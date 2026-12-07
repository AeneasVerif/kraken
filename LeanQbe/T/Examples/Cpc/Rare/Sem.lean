/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Match
public import LeanQbe.T.Examples.Cpc.Dag.Sound
import Init.Omega

/-!
# Semantic Soundness of RARE Patterns & Rules (`Cpc.Rare.Sem`)

Bridges `Cpc.Rare.Pat` / `Cpc.Rare.Match` (`Rare.DagView`) to `Cpc.Dag.Sound` (`Dag.DagView`)
and `Cpc.SmtLib2` (`Wire.TheoryModel`):

1. `toRareDagView` — views any combined `Dag.DagView` (`PROB ‖ CERT`) as a `Rare.DagView`
   preserving operators, children, bit-widths, sort tags, literal constants, and variadic nils.
2. `SemInst`, `PatDenotes`, `SemGuardHolds`, `Rule.Sound`, `RewriteRule.Sound`, `VerifiedRule`,
   and `SemRomSound` — theory-model semantics for RARE patterns, guards, rewrite rules, and ROMs.
3. `patMatch_patDenotes`, `guardEval_imp_semGuardHolds`, `rule_sound_dag`,
   `rareVmExecStep_dag_sound`, and `rareVmExec_dag_sound` — end-to-end instantiation soundness
   (`<= std3`, `0` unsafe).
4. Shared `DynVal`, `PatDenotes`, `evalPatPureOp?`, `foldLeft1`, and theory-operator lemmas
   backing `Cpc.Rare.Tactics`.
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
  | some .and, some r =>
    r.ar == .inline0 && r.op == NodeOp.boolTrue.toUInt16
  | some .or, some r | some .xor, some r =>
    r.ar == .inline0 && r.op == NodeOp.boolFalse.toUInt16
  | some .intAdd, some _ =>
    d.intLitAt? nid == some 0
  | some .intMul, some _ =>
    d.intLitAt? nid == some 1
  | some .bvand, some _ =>
    match rareBvLitConst? d nid with
    | some (w, n) => 0 < w && n == 2 ^ w - 1
    | none => false
  | some .bvor, some _ | some .bvxor, some _ | some .bvadd, some _ =>
    match rareBvLitConst? d nid with
    | some (w, n) => 0 < w && n == 0
    | none => false
  | some .bvmul, some _ =>
    match rareBvLitConst? d nid with
    | some (w, n) => 0 < w && n == 1
    | none => false
  | _, _ => false

/-- Present a combined `PROB ‖ CERT` `Dag.DagView` as a `Rare.DagView` for the RARE VM. -/
def toRareDagView (d : Dag.DagView) : DagView :=
  { nodeOp := d.nodeOpCode
    nodeArgs := fun nid => match d.nodeChildren? nid with | some cs => cs.toArray | none => #[]
    nodeBitWidth := d.nodeBitWidth
    nodeConst := rareNodeConst d
    nodeSort := fun nid => sortTagOfSmtSort (d.nodeSort nid)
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
def isRareConstOp : NodeOp → Bool
  | .boolTrue | .boolFalse => true
  | _ => false

/-- Variadic associative operators allowed in `Pat.appv` and `rareNodeIsNil`. -/
def isVariadicOp : NodeOp → Bool
  | .and | .or | .xor | .intAdd | .intMul | .bvand | .bvor | .bvxor | .bvadd | .bvmul => true
  | _ => false

/-- Indexed bit-vector operators whose numeral parameters are `Int.ofNat` children. -/
def isIndexedBvOp : NodeOp → Bool
  | .bvextract | .bvZeroExtend | .bvSignExtend | .bvRepeat
  | .bvRotateLeft | .bvRotateRight | .intToBv => true
  | _ => false

/-- Non-binder, sort-unambiguous theory operators permitted inside `Pat.app`. -/
def isRarePureOp : NodeOp → Bool
  | .boolTrue | .boolFalse | .not | .and | .or | .xor | .implies | .eq | .distinct | .ite
  | .intNegOp | .intAbs | .intPow2 | .intLog2 | .intDivByZero | .modByZero | .intIsPow2
  | .intAdd | .intMul | .intSub | .intDiv | .intMod | .intDivTotal | .intModTotal
  | .intLe | .intLt | .intGe | .intGt
  | .toReal | .toInt | .isInt | .realNegOp | .realAbs | .realDivByZero
  | .realAdd | .realMul | .realSub | .realDiv | .realDivTotal
  | .realLe | .realLt | .realGe | .realGt
  | .bvnot | .bvneg | .bvnego | .ubvToInt | .sbvToInt | .bvSize
  | .bvand | .bvor | .bvxor | .bvadd | .bvmul | .bvnand | .bvnor | .bvxnor
  | .bvsub | .bvudiv | .bvurem | .bvsdiv | .bvsrem | .bvsmod | .bvshl | .bvlshr | .bvashr
  | .bvcomp | .bvconcat | .bvult | .bvule | .bvugt | .bvuge | .bvslt | .bvsle | .bvsgt | .bvsge
  | .bvuaddo | .bvsaddo | .bvumulo | .bvsmulo | .bvusubo | .bvssubo | .bvsdivo
  | .bvextract | .bvZeroExtend | .bvSignExtend | .bvRepeat
  | .bvRotateLeft | .bvRotateRight | .intToBv
  | .arraySelect | .arrayStore | .purify | .arrayDeqDiff
  | .seqUnit | .seqConcat | .seqLen => true
  | _ => false

/-- Pure theory-model evaluator for `Pat.app` and non-empty `Pat.appv` nodes. -/
noncomputable def evalPatPureOp? (tm : TheoryModel) (op : NodeOp)
    (vals : List (DynVal tm.R tm.U tm.D)) : Option (DynVal tm.R tm.U tm.D) :=
  match op with
  | .bvextract =>
    match vals with
    | [⟨.int, .ofNat hi⟩, ⟨.int, .ofNat lo⟩, ⟨.bv _, x⟩] =>
      some ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩
    | _ => none
  | .bvZeroExtend =>
    match vals with
    | [⟨.int, .ofNat k⟩, ⟨.bv w, x⟩] =>
      some ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩
    | _ => none
  | .bvSignExtend =>
    match vals with
    | [⟨.int, .ofNat k⟩, ⟨.bv w, x⟩] =>
      some ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩
    | _ => none
  | .bvRepeat =>
    match vals with
    | [⟨.int, .ofNat k⟩, ⟨.bv w, x⟩] =>
      some ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩
    | _ => none
  | .bvRotateLeft =>
    match vals with
    | [⟨.int, .ofNat k⟩, ⟨.bv w, x⟩] =>
      some ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩
    | _ => none
  | .bvRotateRight =>
    match vals with
    | [⟨.int, .ofNat k⟩, ⟨.bv w, x⟩] =>
      some ⟨.bv w, Ops.Bv.bvrotateRight k x⟩
    | _ => none
  | .intToBv =>
    match vals with
    | [⟨.int, .ofNat w⟩, ⟨.int, n⟩] =>
      some ⟨.bv w, Ops.Bv.intToBv w n⟩
    | _ => none
  | _ => evalTheoryOp? tm op .bool vals

/-- Semantic nil identity value for a variadic RARE operator `sop`. -/
def IsVariadicNil (tm : TheoryModel) (sop : NodeOp)
    (v : DynVal tm.R tm.U tm.D) : Prop :=
  match sop with
  | .and => v = ⟨.bool, True⟩
  | .or | .xor => v = ⟨.bool, False⟩
  | .intAdd => v = ⟨.int, 0⟩
  | .intMul => v = ⟨.int, 1⟩
  | .bvand => ∃ w, 0 < w ∧ v = ⟨.bv w, BitVec.allOnes w⟩
  | .bvor | .bvxor | .bvadd => ∃ w, 0 < w ∧ v = ⟨.bv w, 0#w⟩
  | .bvmul => ∃ w, 0 < w ∧ v = ⟨.bv w, BitVec.ofNat w 1⟩
  | _ => False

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
  match sop with
  | .and => foldLeft1 Ops.Core.smtAnd True ps
  | .or => foldLeft1 Ops.Core.smtOr False ps
  | .xor => foldLeft1 Ops.Core.smtXor False ps
  | _ => False

/-- Fixed-width bit-vector binary arithmetic/shift ops handled uniformly. -/
def isBvBinOp : NodeOp → Bool
  | .bvnand | .bvnor | .bvxnor | .bvsub | .bvudiv | .bvurem
  | .bvsdiv | .bvsrem | .bvsmod | .bvshl | .bvlshr | .bvashr => true
  | _ => false

/-- Semantics lookup for fixed-width binary BV ops. -/
def bvBinSem (op : NodeOp) {w : Nat} (x y : BitVec w) : BitVec w :=
  match op with
  | .bvnand => Ops.Bv.bvnand x y
  | .bvnor => Ops.Bv.bvnor x y
  | .bvxnor => Ops.Bv.bvxnor x y
  | .bvsub => Ops.Bv.bvsub x y
  | .bvudiv => Ops.Bv.bvudiv x y
  | .bvurem => Ops.Bv.bvurem x y
  | .bvsdiv => Ops.Bv.bvsdiv x y
  | .bvsrem => Ops.Bv.bvsrem x y
  | .bvsmod => Ops.Bv.bvsmod x y
  | .bvshl => Ops.Bv.bvshl x y
  | .bvlshr => Ops.Bv.bvlshr x y
  | .bvashr => Ops.Bv.bvashr x y
  | _ => 0#w

/-- Bit-vector comparison and overflow predicates returning `Bool` (`Prop`). -/
def isBvCmpOp : NodeOp → Bool
  | .bvult | .bvule | .bvugt | .bvuge | .bvslt | .bvsle | .bvsgt | .bvsge
  | .bvuaddo | .bvsaddo | .bvumulo | .bvsmulo | .bvusubo | .bvssubo | .bvsdivo => true
  | _ => false

/-- Semantics lookup for BV comparison/overflow predicates. -/
def bvCmpSem (op : NodeOp) {w : Nat} (x y : BitVec w) : Prop :=
  match op with
  | .bvult => Ops.Bv.bvult x y
  | .bvule => Ops.Bv.bvule x y
  | .bvugt => Ops.Bv.bvugt x y
  | .bvuge => Ops.Bv.bvuge x y
  | .bvslt => Ops.Bv.bvslt x y
  | .bvsle => Ops.Bv.bvsle x y
  | .bvsgt => Ops.Bv.bvsgt x y
  | .bvsge => Ops.Bv.bvsge x y
  | .bvuaddo => Ops.Bv.bvuaddo x y
  | .bvsaddo => Ops.Bv.bvsaddo x y
  | .bvumulo => Ops.Bv.bvumulo x y
  | .bvsmulo => Ops.Bv.bvsmulo x y
  | .bvusubo => Ops.Bv.bvusubo x y
  | .bvssubo => Ops.Bv.bvssubo x y
  | .bvsdivo => Ops.Bv.bvsdivo x y
  | _ => False

/-- Variadic bit-vector operators (`bvand`, `bvor`, `bvxor`, `bvadd`, `bvmul`). -/
def isBvVariadicOp : NodeOp → Bool
  | .bvand | .bvor | .bvxor | .bvadd | .bvmul => true
  | _ => false

/-- Fold helper for variadic bit-vector operators matching `evalTheoryOp?`. -/
def bvVariadicFold {w : Nat} (sop : NodeOp) (xs : List (BitVec w)) : BitVec w :=
  match sop with
  | .bvand => foldLeft1 Ops.Bv.bvand (BitVec.allOnes w) xs
  | .bvor => foldLeft1 Ops.Bv.bvor (0#w) xs
  | .bvxor => foldLeft1 Ops.Bv.bvxor (0#w) xs
  | .bvadd => foldLeft1 Ops.Bv.bvadd (0#w) xs
  | .bvmul => foldLeft1 Ops.Bv.bvmul (BitVec.ofNat w 1) xs
  | _ => 0#w

/-- Result bit-width of single-parameter indexed BV operators. -/
def bvIndexed1Width (op : NodeOp) (k w : Nat) : Nat :=
  match op with
  | .bvZeroExtend | .bvSignExtend => w + k
  | .bvRepeat => w * k
  | _ => w

/-- Semantics lookup for single-parameter indexed BV operators. -/
def bvIndexed1Sem (op : NodeOp) (k : Nat) {w : Nat} (x : BitVec w) :
    BitVec (bvIndexed1Width op k w) :=
  match op with
  | .bvZeroExtend => Ops.Bv.bvzeroExtend k x
  | .bvSignExtend => Ops.Bv.bvsignExtend k x
  | .bvRepeat => Ops.Bv.bvrepeat k x
  | .bvRotateLeft => Ops.Bv.bvrotateLeft k x
  | .bvRotateRight => Ops.Bv.bvrotateRight k x
  | _ => 0#_

/-- Total unary integer operators returning `Int`. -/
def isIntUnOp : NodeOp → Bool
  | .intNegOp | .intAbs | .intPow2 | .intLog2 => true
  | _ => false

/-- Semantics lookup for unary integer operators. -/
def intUnSem (op : NodeOp) (a : Int) : Int :=
  match op with
  | .intNegOp => Ops.Ints.intNeg a
  | .intAbs => Ops.Ints.intAbs a
  | .intPow2 => Ops.Ints.intPow2 a
  | .intLog2 => Ops.Ints.intLog2 a
  | _ => 0

/-- Total binary integer operators returning `Int`. -/
def isIntBinTotalOp : NodeOp → Bool
  | .intSub | .intDivTotal | .intModTotal => true
  | _ => false

/-- Semantics lookup for total binary integer operators. -/
def intBinTotalSem (op : NodeOp) (a b : Int) : Int :=
  match op with
  | .intSub => Ops.Ints.intSub a b
  | .intDivTotal => Ops.Ints.intDivTotal a b
  | .intModTotal => Ops.Ints.intModTotal a b
  | _ => 0

/-- Integer comparison predicates returning `Prop`. -/
def isIntCmpOp : NodeOp → Bool
  | .intLe | .intLt | .intGe | .intGt => true
  | _ => false

/-- Semantics lookup for integer comparison predicates. -/
def intCmpSem (op : NodeOp) (a b : Int) : Prop :=
  match op with
  | .intLe => Ops.Ints.intLe a b
  | .intLt => Ops.Ints.intLt a b
  | .intGe => Ops.Ints.intGe a b
  | .intGt => Ops.Ints.intGt a b
  | _ => False

/-- Variadic integer arithmetic operators (`intAdd`, `intMul`). -/
def isIntVariadicOp : NodeOp → Bool
  | .intAdd | .intMul => true
  | _ => false

/-- Fold helper for variadic integer arithmetic matching `evalTheoryOp?`. -/
def intVariadicFold (sop : NodeOp) (ns : List Int) : Int :=
  match sop with
  | .intAdd => foldLeft1 Ops.Ints.intAdd 0 ns
  | .intMul => foldLeft1 Ops.Ints.intMul 1 ns
  | _ => 0

end

/-! ## 3. BitVec Limb & Operator Family Helper Lemmas -/

public section

private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := by
  have hb : (a == b) = true := by
    cases heq : (a == b)
    · simp [bne, heq] at h
    · rfl
  exact beq_iff_eq.mp hb

private theorem nodeOp_eq_of_bne_false {a b : NodeOp}
    (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem arityCode_eq_of_bne_false {a b : ArityCode}
    (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem arityCode_eq_of_beq {a b : ArityCode}
    (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem bool_or_false_left {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a <;> simp_all

private theorem bool_or_false_right {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a <;> cases b <;> simp_all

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
theorem limbsToNat_lt_of_bvLitCanonicalB :
    ∀ (limbs : List UInt64) (w : Nat),
      bvLitCanonicalB w limbs = true → limbsToNat limbs < 2 ^ w
  | [], w, _ => by rw [limbsToNat_nil]; exact Nat.two_pow_pos w
  | a :: rest, w, h => by
    unfold bvLitCanonicalB at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hlen, htop⟩
    cases rest with
    | nil =>
      have hwPos : 0 < w := by
        cases w with
        | zero => simp at hlen
        | succ _ => exact Nat.succ_pos _
      have hwLe : w ≤ 64 := by simp at hlen; omega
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
        simpa [List.length_cons, Nat.add_assoc] using hlen
      have hdiv2 : 2 ≤ (w + 63) / 64 := by omega
      have hwGt : 64 < w := by omega
      have hlenSub : (b :: rest').length = (w - 64 + 63) / 64 := by
        rw [List.length_cons]; omega
      have hremSub : (w - 64) % 64 = w % 64 := by omega
      have hlast : (b :: rest').getLast? = (a :: b :: rest').getLast? := by
        simp [List.getLast?_cons]
      have hcan : bvLitCanonicalB (w - 64) (b :: rest') = true := by
        unfold bvLitCanonicalB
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

theorem isBinderNodeOp_eq_false_of_isRarePureOp {op : NodeOp}
    (hpure : isRarePureOp op = true) : isBinderNodeOp op = false := by
  cases op <;> simp [isRarePureOp, isBinderNodeOp] at hpure ⊢

theorem isRarePureOp_of_isVariadicOp {op : NodeOp}
    (hv : isVariadicOp op = true) : isRarePureOp op = true := by
  cases op <;> simp [isVariadicOp, isRarePureOp] at hv ⊢

theorem isRarePureOp_of_isRareConstOp {op : NodeOp}
    (hc : isRareConstOp op = true) : isRarePureOp op = true := by
  cases op <;> simp [isRareConstOp, isRarePureOp] at hc ⊢

theorem isIndexedBvOp_false_of_isVariadicOp {op : NodeOp}
    (hv : isVariadicOp op = true) : isIndexedBvOp op = false := by
  cases op <;> simp [isVariadicOp, isIndexedBvOp] at hv ⊢

theorem evalTheoryOp?_ignore_declSort_of_pure {tm : TheoryModel} {op : NodeOp}
    (hpure : isRarePureOp op = true) (declSort : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) :
    evalTheoryOp? tm op declSort vals = evalTheoryOp? tm op .bool vals := by
  cases op <;> first
    | (simp [isRarePureOp] at hpure; done)
    | (unfold evalTheoryOp?; rfl)

theorem evalPatPureOp?_eq_evalTheoryOp? {tm : TheoryModel} {op : NodeOp}
    (hnon : isIndexedBvOp op = false) (declSort : SmtSort) (hpure : isRarePureOp op = true)
    (vals : List (DynVal tm.R tm.U tm.D)) :
    evalPatPureOp? tm op vals = evalTheoryOp? tm op declSort vals := by
  rw [evalTheoryOp?_ignore_declSort_of_pure hpure declSort vals]
  cases op <;> first
    | rfl
    | (simp [isIndexedBvOp] at hnon; done)
    | (simp [isRarePureOp] at hpure; done)

/-! ## 4. `Dag.DagView` Characterization & `PatMatch → PatDenotes` Soundness -/

theorem dag_nodeRec?_none_of_ge {d : Dag.DagView} {nid : Nat} (hge : d.nNodes ≤ nid) :
    d.nodeRec? nid = none := by
  unfold Dag.DagView.nodeRec? Dag.DagView.nNodes at *
  have hp : ¬ nid < d.prob.nodes.size := by omega
  have hc : ¬ nid - d.prob.nodes.size < d.cert.nodesX.size := by omega
  simp [hp, hc]

theorem dag_evalDagNode_sort_all {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    (nid : Nat) (env : VarEnv M.R M.U M.D) :
    (d.evalDagNode M nid env).1 = d.nodeSort nid := by
  by_cases hlt : nid < d.nNodes
  · exact d.dagWf_evalDagNode_sort hwf M hlt env
  · have hge : d.nNodes ≤ nid := Nat.le_of_not_lt hlt
    have hnone : d.nodeRec? nid = none := dag_nodeRec?_none_of_ge hge
    rw [d.evalDagNode_eq M nid env]
    unfold Dag.evalDagStep Dag.evalDagStep?
    simp [hnone]

theorem dag_nodeOp?_of_lt {d : Dag.DagView} (hwf : d.Wf) {nid : Nat} (hn : nid < d.nNodes) :
    ∃ op : NodeOp, d.nodeOp? nid = some op ∧ op.toUInt16 = d.nodeOpCode nid := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  rcases d.allNodes_node_local_spec hvt hn with
    ⟨r, _, _, _, _, hr, _, _, _, _, _, _, _, hrec⟩
  have hopSome : ∃ op : NodeOp, NodeOp.ofUInt16? r.op = some op :=
    (Dag.validateNodeRec?_inv hrec).2.1
  rcases hopSome with ⟨op, hop⟩
  refine ⟨op, ?_, ?_⟩
  · simp [Dag.DagView.nodeOp?, hr, hop]
  · simp only [Dag.DagView.nodeOpCode, hr]
    exact Dag.toUInt16_of_nodeOpOfUInt16? hop

theorem dag_nodeOp?_of_nodeOpCode {d : Dag.DagView} (hwf : d.Wf) {nid : Nat}
    (hn : nid < d.nNodes) {opCode : UInt16} {sop : NodeOp}
    (hdec : NodeOp.ofUInt16? opCode = some sop) (hcode : d.nodeOpCode nid = opCode) :
    d.nodeOp? nid = some sop := by
  rcases dag_nodeOp?_of_lt hwf hn with ⟨op, hop, hto⟩
  have heq : op = sop := by
    have : NodeOp.ofUInt16? op.toUInt16 = some sop := by
      rw [hto, hcode]; exact hdec
    rw [NodeOp.ofUInt16?_toUInt16] at this
    exact Option.some.inj this
  simpa [heq] using hop

theorem dag_intLitAt?_evalDagNode {d : Dag.DagView} (M : Model d.sig) {nid : Nat} {z : Int}
    (hz : d.intLitAt? nid = some z) (env : VarEnv M.R M.U M.D) :
    d.nodeSort nid = .int ∧ d.nodeBitWidth nid = 0 ∧
      d.evalDagNode M nid env = ⟨.int, z⟩ := by
  unfold Dag.DagView.intLitAt? at hz
  cases hr : d.nodeRec? nid with
  | none => rw [hr] at hz; simp [bind, Option.bind] at hz
  | some r =>
    rw [hr] at hz
    simp only [bind, Option.bind] at hz
    cases har : (r.ar != .literal) with
    | true => simp [har] at hz
    | false =>
      simp only [har, Bool.false_eq_true, ↓reduceIte] at hz
      have harEq : r.ar = .literal := arityCode_eq_of_bne_false har
      cases hbad : (d.sortOf r.sortId.toNat != .int ||
          decide (r.a0.toNat + r.a1.toNat > (d.litsForNode nid).size)) with
      | true => simp [hbad] at hz
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hz
        have hsortEq : d.sortOf r.sortId.toNat = .int :=
          eq_of_bne_false (bool_or_false_left hbad)
        have hsortInt : d.nodeSort nid = .int := by simp [Dag.DagView.nodeSort, hr, hsortEq]
        have hbw0 : d.nodeBitWidth nid = 0 := by simp [Dag.DagView.nodeBitWidth, hsortInt]
        cases hlim : extractLitLimbs? (d.litsForNode nid) r.a0.toNat r.a1.toNat with
        | none => simp [hlim] at hz
        | some limbs =>
          simp only [hlim] at hz
          by_cases hpos : r.op == NodeOp.intPos.toUInt16
          · simp only [hpos, ↓reduceIte] at hz
            split at hz
            · simp only [Option.some.injEq] at hz; subst hz
              refine ⟨hsortInt, hbw0, ?_⟩
              exact d.evalDagNode_intPos M hr (beq_iff_eq.mp hpos) harEq hlim env
            · simp at hz
          · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hz
            by_cases hneg : r.op == NodeOp.intNeg.toUInt16
            · simp only [hneg, ↓reduceIte] at hz
              split at hz
              · simp only [Option.some.injEq] at hz; subst hz
                refine ⟨hsortInt, hbw0, ?_⟩
                exact d.evalDagNode_intNeg M hr (beq_iff_eq.mp hneg) harEq hlim env
              · simp at hz
            · simp [hneg] at hz

theorem dag_natLitAt?_evalDagNode {d : Dag.DagView} (M : Model d.sig) {nid n : Nat}
    (hn : d.natLitAt? nid = some n) (env : VarEnv M.R M.U M.D) :
    d.nodeSort nid = .int ∧ d.evalDagNode M nid env = ⟨.int, Int.ofNat n⟩ := by
  unfold Dag.DagView.natLitAt? at hn
  cases hr : d.nodeRec? nid with
  | none => rw [hr] at hn; simp [bind, Option.bind] at hn
  | some r =>
    rw [hr] at hn
    simp only [bind, Option.bind] at hn
    cases h1 : (r.ar != .literal || r.op != NodeOp.intPos.toUInt16) with
    | true => simp [h1] at hn
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hn
      have harEq : r.ar = .literal := arityCode_eq_of_bne_false (bool_or_false_left h1)
      have hopEq : r.op = NodeOp.intPos.toUInt16 := eq_of_bne_false (bool_or_false_right h1)
      cases h2 : (d.sortOf r.sortId.toNat != .int ||
          decide (r.a0.toNat + r.a1.toNat > (d.litsForNode nid).size)) with
      | true => simp [h2] at hn
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hn
        have hsortInt : d.nodeSort nid = .int := by
          simp [Dag.DagView.nodeSort, hr, eq_of_bne_false (bool_or_false_left h2)]
        cases hlim : extractLitLimbs? (d.litsForNode nid) r.a0.toNat r.a1.toNat with
        | none => simp [hlim] at hn
        | some limbs =>
          simp only [hlim] at hn
          split at hn
          · simp only [Option.some.injEq] at hn; subst hn
            exact ⟨hsortInt, d.evalDagNode_intPos M hr hopEq harEq hlim env⟩
          · simp at hn

theorem rareBvLitConst?_evalDagNode {d : Dag.DagView} (M : Model d.sig)
    {nid w n : Nat} (hbv : rareBvLitConst? d nid = some (w, n))
    (env : VarEnv M.R M.U M.D) :
    0 < w ∧ d.nodeSort nid = .bv w ∧ d.nodeBitWidth nid = w ∧ n < 2 ^ w ∧
      d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w n⟩ := by
  unfold rareBvLitConst? at hbv
  cases hr : d.nodeRec? nid with
  | none => rw [hr] at hbv; simp [bind, Option.bind] at hbv
  | some r =>
    rw [hr] at hbv
    simp only [bind, Option.bind] at hbv
    cases hbad : (r.ar != .literal || r.op != NodeOp.bvLit.toUInt16 ||
        decide (r.a0.toNat + r.a1.toNat > (d.litsForNode nid).size)) with
    | true => simp [hbad] at hbv
    | false =>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hbv
      have hbadL := bool_or_false_left hbad
      have harEq : r.ar = .literal := arityCode_eq_of_bne_false (bool_or_false_left hbadL)
      have hopEq : r.op = NodeOp.bvLit.toUInt16 := eq_of_bne_false (bool_or_false_right hbadL)
      cases hns : d.nodeSort nid with
      | bv w' =>
        simp only [hns] at hbv
        by_cases hw0 : w' == 0
        · simp [hw0] at hbv
        · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at hbv
          have hwPos : 0 < w' := Nat.pos_of_ne_zero (fun h => hw0 (beq_iff_eq.mpr h))
          cases hlim : extractLitLimbs? (d.litsForNode nid) r.a0.toNat r.a1.toNat with
          | none => simp [hlim] at hbv
          | some limbs =>
            simp only [hlim] at hbv
            by_cases hcan : bvLitCanonicalB w' limbs
            · simp only [hcan, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbv
              rcases hbv with ⟨rfl, rfl⟩
              refine ⟨hwPos, rfl, by simp [Dag.DagView.nodeBitWidth, hns],
                limbsToNat_lt_of_bvLitCanonicalB limbs w' hcan, ?_⟩
              exact d.evalDagNode_bvLit M hr hopEq harEq hns hlim env
            · simp [hcan] at hbv
      | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
        simp [hns] at hbv

theorem rareNodeConst_evalDagNode {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {z : Int} (hz : rareNodeConst d nid = some z)
    (env : VarEnv M.R M.U M.D) :
    (d.nodeSort nid = .int ∧ d.nodeBitWidth nid = 0 ∧
      d.evalDagNode M nid env = ⟨.int, z⟩) ∨
    (∃ w : Nat, 0 < w ∧ 0 ≤ z ∧ z < 2 ^ w ∧
      d.nodeSort nid = .bv w ∧ d.nodeBitWidth nid = w ∧
      d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w z.toNat⟩) := by
  unfold rareNodeConst at hz
  cases hi : d.intLitAt? nid with
  | some zi =>
    rw [hi] at hz; simp only [Option.some.injEq] at hz; subst hz
    left; exact dag_intLitAt?_evalDagNode M hi env
  | none =>
    rw [hi] at hz
    cases hbv : rareBvLitConst? d nid with
    | none => rw [hbv] at hz; cases hz
    | some pair =>
      rcases pair with ⟨w, n⟩
      rw [hbv] at hz; simp only [Option.some.injEq] at hz; subst hz
      rcases rareBvLitConst?_evalDagNode M hbv env with ⟨hwPos, hsort, hbw, hnLt, hev⟩
      right
      refine ⟨w, hwPos, Int.zero_le_ofNat n, ?_, hsort, hbw, ?_⟩
      · have : (↑n : Int) < ↑(2 ^ w) := Int.ofNat_lt.mpr hnLt
        simpa using this
      · simpa using hev

theorem rareNodeConst_int_of_bw_zero {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {z : Int} (hbw : d.nodeBitWidth nid = 0)
    (hz : rareNodeConst d nid = some z) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M nid env = ⟨.int, z⟩ := by
  rcases rareNodeConst_evalDagNode M hz env with h | ⟨w, hwPos, _, _, _, hbw', hev⟩
  · exact h.2.2
  · omega

theorem rareNodeConst_bv_of_bw_pos {d : Dag.DagView} (M : Model d.sig)
    {nid w : Nat} {z : Int} (hw : 0 < w) (hbw : d.nodeBitWidth nid = w)
    (hz : rareNodeConst d nid = some z) (env : VarEnv M.R M.U M.D) :
    0 ≤ z ∧ z < 2 ^ w ∧ d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w z.toNat⟩ := by
  rcases rareNodeConst_evalDagNode M hz env with ⟨_, hbw0, _⟩ | ⟨w', _, h0, hlt, _, hbw', hev⟩
  · omega
  · have hweq : w' = w := by omega
    subst hweq
    exact ⟨h0, hlt, hev⟩

theorem bitVec_ofNat_allOnes (w : Nat) : BitVec.ofNat w (2 ^ w - 1) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)

theorem rareNodeIsNil_evalDagNode {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {sop : NodeOp} (hv : isVariadicOp sop = true)
    (hnil : rareNodeIsNil d sop.toUInt16 nid = true) (env : VarEnv M.R M.U M.D) :
    IsVariadicNil (toTheoryModel M) sop (d.evalDagNode M nid env) := by
  cases hr : d.nodeRec? nid with
  | none =>
    simp only [rareNodeIsNil, NodeOp.ofUInt16?_toUInt16, hr] at hnil
    cases hnil
  | some r =>
    simp only [rareNodeIsNil, NodeOp.ofUInt16?_toUInt16, hr] at hnil
    cases sop <;> try (simp [isVariadicOp] at hv; done)
    · simp only [Bool.and_eq_true] at hnil
      exact (d.evalDagNode_boolTrue M hr (beq_iff_eq.mp hnil.2)
        (arityCode_eq_of_beq hnil.1) env).1
    · simp only [Bool.and_eq_true] at hnil
      exact (d.evalDagNode_boolFalse M hr (beq_iff_eq.mp hnil.2)
        (arityCode_eq_of_beq hnil.1) env).1
    · simp only [Bool.and_eq_true] at hnil
      exact (d.evalDagNode_boolFalse M hr (beq_iff_eq.mp hnil.2)
        (arityCode_eq_of_beq hnil.1) env).1
    · exact (dag_intLitAt?_evalDagNode M (beq_iff_eq.mp hnil) env).2.2
    · exact (dag_intLitAt?_evalDagNode M (beq_iff_eq.mp hnil) env).2.2
    · cases hbv : rareBvLitConst? d nid with
      | none => rw [hbv] at hnil; cases hnil
      | some pair =>
        rcases pair with ⟨w, n⟩
        simp only [hbv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
        rcases hnil with ⟨hwPos, rfl⟩
        rcases rareBvLitConst?_evalDagNode M hbv env with ⟨_, _, _, _, hev⟩
        refine ⟨w, hwPos, ?_⟩
        dsimp only [toTheoryModel]
        rw [hev, bitVec_ofNat_allOnes w]
    · cases hbv : rareBvLitConst? d nid with
      | none => rw [hbv] at hnil; cases hnil
      | some pair =>
        rcases pair with ⟨w, n⟩
        simp only [hbv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
        rcases hnil with ⟨hwPos, rfl⟩
        exact ⟨w, hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩
    · cases hbv : rareBvLitConst? d nid with
      | none => rw [hbv] at hnil; cases hnil
      | some pair =>
        rcases pair with ⟨w, n⟩
        simp only [hbv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
        rcases hnil with ⟨hwPos, rfl⟩
        exact ⟨w, hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩
    · cases hbv : rareBvLitConst? d nid with
      | none => rw [hbv] at hnil; cases hnil
      | some pair =>
        rcases pair with ⟨w, n⟩
        simp only [hbv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
        rcases hnil with ⟨hwPos, rfl⟩
        exact ⟨w, hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩
    · cases hbv : rareBvLitConst? d nid with
      | none => rw [hbv] at hnil; cases hnil
      | some pair =>
        rcases pair with ⟨w, n⟩
        simp only [hbv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
        rcases hnil with ⟨hwPos, rfl⟩
        exact ⟨w, hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩

private theorem extractBoundedPoolChildren?_zero (pool : Array UInt32) (bound off : Nat) :
    extractBoundedPoolChildren? pool bound off 0 = some [] := rfl

private theorem extractBoundedPoolChildren?_succ (pool : Array UInt32) (bound off k : Nat) :
    extractBoundedPoolChildren? pool bound off (k + 1) =
      if hOff : off < pool.size then
        if hc : pool[off].toNat < bound then
          match extractBoundedPoolChildren? pool bound (off + 1) k with
          | some rest => some (⟨pool[off].toNat, hc⟩ :: rest)
          | none => none
        else none
      else none := rfl

private theorem extractPoolChildren?_zero (pool : Array UInt32) (bound off : Nat) :
    extractPoolChildren? pool bound off 0 = some [] := rfl

private theorem extractPoolChildren?_succ (pool : Array UInt32) (bound off k : Nat) :
    extractPoolChildren? pool bound off (k + 1) =
      if h : off < pool.size then
        let c := pool[off].toNat
        if c < bound then
          match extractPoolChildren? pool bound (off + 1) k with
          | some rest => some (c :: rest)
          | none => none
        else none
      else none := rfl

private theorem extractPoolChildren?_of_bounded (pool : Array UInt32) (bound off cnt : Nat) :
    ∀ bcs : List { c : Nat // c < bound },
      extractBoundedPoolChildren? pool bound off cnt = some bcs →
      extractPoolChildren? pool bound off cnt = some (bcs.map Subtype.val) := by
  induction cnt generalizing off with
  | zero =>
    intro bcs h
    rw [extractBoundedPoolChildren?_zero] at h
    rw [extractPoolChildren?_zero]
    simp only [Option.some.injEq] at h
    subst h; rfl
  | succ k ih =>
    intro bcs h
    rw [extractBoundedPoolChildren?_succ] at h
    rw [extractPoolChildren?_succ]
    by_cases hoff : off < pool.size
    · simp only [hoff, ↓reduceDIte] at h ⊢
      by_cases hc : pool[off].toNat < bound
      · simp only [hc, ↓reduceDIte] at h
        cases hrec : extractBoundedPoolChildren? pool bound (off + 1) k with
        | none => rw [hrec] at h; cases h
        | some rest =>
          rw [hrec] at h
          simp only [Option.some.injEq] at h
          subst h
          rw [ih (off + 1) rest hrec]
          simp only [hc, ↓reduceIte]; rfl
      · simp only [hc, ↓reduceDIte] at h
        cases h
    · simp only [hoff, ↓reduceDIte] at h
      cases h

private theorem validateNodeRec?_reject_nonPureAr {localPool : Array UInt32}
    {localLits : Array UInt64} {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo} {op : NodeOp}
    (hrec : validateNodeRec? localPool localLits sorts syms acc r = some info)
    (hop : NodeOp.ofUInt16? r.op = some op) (hpure : isRarePureOp op = true) :
    (r.ar = .inline0 → r.a0 = 0 ∧ r.a1 = 0) ∧
    (r.ar = .inline1 → r.a0.toNat < acc.size ∧ r.a1 = 0) ∧
    (r.ar = .inline2 → r.a0.toNat < acc.size ∧ r.a1.toNat < acc.size) ∧
    (r.ar ≠ .symRef ∧ r.ar ≠ .symApp ∧ r.ar ≠ .literal) := by
  have harCases : ∀ h : r.ar = .symRef ∨ r.ar = .symApp ∨ r.ar = .literal, False := by
    intro h
    unfold validateNodeRec? at hrec
    split at hrec
    · simp only [hop, bind, Option.bind] at hrec
      rcases h with har | har | har
      · simp only [har] at hrec
        split at hrec
        · simp at hrec
        · rename_i hok
          simp only [Bool.or_eq_true, not_or] at hok
          have hopS : op = .symRef := nodeOp_eq_of_bne_false (Bool.eq_false_iff.mpr hok.1)
          subst hopS; simp [isRarePureOp] at hpure
      · simp only [har] at hrec
        split at hrec
        · simp at hrec
        · rename_i hok
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
          have hopS : op = .symApp := nodeOp_eq_of_bne_false (Bool.eq_false_iff.mpr hok.1.1)
          subst hopS; simp [isRarePureOp] at hpure
      · simp only [har] at hrec
        split at hrec
        · simp at hrec
        · cases hex : extractLitLimbs? localLits r.a0.toNat r.a1.toNat with
          | none => simp [hex] at hrec
          | some limbs =>
            simp only [hex] at hrec
            cases op <;> simp [isRarePureOp] at hpure hrec
    · simp at hrec
  refine ⟨?_, ?_, ?_, fun h => harCases (.inl h), fun h => harCases (.inr (.inl h)),
    fun h => harCases (.inr (.inr h))⟩
  · intro har
    unfold validateNodeRec? at hrec
    split at hrec
    · simp only [hop, har, bind, Option.bind] at hrec
      split at hrec
      · simp at hrec
      · rename_i hok
        simp only [Bool.or_eq_true, not_or] at hok
        exact ⟨eq_of_bne_false (Bool.eq_false_iff.mpr hok.1.2),
          eq_of_bne_false (Bool.eq_false_iff.mpr hok.2)⟩
    · simp at hrec
  · intro har
    unfold validateNodeRec? at hrec
    split at hrec
    · simp only [hop, har, bind, Option.bind] at hrec
      split at hrec
      · simp at hrec
      · rename_i hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
        exact ⟨Nat.lt_of_not_le hok.1.2, eq_of_bne_false (Bool.eq_false_iff.mpr hok.2)⟩
    · simp at hrec
  · intro har
    unfold validateNodeRec? at hrec
    split at hrec
    · simp only [hop, har, bind, Option.bind] at hrec
      split at hrec
      · simp at hrec
      · rename_i hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
        exact ⟨Nat.lt_of_not_le hok.1.2, Nat.lt_of_not_le hok.2⟩
    · simp at hrec

/-- Under `d.Wf`, every node with `isRarePureOp op = true` evaluates via `evalDagPureOp?` over
its `nodeChildren?` list with every child strictly below `cur`. -/
theorem dag_evalDagNode_pureOp_of_wf {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {cur : Nat} (hcur : cur < d.nNodes) {op : NodeOp} (hop : d.nodeOp? cur = some op)
    (hpure : isRarePureOp op = true) (env : VarEnv M.R M.U M.D) :
    ∃ cs : List Nat,
      d.nodeChildren? cur = some cs ∧
      (∀ c ∈ cs, c < cur) ∧
      Dag.evalDagPureOp? d M op (d.nodeSort cur) cs
        (cs.map fun c => d.evalDagNode M c env) = some (d.evalDagNode M cur env) := by
  have hnb : isBinderNodeOp op = false := isBinderNodeOp_eq_false_of_isRarePureOp hpure
  rcases d.dagWf_evalDagStep?_some_nonBinder hwf M hcur hop hnb env with ⟨v, hstep, hev⟩
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  rcases d.allNodes_node_local_spec hvt hcur with
    ⟨r, info, _, _, pref, hr, _, _, _, hpsz, _, _, _, hrec⟩
  have hrop : NodeOp.ofUInt16? r.op = some op := by
    simpa [Dag.DagView.nodeOp?, hr] using hop
  have hrecInv := validateNodeRec?_reject_nonPureAr hrec hrop hpure
  have hnfa : (op == .forallOp) = false := nodeOp_not_forall_of_nobind hnb
  have hnex : (op == .existsOp) = false := nodeOp_not_exists_of_nobind hnb
  rw [hev]
  cases har : r.ar with
  | symRef => exact (hrecInv.2.2.2.1 har).elim
  | symApp => exact (hrecInv.2.2.2.2.1 har).elim
  | literal => exact (hrecInv.2.2.2.2.2 har).elim
  | inline0 =>
    rcases hrecInv.1 har with ⟨ha0, ha1⟩
    refine ⟨[], ?_, fun _ hc => False.elim (List.not_mem_nil hc), ?_⟩
    · simp [Dag.DagView.nodeChildren?, hr, har, ha0, ha1]
    · unfold Dag.evalDagStep? at hstep
      simpa [hr, hrop, har, bind, Option.bind] using hstep
  | inline1 =>
    rcases hrecInv.2.1 har with ⟨ha0, ha1⟩
    have hc0 : r.a0.toNat < cur := by omega
    refine ⟨[r.a0.toNat], ?_, by simp [hc0], ?_⟩
    · simp [Dag.DagView.nodeChildren?, hr, har, hc0, ha1]
    · unfold Dag.evalDagStep? at hstep
      simpa [hr, hrop, har, hc0, bind, Option.bind] using hstep
  | inline2 =>
    rcases hrecInv.2.2.1 har with ⟨ha0, ha1⟩
    have hc0 : r.a0.toNat < cur := by omega
    have hc1 : r.a1.toNat < cur := by omega
    refine ⟨[r.a0.toNat, r.a1.toNat], ?_, ?_, ?_⟩
    · simp [Dag.DagView.nodeChildren?, hr, har, hc0, hc1]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    · unfold Dag.evalDagStep? at hstep
      simpa [hr, hrop, har, hc0, hc1, bind, Option.bind] using hstep
  | pooled =>
    unfold Dag.evalDagStep? at hstep
    simp only [hr, hrop, har, bind, Option.bind] at hstep
    cases hb : extractBoundedPoolChildren? (d.poolForNode cur) cur r.a0.toNat r.a1.toNat with
    | none => simp [hb] at hstep
    | some bChildren =>
      simp only [hb, hnfa, hnex, Bool.false_eq_true, ↓reduceIte] at hstep
      refine ⟨bChildren.map Subtype.val, ?_, ?_, ?_⟩
      · simp [Dag.DagView.nodeChildren?, hr, har,
          extractPoolChildren?_of_bounded _ cur r.a0.toNat r.a1.toNat bChildren hb]
      · intro c hc
        rcases List.mem_map.mp hc with ⟨⟨c', hc'⟩, _, rfl⟩
        exact hc'
      · simpa [List.map_map, Function.comp] using hstep

private theorem evalPatPureOp?_indexed1_aux {d : Dag.DagView} (M : Model d.sig)
    {op : NodeOp} {cK cX : Nat} {env : VarEnv M.R M.U M.D} {dv : DynVal M.R M.U M.D}
    {declSort : SmtSort}
    (hop : op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight)
    (hev : Dag.evalDagPureOp? d M op declSort [cK, cX]
      [d.evalDagNode M cK env, d.evalDagNode M cX env] = some dv) :
    evalPatPureOp? (toTheoryModel M) op
      [d.evalDagNode M cK env, d.evalDagNode M cX env] = some dv := by
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    · unfold Dag.evalDagPureOp? at hev
      revert hev
      cases hx : d.evalDagNode M cX env with
      | mk sx x =>
        cases sx with
        | bv wx =>
          cases hk : d.natLitAt? cK with
          | none =>
            intro hev
            simp only [hk, bind, Option.bind, reduceCtorEq] at hev
          | some k =>
            have hkEval := (dag_natLitAt?_evalDagNode M hk env).2
            intro hev
            simp only [hk, bind, Option.bind, Option.some.injEq] at hev
            subst hev
            dsimp only [evalPatPureOp?, toTheoryModel]
            rw [hkEval]
        | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
          intro hev
          cases hev

theorem evalPatPureOp?_eq_of_evalDagPureOp? {d : Dag.DagView} (M : Model d.sig)
    {op : NodeOp} (hpure : isRarePureOp op = true) {declSort : SmtSort}
    {cs : List Nat} {env : VarEnv M.R M.U M.D} {dv : DynVal M.R M.U M.D}
    (hev : Dag.evalDagPureOp? d M op declSort cs
      (cs.map fun c => d.evalDagNode M c env) = some dv) :
    evalPatPureOp? (toTheoryModel M) op
      (cs.map fun c => d.evalDagNode M c env) = some dv := by
  by_cases hidx : isIndexedBvOp op = false
  · rw [evalPatPureOp?_eq_evalTheoryOp? hidx declSort hpure]
    unfold Dag.evalDagPureOp? at hev
    cases op <;> try exact hev
    all_goals (simp [isIndexedBvOp] at hidx)
  · cases hidxT : isIndexedBvOp op with
    | false => exact (hidx hidxT).elim
    | true =>
      cases op <;> try (simp [isIndexedBvOp] at hidxT; done)
      · rcases cs with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨cX, _ | _⟩⟩⟩ <;>
          try (dsimp only [Dag.evalDagPureOp?] at hev; cases hev; done)
        dsimp only [List.map] at hev ⊢
        unfold Dag.evalDagPureOp? at hev
        revert hev
        cases hx : d.evalDagNode M cX env with
        | mk sx x =>
          cases sx with
          | bv wx =>
            cases hhi : d.natLitAt? cHi with
            | none =>
              intro hev
              simp only [hhi, bind, Option.bind, reduceCtorEq] at hev
            | some hi =>
              cases hlo : d.natLitAt? cLo with
              | none =>
                intro hev
                simp only [hhi, hlo, bind, Option.bind, reduceCtorEq] at hev
              | some lo =>
                intro hev
                simp only [hhi, hlo, bind, Option.bind, Option.some.injEq] at hev
                subst hev
                dsimp only [evalPatPureOp?, toTheoryModel]
                rw [(dag_natLitAt?_evalDagNode M hhi env).2,
                  (dag_natLitAt?_evalDagNode M hlo env).2]
          | _ =>
            intro hev
            cases hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (dsimp only [Dag.evalDagPureOp?] at hev; cases hev; done)
        dsimp only [List.map] at hev ⊢
        exact evalPatPureOp?_indexed1_aux M (.inl rfl) hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (dsimp only [Dag.evalDagPureOp?] at hev; cases hev; done)
        dsimp only [List.map] at hev ⊢
        exact evalPatPureOp?_indexed1_aux M (.inr (.inl rfl)) hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (dsimp only [Dag.evalDagPureOp?] at hev; cases hev; done)
        dsimp only [List.map] at hev ⊢
        exact evalPatPureOp?_indexed1_aux M (.inr (.inr (.inl rfl))) hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (dsimp only [Dag.evalDagPureOp?] at hev; cases hev; done)
        dsimp only [List.map] at hev ⊢
        exact evalPatPureOp?_indexed1_aux M (.inr (.inr (.inr (.inl rfl)))) hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (dsimp only [Dag.evalDagPureOp?] at hev; cases hev; done)
        dsimp only [List.map] at hev ⊢
        exact evalPatPureOp?_indexed1_aux M (.inr (.inr (.inr (.inr rfl)))) hev
      · rcases cs with _ | ⟨cW, _ | ⟨cN, _ | _⟩⟩ <;>
          try (dsimp only [Dag.evalDagPureOp?] at hev; cases hev; done)
        dsimp only [List.map] at hev ⊢
        unfold Dag.evalDagPureOp? at hev
        revert hev
        cases hn : d.evalDagNode M cN env with
        | mk sn n =>
          cases sn with
          | int =>
            cases hw : d.natLitAt? cW with
            | none =>
              intro hev
              simp only [hw, bind, Option.bind, reduceCtorEq] at hev
            | some w =>
              intro hev
              simp only [hw, bind, Option.bind, Option.some.injEq] at hev
              subst hev
              dsimp only [evalPatPureOp?, toTheoryModel]
              rw [(dag_natLitAt?_evalDagNode M hw env).2]
          | _ =>
            intro hev
            cases hev

private theorem evalDagNode_sort_bv_of_width {d : Dag.DagView} (hwf : d.Wf)
    (M : Model d.sig) {nid w : Nat} (hw : 0 < w)
    (hbw : d.nodeBitWidth nid = w) (env : VarEnv M.R M.U M.D) :
    ∃ x : BitVec w, d.evalDagNode M nid env = ⟨.bv w, x⟩ := by
  have hs := dag_evalDagNode_sort_all hwf M nid env
  cases hns : d.nodeSort nid with
  | bv w' =>
    have hweq : w' = w := by simp [Dag.DagView.nodeBitWidth, hns] at hbw; exact hbw
    subst hweq
    cases hev : d.evalDagNode M nid env with
    | mk σ x =>
      rw [hev, hns] at hs
      dsimp only at hs
      subst hs
      exact ⟨x, rfl⟩
  | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
    simp [Dag.DagView.nodeBitWidth, hns] at hbw; omega

private theorem nodeSort_of_effectiveSort_nonBv {d : Dag.DagView} {t : Nat}
    (hbw : d.nodeBitWidth t = 0) :
    ((toRareDagView d).effectiveSort t == .bool → d.nodeSort t = .bool) ∧
    ((toRareDagView d).effectiveSort t == .int → d.nodeSort t = .int) ∧
    ((toRareDagView d).effectiveSort t == .real → d.nodeSort t = .real) ∧
    ((toRareDagView d).effectiveSort t == .seq → ∃ elem, d.nodeSort t = .seq elem) := by
  have heff : (toRareDagView d).effectiveSort t = sortTagOfSmtSort (d.nodeSort t) := by
    simp [DagView.effectiveSort, toRareDagView, hbw]
  rw [heff]
  cases hns : d.nodeSort t <;> simp [sortTagOfSmtSort, Dag.DagView.nodeBitWidth, hns] at hbw ⊢

theorem guardEval_imp_semGuardHolds {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} {env : VarEnv M.R M.U M.D} {g : Guard}
    (hg : guardEval (toRareDagView d) σ g = true) :
    SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g := by
  cases g with
  | sort r kind =>
    unfold guardEval at hg
    cases ht : σ.terms r with
    | none => simp [ht] at hg
    | some t =>
      simp only [ht] at hg
      refine ⟨d.evalDagNode M t env, by dsimp only [Subst.toSemInst]; rw [ht]; rfl, ?_⟩
      have hsort := dag_evalDagNode_sort_all hwf M t env
      cases kind with
      | bool =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        exact hsort.trans ((nodeSort_of_effectiveSort_nonBv hg.2).1 (beq_iff_eq.mpr hg.1))
      | int =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        exact hsort.trans ((nodeSort_of_effectiveSort_nonBv hg.2).2.1 (beq_iff_eq.mpr hg.1))
      | real =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        exact hsort.trans ((nodeSort_of_effectiveSort_nonBv hg.2).2.2.1 (beq_iff_eq.mpr hg.1))
      | seq =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        rcases (nodeSort_of_effectiveSort_nonBv hg.2).2.2.2 (beq_iff_eq.mpr hg.1) with ⟨elem, hs⟩
        exact ⟨elem, hsort.trans hs⟩
      | bv rw =>
        cases hw : σ.nums rw with
        | none => simp [hw] at hg
        | some w =>
          simp only [hw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
          rcases hg with ⟨⟨⟨_, hwPos⟩, hwLt⟩, hbw⟩
          rcases evalDagNode_sort_bv_of_width hwf M hwPos hbw env with ⟨x, hx⟩
          exact ⟨w, hw, hwPos, hwLt, by simp [hx]⟩
      | same r2 =>
        cases ht2 : σ.terms r2 with
        | none => simp [ht2] at hg
        | some t2 =>
          simp only [ht2, Bool.and_eq_true, beq_iff_eq] at hg
          refine ⟨d.evalDagNode M t2 env,
            by dsimp only [Subst.toSemInst]; rw [ht2]; rfl, ?_⟩
          have hsort2 := dag_evalDagNode_sort_all hwf M t2 env
          have heff1 : (toRareDagView d).effectiveSort t = sortTagOfSmtSort (d.nodeSort t) := by
            unfold DagView.effectiveSort toRareDagView
            split
            · rename_i hbw; cases hs : d.nodeSort t <;> simp [Dag.DagView.nodeBitWidth, hs] at hbw
              simp [sortTagOfSmtSort]
            · rfl
          have heff2 : (toRareDagView d).effectiveSort t2 = sortTagOfSmtSort (d.nodeSort t2) := by
            unfold DagView.effectiveSort toRareDagView
            split
            · rename_i hbw; cases hs : d.nodeSort t2 <;> simp [Dag.DagView.nodeBitWidth, hs] at hbw
              simp [sortTagOfSmtSort]
            · rfl
          have hbw1 : smtBvWidth (d.nodeSort t) = d.nodeBitWidth t := by
            unfold Dag.DagView.nodeBitWidth; cases d.nodeSort t <;> rfl
          have hbw2 : smtBvWidth (d.nodeSort t2) = d.nodeBitWidth t2 := by
            unfold Dag.DagView.nodeBitWidth; cases d.nodeSort t2 <;> rfl
          rw [hsort, hsort2, hbw1, hbw2]
          exact ⟨by simpa [heff1, heff2] using hg.1, by simpa [toRareDagView] using hg.2⟩
  | numv rn r =>
    unfold guardEval at hg
    cases ht : σ.terms r with
    | none => simp [ht] at hg
    | some t =>
      cases hn : σ.nums rn with
      | none => simp [ht, hn] at hg
      | some n =>
        simp only [ht, hn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
        rcases hg with ⟨⟨_, hnLt⟩, hc⟩
        refine ⟨d.evalDagNode M t env, n,
          by dsimp only [Subst.toSemInst]; rw [ht]; rfl, hn, hnLt, ?_⟩
        dsimp only [toTheoryModel]
        rcases rareNodeConst_evalDagNode M hc env with ⟨_, _, hev⟩ | ⟨w, hwPos, _, hlt, _, _, hev⟩
        · exact Or.inl hev
        · refine Or.inr ⟨w, hwPos, ?_, hev⟩
          exact Int.ofNat_lt.mp (by simpa using hlt)
  | width rn r =>
    unfold guardEval at hg
    cases ht : σ.terms r with
    | none => simp [ht] at hg
    | some t =>
      cases hn : σ.nums rn with
      | none => simp [ht, hn] at hg
      | some w =>
        simp only [ht, hn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
        rcases hg with ⟨⟨hwPos, hwLt⟩, hbw⟩
        rcases evalDagNode_sort_bv_of_width hwf M hwPos hbw env with ⟨x, hx⟩
        refine ⟨w, x, ?_, hn, hwPos, hwLt⟩
        dsimp only [Subst.toSemInst, toTheoryModel]
        simp only [ht, Option.map_some, hx]
  | gnum rel e1 e2 =>
    unfold guardEval at hg
    cases h1 : evalExpr σ.nums e1 with
    | none => simp [h1] at hg
    | some v1 =>
      cases h2 : evalExpr σ.nums e2 with
      | none => simp [h1, h2] at hg
      | some v2 =>
        simp only [h1, h2] at hg
        exact ⟨v1, v2, h1, h2, hg⟩
  | glit pred r e =>
    unfold guardEval at hg
    cases ht : σ.terms r with
    | none => simp [ht] at hg
    | some t =>
      simp only [ht, Bool.and_eq_true] at hg
      cases hc : rareNodeConst d t with
      | none => simp [toRareDagView, hc] at hg
      | some z =>
        simp only [toRareDagView, hc, Bool.and_eq_true] at hg
        rcases hg with ⟨_, ⟨hbnd, hpred⟩⟩
        refine ⟨d.evalDagNode M t env, d.nodeBitWidth t, z,
          by dsimp only [Subst.toSemInst]; rw [ht]; rfl, ?_, hpred⟩
        dsimp only [toTheoryModel]
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hbnd
        rcases hbnd with hw0 | _
        · exact Or.inl ⟨hw0, rareNodeConst_int_of_bw_zero M hw0 hc env⟩
        · by_cases hw0 : d.nodeBitWidth t = 0
          · exact Or.inl ⟨hw0, rareNodeConst_int_of_bw_zero M hw0 hc env⟩
          · have hwPos : 0 < d.nodeBitWidth t := Nat.pos_of_ne_zero hw0
            rcases rareNodeConst_bv_of_bw_pos M hwPos rfl hc env with ⟨h0', hlt', hev⟩
            exact Or.inr ⟨hwPos, h0', hlt', hev⟩

/-! ## 5. End-to-End Instantiation & VM Soundness (`patMatch_patDenotes`, `rareVmExec`) -/

private theorem evalBvx_width_pos {nums : Nat → Option Nat} {k : BvxKind}
    {e1 e2 : List ExprOp} {w : Nat} {z : Int}
    (h : evalBvx nums k e1 e2 = some (w, z)) : 0 < w := by
  unfold evalBvx at h
  cases he2 : evalExpr nums e2 with
  | none => rw [he2] at h; cases h
  | some w' =>
    rw [he2] at h
    by_cases hw : 0 < w'
    · simp only [hw, ↓reduceIte] at h
      cases k <;> simp only at h
      · cases he1 : evalExpr nums e1 <;> simp [he1] at h
        rcases h with ⟨_, rfl, _⟩; exact hw
      · simp at h; rcases h with ⟨rfl, _⟩; exact hw
      · simp at h; rcases h with ⟨rfl, _⟩; exact hw
      · cases he1 : evalExpr nums e1 <;> simp [he1] at h
        rcases h with ⟨_, rfl, _⟩; exact hw
      · cases he1 : evalExpr nums e1 <;> simp [he1] at h
        rcases h with ⟨_, rfl, _⟩; exact hw
    · simp [hw] at h

private theorem patListMatch_nil_iff (dag : DagView) (σ : Subst) (cs : List Nat) :
    PatListMatch dag σ [] cs ↔ cs = [] := by
  cases cs with
  | nil => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | cons _ _ => exact ⟨fun h => False.elim h, fun h => by cases h⟩

private theorem patListMatch_cons_iff (dag : DagView) (σ : Subst) (p : Pat) (ps : List Pat)
    (cs : List Nat) :
    PatListMatch dag σ (p :: ps) cs ↔
      ∃ c rest, cs = c :: rest ∧ PatMatch dag σ p c ∧ PatListMatch dag σ ps rest := by
  cases cs with
  | nil => exact ⟨fun h => False.elim h, fun ⟨_, _, h, _⟩ => by cases h⟩
  | cons c rest =>
    refine ⟨fun h => ⟨c, rest, rfl, h.1, h.2⟩, ?_⟩
    rintro ⟨c', rest', heq, hp, hps⟩
    cases heq
    exact ⟨hp, hps⟩

private theorem appvItemsMatch_nil_iff (dag : DagView) (σ : Subst) (cs : List Nat) :
    AppvItemsMatch dag σ [] cs ↔ cs = [] := Iff.rfl

private theorem appvItemsMatch_list_iff (dag : DagView) (σ : Subst) (l : Nat) (rest : List Pat)
    (cs : List Nat) :
    AppvItemsMatch dag σ (.list l :: rest) cs ↔
      ∃ slice tail, cs = slice ++ tail ∧ σ.lists l = some slice ∧
        AppvItemsMatch dag σ rest tail := Iff.rfl

private theorem appvItemsMatch_nonList_iff (dag : DagView) (σ : Subst)
    (p : Pat) (hnon : ∀ l, p ≠ .list l) (rest : List Pat) (cs : List Nat) :
    AppvItemsMatch dag σ (p :: rest) cs ↔
      ∃ c tail, cs = c :: tail ∧ PatMatch dag σ p c ∧ AppvItemsMatch dag σ rest tail := by
  cases p <;> first
    | exact Iff.rfl
    | exact (hnon _ rfl).elim

private theorem pat_eq_list_or_ne (p : Pat) : (∃ l, p = .list l) ∨ (∀ l, p ≠ .list l) := by
  cases p with
  | list l => exact Or.inl ⟨l, rfl⟩
  | _ => exact Or.inr (fun _ h => by cases h)

private theorem appvItemsDenotes_nonList_cons {tm : TheoryModel} {si : SemInst tm}
    {p : Pat} (hnon : ∀ l, p ≠ .list l) {rest : List Pat}
    {dv : DynVal tm.R tm.U tm.D} {tail : List (DynVal tm.R tm.U tm.D)}
    (hp : PatDenotes tm si p dv) (hrest : AppvItemsDenotes tm si rest tail) :
    AppvItemsDenotes tm si (p :: rest) (dv :: tail) := by
  cases p <;> try exact ⟨dv, tail, rfl, hp, hrest⟩
  exact (hnon _ rfl).elim

mutual

/-- Soundness of syntactic pattern matching (`PatMatch`) w.r.t. denotational `PatDenotes`. -/
theorem patMatch_patDenotes {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} (env : VarEnv M.R M.U M.D) :
    ∀ (p : Pat) (cur : Nat),
      cur < d.nNodes → p.theoryWf = true →
      PatMatch (toRareDagView d) σ p cur →
      PatDenotes (toTheoryModel M) (σ.toSemInst d M env) p (d.evalDagNode M cur env)
  | .var r, cur, _, _, hm => by
    dsimp only [PatMatch] at hm
    dsimp only [PatDenotes, Subst.toSemInst]
    simp only [hm]
    rfl
  | .wild w, cur, _, _, hm => by
    dsimp only [PatMatch] at hm
    dsimp only [PatDenotes, Subst.toSemInst]
    simp only [hm]
    rfl
  | .const c, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm
    rcases hm with ⟨_, hcode, hsz⟩
    simp only [Pat.theoryWf] at hwfP
    cases hdec : NodeOp.ofUInt16? c with
    | none => rw [hdec] at hwfP; cases hwfP
    | some sop =>
      rw [hdec] at hwfP
      have hop : d.nodeOp? cur = some sop :=
        dag_nodeOp?_of_nodeOpCode hwf hcur hdec (by simpa [toRareDagView] using hcode)
      have hpure : isRarePureOp sop = true := isRarePureOp_of_isRareConstOp hwfP
      rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hpure env with
        ⟨cs, hcs, _, hev⟩
      have hcsNil : cs = [] := by
        rw [← List.length_eq_zero_iff]
        simpa [toRareDagView, hcs] using hsz
      subst hcsNil
      have hevPat := evalPatPureOp?_eq_of_evalDagPureOp? M hpure hev
      dsimp only [List.map] at hevPat
      exact ⟨sop, hdec, hwfP, hevPat⟩
  | .num r, cur, _, _, hm => by
    dsimp only [PatMatch] at hm
    rcases hm with ⟨hbw, _, ⟨z, hc⟩, hterm⟩
    have hev : d.evalDagNode M cur env = ⟨.int, z⟩ :=
      rareNodeConst_int_of_bw_zero M (by simpa [toRareDagView] using hbw)
        (by simpa [toRareDagView] using hc) env
    refine ⟨z, ?_, ?_⟩
    · dsimp only [toTheoryModel]; exact hev
    · dsimp only [Subst.toSemInst]; simp only [hterm]; rfl
  | .numx e, cur, _, _, hm => by
    dsimp only [PatMatch] at hm
    rcases hm with ⟨v, he, hbw, _, hc⟩
    have hev : d.evalDagNode M cur env = ⟨.int, Int.ofNat v⟩ :=
      rareNodeConst_int_of_bw_zero M (by simpa [toRareDagView] using hbw)
        (by simpa [toRareDagView] using hc) env
    refine ⟨v, he, ?_⟩
    dsimp only [toTheoryModel]; exact hev
  | .bvlit rv rw, cur, _, _, hm => by
    dsimp only [PatMatch] at hm
    rcases hm with ⟨w, z, hwPos, hwLt, _, _, hbw, _, hc, htrv, hnrw⟩
    rcases rareNodeConst_bv_of_bw_pos M hwPos (by simpa [toRareDagView] using hbw)
        (by simpa [toRareDagView] using hc) env with ⟨h0', hlt', hev⟩
    refine ⟨w, z, hwPos, hwLt, h0', hlt', ?_, ?_, hnrw⟩
    · dsimp only [toTheoryModel]; exact hev
    · dsimp only [Subst.toSemInst]; simp only [htrv]; rfl
  | .bvx k e1 e2, cur, _, _, hm => by
    dsimp only [PatMatch] at hm
    rcases hm with ⟨w, z, hbvx, hbw, _, hc⟩
    have hwPos := evalBvx_width_pos hbvx
    rcases rareNodeConst_bv_of_bw_pos M hwPos (by simpa [toRareDagView] using hbw)
        (by simpa [toRareDagView] using hc) env with ⟨_, _, hev⟩
    refine ⟨w, z, hbvx, ?_⟩
    dsimp only [toTheoryModel]; exact hev
  | .withGuard g body, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm
    simp only [Pat.theoryWf] at hwfP
    exact ⟨guardEval_imp_semGuardHolds hwf M hm.1,
      patMatch_patDenotes hwf M env body cur hcur hwfP hm.2⟩
  | .list l, _, _, _, hm => by
    exact hm
  | .app opCode args, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm
    rcases hm with ⟨_, hcode, hmList⟩
    simp only [Pat.theoryWf, Bool.and_eq_true] at hwfP
    rcases hwfP with ⟨hwfOp, hwfArgs⟩
    cases hdec : NodeOp.ofUInt16? opCode with
    | none => rw [hdec] at hwfOp; cases hwfOp
    | some sop =>
      rw [hdec] at hwfOp
      have hop : d.nodeOp? cur = some sop :=
        dag_nodeOp?_of_nodeOpCode hwf hcur hdec (by simpa [toRareDagView] using hcode)
      rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hwfOp env with
        ⟨cs, hcs, hcsLt, hev⟩
      have hargsEq : ((toRareDagView d).nodeArgs cur).toList = cs := by
        simp [toRareDagView, hcs]
      rw [hargsEq] at hmList
      have hdenList := patListMatch_patListDenotes hwf M env args cs
        (fun c hc => Nat.lt_trans (hcsLt c hc) hcur) hwfArgs hmList
      have hevPat := evalPatPureOp?_eq_of_evalDagPureOp? M hwfOp hev
      exact ⟨sop, cs.map (fun c => d.evalDagNode M c env), hdec, hwfOp, hdenList, hevPat⟩
  | .appv opCode se items, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm
    rcases hm with ⟨children, hdecmp, hitems⟩
    simp only [Pat.theoryWf, Bool.and_eq_true] at hwfP
    rcases hwfP with ⟨hwfOp, hwfItems⟩
    cases hdec : NodeOp.ofUInt16? opCode with
    | none => rw [hdec] at hwfOp; cases hwfOp
    | some sop =>
      rw [hdec] at hwfOp
      have htoCode : sop.toUInt16 = opCode := Dag.toUInt16_of_nodeOpOfUInt16? hdec
      unfold AppvDecomp at hdecmp
      rcases hdecmp with ⟨rfl, hnil⟩ | ⟨rfl, rfl⟩ | ⟨hlen, _, hcode, hargs⟩
      · have hnil' : rareNodeIsNil d sop.toUInt16 cur = true := by
          simpa [toRareDagView, htoCode] using hnil
        have hdenItems := appvItemsMatch_appvItemsDenotes hwf M env items []
          (fun _ hc => False.elim (List.not_mem_nil hc)) hwfItems hitems
        dsimp only [List.map] at hdenItems
        exact ⟨sop, [], hdec, hwfOp, hdenItems,
          Or.inl ⟨rfl, rareNodeIsNil_evalDagNode M hwfOp hnil' env⟩⟩
      · have hdenItems := appvItemsMatch_appvItemsDenotes hwf M env items [cur]
          (by intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hcur)
          hwfItems hitems
        dsimp only [List.map] at hdenItems
        exact ⟨sop, [d.evalDagNode M cur env], hdec, hwfOp, hdenItems,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · have hpure := isRarePureOp_of_isVariadicOp hwfOp
        have hop : d.nodeOp? cur = some sop :=
          dag_nodeOp?_of_nodeOpCode hwf hcur hdec (by simpa [toRareDagView] using hcode)
        rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hpure env with
          ⟨cs, hcs, hcsLt, hev⟩
        have hchEq : children = cs := by
          rw [← hargs]
          simp [toRareDagView, hcs]
        subst hchEq
        have hdenItems := appvItemsMatch_appvItemsDenotes hwf M env items children
          (fun c hc => Nat.lt_trans (hcsLt c hc) hcur) hwfItems hitems
        have hevPat := evalPatPureOp?_eq_of_evalDagPureOp? M hpure hev
        rw [evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hwfOp)
          .bool hpure] at hevPat
        have hlenPos : 1 ≤ (children.map (fun c => d.evalDagNode M c env)).length := by
          rw [List.length_map]
          rcases hlen with h2 | ⟨h1, _⟩ <;> omega
        exact ⟨sop, children.map (fun c => d.evalDagNode M c env), hdec, hwfOp, hdenItems,
          Or.inr (Or.inr ⟨hlenPos, hevPat⟩)⟩

/-- Fixed-arity pattern list soundness (`PatListMatch → PatListDenotes`). -/
theorem patListMatch_patListDenotes {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} (env : VarEnv M.R M.U M.D) :
    ∀ (ps : List Pat) (cs : List Nat),
      (∀ c ∈ cs, c < d.nNodes) → ps.all Pat.theoryWf = true →
      PatListMatch (toRareDagView d) σ ps cs →
      PatListDenotes (toTheoryModel M) (σ.toSemInst d M env) ps
        (cs.map fun c => d.evalDagNode M c env)
  | [], cs, _, _, hm => by
    rw [patListMatch_nil_iff] at hm; subst hm; rfl
  | p :: ps, cs, hcs, hwfPs, hm => by
    rw [patListMatch_cons_iff] at hm
    rcases hm with ⟨c, rest, rfl, hp, hps⟩
    simp only [List.all_cons, Bool.and_eq_true] at hwfPs
    have hcLt : c < d.nNodes := hcs c (List.mem_cons_self ..)
    have hrestLt : ∀ c' ∈ rest, c' < d.nNodes :=
      fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    exact ⟨d.evalDagNode M c env, rest.map (fun x => d.evalDagNode M x env), rfl,
      patMatch_patDenotes hwf M env p c hcLt hwfPs.1 hp,
      patListMatch_patListDenotes hwf M env ps rest hrestLt hwfPs.2 hps⟩

/-- Variadic pattern item list soundness (`AppvItemsMatch → AppvItemsDenotes`). -/
theorem appvItemsMatch_appvItemsDenotes {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} (env : VarEnv M.R M.U M.D) :
    ∀ (items : List Pat) (cs : List Nat),
      (∀ c ∈ cs, c < d.nNodes) → items.all Pat.theoryWf = true →
      AppvItemsMatch (toRareDagView d) σ items cs →
      AppvItemsDenotes (toTheoryModel M) (σ.toSemInst d M env) items
        (cs.map fun c => d.evalDagNode M c env)
  | [], cs, _, _, hm => by
    rw [appvItemsMatch_nil_iff] at hm; subst hm; rfl
  | p :: rest, cs, hcs, hwfItems, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at hwfItems
    rcases pat_eq_list_or_ne p with ⟨l, rfl⟩ | hnon
    · rw [appvItemsMatch_list_iff] at hm
      rcases hm with ⟨slice, tail, rfl, hsl, htail⟩
      have htailLt : ∀ c ∈ tail, c < d.nNodes := fun c hc => hcs c (by simp [hc])
      refine ⟨slice.map (fun c => d.evalDagNode M c env),
        tail.map (fun c => d.evalDagNode M c env), List.map_append .., ?_,
        appvItemsMatch_appvItemsDenotes hwf M env rest tail htailLt hwfItems.2 htail⟩
      dsimp only [Subst.toSemInst]; rw [hsl]; rfl
    · rw [appvItemsMatch_nonList_iff _ _ _ hnon] at hm
      rcases hm with ⟨c, tail, rfl, hpMatch, htail⟩
      have hcLt : c < d.nNodes := hcs c (List.mem_cons_self ..)
      have htailLt : ∀ c' ∈ tail, c' < d.nNodes :=
        fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      exact appvItemsDenotes_nonList_cons hnon
        (patMatch_patDenotes hwf M env p c hcLt hwfItems.1 hpMatch)
        (appvItemsMatch_appvItemsDenotes hwf M env rest tail htailLt hwfItems.2 htail)

end

private theorem patListDenotes_all_prems {d : Dag.DagView} (M : Model d.sig)
    {si : SemInst (toTheoryModel M)} (env : VarEnv M.R M.U M.D)
    {ps : List Pat} {cids : List Nat}
    (hden : PatListDenotes (toTheoryModel M) si ps (cids.map fun c => d.evalDagNode M c env))
    (hholds : ∀ c ∈ cids, d.holdsNode M c env) :
    ∀ p ∈ ps, ∃ vp, PatDenotes (toTheoryModel M) si p vp ∧ dynHolds vp := by
  induction ps generalizing cids with
  | nil =>
    intro p hp; cases hp
  | cons p ps ih =>
    intro q hq
    cases cids with
    | nil =>
      simp only [PatListDenotes] at hden
      rcases hden with ⟨_, _, heq, _⟩
      cases heq
    | cons c rest =>
      simp only [PatListDenotes] at hden
      rcases hden with ⟨dv, dvRest, heq, hpDen, hpsDen⟩
      have hdvEq : dv = d.evalDagNode M c env := (List.cons.inj heq).1.symm
      have hrestEq : dvRest = rest.map (fun x => d.evalDagNode M x env) :=
        (List.cons.inj heq).2.symm
      rw [hdvEq] at hpDen
      rw [hrestEq] at hpsDen
      rcases List.mem_cons.mp hq with rfl | hqMem
      · exact ⟨d.evalDagNode M c env, hpDen, hholds c (List.mem_cons_self ..)⟩
      · exact ih hpsDen (fun c' hc' => hholds c' (List.mem_cons_of_mem c hc')) q hqMem

/-- Any `Rule.Sound` rule transfers directly from `PatMatch`/`guardEval` on `d : Dag.DagView`
to semantic truth (`d.holdsNode M concl env`). -/
theorem rule_sound_dag {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {r : Rule} {σ : Subst} {concl : Nat} {prems : List Nat}
    (env : VarEnv M.R M.U M.D)
    (htwf : r.theoryWf = true) (hsound : r.Sound)
    (hconclLt : concl < d.nNodes) (hpremsLt : ∀ c ∈ prems, c < d.nNodes)
    (hconclMatch : PatMatch (toRareDagView d) σ r.concl concl)
    (hpremsMatch : PatListMatch (toRareDagView d) σ r.prems prems)
    (hguards : ∀ g ∈ r.guards, guardEval (toRareDagView d) σ g = true)
    (hpremsHold : ∀ c ∈ prems, d.holdsNode M c env) :
    d.holdsNode M concl env := by
  simp only [Rule.theoryWf, Bool.and_eq_true] at htwf
  have hgSem : ∀ g ∈ r.guards, SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g :=
    fun g hg => guardEval_imp_semGuardHolds hwf M (hguards g hg)
  have hpremsDen := patListMatch_patListDenotes hwf M env r.prems prems hpremsLt htwf.2 hpremsMatch
  have hpremsSem := patListDenotes_all_prems M env hpremsDen hpremsHold
  have hconclDen := patMatch_patDenotes hwf M env r.concl concl hconclLt htwf.1 hconclMatch
  exact hsound (toTheoryModel M) (σ.toSemInst d M env) hgSem hpremsSem
    (d.evalDagNode M concl env) hconclDen

/-- A semantically sound `RewriteRule` (`rr.Sound`) immediately yields a sound `Rule` when
lowered to `(rr.toRule NodeOp.eq.toUInt16)`. -/
theorem RewriteRule.sound_toRule {rr : RewriteRule} (hs : rr.Sound) :
    (rr.toRule NodeOp.eq.toUInt16).Sound := by
  intro tm si hg hp vc hconcl
  dsimp only [RewriteRule.toRule, PatDenotes] at hconcl
  rcases hconcl with ⟨sop, childDvs, hdec, _, hlist, hev⟩
  have hsop : sop = .eq := by
    rw [NodeOp.ofUInt16?_toUInt16] at hdec
    exact (Option.some.inj hdec).symm
  subst hsop
  rcases hlist with ⟨vL, r1, rfl, hL, vR, r2, rfl, hR, hnil⟩
  have hnil' : r2 = [] := hnil
  subst hnil'
  unfold evalPatPureOp? evalTheoryOp? at hev
  dsimp only at hev
  rcases vL with ⟨σL, a⟩
  rcases vR with ⟨σR, b⟩
  simp only [castDynList?, castDynVal?, ↓reduceDIte, bind, Option.bind] at hev
  by_cases hsort : σR = σL
  · subst hsort
    simp only [↓reduceDIte, Option.some.injEq] at hev
    subst hev
    have hEq := hs tm si hg hp ⟨σR, a⟩ ⟨σR, b⟩ hL hR rfl
    have haEq : a = b := eq_of_heq (Sigma.mk.inj hEq).2
    simpa [dynHolds] using haEq
  · simp [hsort] at hev

/-- End-to-end soundness of `rareVmExecStep` against a well-formed combined `Dag.DagView` and
an explicitly proved `Rule.Sound` rule decoded from ROM `rom`. -/
theorem rareVmExecStep_dag_sound {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {rom : ByteArray} {ruleId concl : Nat} {prems hints : Array Nat}
    {r : Rule} (hdec : decodeRomRule rom ruleId = some r)
    (htwf : r.theoryWf = true) (hsound : r.Sound)
    (hconclLt : concl < d.nNodes) (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes)
    (hstep : rareVmExecStep (toRareDagView d) rom ruleId concl prems hints = true)
    (env : VarEnv M.R M.U M.D)
    (hpremsHold : ∀ c ∈ prems.toList, d.holdsNode M c env) :
    d.holdsNode M concl env := by
  rcases rareVmExecStep_sound hstep with ⟨r', σ, hdec', _, hcm, hpm, hgm⟩
  have hrEq : r' = r := Option.some.inj (hdec'.symm.trans hdec)
  subst hrEq
  exact rule_sound_dag hwf M env htwf hsound hconclLt hpremsLt hcm hpm hgm hpremsHold

/-- End-to-end ROM-level soundness of `rareVmExecStep` under `SemRomSound rom`. -/
theorem rareVmExecStep_rom_dag_sound {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {rom : ByteArray} (hrom : SemRomSound rom)
    {ruleId concl : Nat} {prems hints : Array Nat}
    (hconclLt : concl < d.nNodes) (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes)
    (hstep : rareVmExecStep (toRareDagView d) rom ruleId concl prems hints = true)
    (env : VarEnv M.R M.U M.D)
    (hpremsHold : ∀ c ∈ prems.toList, d.holdsNode M c env) :
    d.holdsNode M concl env := by
  rcases rareVmExecStep_sound hstep with ⟨r, σ, hdec, _, hcm, hpm, hgm⟩
  cases hlu : romLookupEntry rom ruleId with
  | none => simp [decodeRomRule, hlu] at hdec
  | some pair =>
    rcases pair with ⟨rmeta, ruleWords⟩
    rcases hrom ruleId rmeta ruleWords hlu with ⟨r', hdec', _, htwf', hsound'⟩
    simp only [decodeRomRule, hlu] at hdec hdec'
    have hrEq : r = r' := Option.some.inj (hdec.symm.trans hdec')
    subst hrEq
    exact rule_sound_dag hwf M env htwf' hsound' hconclLt hpremsLt hcm hpm hgm hpremsHold

/-- End-to-end rewrite soundness of `rareVmExec` against `Dag.DagView` (`d.evalDagNode M lhs env =
d.evalDagNode M rhs env`), with `eqOp := NodeOp.eq.toUInt16`. -/
theorem rareVmExec_dag_sound {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {rom : ByteArray} {ruleId lhs rhs : Nat} {prems hints : Array Nat}
    {rr : RewriteRule}
    (hdec : decodeRomRule rom ruleId = some (rr.toRule NodeOp.eq.toUInt16))
    (htwf : rr.theoryWf = true) (hsound : rr.Sound)
    (hlhsLt : lhs < d.nNodes) (hrhsLt : rhs < d.nNodes)
    (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes)
    (hexec : rareVmExec (toRareDagView d) rom ruleId lhs rhs prems hints NodeOp.eq.toUInt16 = true)
    (env : VarEnv M.R M.U M.D)
    (hpremsHold : ∀ c ∈ prems.toList, d.holdsNode M c env)
    (hsortEq : d.nodeSort lhs = d.nodeSort rhs) :
    d.evalDagNode M lhs env = d.evalDagNode M rhs env := by
  rcases rareVmExec_match_sound hexec with
    ⟨patL, patR, premsPat, guards, σ, hdec', hml, hmr, hpm, hgm⟩
  have hrEq : Rule.mk (Pat.app NodeOp.eq.toUInt16 [patL, patR]) premsPat guards =
      rr.toRule NodeOp.eq.toUInt16 :=
    Option.some.inj (hdec'.symm.trans hdec)
  have hpremsPat : premsPat = rr.prems := congrArg Rule.prems hrEq
  have hguardsEq : guards = rr.guards := congrArg Rule.guards hrEq
  have hconclEq := congrArg Rule.concl hrEq
  have hpatL : patL = rr.lhs := by
    simp only [RewriteRule.toRule, Pat.app.injEq, List.cons.injEq] at hconclEq
    exact hconclEq.2.1
  have hpatR : patR = rr.rhs := by
    simp only [RewriteRule.toRule, Pat.app.injEq, List.cons.injEq] at hconclEq
    exact hconclEq.2.2.1
  subst hpremsPat hguardsEq hpatL hpatR
  simp only [RewriteRule.theoryWf, Bool.and_eq_true] at htwf
  have hgSem : ∀ g ∈ rr.guards, SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g :=
    fun g hg => guardEval_imp_semGuardHolds hwf M (hgm g hg)
  have hpremsDen := patListMatch_patListDenotes hwf M env rr.prems prems.toList hpremsLt htwf.2 hpm
  have hpremsSem := patListDenotes_all_prems M env hpremsDen hpremsHold
  have hdenL := patMatch_patDenotes hwf M env rr.lhs lhs hlhsLt htwf.1.1 hml
  have hdenR := patMatch_patDenotes hwf M env rr.rhs rhs hrhsLt htwf.1.2 hmr
  have hsEq : (d.evalDagNode M lhs env).1 = (d.evalDagNode M rhs env).1 := by
    rw [dag_evalDagNode_sort_all hwf M lhs env, dag_evalDagNode_sort_all hwf M rhs env, hsortEq]
  exact hsound (toTheoryModel M) (σ.toSemInst d M env) hgSem hpremsSem
    (d.evalDagNode M lhs env) (d.evalDagNode M rhs env) hdenL hdenR hsEq

/-! ## 6. Supporting Combinators & Lemma Library for `Cpc.Rare.Tactics` -/

theorem dynHolds_bool_iff {R : Type} {U D : Nat → Type} (P : Prop) :
    dynHolds (⟨.bool, P⟩ : DynVal R U D) ↔ P := Iff.rfl

theorem dynVal_bv_eq_of_cast {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x1 : BitVec w1} {x2 : BitVec w2} (hw : w1 = w2) (hx : x1.cast hw = x2) :
    (⟨.bv w1, x1⟩ : DynVal R U D) = ⟨.bv w2, x2⟩ := by subst hw; cases hx; rfl

theorem dynVal_bv_eq_of_toNat {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x1 : BitVec w1} {x2 : BitVec w2} (hw : w1 = w2) (hn : x1.toNat = x2.toNat) :
    (⟨.bv w1, x1⟩ : DynVal R U D) = ⟨.bv w2, x2⟩ :=
  dynVal_bv_eq_of_cast hw (BitVec.eq_of_toNat_eq (by simpa using hn))

theorem dynVal_bv_inj {R : Type} {U D : Nat → Type} {w : Nat} {x y : BitVec w}
    (h : (⟨.bv w, x⟩ : DynVal R U D) = ⟨.bv w, y⟩) : x = y := eq_of_heq (Sigma.mk.inj h).2

theorem dynVal_int_inj {R : Type} {U D : Nat → Type} {x y : Int}
    (h : (⟨.int, x⟩ : DynVal R U D) = ⟨.int, y⟩) : x = y := eq_of_heq (Sigma.mk.inj h).2

theorem dynVal_bool_inj {R : Type} {U D : Nat → Type} {P Q : Prop}
    (h : (⟨.bool, P⟩ : DynVal R U D) = ⟨.bool, Q⟩) : P = Q := eq_of_heq (Sigma.mk.inj h).2

theorem castDynVal?_some_iff {R : Type} {U D : Nat → Type} {σ σ' : SmtSort}
    {x : Value R U D σ'} {y : Value R U D σ} :
    castDynVal? σ ⟨σ', x⟩ = some y ↔ ∃ h : σ' = σ, h ▸ x = y := by
  unfold castDynVal?; by_cases h : σ' = σ; · subst h; simp
  · simp [h]

theorem castDynVal?_same_iff {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {x y : Value R U D σ} : castDynVal? σ ⟨σ, x⟩ = some y ↔ x = y := by simp [castDynVal?]

theorem castDynList?_eq_some_map {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (xs : List (Value R U D σ)) :
    castDynList? (R := R) (U := U) (D := D) σ (xs.map fun x => ⟨σ, x⟩) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [castDynList?, castDynVal?, ih, bind, Option.bind]

theorem castDynList?_eq_some_iff_map {R : Type} {U D : Nat → Type} (σ : SmtSort)
    {dvs : List (DynVal R U D)} {xs : List (Value R U D σ)} :
    castDynList? σ dvs = some xs ↔ dvs = xs.map (fun x => ⟨σ, x⟩) := by
  induction dvs generalizing xs with
  | nil => cases xs <;> simp [castDynList?]
  | cons dv dvs ih =>
    constructor
    · intro h
      rcases dv with ⟨σ', v⟩; simp only [castDynList?] at h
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

theorem foldLeft1_nil {α : Type} (op : α → α → α) (u : α) :
    foldLeft1 op u [] = u := by rw [foldLeft1]

theorem foldLeft1_singleton {α : Type} (op : α → α → α) (u a : α) :
    foldLeft1 op u [a] = a := by rw [foldLeft1]

theorem foldLeft1_cons_cons {α : Type} (op : α → α → α) (u a b : α) (rest : List α) :
    foldLeft1 op u (a :: b :: rest) = foldLeft1 op u (op a b :: rest) := by rw [foldLeft1]

theorem foldLeft1_prepend {α : Type} (op : α → α → α) (u : α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (huL : ∀ a, op u a = a) (huR : ∀ a, op a u = a) :
    ∀ (xs : List α) (a : α), foldLeft1 op u (a :: xs) = op a (foldLeft1 op u xs)
  | [], a => by simp [foldLeft1, huR]
  | [b], a => by simp [foldLeft1]
  | b :: c :: rest, a => by
    rw [foldLeft1_cons_cons, foldLeft1_prepend op u hassoc huL huR (c :: rest) (op a b),
      foldLeft1_prepend op u hassoc huL huR (c :: rest) b]
    exact hassoc a b (foldLeft1 op u (c :: rest))

theorem foldLeft1_append {α : Type} (op : α → α → α) (u : α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (huL : ∀ a, op u a = a) (huR : ∀ a, op a u = a) :
    ∀ (xs ys : List α), foldLeft1 op u (xs ++ ys) = op (foldLeft1 op u xs) (foldLeft1 op u ys)
  | [], ys => by simp [foldLeft1, huL]
  | x :: xs, ys => by
    rw [List.cons_append, foldLeft1_prepend op u hassoc huL huR (xs ++ ys) x,
      foldLeft1_prepend op u hassoc huL huR xs x,
      foldLeft1_append op u hassoc huL huR xs ys, hassoc]

theorem smtAnd_assoc (a b c : Prop) :
    Ops.Core.smtAnd (Ops.Core.smtAnd a b) c = Ops.Core.smtAnd a (Ops.Core.smtAnd b c) :=
  propext and_assoc

theorem smtAnd_true_left (a : Prop) :
    Ops.Core.smtAnd True a = a := by unfold Ops.Core.smtAnd; exact true_and a

theorem smtAnd_true_right (a : Prop) :
    Ops.Core.smtAnd a True = a := by unfold Ops.Core.smtAnd; exact and_true a

theorem smtOr_assoc (a b c : Prop) :
    Ops.Core.smtOr (Ops.Core.smtOr a b) c = Ops.Core.smtOr a (Ops.Core.smtOr b c) :=
  propext or_assoc

theorem smtOr_false_left (a : Prop) :
    Ops.Core.smtOr False a = a := by unfold Ops.Core.smtOr; exact false_or a

theorem smtOr_false_right (a : Prop) :
    Ops.Core.smtOr a False = a := by unfold Ops.Core.smtOr; exact or_false a

theorem smtXor_assoc (a b c : Prop) :
    Ops.Core.smtXor (Ops.Core.smtXor a b) c = Ops.Core.smtXor a (Ops.Core.smtXor b c) := by
  apply propext; by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp [Ops.Core.smtXor, ha, hb, hc]

theorem smtXor_false_left (a : Prop) :
    Ops.Core.smtXor False a = a := by apply propext; by_cases ha : a <;> simp [Ops.Core.smtXor, ha]

theorem smtXor_false_right (a : Prop) :
    Ops.Core.smtXor a False = a := by apply propext; by_cases ha : a <;> simp [Ops.Core.smtXor, ha]

theorem bvand_allOnes_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvand (BitVec.allOnes w) a = a := by simp [Ops.Bv.bvand]

theorem bvand_allOnes_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvand a (BitVec.allOnes w) = a := by simp [Ops.Bv.bvand]

theorem bvand_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvand (Ops.Bv.bvand a b) c = Ops.Bv.bvand a (Ops.Bv.bvand b c) := by
  simp [Ops.Bv.bvand, BitVec.and_assoc]

theorem bvor_zero_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvor (0#w) a = a := by simp [Ops.Bv.bvor]

theorem bvor_zero_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvor a (0#w) = a := by simp [Ops.Bv.bvor]

theorem bvor_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvor (Ops.Bv.bvor a b) c = Ops.Bv.bvor a (Ops.Bv.bvor b c) := by
  simp [Ops.Bv.bvor, BitVec.or_assoc]

theorem bvxor_zero_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvxor (0#w) a = a := by simp [Ops.Bv.bvxor]

theorem bvxor_zero_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvxor a (0#w) = a := by simp [Ops.Bv.bvxor]

theorem bvxor_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvxor (Ops.Bv.bvxor a b) c = Ops.Bv.bvxor a (Ops.Bv.bvxor b c) := by
  simp [Ops.Bv.bvxor, BitVec.xor_assoc]

theorem bvadd_zero_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvadd (0#w) a = a := by simp [Ops.Bv.bvadd]

theorem bvadd_zero_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvadd a (0#w) = a := by simp [Ops.Bv.bvadd]

theorem bvadd_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvadd (Ops.Bv.bvadd a b) c = Ops.Bv.bvadd a (Ops.Bv.bvadd b c) := by
  simp [Ops.Bv.bvadd, BitVec.add_assoc]

theorem bvmul_one_left {w : Nat} (a : BitVec w) : Ops.Bv.bvmul (BitVec.ofNat w 1) a = a := by
  cases w with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    apply BitVec.eq_of_toNat_eq; rw [Ops.Bv.bvmul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hlt : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero k)
    rw [Nat.mod_eq_of_lt hlt, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]

theorem bvmul_one_right {w : Nat} (a : BitVec w) : Ops.Bv.bvmul a (BitVec.ofNat w 1) = a := by
  simp [Ops.Bv.bvmul]

theorem bvmul_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul (Ops.Bv.bvmul a b) c = Ops.Bv.bvmul a (Ops.Bv.bvmul b c) := by
  simpa [Ops.Bv.bvmul] using BitVec.mul_assoc a b c

/-! ### `PatDenotes` & `evalPatPureOp?` Inversion Theorems -/

private theorem castDynList?_un_elim {tm : TheoryModel} {σIn σOut : SmtSort}
    (f : Value tm.R tm.U tm.D σIn → Value tm.R tm.U tm.D σOut)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} {a : Value tm.R tm.U tm.D σIn}
    (hc : castDynList? σIn dvs = some [a])
    (hv : (⟨σOut, f a⟩ : DynVal tm.R tm.U tm.D) = v) :
    ∃ x, dvs = [⟨σIn, x⟩] ∧ v = ⟨σOut, f x⟩ :=
  ⟨a, by simpa using (castDynList?_eq_some_iff_map σIn).mp hc, hv.symm⟩

private theorem castDynList?_bin_elim {tm : TheoryModel} {σIn σOut : SmtSort}
    (f : Value tm.R tm.U tm.D σIn → Value tm.R tm.U tm.D σIn → Value tm.R tm.U tm.D σOut)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D}
    {a b : Value tm.R tm.U tm.D σIn}
    (hc : castDynList? σIn dvs = some [a, b])
    (hv : (⟨σOut, f a b⟩ : DynVal tm.R tm.U tm.D) = v) :
    ∃ x y, dvs = [⟨σIn, x⟩, ⟨σIn, y⟩] ∧ v = ⟨σOut, f x y⟩ :=
  ⟨a, b, by simpa using (castDynList?_eq_some_iff_map σIn).mp hc, hv.symm⟩

private theorem narySortMatch_iff {tm : TheoryModel} (σ : SmtSort)
    (u : Value tm.R tm.U tm.D σ)
    (f : Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    (castDynList? σ dvs >>= fun ps => some ⟨σ, foldLeft1 f u ps⟩) = some v ↔
      ∃ xs : List (Value tm.R tm.U tm.D σ), dvs = xs.map (fun x => ⟨σ, x⟩) ∧
        v = ⟨σ, foldLeft1 f u xs⟩ := by
  constructor
  · intro h
    dsimp only [bind, Option.bind] at h
    cases hc : castDynList? σ dvs with
    | none => rw [hc] at h; cases h
    | some xs =>
      rw [hc] at h; dsimp only at h; simp only [Option.some.injEq] at h
      exact ⟨xs, (castDynList?_eq_some_iff_map σ).mp hc, h.symm⟩
  · rintro ⟨xs, rfl, rfl⟩
    rw [show castDynList? (R := tm.R) (U := tm.U) (D := tm.D) σ
      (xs.map fun x => ⟨σ, x⟩) = some xs from castDynList?_eq_some_map σ xs]
    rfl

private theorem unBvMatch_iff {tm : TheoryModel} (outSort : Nat → SmtSort)
    (f : ∀ {w : Nat}, BitVec w → Value tm.R tm.U tm.D (outSort w))
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    (match dvs with | [⟨.bv w, x⟩] => some ⟨outSort w, f x⟩ | _ => none) = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨outSort w, f x⟩ := by
  constructor
  · intro h
    rcases dvs with _ | ⟨⟨σ1, x⟩, _ | _⟩
    · cases h
    · cases σ1 <;> try (cases h; done)
      simp only [Option.some.injEq] at h; exact ⟨_, x, rfl, h.symm⟩
    · cases σ1 <;> cases h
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
  · intro h
    rcases dvs with _ | ⟨⟨σ1, x⟩, _ | ⟨dv2, _ | _⟩⟩
    · cases h
    · cases σ1 <;> cases h
    · cases σ1 with
      | bv w =>
        rcases dv2 with ⟨σ2, y⟩
        dsimp only [bind, Option.bind] at h
        cases hc : castDynVal? (.bv w) ⟨σ2, y⟩ with
        | none => rw [hc] at h; cases h
        | some y' =>
          rw [hc] at h; rcases castDynVal?_some_iff.mp hc with ⟨rfl, rfl⟩
          dsimp only at h; exact ⟨w, x, _, rfl, (Option.some.inj h).symm⟩
      | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases h
    · cases σ1 <;> cases h
  · rintro ⟨w, x, y, rfl, rfl⟩; simp [castDynVal?, bind, Option.bind]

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
  · intro h
    rcases dvs with _ | ⟨⟨σ1, x0⟩, rest⟩
    · cases h
    · cases σ1 with
      | bv w =>
        cases hc : castDynList? (.bv w) (⟨.bv w, x0⟩ :: rest) with
        | none => dsimp only [bind, Option.bind] at h; rw [hc] at h; cases h
        | some xs =>
          dsimp only [bind, Option.bind] at h; rw [hc] at h
          dsimp only at h; simp only [Option.some.injEq] at h
          have hmap := (castDynList?_eq_some_iff_map (.bv w)).mp hc
          cases xs with
          | nil => cases hmap
          | cons y ys => exact ⟨w, y, ys, hmap, h.symm⟩
      | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases h
  · rintro ⟨w, x0, xs, rfl, rfl⟩
    dsimp only [List.map]
    rw [show castDynList? (R := tm.R) (U := tm.U) (D := tm.D) (.bv w)
      (⟨.bv w, x0⟩ :: xs.map fun x => ⟨.bv w, x⟩) = some (x0 :: xs) from
        castDynList?_eq_some_map (.bv w) (x0 :: xs)]
    rfl

theorem patDenotes_app_iff (tm : TheoryModel) (si : SemInst tm) (op : UInt16) (args : List Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.app op args) v ↔
      ∃ sop childDvs, NodeOp.ofUInt16? op = some sop ∧ isRarePureOp sop = true ∧
        PatListDenotes tm si args childDvs ∧ evalPatPureOp? tm sop childDvs = some v := Iff.rfl

theorem patDenotes_appv_iff (tm : TheoryModel) (si : SemInst tm) (op : UInt16) (se : Bool)
    (items : List Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.appv op se items) v ↔
      ∃ sop childDvs, NodeOp.ofUInt16? op = some sop ∧ isVariadicOp sop = true ∧
        AppvItemsDenotes tm si items childDvs ∧ AppvSemOp tm sop se childDvs v := Iff.rfl

theorem evalPatPureOp?_boolTrue_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .boolTrue dvs = some v ↔ v = ⟨.bool, True⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; simp [eq_comm]

theorem evalPatPureOp?_boolFalse_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .boolFalse dvs = some v ↔ v = ⟨.bool, False⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; simp [eq_comm]

theorem evalPatPureOp?_not_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .not dvs = some v ↔
      ∃ P : Prop, dvs = [⟨.bool, P⟩] ∧ v = ⟨.bool, ¬ P⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; dsimp only
  constructor
  · intro h; cases hc : castDynList? .bool dvs with
    | none => rw [hc] at h; cases h
    | some xs =>
      rw [hc] at h; rcases xs with _ | ⟨P, _ | _⟩ <;> try (cases h; done)
      dsimp only at h
      exact castDynList?_un_elim (σOut := .bool) Ops.Core.smtNot hc (Option.some.inj h)
  · rintro ⟨P, rfl, rfl⟩; simp [castDynList?, castDynVal?, Ops.Core.smtNot, bind, Option.bind]

theorem evalPatPureOp?_implies_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .implies dvs = some v ↔
      ∃ P Q : Prop, dvs = [⟨.bool, P⟩, ⟨.bool, Q⟩] ∧ v = ⟨.bool, P → Q⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; dsimp only
  constructor
  · intro h; cases hc : castDynList? .bool dvs with
    | none => rw [hc] at h; cases h
    | some xs =>
      rw [hc] at h; rcases xs with _ | ⟨P, _ | ⟨Q, _ | _⟩⟩ <;> try (cases h; done)
      dsimp only at h
      exact castDynList?_bin_elim (σOut := .bool) Ops.Core.smtImp hc (Option.some.inj h)
  · rintro ⟨P, Q, rfl, rfl⟩
    simp [castDynList?, castDynVal?, Ops.Core.smtImp, bind, Option.bind]

private theorem pairCore_false {R : Type} {U D : Nat → Type} {σ1 σ2 : SmtSort}
    {a : Value R U D σ1} {b : Value R U D σ2} (hsort : σ2 ≠ σ1)
    {P : ∀ σ, Value R U D σ → Value R U D σ → Prop} {v : DynVal R U D} :
    ¬ ∃ (σ : SmtSort) (a' b' : Value R U D σ),
      (⟨σ1, a⟩ : DynVal R U D) = ⟨σ, a'⟩ ∧ (⟨σ2, b⟩ : DynVal R U D) = ⟨σ, b'⟩ ∧
        v = ⟨.bool, P σ a' b'⟩ := by
  rintro ⟨_, _, _, h1, h2, _⟩; exact hsort ((Sigma.mk.inj h2).1.trans (Sigma.mk.inj h1).1.symm)

theorem evalPatPureOp?_eq_pair_iff {tm : TheoryModel} {d1 d2 v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .eq [d1, d2] = some v ↔
      ∃ (σ : SmtSort) (a b : Value tm.R tm.U tm.D σ),
        d1 = ⟨σ, a⟩ ∧ d2 = ⟨σ, b⟩ ∧ v = ⟨.bool, a = b⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; rcases d1 with ⟨σ1, a⟩; rcases d2 with ⟨σ2, b⟩
  simp only [castDynList?, castDynVal?, ↓reduceDIte, bind, Option.bind]
  by_cases hsort : σ2 = σ1
  · subst hsort; simp only [↓reduceDIte, Option.some.injEq]
    exact ⟨fun hv => ⟨σ2, a, b, rfl, rfl, hv.symm⟩,
      fun ⟨_, _, _, h1, h2, hv⟩ => by cases h1; cases h2; exact hv.symm⟩
  · simp only [hsort, ↓reduceDIte, reduceCtorEq, false_iff]
    exact pairCore_false (P := fun _ x y => x = y) hsort

theorem evalPatPureOp?_distinct_pair_iff {tm : TheoryModel} {d1 d2 v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .distinct [d1, d2] = some v ↔
      ∃ (σ : SmtSort) (a b : Value tm.R tm.U tm.D σ),
        d1 = ⟨σ, a⟩ ∧ d2 = ⟨σ, b⟩ ∧ v = ⟨.bool, a ≠ b⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; rcases d1 with ⟨σ1, a⟩; rcases d2 with ⟨σ2, b⟩
  simp only [castDynList?, castDynVal?, ↓reduceDIte, bind, Option.bind]
  by_cases hsort : σ2 = σ1
  · subst hsort; simp only [↓reduceDIte, Option.some.injEq, Ops.Core.smtDistinct]
    exact ⟨fun hv => ⟨σ2, a, b, rfl, rfl, by simpa [List.pairwise_cons] using hv.symm⟩,
      fun ⟨_, _, _, h1, h2, hv⟩ => by cases h1; cases h2; simpa [List.pairwise_cons] using hv.symm⟩
  · simp only [hsort, ↓reduceDIte, reduceCtorEq, false_iff]
    exact pairCore_false (P := fun _ x y => x ≠ y) hsort

theorem evalPatPureOp?_ite_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .ite dvs = some v ↔
      ∃ (c : Prop) (σ : SmtSort) (t e : Value tm.R tm.U tm.D σ),
        dvs = [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] ∧ v = ⟨σ, Ops.Core.smtIte c t e⟩ := by
  unfold evalPatPureOp? evalTheoryOp?
  constructor
  · intro h
    rcases dvs with _ | ⟨⟨σC, c⟩, _ | ⟨⟨σT, t⟩, _ | ⟨⟨σE, e⟩, _ | _⟩⟩⟩ <;>
      try (cases h; done)
    simp only [bind, Option.bind] at h
    cases hc1 : castDynVal? .bool ⟨σC, c⟩ with
    | none => rw [hc1] at h; cases h
    | some cVal =>
      rw [hc1] at h
      cases hc2 : castDynVal? σT ⟨σE, e⟩ with
      | none => rw [hc2] at h; cases h
      | some eVal =>
        rw [hc2] at h; dsimp only at h; simp only [Option.some.injEq] at h
        rcases castDynVal?_some_iff.mp hc1 with ⟨rfl, rfl⟩
        rcases castDynVal?_some_iff.mp hc2 with ⟨rfl, rfl⟩
        exact ⟨_, _, _, _, rfl, h.symm⟩
  · rintro ⟨c, σ, t, e, rfl, rfl⟩; simp [castDynVal?, bind, Option.bind]

theorem evalPatPureOp?_bool_nary_iff {tm : TheoryModel} {op : NodeOp}
    (hop : op = .and ∨ op = .or ∨ op = .xor)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ ps : List Prop, dvs = ps.map (fun P => ⟨.bool, P⟩) ∧
        v = ⟨.bool, boolVariadicFold op ps⟩ := by
  rcases hop with rfl | rfl | rfl <;> unfold evalPatPureOp? evalTheoryOp? boolVariadicFold <;>
    exact narySortMatch_iff .bool _ _

theorem appvSemOp_bool_iff {tm : TheoryModel} {sop : NodeOp}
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
        · simp only [IsVariadicNil] at hnil
          simp only [boolVariadicFold, foldLeft1_nil]; exact hnil
    · refine ⟨[P], by simp, ?_⟩
      rcases hsop with rfl | rfl | rfl <;> simp only [boolVariadicFold, foldLeft1_singleton]
    · have hpure : isRarePureOp sop = true := by rcases hsop with rfl | rfl | rfl <;> rfl
      have hnon : isIndexedBvOp sop = false := by rcases hsop with rfl | rfl | rfl <;> rfl
      rw [← evalPatPureOp?_eq_evalTheoryOp? hnon .bool hpure] at hev
      exact (evalPatPureOp?_bool_nary_iff hsop).mp hev
  · rintro ⟨ps, rfl, hv⟩
    cases ps with
    | nil =>
      refine Or.inl ⟨rfl, ?_⟩
      rcases hsop with rfl | rfl | rfl <;>
        · simp only [boolVariadicFold, foldLeft1_nil] at hv; exact hv
    | cons P0 ps' =>
      refine Or.inr (Or.inr ⟨by simp, ?_⟩)
      have hpure : isRarePureOp sop = true := by rcases hsop with rfl | rfl | rfl <;> rfl
      have hnon : isIndexedBvOp sop = false := by rcases hsop with rfl | rfl | rfl <;> rfl
      rw [← evalPatPureOp?_eq_evalTheoryOp? hnon .bool hpure]
      exact (evalPatPureOp?_bool_nary_iff hsop).mpr ⟨P0 :: ps', rfl, hv⟩

theorem evalPatPureOp?_bv_un_iff {tm : TheoryModel} {op : NodeOp}
    (hop : op = .bvnot ∨ op = .bvneg) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧
        v = ⟨.bv w, match op with | .bvnot => Ops.Bv.bvnot x | _ => Ops.Bv.bvneg x⟩ := by
  rcases hop with rfl | rfl <;> unfold evalPatPureOp? evalTheoryOp? <;> exact unBvMatch_iff .bv _

theorem evalPatPureOp?_bv_bin_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isBvBinOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x y : BitVec w), dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧
        v = ⟨.bv w, bvBinSem op x y⟩ := by
  cases op <;> try (simp [isBvBinOp] at hop; done)
  all_goals (unfold evalPatPureOp? evalTheoryOp? bvBinSem; exact binBvMatch_iff .bv _)

theorem evalPatPureOp?_bv_cmp_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isBvCmpOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x y : BitVec w), dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧
        v = ⟨.bool, bvCmpSem op x y⟩ := by
  cases op <;> try (simp [isBvCmpOp] at hop; done)
  all_goals (unfold evalPatPureOp? evalTheoryOp? bvCmpSem; exact binBvMatch_iff (fun _ => .bool) _)

theorem evalPatPureOp?_bv_nary_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isBvVariadicOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
        dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧
        v = ⟨.bv w, bvVariadicFold op (x0 :: xs)⟩ := by
  cases op <;> try (simp [isBvVariadicOp] at hop; done)
  all_goals (unfold evalPatPureOp? evalTheoryOp? bvVariadicFold; exact naryBvMatch_iff _ _)

theorem appvSemOp_bv_iff {tm : TheoryModel} {sop : NodeOp}
    (hsop : isBvVariadicOp sop = true) {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {w : Nat} {x : BitVec w} :
    AppvSemOp tm sop se dvs ⟨.bv w, x⟩ ↔
      ∃ xs : List (BitVec w), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ x = bvVariadicFold sop xs := by
  constructor
  · intro h
    rcases h with ⟨rfl, hnil⟩ | ⟨_, rfl⟩ | ⟨_, hev⟩
    · have hnilSpec : 0 < w ∧ x = bvVariadicFold sop [] := by
        cases sop <;> try (simp [isBvVariadicOp] at hsop; done)
        all_goals
          (rcases hnil with ⟨w', hw', hv⟩; cases (Sigma.mk.inj hv).1
           refine ⟨hw', ?_⟩
           simpa [bvVariadicFold, foldLeft1_nil] using dynVal_bv_inj hv)
      exact ⟨[], rfl, (fun _ => hnilSpec.1), hnilSpec.2⟩
    · refine ⟨[x], by simp, (fun hc => by cases hc), ?_⟩
      cases sop <;> try (simp [isBvVariadicOp] at hsop; done)
      all_goals (simp [bvVariadicFold, foldLeft1_singleton])
    · have hvar : isVariadicOp sop = true := by
        cases sop <;> first | exact rfl | simp [isBvVariadicOp] at hsop
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar), evalPatPureOp?_bv_nary_iff hsop] at hev
      rcases hev with ⟨w', y0, ys, rfl, hv⟩
      cases (Sigma.mk.inj hv).1
      exact ⟨y0 :: ys, rfl, (fun hc => by cases hc), dynVal_bv_inj hv⟩
  · rintro ⟨xs, rfl, hpos, rfl⟩
    cases xs with
    | nil =>
      refine Or.inl ⟨rfl, ?_⟩
      cases sop <;> try (simp [isBvVariadicOp] at hsop; done)
      all_goals exact ⟨w, hpos rfl, by simp [bvVariadicFold, foldLeft1_nil]⟩
    | cons x0 xs' =>
      refine Or.inr (Or.inr ⟨by simp, ?_⟩)
      have hvar : isVariadicOp sop = true := by
        cases sop <;> first | exact rfl | simp [isBvVariadicOp] at hsop
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar), evalPatPureOp?_bv_nary_iff hsop]
      exact ⟨w, x0, xs', rfl, rfl⟩

theorem evalPatPureOp?_bvcomp_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvcomp dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv 1, Ops.Bv.bvcomp x y⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; exact binBvMatch_iff (fun _ => .bv 1) _

theorem evalPatPureOp?_ubvToInt_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .ubvToInt dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.int, Ops.Bv.ubvToInt x⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; exact unBvMatch_iff (fun _ => .int) _

theorem evalPatPureOp?_sbvToInt_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .sbvToInt dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.int, Ops.Bv.sbvToInt x⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; exact unBvMatch_iff (fun _ => .int) _

theorem evalPatPureOp?_bvextract_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvextract dvs = some v ↔ ∃ (hi lo w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat hi⟩, ⟨.int, Int.ofNat lo⟩, ⟨.bv w, x⟩] ∧
      v = ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩ := by
  constructor
  · intro h; unfold evalPatPureOp? at h; dsimp only at h; split at h
    · simp only [Option.some.injEq] at h; exact ⟨_, _, _, _, rfl, h.symm⟩
    · cases h
  · rintro ⟨hi, lo, w, x, rfl, rfl⟩; rfl

theorem evalPatPureOp?_intToBv_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intToBv dvs = some v ↔ ∃ (w : Nat) (n : Int),
      dvs = [⟨.int, Int.ofNat w⟩, ⟨.int, n⟩] ∧ v = ⟨.bv w, Ops.Bv.intToBv w n⟩ := by
  constructor
  · intro h; unfold evalPatPureOp? at h; dsimp only at h; split at h
    · simp only [Option.some.injEq] at h; exact ⟨_, _, rfl, h.symm⟩
    · cases h
  · rintro ⟨w, n, rfl, rfl⟩; rfl

theorem evalPatPureOp?_bv_indexed1_iff {tm : TheoryModel} {op : NodeOp}
    (hop : op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔ ∃ (k w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat k⟩, ⟨.bv w, x⟩] ∧
      v = ⟨.bv (bvIndexed1Width op k w), bvIndexed1Sem op k x⟩ := by
  constructor
  · intro h
    rcases hop with rfl | rfl | rfl | rfl | rfl <;>
      · unfold evalPatPureOp? at h; dsimp only at h; split at h
        · simp only [Option.some.injEq] at h; exact ⟨_, _, _, rfl, h.symm⟩
        · cases h
  · rintro ⟨k, w, x, rfl, rfl⟩; rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem evalPatPureOp?_bvconcat_pair_iff {tm : TheoryModel}
    {d1 d2 v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvconcat [d1, d2] = some v ↔
      ∃ (w1 w2 : Nat) (x1 : BitVec w1) (x2 : BitVec w2),
        d1 = ⟨.bv w1, x1⟩ ∧ d2 = ⟨.bv w2, x2⟩ ∧
        v = ⟨.bv (w1 + w2), Ops.Bv.bvconcat x1 x2⟩ := by
  rcases d1 with ⟨s1, x1⟩; rcases d2 with ⟨s2, x2⟩
  cases s1 <;> cases s2 <;>
    try (simp [evalPatPureOp?, evalTheoryOp?, evalBvConcat?, evalBvConcatLoop,
      bind, Option.bind]; done)
  simp only [evalPatPureOp?, evalTheoryOp?, evalBvConcat?, evalBvConcatLoop, bind, Option.bind]
  constructor
  · intro h; exact ⟨_, _, x1, x2, rfl, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨_, _, _, _, h1, h2, hv⟩; cases h1; cases h2; exact congrArg some hv.symm

theorem evalPatPureOp?_int_un_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isIntUnOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ a : Int, dvs = [⟨.int, a⟩] ∧ v = ⟨.int, intUnSem op a⟩ := by
  cases op <;> try (simp [isIntUnOp] at hop; done)
  all_goals
    (unfold evalPatPureOp? evalTheoryOp? intUnSem; dsimp only
     constructor
     · intro h; cases hc : castDynList? .int dvs with
       | none => rw [hc] at h; cases h
       | some xs =>
         rw [hc] at h; rcases xs with _ | ⟨a, _ | _⟩ <;> try (cases h; done)
         exact castDynList?_un_elim _ hc (Option.some.inj h)
     · rintro ⟨a, rfl, rfl⟩; simp [castDynList?, castDynVal?, bind, Option.bind])

theorem evalPatPureOp?_int_bin_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isIntBinTotalOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.int, intBinTotalSem op a b⟩ := by
  cases op <;> try (simp [isIntBinTotalOp] at hop; done)
  all_goals
    (unfold evalPatPureOp? evalTheoryOp? intBinTotalSem; dsimp only
     constructor
     · intro h; cases hc : castDynList? .int dvs with
       | none => rw [hc] at h; cases h
       | some xs =>
         rw [hc] at h; rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases h; done)
         exact castDynList?_bin_elim _ hc (Option.some.inj h)
     · rintro ⟨a, b, rfl, rfl⟩; simp [castDynList?, castDynVal?, bind, Option.bind])

theorem evalPatPureOp?_int_cmp_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isIntCmpOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.bool, intCmpSem op a b⟩ := by
  cases op <;> try (simp [isIntCmpOp] at hop; done)
  all_goals
    (unfold evalPatPureOp? evalTheoryOp? intCmpSem; dsimp only
     constructor
     · intro h; cases hc : castDynList? .int dvs with
       | none => rw [hc] at h; cases h
       | some xs =>
         rw [hc] at h; rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases h; done)
         exact castDynList?_bin_elim _ hc (Option.some.inj h)
     · rintro ⟨a, b, rfl, rfl⟩; simp [castDynList?, castDynVal?, bind, Option.bind])

theorem evalPatPureOp?_int_nary_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isIntVariadicOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔ ∃ ns : List Int,
      dvs = ns.map (fun z => ⟨.int, z⟩) ∧ v = ⟨.int, intVariadicFold op ns⟩ := by
  cases op <;> try (simp [isIntVariadicOp] at hop; done)
  all_goals (unfold evalPatPureOp? evalTheoryOp? intVariadicFold; exact narySortMatch_iff .int _ _)

theorem appvSemOp_int_iff {tm : TheoryModel} {sop : NodeOp}
    (hsop : isIntVariadicOp sop = true) {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {n : Int} :
    AppvSemOp tm sop se dvs ⟨.int, n⟩ ↔ ∃ ns : List Int,
      dvs = ns.map (fun z => ⟨.int, z⟩) ∧
      (⟨.int, n⟩ : DynVal tm.R tm.U tm.D) = ⟨.int, intVariadicFold sop ns⟩ := by
  constructor
  · intro h
    rcases h with ⟨rfl, hnil⟩ | ⟨_, rfl⟩ | ⟨_, hev⟩
    · refine ⟨[], rfl, ?_⟩
      cases sop <;> try (simp [isIntVariadicOp] at hsop; done)
      all_goals
        (simp only [IsVariadicNil] at hnil
         simp only [intVariadicFold, foldLeft1_nil]; exact hnil)
    · refine ⟨[n], by simp, ?_⟩
      cases sop <;> try (simp [isIntVariadicOp] at hsop; done)
      all_goals simp only [intVariadicFold, foldLeft1_singleton]
    · have hvar : isVariadicOp sop = true := by
        cases sop <;> first | exact rfl | simp [isIntVariadicOp] at hsop
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar)] at hev
      exact (evalPatPureOp?_int_nary_iff hsop).mp hev
  · rintro ⟨ns, rfl, hv⟩
    cases ns with
    | nil =>
      refine Or.inl ⟨rfl, ?_⟩
      cases sop <;> try (simp [isIntVariadicOp] at hsop; done)
      all_goals (simp only [intVariadicFold, foldLeft1_nil] at hv; exact hv)
    | cons n0 ns' =>
      refine Or.inr (Or.inr ⟨by simp, ?_⟩)
      have hvar : isVariadicOp sop = true := by
        cases sop <;> first | exact rfl | simp [isIntVariadicOp] at hsop
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar)]
      exact (evalPatPureOp?_int_nary_iff hsop).mpr ⟨n0 :: ns', rfl, hv⟩

end

end LeanQbe.T.Examples.Cpc.Rare
