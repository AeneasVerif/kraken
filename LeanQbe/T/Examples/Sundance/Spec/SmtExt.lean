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
public import LeanQbe.T.Examples.Sundance.Ref.Wire

/-!
# Sundance L0 Semantics Extension over `Cpc.SmtLib2` (`Sundance.Spec.SmtExt`)

Pure L0 specification (`<= std3`, zero LeanQbe compiler/C0/Proof imports) extending
`Cpc.SmtLib2.{Sort, RealField, Value, Model, Ops}` cleanly (ZERO edits to `Cpc/`) with:
1. Quantifier binder environments (`VarEnv`, `QuantKind`, `evalForall`, `evalExists`) and
   model-signature extension (`extendSig`, `extendModel`) for Skolemization.
2. Algebraic datatype declarations (`DtCtorDecl`, `DtDecl`), canonical tester (`isCtorVal`),
   SMT-LIB 2.6 datatype model axioms (`DtModelAxioms`: exhaustiveness, injectivity,
   disjointness, selector collapse, and rank-based well-founded acyclicity `DtSubtermChain`).
3. Non-recursive fuel-free topological DAG evaluator (`evalDagNode`, `termination_by i`) and
   problem denotation (`evalProb`, `SundanceUnsat`) over `SundanceProb` / `DagTable`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option genSizeOf false

namespace LeanQbe.T.Examples.Sundance.Spec

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref

@[expose] public section

/-! ## 1. Quantifier Binder Environments (`VarEnv`) & Quantifiers (`Quant`) -/

/-- Typed variable assignment for bound variables and eigenvariables (`SymKind.varSym`). -/
abbrev VarEnv {sig : Sig} (M : Model sig) : Type :=
  Nat → (σ : SmtSort) → M.Val σ

/-- Classical default variable assignment using `Model.defaultVal`. -/
noncomputable def defaultVarEnv {sig : Sig} (M : Model sig) : VarEnv M :=
  fun _ σ => M.defaultVal σ

/-- Update `ρ` at `(v, σ)` with value `x` (computable via `DecidableEq` on `Nat`/`SmtSort`). -/
def VarEnv.update {sig : Sig} {M : Model sig} (ρ : VarEnv M)
    (v : Nat) (σ : SmtSort) (x : M.Val σ) : VarEnv M :=
  fun v' σ' => if h : v' = v ∧ σ' = σ then h.2 ▸ x else ρ v' σ'

/-- Simultaneously bind a list of `(varSymId, sort)` pairs to a heterogeneous `ArgsVal` tuple. -/
def VarEnv.updateList {sig : Sig} {M : Model sig} (ρ : VarEnv M) :
    (vs : List (Nat × SmtSort)) → M.Args (vs.map Prod.snd) → VarEnv M
  | [] => fun _ => ρ
  | (v, σ) :: vs => fun args =>
    match args with
    | .cons x xs => (ρ.update v σ x).updateList vs xs

/-- Quantifier polarity (`forall` or `exists`). -/
inductive QuantKind where | qForall | qExists deriving DecidableEq, Repr, BEq, Inhabited

/-- Semantic denotation of `(forall ((v₁ σ₁) ... (vₖ σₖ)) body)`. -/
def evalForall {sig : Sig} (M : Model sig) (vs : List (Nat × SmtSort))
    (body : VarEnv M → Prop) (ρ : VarEnv M) : Prop :=
  ∀ args : M.Args (vs.map Prod.snd), body (ρ.updateList vs args)

/-- Semantic denotation of `(exists ((v₁ σ₁) ... (vₖ σₖ)) body)`. -/
def evalExists {sig : Sig} (M : Model sig) (vs : List (Nat × SmtSort))
    (body : VarEnv M → Prop) (ρ : VarEnv M) : Prop :=
  ∃ args : M.Args (vs.map Prod.snd), body (ρ.updateList vs args)

/-- Unified quantifier evaluator dispatched on `QuantKind`. -/
def evalQuant {sig : Sig} (M : Model sig) (qk : QuantKind) (vs : List (Nat × SmtSort))
    (body : VarEnv M → Prop) (ρ : VarEnv M) : Prop :=
  QuantKind.casesOn qk (evalForall M vs body ρ) (evalExists M vs body ρ)

end
public section

/-- Rebase a `CERT.SYMX` record's 0-based `CERT.POOLX` offset by `poolBase = p.pool.size`. -/
def rebaseCertSym (poolBase : Nat) (sr : SymRec) : SymRec :=
  { sr with argPoolOff := UInt32.ofNat (poolBase + sr.argPoolOff.toNat) }

/-- Rebase a `CERT.NODEX` record's 0-based `CERT.POOLX` or `CERT.LITX` offset. -/
def rebaseCertNode (poolBase litBase : Nat) (n : NodeRec) : NodeRec :=
  let np := { n with a0 := UInt32.ofNat (poolBase + n.a0.toNat) }
  let nl := { n with a0 := UInt32.ofNat (litBase + n.a0.toNat) }
  ArityCode.casesOn n.ar n n n np nl n np

/-- Constant `FunVal` returning `M.defaultVal cod` for every argument tuple. -/
noncomputable def defaultFunVal {sig : Sig} (M : Model sig) :
    (dom : List SmtSort) → (cod : SmtSort) → FunVal M.R M.U M.D dom cod
  | [],      cod => M.defaultVal cod
  | _ :: ds, cod => fun _ => defaultFunVal M ds cod

/-- Helper: concatenate a nonempty list of dynamic `BitVec` values left-to-right. -/
def evalBvConcatList? {sig : Sig} {M : Model sig}
    (xs : List (Option (Σ σ : SmtSort, M.Val σ))) : Option (Σ w : Nat, BitVec w) :=
  match xs with
  | [] => none
  | o :: rest =>
    Option.casesOn o none fun d =>
      Option.casesOn (SmtSort.casesOn (motive := fun σ => M.Val σ → Option (Σ w : Nat, BitVec w))
        d.1 (fun _ => none) (fun _ => none) (fun _ => none) (fun w x => some ⟨w, x⟩)
        (fun _ _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ => none)
        (fun _ => none) (fun _ _ => none) d.2) none fun b =>
        List.casesOn rest (some b) fun _ _ =>
          Option.casesOn (evalBvConcatList? rest) none fun b2 =>
            some ⟨b.1 + b2.1, Bv.bvconcat b.2 b2.2⟩
termination_by structural xs

end
@[expose] public section

/-! ## 2. Algebraic Datatype Semantics & Signature Extension (`Cpc.SmtLib2.Datatypes`) -/

export LeanQbe.T.Examples.Cpc.SmtLib2 (
  argsValGet DtCtorDecl DtDecl castSortVal isCtorVal
  DtDirectSubterm DtSubtermChain DtModelAxioms
  extendSig castFunVal extendModel
)

/-! ## 3. Unified `DagTable`, Sort/Sig Decoding & Strict Topological `DagWf` -/

/-- Unified `CPC1` DAG table (`PROB` alone or `PROB` extended with `CERT.*X`). -/
structure DagTable where
  sorts : Array SortRec
  syms  : Array SymRec
  nodes : Array NodeRec
  pool  : Array UInt32
  lits  : Array UInt64
  deriving DecidableEq, Repr, BEq, Inhabited

/-- View a `SundanceProb` as a `DagTable`. -/
def probToDag (p : SundanceProb) : DagTable :=
  { sorts := p.sorts, syms := p.syms, nodes := p.nodes, pool := p.pool, lits := p.lits }

/-- Extend `PROB`'s `DagTable` with `CERT.*X` sections (`SORTX`, `SYMX`, `NODEX`, `POOLX`,
`LITX`), rebasing 0-based `CERT.POOLX` / `CERT.LITX` offsets on `c.symsX` and `c.nodesX`. -/
def extendDag (p : SundanceProb) (c : SundanceCert) : DagTable :=
  { sorts := p.sorts ++ c.sortsX
    syms  := p.syms ++ c.symsX.map (rebaseCertSym p.pool.size)
    nodes := p.nodes ++ c.nodesX.map (rebaseCertNode p.pool.size p.lits.size)
    pool  := p.pool ++ c.poolX
    lits  := p.lits ++ c.litX }

/-- Structural fuel helper for `resolveSort` (zero `WellFounded.fix`, zero `._unsafe_rec`). -/
def resolveSortAux (sorts : Array SortRec) : Nat → Nat → Option SmtSort :=
  Nat.rec (fun _ => none) fun _ ih id =>
    Option.casesOn sorts[id]? none fun r =>
      SortKind.casesOn r.kind
        (some .bool) (some .int) (some .real)
        (if 0 < r.a.toNat then some (.bv r.a.toNat) else none)
        (if _ : r.a.toNat < id then
          if _ : r.b.toNat < id then do
            let si ← ih r.a.toNat
            let se ← ih r.b.toNat
            some (.array si se)
          else none
         else none)
        (some (.usort r.a.toNat))
        (if _ : r.a.toNat < id then (ih r.a.toNat).map .seq else none)
        (some .char) (some .regLan) (some (.dt r.a.toNat))

/-- Fuel-free topological sort decoder (`a < id`, `b < id` for compound sorts). -/
def resolveSort (sorts : Array SortRec) (id : Nat) : Option SmtSort :=
  Option.casesOn sorts[id]? none fun r =>
    SortKind.casesOn r.kind
      (some .bool) (some .int) (some .real)
      (if 0 < r.a.toNat then some (.bv r.a.toNat) else none)
      (if _ : r.a.toNat < id then
        if _ : r.b.toNat < id then do
          let si ← resolveSortAux sorts id r.a.toNat
          let se ← resolveSortAux sorts id r.b.toNat
          some (.array si se)
        else none
       else none)
      (some (.usort r.a.toNat))
      (if _ : r.a.toNat < id then (resolveSortAux sorts id r.a.toNat).map .seq else none)
      (some .char) (some .regLan) (some (.dt r.a.toNat))

/-- Resolve a list of `SortId` words from `pool[off .. off + count)` into `List SmtSort`. -/
def resolveSortList (sorts : Array SortRec) (pool : Array UInt32) (off : Nat) (k : Nat) :
    Option (List SmtSort) :=
  match k with
  | 0 => some []
  | k + 1 => do
    let sid ← pool[off]?
    let s ← resolveSort sorts sid.toNat
    let rest ← resolveSortList sorts pool (off + 1) k
    some (s :: rest)
termination_by structural k

/-- Decode one `SymRec` into a `FunSig` (defaulting to `FunSig.const .bool` on malformed sort). -/
def decodeSymFunSig (sorts : Array SortRec) (pool : Array UInt32) (sr : SymRec) : FunSig :=
  { args := (resolveSortList sorts pool sr.argPoolOff.toNat sr.arity.toNat).getD []
    ret  := (resolveSort sorts sr.retSort.toNat).getD .bool }

/-- Compute the maximum uninterpreted/datatype sort ordinal declared in `sorts`. -/
def countSortKindMax (sorts : Array SortRec) (k : SortKind) : Nat :=
  sorts.foldl (fun acc r => if r.kind == k then Nat.max acc (r.a.toNat + 1) else acc) 0

/-- Extract the `Cpc.SmtLib2.Sig` induced by a `DagTable`. -/
def dagToSig (dag : DagTable) : Sig :=
  { usorts := countSortKindMax dag.sorts .usort
    dts    := countSortKindMax dag.sorts .dt
    funs   := dag.syms.toList.map (decodeSymFunSig dag.sorts dag.pool) }

/-- Extract the `Cpc.SmtLib2.Sig` induced by a `SundanceProb`. -/
def probToSig (p : SundanceProb) : Sig :=
  dagToSig (probToDag p)

set_option backward.match.sparseCases true in
/-- Raw conversion of wire `PROB.DT` descriptors into semantic `List DtDecl`. -/
def probToDtDeclsRaw (p : SundanceProb) : List DtDecl :=
  p.dts.toList.filterMap fun dw =>
    match resolveSort p.sorts dw.sortId.toNat with
    | some (.dt dtId) =>
      some {
        dtId := dtId
        ctors := dw.ctors.toList.map fun cw =>
          { ctorSym := cw.ctorSym.toNat
            selSyms := cw.selSyms.toList.map UInt32.toNat }
      }
    | _ => none

export LeanQbe.T.Examples.Cpc.Wire (natListNodupB sortInhabitedWith)

/-- Validate one constructor's symbol & selector records and extract its argument `SmtSort` list. -/
def validateDtCtorSorts? (p : SundanceProb) (dtSortId : SortId) (dtId : Nat)
    (cw : DtCtorWire) : Option (List SmtSort) := do
  let sr ← p.syms[cw.ctorSym.toNat]?
  if decide (sr.kind ≠ .ctorSym) || sr.retSort != dtSortId ||
      sr.arity.toNat != cw.selSyms.size ||
      sr.argPoolOff.toNat + sr.arity.toNat > p.pool.size then none
  else do
    let argSorts ← resolveSortList p.sorts p.pool sr.argPoolOff.toNat sr.arity.toNat
    let rec checkSels (sels : List UInt32) (args : List SmtSort) : Bool :=
      List.casesOn sels (List.casesOn args true fun _ _ => false) fun selId srest =>
        List.casesOn args false fun argSort arest =>
          Option.casesOn p.syms[selId.toNat]? false fun selSr =>
            decide (selSr.kind = .selSym) && selSr.arity == 1 &&
            selSr.argPoolOff.toNat + 1 ≤ p.pool.size &&
            decide (resolveSortList p.sorts p.pool selSr.argPoolOff.toNat 1 = some [.dt dtId]) &&
            decide (resolveSort p.sorts selSr.retSort.toNat = some argSort) &&
            checkSels srest arest
    if checkSels cw.selSyms.toList argSorts then some argSorts else none

/-- Extract `(dtId, List (List SmtSort))` for each datatype declaration in `p.dts`. -/
def extractValidatedDts? (p : SundanceProb) : List DtDeclWire →
    Option (List (Nat × List (List SmtSort)))
  | [] => some []
  | dw :: rest =>
    if dw.ctors.isEmpty then none
    else
      Option.casesOn (resolveSort p.sorts dw.sortId.toNat) none fun s =>
        let n : Option (List (Nat × List (List SmtSort))) := none
        SmtSort.casesOn s n n n (fun _ => n) (fun _ _ => n) (fun _ => n) (fun _ => n) n n
          fun dtId => do
            let ctorArgLists ← dw.ctors.toList.mapM (validateDtCtorSorts? p dw.sortId dtId)
            let tail ← extractValidatedDts? p rest
            some ((dtId, ctorArgLists) :: tail)

/-- Least fixed point computing constructively inhabited datatype IDs in `fuel` rounds. -/
def computeInhabitedDts (declaredDts : List Nat)
    (specs : List (Nat × List (List SmtSort))) : Nat → List Nat → List Nat
  | 0, inhab => inhab
  | fuel + 1, inhab =>
    let newly := specs.filterMap fun (dtId, ctorArgLists) =>
      if inhab.contains dtId then none
      else if ctorArgLists.any (fun args => args.all (sortInhabitedWith declaredDts inhab)) then
        some dtId
      else none
    if newly.isEmpty then inhab
    else computeInhabitedDts declaredDts specs fuel (inhab ++ newly)

/-- Computable SMT-LIB 2.6 §4.2.3 datatype declaration well-foundedness check. -/
def checkDtDeclsWf (p : SundanceProb) : Bool :=
  Option.casesOn (extractValidatedDts? p p.dts.toList) false fun specs =>
    let declaredDts := specs.map Prod.fst
    let allCtorSyms := p.dts.toList.flatMap fun dw =>
      dw.ctors.toList.map fun cw => cw.ctorSym.toNat
    let allSelSyms := p.dts.toList.flatMap fun dw =>
      dw.ctors.toList.flatMap fun cw => cw.selSyms.toList.map UInt32.toNat
    let allDtSortsDeclared := p.sorts.toList.all fun sr =>
      if decide (sr.kind = .dt) then declaredDts.contains sr.a.toNat else true
    let inhab := computeInhabitedDts declaredDts specs specs.length []
    allDtSortsDeclared &&
    natListNodupB declaredDts &&
    natListNodupB (allCtorSyms ++ allSelSyms) &&
    declaredDts.all inhab.contains

/-- Proposition asserting SMT-LIB 2.6 §4.2.3 well-foundedness of `p.dts`. -/
def DtDeclsWf (p : SundanceProb) : Prop :=
  checkDtDeclsWf p = true

/-- Convert wire `PROB.DT` descriptors into semantic `List DtDecl` when `checkDtDeclsWf p` holds
(returning `[]` on ill-founded `PROB.DT` tables so `evalProb` never collapses to vacuous UNSAT). -/
def probToDtDecls (p : SundanceProb) : List DtDecl :=
  if checkDtDeclsWf p then probToDtDeclsRaw p else []

end

public section

/-- Lift a problem model `M : Model (probToSig p)` to `Model (dagToSig (extendDag p c))`. -/
noncomputable def liftCertModel (p : SundanceProb) (c : SundanceCert)
    (M : Model (probToSig p)) : Model (dagToSig (extendDag p c)) where
  R := M.R; realField := M.realField; U := M.U; uNonempty := M.uNonempty
  D := M.D; dNonempty := M.dNonempty; divZ := M.divZ; modZ := M.modZ; divR := M.divR
  sym := fun i =>
    let sigExt := dagToSig (extendDag p c)
    let fExt := sigExt.funs.get i
    if h : i.val < (probToSig p).funs.length then
      let fOrig := (probToSig p).funs.get ⟨i.val, h⟩
      if heq : fOrig = fExt then castFunVal heq (M.sym ⟨i.val, h⟩)
      else defaultFunVal M fExt.args fExt.ret
    else defaultFunVal M fExt.args fExt.ret

end

@[expose] public section

/-- Little-endian `u64` limb slice `lits[off .. off + count)` decoded to `Nat`. -/
def decodeLimbsNat (lits : Array UInt64) (off : Nat) (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | k + 1 => (lits.getD off 0).toNat + 2 ^ 64 * decodeLimbsNat lits (off + 1) k
termination_by structural k

/-- Decode a canonical `CPC1` `NodeOp.realLit` limb slice `lits[off .. off + count)` into `R`. -/
def decodeRealLit? {R : Type} [RealField R] (lits : Array UInt64) (off count : Nat) :
    Option R :=
  if off + count ≤ lits.size then
    (limbsToRat? (lits.extract off (off + count)).toList).map RealField.ofRat
  else none

/-- Extract the non-negative `Nat` value of a canonical `NodeOp.intPos` literal node `tid` in
`dag` (for indexed BitVec/arithmetic operators). -/
def dagNatLitAt? (dag : DagTable) (tid : Nat) : Option Nat := do
  let r ← dag.nodes[tid]?
  if r.ar != .literal || NodeOp.ofUInt16? r.op != some .intPos then none
  else if resolveSort dag.sorts r.sortId.toNat != some .int then none
  else if r.a0.toNat + r.a1.toNat > dag.lits.size then none
  else
    let limbs := (dag.lits.extract r.a0.toNat (r.a0.toNat + r.a1.toNat)).toList
    if nonZeroTopLimbB limbs then some (limbsToNat limbs) else none

/-- Extract all child `TermId` indices referenced by `n` in `dag` (for topological `DagWf`). -/
def dagNodeChildIds (dag : DagTable) (n : NodeRec) : List Nat :=
  ArityCode.casesOn n.ar [] [n.a0.toNat] [n.a0.toNat, n.a1.toNat]
    ((dag.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat) [] []
    (if 1 ≤ n.a1.toNat then
       (dag.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat
     else [])

/-- Strict topological and structural well-formedness of a `DagTable`. -/
def DagWf (dag : DagTable) : Prop :=
  (∀ i < dag.sorts.size,
    (dag.sorts[i]?).map (fun s => s.self.toNat) = some i ∧
    ∃ s, resolveSort dag.sorts i = some s ∧ s.wf) ∧
  (∀ i < dag.nodes.size,
    ∀ n, dag.nodes[i]? = some n →
      (NodeOp.ofUInt16? n.op).isSome = true ∧
      n.sortId.toNat < dag.sorts.size ∧
      ∀ c ∈ dagNodeChildIds dag n, c < i)

/-- Problem-level well-formedness: `DagWf` + all assertion/lemma `TermId`s in bounds +
SMT-LIB 2.6 §4.2.3 datatype declaration well-foundedness `DtDeclsWf`. -/
def ProbDagWf (p : SundanceProb) : Prop :=
  DagWf (probToDag p) ∧
  (∀ t ∈ p.asserts.toList, t.toNat < p.nodes.size) ∧
  (∀ t ∈ p.lemmas.toList, t.toNat < p.nodes.size) ∧
  DtDeclsWf p

/-! ## 5. Non-Recursive Fuel-Free Topological DAG Evaluator (`evalDagNode`, `evalProb`) -/

/-- Helper: coerce a dynamic typed value `Option (Σ σ, M.Val σ)` to expected sort `τ`. -/
def castVal? {sig : Sig} {M : Model sig} (τ : SmtSort) (v : Option (Σ σ : SmtSort, M.Val σ)) :
    Option (M.Val τ) :=
  Option.casesOn v none fun d => if h : d.1 = τ then some (h ▸ d.2) else none

/-- Build an `ArgsVal` tuple matching `dom` from a list of dynamic evaluated values. -/
def buildArgsVal? {sig : Sig} {M : Model sig}
    (dom : List SmtSort) (vs : List (Option (Σ σ : SmtSort, M.Val σ))) : Option (M.Args dom) :=
  match dom with
  | [] => List.casesOn vs (some .nil) fun _ _ => none
  | σ :: σs =>
    List.casesOn vs none fun v rest => do
      let x ← castVal? σ v
      let xs ← buildArgsVal? σs rest
      some (.cons x xs)
termination_by structural dom

/-- Apply a declared symbol `symId` in `M` to dynamic evaluated arguments `argVals`. -/
def evalSymApply {sig : Sig} (M : Model sig) (symId : Nat)
    (argVals : List (Option (Σ σ : SmtSort, M.Val σ))) : Option (Σ σ : SmtSort, M.Val σ) :=
  if h : symId < sig.funs.length then
    let fs := sig.funs.get ⟨symId, h⟩
    Option.casesOn (buildArgsVal? fs.args argVals) none fun args =>
      some ⟨fs.ret, M.symApply ⟨symId, h⟩ args⟩
  else none

/-- Sort-indexed extractors via `SmtSort.casesOn` (kernel iota-reducible, zero `.match_*` bloat). -/
abbrev asBool? {sig : Sig} {M : Model sig} (v : Σ σ : SmtSort, M.Val σ) : Option Prop :=
  SmtSort.casesOn (motive := fun σ => M.Val σ → Option Prop) v.1
    some (fun _ => none) (fun _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none) v.2

abbrev asInt? {sig : Sig} {M : Model sig} (v : Σ σ : SmtSort, M.Val σ) : Option Int :=
  SmtSort.casesOn (motive := fun σ => M.Val σ → Option Int) v.1
    (fun _ => none) some (fun _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none) v.2

abbrev asReal? {sig : Sig} {M : Model sig} (v : Σ σ : SmtSort, M.Val σ) : Option M.R :=
  SmtSort.casesOn (motive := fun σ => M.Val σ → Option M.R) v.1
    (fun _ => none) (fun _ => none) some (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none) v.2

abbrev asBv? {sig : Sig} {M : Model sig} (v : Σ σ : SmtSort, M.Val σ) :
    Option (Σ w : Nat, BitVec w) :=
  SmtSort.casesOn (motive := fun σ => M.Val σ → Option (Σ w : Nat, BitVec w)) v.1
    (fun _ => none) (fun _ => none) (fun _ => none) (fun w x => some ⟨w, x⟩) (fun _ _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none) v.2

abbrev asArray? {sig : Sig} {M : Model sig} (v : Σ σ : SmtSort, M.Val σ) :
    Option (Σ i : SmtSort, Σ e : SmtSort, M.Val i → M.Val e) :=
  SmtSort.casesOn (motive := fun σ => M.Val σ → Option (Σ i e : SmtSort, M.Val i → M.Val e)) v.1
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun i e a => some ⟨i, e, a⟩) (fun _ _ => none) (fun _ _ => none) (fun _ => none)
    (fun _ => none) (fun _ _ => none) v.2

abbrev asDt? {sig : Sig} {M : Model sig} (v : Σ σ : SmtSort, M.Val σ) :
    Option (Σ d : Nat, M.D d) :=
  SmtSort.casesOn (motive := fun σ => M.Val σ → Option (Σ d : Nat, M.D d)) v.1
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none)
    (fun d x => some ⟨d, x⟩) v.2

/-- Evaluate a unary DAG operator on evaluated child value `v0` (target sort `resSort`). -/
noncomputable def evalUnaryOp {sig : Sig} (M : Model sig) (op : NodeOp)
    (resSort : SmtSort) (a1 : UInt32) (v0 : Σ σ : SmtSort, M.Val σ) :
    Option (Σ σ : SmtSort, M.Val σ) :=
  letI : RealField M.R := M.realField
  let n : Option (Σ σ : SmtSort, M.Val σ) := none
  let uBool (f : Prop → Prop) := Option.casesOn (asBool? v0) n fun p => some ⟨.bool, f p⟩
  let uInt (τ : SmtSort) (f : Int → M.Val τ) := Option.casesOn (asInt? v0) n fun a => some ⟨τ, f a⟩
  let uReal (τ : SmtSort) (f : M.R → M.Val τ) :=
    Option.casesOn (asReal? v0) n fun x => some ⟨τ, f x⟩
  let uBvSame (f : ∀ {w : Nat}, BitVec w → BitVec w) :=
    Option.casesOn (asBv? v0) n fun b => some ⟨.bv b.1, f b.2⟩
  let uBv (τ : SmtSort) (f : ∀ {w : Nat}, BitVec w → M.Val τ) :=
    Option.casesOn (asBv? v0) n fun b => some ⟨τ, f b.2⟩
  let uArrConst : Option (Σ σ : SmtSort, M.Val σ) :=
    SmtSort.casesOn resSort n n n (fun _ => n)
      (fun i e' => if h : v0.1 = e' then some ⟨.array i e', Arrays.constArray (h ▸ v0.2)⟩ else n)
      (fun _ => n) (fun _ => n) n n (fun _ => n)
  let uDtTester :=
    Option.casesOn (asDt? v0) n fun d => some ⟨.bool, isCtorVal M d.1 a1.toNat d.2⟩
  NodeOp.casesOn op
    n n n n n n n n (uBool Core.smtNot) n n n n n n n (uInt .int Ints.intNeg)
    (uInt .int Ints.intAbs) n n n n n n n n n n n (uInt .int Ints.intPow2)
    (uInt .int Ints.intLog2) (uInt .bool Ints.intIsPow2) (uInt .real Reals.toReal)
    (uReal .int Reals.toInt) (uReal .bool Reals.isInt) (uReal .real Reals.realNeg)
    (uReal .real Reals.realAbs) n n n n n n n n n n (uBvSame Bv.bvnot) (uBvSame Bv.bvneg)
    (uBv .bool Bv.bvnego) n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n
    n n n n n (uBv .int Bv.ubvToInt) (uBv .int Bv.sbvToInt) (uBv .int Bv.bvsize) n n uArrConst
    (some ⟨v0.1, Core.smtPurify v0.2⟩) (uInt .int M.divZ) (uInt .int M.modZ)
    (uReal .real M.divR) n n n n n uDtTester n n n n n n n n n n n n n n n n n n n n n n n n n n n
    n n n n n n n n n n n n

/-- True iff `op` is a canonical `CPC1` `ArityCode.inline2` indexed operator whose first child
`c0` is a static `NodeOp.intPos` numeral parameter (`dagNatLitAt?`). -/
def isIndexedInline2Op (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f true true true true true f f f f f f f f f
    f f f f f f true f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f

/-- Evaluate a canonical `CPC1` `ArityCode.inline2` indexed operator (`[k_tid, x_tid]`). -/
noncomputable def evalIndexedInline2Op {sig : Sig} (dag : DagTable) (M : Model sig)
    (op : NodeOp) (resSort : SmtSort) (c0 : Nat) (v1 : Σ σ : SmtSort, M.Val σ) :
    Option (Σ σ : SmtSort, M.Val σ) := do
  let k ← dagNatLitAt? dag c0
  let n : Option (Σ σ : SmtSort, M.Val σ) := none
  let iBvExt (f : ∀ {w : Nat}, BitVec w → BitVec (w + k)) :=
    Option.casesOn (asBv? v1) n fun b =>
      if resSort == .bv (b.1 + k) then some ⟨.bv (b.1 + k), f b.2⟩ else n
  let iBvRot (f : ∀ {w : Nat}, BitVec w → BitVec w) :=
    Option.casesOn (asBv? v1) n fun b =>
      if resSort == .bv b.1 then some ⟨.bv b.1, f b.2⟩ else n
  let iBvRep :=
    Option.casesOn (asBv? v1) n fun b =>
      if 0 < k && resSort == .bv (b.1 * k) then some ⟨.bv (b.1 * k), Bv.bvrepeat k b.2⟩ else n
  let iIntToBv :=
    Option.casesOn (asInt? v1) n fun m =>
      if 0 < k && resSort == .bv k then some ⟨.bv k, Bv.intToBv k m⟩ else n
  NodeOp.casesOn op
    n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n
    n n n n n n n n n n n n n n n n n n n n n n n n (iBvExt (Bv.bvzeroExtend k))
    (iBvExt (Bv.bvsignExtend k)) iBvRep (iBvRot (Bv.bvrotateLeft k))
    (iBvRot (Bv.bvrotateRight k)) n n n n n n n n n n n n n n n iIntToBv n n n n n n n n n n n n
    n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n

/-- Evaluate a binary DAG operator on evaluated children `(v0, v1)`. -/
noncomputable def evalBinaryOp {sig : Sig} (M : Model sig) (op : NodeOp)
    (v0 v1 : Σ σ : SmtSort, M.Val σ) : Option (Σ σ : SmtSort, M.Val σ) :=
  letI : RealField M.R := M.realField
  let n : Option (Σ σ : SmtSort, M.Val σ) := none
  let bBool (f : Prop → Prop → Prop) :=
    Option.casesOn (asBool? v0) n fun p =>
      Option.casesOn (asBool? v1) n fun q => some ⟨.bool, f p q⟩
  let bInt (τ : SmtSort) (f : Int → Int → M.Val τ) :=
    Option.casesOn (asInt? v0) n fun a => Option.casesOn (asInt? v1) n fun b => some ⟨τ, f a b⟩
  let bReal (τ : SmtSort) (f : M.R → M.R → M.Val τ) :=
    Option.casesOn (asReal? v0) n fun x => Option.casesOn (asReal? v1) n fun y => some ⟨τ, f x y⟩
  let bBvSame (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :=
    Option.casesOn (asBv? v0) n fun a =>
      Option.casesOn (asBv? v1) n fun b =>
        if h : a.1 = b.1 then some ⟨.bv b.1, f (h ▸ a.2) b.2⟩ else n
  let bBv (τ : SmtSort) (f : ∀ {w : Nat}, BitVec w → BitVec w → M.Val τ) :=
    Option.casesOn (asBv? v0) n fun a =>
      Option.casesOn (asBv? v1) n fun b =>
        if h : a.1 = b.1 then some ⟨τ, f (h ▸ a.2) b.2⟩ else n
  let bEq := if h : v0.1 = v1.1 then some ⟨.bool, Core.smtEq (h ▸ v0.2) v1.2⟩ else n
  let bDistinct := if h : v0.1 = v1.1 then some ⟨.bool, (h ▸ v0.2) ≠ v1.2⟩ else n
  let bBvConcat :=
    Option.casesOn (asBv? v0) n fun a =>
      Option.casesOn (asBv? v1) n fun b => some ⟨.bv (a.1 + b.1), Bv.bvconcat a.2 b.2⟩
  let bArrSelect :=
    Option.casesOn (asArray? v0) n fun arr =>
      if h : v1.1 = arr.1 then some ⟨arr.2.1, Arrays.select arr.2.2 (h ▸ v1.2)⟩ else n
  let bArrDeqDiff :=
    Option.casesOn (asArray? v0) n fun a =>
      Option.casesOn (asArray? v1) n fun b =>
        if h : b.1 = a.1 ∧ b.2.1 = a.2.1 then
          let b' : M.Val a.1 → M.Val a.2.1 := fun k => h.2 ▸ b.2.2 (h.1.symm ▸ k)
          some ⟨a.1, Arrays.deqDiff (M.valNonempty a.1) a.2.2 b'⟩
        else n
  NodeOp.casesOn op
    n n n n n n n n n (bBool Core.smtAnd) (bBool Core.smtOr) (bBool Core.smtXor)
    (bBool Core.smtImp) bEq bDistinct n n n (bInt .int Ints.intAdd) (bInt .int Ints.intSub)
    (bInt .int Ints.intMul) (bInt .int (Ints.intDiv M)) (bInt .int (Ints.intMod M))
    (bInt .int Ints.intDivTotal) (bInt .int Ints.intModTotal) (bInt .bool Ints.intLe)
    (bInt .bool Ints.intLt) (bInt .bool Ints.intGe) (bInt .bool Ints.intGt) n n n n n n n n
    (bReal .real Reals.realAdd) (bReal .real Reals.realSub) (bReal .real Reals.realMul)
    (bReal .real (Reals.realDiv M)) (bReal .real Reals.realDivTotal) (bReal .bool Reals.realLe)
    (bReal .bool Reals.realLt) (bReal .bool Reals.realGe) (bReal .bool Reals.realGt) n n n n
    (bBvSame Bv.bvand) (bBvSame Bv.bvor) (bBvSame Bv.bvxor) (bBvSame Bv.bvnand)
    (bBvSame Bv.bvnor) (bBvSame Bv.bvxnor) (bBvSame Bv.bvadd) (bBvSame Bv.bvsub)
    (bBvSame Bv.bvmul) (bBvSame Bv.bvudiv) (bBvSame Bv.bvurem) (bBvSame Bv.bvsdiv)
    (bBvSame Bv.bvsrem) (bBvSame Bv.bvsmod) (bBvSame Bv.bvshl) (bBvSame Bv.bvlshr)
    (bBvSame Bv.bvashr) (bBv (.bv 1) Bv.bvcomp) bBvConcat n n n n n n (bBv .bool Bv.bvult)
    (bBv .bool Bv.bvule) (bBv .bool Bv.bvugt) (bBv .bool Bv.bvuge) (bBv .bool Bv.bvslt)
    (bBv .bool Bv.bvsle) (bBv .bool Bv.bvsgt) (bBv .bool Bv.bvsge) (bBv .bool Bv.bvuaddo)
    (bBv .bool Bv.bvsaddo) (bBv .bool Bv.bvumulo) (bBv .bool Bv.bvsmulo) (bBv .bool Bv.bvusubo)
    (bBv .bool Bv.bvssubo) (bBv .bool Bv.bvsdivo) n n n n bArrSelect n n n n n n bArrDeqDiff
    n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n

/-- Evaluate variadic/pooled operators on evaluated child values. -/
noncomputable def evalPooledOp {sig : Sig} (dag : DagTable) (M : Model sig) (op : NodeOp)
    (resSort : SmtSort) (rawIds : List Nat)
    (vals : List (Option (Σ σ : SmtSort, M.Val σ))) : Option (Σ σ : SmtSort, M.Val σ) :=
  letI : RealField M.R := M.realField
  let n : Option (Σ σ : SmtSort, M.Val σ) := none
  let pList (sA sR : SmtSort) (f : List (M.Val sA) → M.Val sR) :=
    (vals.mapM (castVal? sA)).map fun xs => ⟨sR, f xs⟩
  let pChain (f : ∀ {α : Type}, List α → Prop) :=
    List.casesOn vals n fun v0 rest =>
      Option.casesOn v0 n fun d0 =>
        if 1 ≤ rest.length then (rest.mapM (castVal? d0.1)).map fun xs => ⟨.bool, f (d0.2 :: xs)⟩
        else n
  let pBvFold (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :=
    List.casesOn vals n fun v0 rest =>
      Option.casesOn v0 n fun d0 =>
        Option.casesOn (asBv? d0) n fun b =>
          (rest.mapM (castVal? (.bv b.1))).map fun xs => ⟨.bv b.1, xs.foldl f b.2⟩
  let pIte :=
    List.casesOn vals n fun v0 t1 => Option.casesOn v0 n fun d0 =>
      Option.casesOn (asBool? d0) n fun c =>
        List.casesOn t1 n fun v1 t2 => Option.casesOn v1 n fun d1 =>
          List.casesOn t2 n fun v2 t3 => List.casesOn t3
            (Option.casesOn v2 n fun d2 =>
              if h : d1.1 = d2.1 then some ⟨d2.1, Core.smtIte c (h ▸ d1.2) d2.2⟩ else n)
            fun _ _ => n
  let pArrStore :=
    List.casesOn vals n fun v0 t1 => Option.casesOn v0 n fun d0 =>
      Option.casesOn (asArray? d0) n fun arr =>
        List.casesOn t1 n fun v1 t2 => Option.casesOn v1 n fun d1 =>
          List.casesOn t2 n fun v2 t3 => List.casesOn t3
            (Option.casesOn v2 n fun d2 =>
              if h : d1.1 = arr.1 ∧ d2.1 = arr.2.1 then
                some ⟨.array arr.1 arr.2.1, Arrays.store arr.2.2 (h.1 ▸ d1.2) (h.2 ▸ d2.2)⟩
              else n)
            fun _ _ => n
  let pBvConcat :=
    if 2 ≤ vals.length then (evalBvConcatList? vals).map fun b => ⟨.bv b.1, b.2⟩ else n
  let pBvExtract :=
    List.casesOn vals n fun v0 t1 => Option.casesOn v0 n fun _ =>
      List.casesOn t1 n fun v1 t2 => Option.casesOn v1 n fun _ =>
        List.casesOn t2 n fun v2 t3 => List.casesOn t3
          (Option.casesOn v2 n fun d2 => Option.casesOn (asBv? d2) n fun b =>
            List.casesOn rawIds n fun cHi r1 =>
              List.casesOn r1 n fun cLo r2 =>
                List.casesOn r2 n fun _ r3 => List.casesOn r3
                  (do
                    let hi ← dagNatLitAt? dag cHi
                    let lo ← dagNatLitAt? dag cLo
                    if lo ≤ hi && hi < b.1 && resSort == .bv (hi - lo + 1) then
                      some ⟨.bv (hi - lo + 1), Bv.bvextract hi lo b.2⟩
                    else none)
                  fun _ _ => n)
          fun _ _ => n
  NodeOp.casesOn op
    n n n n n n n n n (pList .bool .bool Core.smtAndN) (pList .bool .bool Core.smtOrN)
    (pList .bool .bool Core.smtXorN)
    (if 2 ≤ vals.length then pList .bool .bool Core.smtImpN else n) (pChain Core.smtEqChain)
    (pChain Core.smtDistinct) pIte n n (pList .int .int Ints.intAddN) n
    (pList .int .int Ints.intMulN) n n n n n n n n n n n n n n n n
    (pList .real .real Reals.realAddN) n (pList .real .real Reals.realMulN) n n n n n n n n n n
    (pBvFold Bv.bvand) (pBvFold Bv.bvor) (pBvFold Bv.bvxor) n n n (pBvFold Bv.bvadd) n
    (pBvFold Bv.bvmul) n n n n n n n n n pBvConcat pBvExtract n n n n n n n n n n n n n n n n n
    n n n n n n n n pArrStore n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n
    n n n n n n n n n n n n n n n n n

/-- Decode bound `(varSymId, sort)` pairs for `forallOp`/`existsOp` from
`dag.pool[off .. off + cnt)`. -/
def decodeBinderVars (dag : DagTable) (off : Nat) (k : Nat) : Option (List (Nat × SmtSort)) :=
  match k with
  | 0 => some []
  | k + 1 => do
    let vTid ← dag.pool[off]?
    let vn ← dag.nodes[vTid.toNat]?
    if vn.ar != .symRef || NodeOp.ofUInt16? vn.op != some .symRef || vn.a1 != 0 then none
    else do
      let sr ← dag.syms[vn.a0.toNat]?
      if sr.kind != .varSym || sr.arity != 0 || sr.retSort != vn.sortId then none
      else do
        let σ ← resolveSort dag.sorts sr.retSort.toNat
        let rest ← decodeBinderVars dag (off + 1) k
        some ((vn.a0.toNat, σ) :: rest)
termination_by structural k

set_option backward.match.sparseCases true in
/-- Sparse-cases-compatible boolean result extractor (def-eq to `Extends.binderArm`). -/
abbrev evalBoolOpt {sig : Sig} {M : Model sig} (x : Option (Σ σ : SmtSort, M.Val σ)) : Prop :=
  match x with | some ⟨.bool, p⟩ => p | _ => False

/-- Helper for `evalDagNode`'s `.inline0` arm without a 146-arm `_sparseCasesOn`. -/
abbrev evalInline0Arm {sig : Sig} {M : Model sig} (op : NodeOp) (resSort : SmtSort)
    (a0 a1 : UInt32) : Option (Σ σ : SmtSort, M.Val σ) :=
  let n : Option (Σ σ : SmtSort, M.Val σ) := none
  let mkB (p : Prop) : Option (Σ σ : SmtSort, M.Val σ) :=
    SmtSort.casesOn resSort (if a0 == 0 && a1 == 0 then some ⟨.bool, p⟩ else n)
      n n (fun _ => n) (fun _ _ => n) (fun _ => n) (fun _ => n) n n (fun _ => n)
  NodeOp.casesOn op
    n n (mkB Core.smtTrue) (mkB Core.smtFalse) n n n n n n n n n n n n n n n n n n n n n n n n n n
    n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n
    n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n n
    n n n n n n n n n n n n n n n n n n n n n n

/-- Non-recursive fuel-free topological DAG evaluator (`termination_by i`).
Every child lookup is guarded by `c < i`, which succeeds automatically under `DagWf dag`. -/
noncomputable def evalDagNode {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (i : Nat) : Option (Σ σ : SmtSort, M.Val σ) :=
  letI : RealField M.R := M.realField
  Option.casesOn dag.nodes[i]? none fun n =>
    Option.casesOn (NodeOp.ofUInt16? n.op) none fun op =>
      Option.casesOn (resolveSort dag.sorts n.sortId.toNat) none fun resSort =>
        ArityCode.casesOn n.ar
          (evalInline0Arm (M := M) op resSort n.a0 n.a1)
          (if _ : n.a0.toNat < i then
            Option.casesOn (evalDagNode dag M ρ n.a0.toNat) none fun v0 =>
              evalUnaryOp M op resSort n.a1 v0
           else none)
          (if _ : n.a0.toNat < i then
            if _ : n.a1.toNat < i then
              if isIndexedInline2Op op then
                Option.casesOn (evalDagNode dag M ρ n.a1.toNat) none fun v1 =>
                  evalIndexedInline2Op dag M op resSort n.a0.toNat v1
              else
                match evalDagNode dag M ρ n.a0.toNat, evalDagNode dag M ρ n.a1.toNat with
                | some v0, some v1 => evalBinaryOp M op v0 v1
                | _, _ => none
            else none
           else none)
          (if n.a0.toNat + n.a1.toNat ≤ dag.pool.size then
            match op with
            | .forallOp =>
              if 2 ≤ n.a1.toNat then
                let nVars := n.a1.toNat - 1
                let bodyId := (dag.pool[n.a0.toNat + nVars]?.getD 0).toNat
                if _ : bodyId < i then
                  match decodeBinderVars dag n.a0.toNat nVars with
                  | some vs =>
                    if resSort == .bool then
                      some ⟨.bool, evalForall M vs
                        (fun ρ' => evalBoolOpt (evalDagNode dag M ρ' bodyId)) ρ⟩
                    else none
                  | none => none
                else none
              else none
            | .existsOp =>
              if 2 ≤ n.a1.toNat then
                let nVars := n.a1.toNat - 1
                let bodyId := (dag.pool[n.a0.toNat + nVars]?.getD 0).toNat
                if _ : bodyId < i then
                  match decodeBinderVars dag n.a0.toNat nVars with
                  | some vs =>
                    if resSort == .bool then
                      some ⟨.bool, evalExists M vs
                        (fun ρ' => evalBoolOpt (evalDagNode dag M ρ' bodyId)) ρ⟩
                    else none
                  | none => none
                else none
              else none
            | _ =>
              let ids := (dag.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList
              let rawIds := ids.map UInt32.toNat
              let vals := ids.map fun cid =>
                if _ : cid.toNat < i then evalDagNode dag M ρ cid.toNat else none
              evalPooledOp dag M op resSort rawIds vals
           else none)
          (if n.a0.toNat + n.a1.toNat ≤ dag.lits.size then
            let mag := decodeLimbsNat dag.lits n.a0.toNat n.a1.toNat
            let nl : Option (Σ σ : SmtSort, M.Val σ) := none
            let aIntPos : Option (Σ σ : SmtSort, M.Val σ) :=
              SmtSort.casesOn resSort nl (some ⟨.int, (mag : Int)⟩) nl (fun _ => nl)
                (fun _ _ => nl) (fun _ => nl) (fun _ => nl) nl nl (fun _ => nl)
            let aIntNeg : Option (Σ σ : SmtSort, M.Val σ) :=
              SmtSort.casesOn resSort nl (if 0 < mag then some ⟨.int, -(mag : Int)⟩ else nl) nl
                (fun _ => nl) (fun _ _ => nl) (fun _ => nl) (fun _ => nl) nl nl (fun _ => nl)
            let aBvLit : Option (Σ σ : SmtSort, M.Val σ) :=
              SmtSort.casesOn resSort nl nl nl (fun w => some ⟨.bv w, BitVec.ofNat w mag⟩)
                (fun _ _ => nl) (fun _ => nl) (fun _ => nl) nl nl (fun _ => nl)
            let aRealLit : Option (Σ σ : SmtSort, M.Val σ) :=
              SmtSort.casesOn resSort nl nl
                ((decodeRealLit? dag.lits n.a0.toNat n.a1.toNat).map fun r => ⟨.real, r⟩)
                (fun _ => nl) (fun _ _ => nl) (fun _ => nl) (fun _ => nl) nl nl (fun _ => nl)
            NodeOp.casesOn op
              nl nl nl nl aIntPos aIntNeg aBvLit nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl
              nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl aRealLit nl nl nl nl
              nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl
              nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl
              nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl nl
              nl nl nl nl nl nl nl nl
           else none)
          (if op != .symRef || n.a1 != 0 then none
           else
             Option.casesOn dag.syms[n.a0.toNat]? none fun sr =>
               if sr.arity != 0 || sr.retSort != n.sortId then none
               else if sr.kind == .varSym then some ⟨resSort, ρ n.a0.toNat resSort⟩
               else evalSymApply M n.a0.toNat [])
          (if 1 ≤ n.a1.toNat && n.a0.toNat + n.a1.toNat ≤ dag.pool.size then
            let symId := (dag.pool.getD n.a0.toNat 0).toNat
            let argIds := (dag.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList
            let argVals := argIds.map fun cid =>
              if _ : cid.toNat < i then evalDagNode dag M ρ cid.toNat else none
            evalSymApply M symId argVals
           else none)
termination_by i

/-- Evaluate a `SmtSort.bool` DAG node `tid` as a Lean `Prop` (`False` if ill-typed/OOB). -/
noncomputable def evalBoolNode {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (tid : TermId) : Prop :=
  Option.casesOn (evalDagNode dag M ρ tid.toNat) False fun d =>
    Option.casesOn (asBool? d) False id

/-- Semantic denotation of a `SundanceProb`: model `M` satisfies all declared `PROB.DT`
datatype axioms and every top-level assertion in `p.asserts`. -/
noncomputable def evalProb (p : SundanceProb) (M : Model (probToSig p)) : Prop :=
  DtModelAxioms (probToSig p) (probToDtDecls p) M ∧
  ∀ tid ∈ p.asserts.toList, evalBoolNode (probToDag p) M (defaultVarEnv M) tid

/-- Top-level L0 unsatisfiability predicate for Sundance (`Cpc.SmtLib2.Unsat`). -/
def SundanceUnsat (p : SundanceProb) : Prop :=
  Cpc.SmtLib2.Unsat (probToSig p) (evalProb p)

end -- @[expose] public section

/-! ## 6. L0 Semantic Theorems (`<= std3`, plain `public section`) -/

public section

theorem varEnv_update_same {sig : Sig} {M : Model sig} (ρ : VarEnv M)
    (v : Nat) (σ : SmtSort) (x : M.Val σ) :
    (ρ.update v σ x) v σ = x := by
  dsimp only [VarEnv.update]; rw [dite_eq_left ⟨rfl, rfl⟩]

theorem varEnv_update_ne {sig : Sig} {M : Model sig} (ρ : VarEnv M)
    {v v' : Nat} {σ σ' : SmtSort} (x : M.Val σ) (h : v' ≠ v ∨ σ' ≠ σ) :
    (ρ.update v σ x) v' σ' = ρ v' σ' := by
  dsimp only [VarEnv.update]
  exact dite_eq_right fun ⟨hv, hs⟩ => h.elim (· hv) (· hs)

/-- Quantifier instantiation (`∀`-elimination) at any witness argument tuple `args`. -/
theorem evalForall_inst {sig : Sig} (M : Model sig) (vs : List (Nat × SmtSort))
    (body : VarEnv M → Prop) (ρ : VarEnv M) (h : evalForall M vs body ρ)
    (args : M.Args (vs.map Prod.snd)) :
    body (ρ.updateList vs args) :=
  h args

/-- Existential introduction from a concrete witness tuple `args`. -/
theorem evalExists_intro {sig : Sig} (M : Model sig) (vs : List (Nat × SmtSort))
    (body : VarEnv M → Prop) (ρ : VarEnv M) (args : M.Args (vs.map Prod.snd))
    (h : body (ρ.updateList vs args)) :
    evalExists M vs body ρ :=
  ⟨args, h⟩

/-- Classical quantifier duality: `¬ (∀ args, P args) ↔ ∃ args, ¬ P args`. -/
theorem not_evalForall_iff_evalExists_not {sig : Sig} (M : Model sig)
    (vs : List (Nat × SmtSort)) (body : VarEnv M → Prop) (ρ : VarEnv M) :
    (¬ evalForall M vs body ρ) ↔ evalExists M vs (fun ρ' => ¬ body ρ') ρ :=
  ⟨fun h => Classical.byContradiction fun hne => h fun args =>
     Classical.byContradiction fun hnb => hne ⟨args, hnb⟩,
   fun ⟨args, hnb⟩ hall => hnb (hall args)⟩

/-- Along any nonempty DT subterm chain `x ≺⁺ y`, the rank strictly decreases. -/
theorem dtSubtermChain_rank_lt {sig : Sig} {dts : List DtDecl} {M : Model sig}
    {rank : (id : Nat) → M.D id → Nat}
    (hrank : ∀ a b, DtDirectSubterm M dts a b → rank a.1 a.2 < rank b.1 b.2)
    {x y : Σ id : Nat, M.D id} (hc : DtSubtermChain M dts x y) :
    rank x.1 x.2 < rank y.1 y.2 :=
  Cpc.SmtLib2.dtSubtermChain_rank_lt hrank hc

/-- **Algebraic Datatype Acyclicity (`StepOp.dtCycle`):**
No datatype value can be a proper constructor subterm of itself under `DtModelAxioms`. -/
theorem dtSubtermChain_irrefl {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) (x : Σ id : Nat, M.D id) :
    ¬ DtSubtermChain M dts x x :=
  Cpc.SmtLib2.dtSubtermChain_irrefl hdt x

/-- Extending `M : Model sig` with extra symbols leaves every original `sig` symbol unchanged. -/
theorem extendModel_symApply_orig {sig : Sig} (M : Model sig) (extraFuns : List FunSig)
    (extraSyms : (j : Fin extraFuns.length) →
      FunVal M.R M.U M.D (extraFuns.get j).args (extraFuns.get j).ret)
    (i : Fin sig.funs.length)
    (args : M.Args (sig.funs.get i).args) :
    have hi : i.val < (extendSig sig extraFuns).funs.length := by
      dsimp only [extendSig]; rw [List.length_append]
      exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
    have hget : sig.funs.get i = (extendSig sig extraFuns).funs.get ⟨i.val, hi⟩ := by
      simp only [extendSig, List.get_eq_getElem]
      exact (List.getElem_append_left i.isLt).symm
    (extendModel M extraFuns extraSyms).symApply ⟨i.val, hi⟩ (hget ▸ args) =
      castSortVal (congrArg FunSig.ret hget) (M.symApply i args) :=
  Cpc.SmtLib2.extendModel_symApply_orig M extraFuns extraSyms i args

/-- `DtModelAxioms` is trivially satisfied when no datatypes are declared (`dts = []`). -/
theorem dtModelAxioms_nil (sig : Sig) (M : Model sig) :
    DtModelAxioms sig [] M :=
  Cpc.SmtLib2.dtModelAxioms_nil sig M

/-- Classical Skolem choice witness (`<= std3`). -/
theorem skolem_choice_exists {A B : Type} (hB : Nonempty B) (P : A → B → Prop) :
    ∃ sk : A → B, ∀ x : A, (∃ y : B, P x y) → P x (sk x) :=
  Cpc.SmtLib2.skolem_choice_exists hB P

private theorem nat_fix_eq_of_eq {α : Type} {β : α → Sort _} {f : α → Nat}
    {F : (x : α) → ((y : α) → InvImage (· < ·) f y x → β y) → β x}
    {g : (x : α) → β x} (hg : g = WellFounded.Nat.fix f F) (x : α) :
    g x = F x (fun y _ => g y) := by
  subst hg; exact WellFounded.Nat.fix_eq f F x

private theorem resolveSortStep_congr {f g : Nat → Option SmtSort} {r : SortRec} {id : Nat}
    (h : ∀ k < id, f k = g k) :
    (SortKind.casesOn r.kind
      (some .bool) (some .int) (some .real)
      (if _ : 0 < r.a.toNat then some (.bv r.a.toNat) else none)
      (if _ : r.a.toNat < id then
        if _ : r.b.toNat < id then do
          let si ← f r.a.toNat; let se ← f r.b.toNat; some (.array si se)
        else none
       else none)
      (some (.usort r.a.toNat))
      (if _ : r.a.toNat < id then (f r.a.toNat).map .seq else none)
      (some .char) (some .regLan) (some (.dt r.a.toNat)) : Option SmtSort) =
    (SortKind.casesOn r.kind
      (some .bool) (some .int) (some .real)
      (if _ : 0 < r.a.toNat then some (.bv r.a.toNat) else none)
      (if _ : r.a.toNat < id then
        if _ : r.b.toNat < id then do
          let si ← g r.a.toNat; let se ← g r.b.toNat; some (.array si se)
        else none
       else none)
      (some (.usort r.a.toNat))
      (if _ : r.a.toNat < id then (g r.a.toNat).map .seq else none)
      (some .char) (some .regLan) (some (.dt r.a.toNat)) : Option SmtSort) := by
  rcases r with ⟨_, k, a, b⟩
  cases k <;> try rfl
  · exact dite_congr rfl (fun ha =>
      dite_congr rfl (fun hb => by dsimp only; rw [h _ ha, h _ hb]) (fun _ => rfl)) (fun _ => rfl)
  · exact dite_congr rfl (fun ha => by dsimp only; rw [h _ ha]) (fun _ => rfl)

private theorem resolveSortAux_eq_of_lt (sorts : Array SortRec)
    (fuel₁ fuel₂ id : Nat) (h1 : id < fuel₁) (h2 : id < fuel₂) :
    resolveSortAux sorts fuel₁ id = resolveSortAux sorts fuel₂ id := by
  induction fuel₁ generalizing fuel₂ id with
  | zero => exact absurd h1 (Nat.not_lt_zero _)
  | succ f1 ih =>
    cases fuel₂ with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ f2 =>
      delta resolveSortAux; dsimp only
      cases sorts[id]? with
      | none => rfl
      | some r =>
        exact resolveSortStep_congr fun k hk =>
          ih f2 k (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ h1))
            (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ h2))

private theorem resolveSortAux_eq_resolveSort (sorts : Array SortRec) {fuel id : Nat}
    (h : id < fuel) : resolveSortAux sorts fuel id = resolveSort sorts id :=
  resolveSortAux_eq_of_lt sorts fuel (id + 1) id h (Nat.lt_succ_self id)

private theorem resolveSort_some {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) :
    resolveSort sorts id =
      SortKind.casesOn r.kind
        (some .bool) (some .int) (some .real)
        (if _ : 0 < r.a.toNat then some (.bv r.a.toNat) else none)
        (if _ : r.a.toNat < id then
          if _ : r.b.toNat < id then
            do let si ← resolveSort sorts r.a.toNat; let se ← resolveSort sorts r.b.toNat
               some (.array si se)
          else none
         else none)
        (some (.usort r.a.toNat))
        (if _ : r.a.toNat < id then (resolveSort sorts r.a.toNat).map .seq else none)
        (some .char) (some .regLan) (some (.dt r.a.toNat)) := by
  have h0 : resolveSort sorts id = resolveSortAux sorts (id + 1) id := rfl
  rw [h0]; delta resolveSortAux; dsimp only; rw [hr]
  exact resolveSortStep_congr fun _ hk => resolveSortAux_eq_resolveSort sorts hk

/-- **Sort-table extension invariance:** appending `CERT.SORTX` preserves `resolveSort` on
all existing `PROB` sort indices `id < sorts.size`. -/
theorem resolveSort_append {sorts extra : Array SortRec} (id : Nat) (hid : id < sorts.size) :
    resolveSort (sorts ++ extra) id = resolveSort sorts id := by
  induction id using Nat.strongRecOn with
  | ind id ih =>
    have hget : (sorts ++ extra)[id]? = sorts[id]? := Array.getElem?_append_left hid
    cases hs : sorts[id]? with
    | none =>
      dsimp only [resolveSort]; rw [hget, hs]
    | some r =>
      rw [resolveSort_some (hget.trans hs), resolveSort_some hs]
      exact resolveSortStep_congr fun k hk => ih k hk (Nat.lt_trans hk hid)

/-- Unfolding lemma for `resolveSort` on a `SortKind.bool` record. -/
theorem resolveSort_bool {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .bool) :
    resolveSort sorts id = some .bool := by
  rw [resolveSort_some hr, hk]

/-- Unfolding lemma for `resolveSort` on a `SortKind.dt` record. -/
theorem resolveSort_dt {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .dt) :
    resolveSort sorts id = some (.dt r.a.toNat) := by
  rw [resolveSort_some hr, hk]

/-- Unfolding lemma for `resolveSort` on a `SortKind.bv` record with nonzero width. -/
theorem resolveSort_bv {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .bv) (hw : 0 < r.a.toNat) :
    resolveSort sorts id = some (.bv r.a.toNat) := by
  rw [resolveSort_some hr, hk]; dsimp only; exact dite_eq_left hw

private theorem opt_cases_some {α β : Type _} {o : Option α} {a : α} {d : β} {f : α → β}
    (h : o = some a) : Option.casesOn o d f = f a := by
  rw [h]

private theorem evalDagNode_step {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort) :
    letI : RealField M.R := M.realField
    ∃ aPooled aLit aSymApp,
      evalDagNode dag M ρ i =
        ArityCode.casesOn n.ar
          (evalInline0Arm (M := M) op resSort n.a0 n.a1)
          (if _ : n.a0.toNat < i then
            Option.casesOn (evalDagNode dag M ρ n.a0.toNat) none fun v0 =>
              evalUnaryOp M op resSort n.a1 v0
           else none)
          (if _ : n.a0.toNat < i then
            if _ : n.a1.toNat < i then
              if _ : isIndexedInline2Op op = true then
                Option.casesOn (evalDagNode dag M ρ n.a1.toNat) none fun v1 =>
                  evalIndexedInline2Op dag M op resSort n.a0.toNat v1
              else
                match evalDagNode dag M ρ n.a0.toNat, evalDagNode dag M ρ n.a1.toNat with
                | some v0, some v1 => evalBinaryOp M op v0 v1
                | _, _ => none
            else none
           else none)
          aPooled aLit
          (if _ : (op != .symRef || n.a1 != 0) = true then none
           else
             Option.casesOn dag.syms[n.a0.toNat]? none fun sr =>
               if _ : (sr.arity != 0 || sr.retSort != n.sortId) = true then none
               else if _ : (sr.kind == .varSym) = true then some ⟨resSort, ρ n.a0.toNat resSort⟩
               else evalSymApply M n.a0.toNat [])
          aSymApp := by
  delta evalDagNode
  have hf := nat_fix_eq_of_eq (g := evalDagNode._unary dag M)
    (by delta evalDagNode._unary; rfl) ⟨ρ, i⟩
  exact ⟨_, _, _,
    hf.trans ((opt_cases_some hn).trans ((opt_cases_some hop).trans (opt_cases_some hs)))⟩

/-- Unfolding lemma for `evalDagNode` on a canonical `NodeOp.boolTrue` node. -/
theorem evalDagNode_boolTrue {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} (hn : dag.nodes[i]? = some n)
    (hop : NodeOp.ofUInt16? n.op = some .boolTrue) (har : n.ar = .inline0)
    (hs : resolveSort dag.sorts n.sortId.toNat = some .bool)
    (ha0 : n.a0 = 0 := by decide) (ha1 : n.a1 = 0 := by decide) :
    evalDagNode dag M ρ i = some ⟨.bool, Core.smtTrue⟩ := by
  obtain ⟨_, _, _, h⟩ := evalDagNode_step dag M ρ hn hop hs
  rw [h, har]; dsimp only [evalInline0Arm]; rw [ha0, ha1]; rfl

/-- Unfolding lemma for `evalDagNode` on a canonical `NodeOp.boolFalse` node. -/
theorem evalDagNode_boolFalse {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} (hn : dag.nodes[i]? = some n)
    (hop : NodeOp.ofUInt16? n.op = some .boolFalse) (har : n.ar = .inline0)
    (hs : resolveSort dag.sorts n.sortId.toNat = some .bool)
    (ha0 : n.a0 = 0 := by decide) (ha1 : n.a1 = 0 := by decide) :
    evalDagNode dag M ρ i = some ⟨.bool, Core.smtFalse⟩ := by
  obtain ⟨_, _, _, h⟩ := evalDagNode_step dag M ρ hn hop hs
  rw [h, har]; dsimp only [evalInline0Arm]; rw [ha0, ha1]; rfl

/-- Unfolding lemma for `evalDagNode` on an `ArityCode.inline1` node with `n.a0.toNat < i`. -/
theorem evalDagNode_inline1 {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort)
    (har : n.ar = .inline1) (h0 : n.a0.toNat < i) :
    evalDagNode dag M ρ i =
      match evalDagNode dag M ρ n.a0.toNat with
      | some v0 => evalUnaryOp M op resSort n.a1 v0
      | none => none := by
  obtain ⟨_, _, _, h⟩ := evalDagNode_step dag M ρ hn hop hs
  rw [h, har]; dsimp only; rw [dite_eq_left h0]
  cases evalDagNode dag M ρ n.a0.toNat <;> rfl

/-- Unfolding lemma for `evalDagNode` on a non-indexed `ArityCode.inline2` node. -/
theorem evalDagNode_inline2 {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort)
    (har : n.ar = .inline2) (h0 : n.a0.toNat < i) (h1 : n.a1.toNat < i)
    (hnidx : isIndexedInline2Op op = false := by decide) :
    evalDagNode dag M ρ i =
      match evalDagNode dag M ρ n.a0.toNat, evalDagNode dag M ρ n.a1.toNat with
      | some v0, some v1 => evalBinaryOp M op v0 v1
      | _, _ => none := by
  obtain ⟨_, _, _, h⟩ := evalDagNode_step dag M ρ hn hop hs
  rw [h, har]; dsimp only; rw [dite_eq_left h0, dite_eq_left h1, hnidx,
    dite_eq_right Bool.false_ne_true]

/-- Unfolding lemma for `evalDagNode` on a 0-ary `funSym` `ArityCode.symRef` node. -/
theorem evalDagNode_symRef_fun {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {resSort : SmtSort} {sr : SymRec}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some .symRef)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort) (har : n.ar = .symRef)
    (ha1 : n.a1 = 0) (hsym : dag.syms[n.a0.toNat]? = some sr)
    (harity : sr.arity = 0) (hret : sr.retSort = n.sortId)
    (hkind : (sr.kind == .varSym) = false) :
    evalDagNode dag M ρ i = evalSymApply M n.a0.toNat [] := by
  obtain ⟨_, _, _, h⟩ := evalDagNode_step dag M ρ hn hop hs
  rw [h, har]; dsimp only; rw [ha1]
  have h1 : (NodeOp.symRef != NodeOp.symRef || (0 : UInt32) != 0) = false := by decide
  rw [h1, dite_eq_right Bool.false_ne_true, hsym]; dsimp only
  rw [harity, hret, show ((0 : UInt32) != 0) = false from rfl, bne_self_eq_false]
  rw [show (false || false) = false from rfl, dite_eq_right Bool.false_ne_true,
      hkind, dite_eq_right Bool.false_ne_true]

/-- Unfolding lemma for `evalDagNode` on a `NodeOp.bvLit` (`ArityCode.literal`) node. -/
theorem evalDagNode_bvLit {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {w : Nat}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some .bvLit)
    (hs : resolveSort dag.sorts n.sortId.toNat = some (.bv w))
    (har : n.ar = .literal) (hsz : n.a0.toNat + n.a1.toNat ≤ dag.lits.size) :
    evalDagNode dag M ρ i =
      some ⟨.bv w, BitVec.ofNat w (decodeLimbsNat dag.lits n.a0.toNat n.a1.toNat)⟩ := by
  delta evalDagNode
  have hf := nat_fix_eq_of_eq (g := evalDagNode._unary dag M)
    (by delta evalDagNode._unary; rfl) ⟨ρ, i⟩
  have h1 := hf.trans ((opt_cases_some hn).trans ((opt_cases_some hop).trans (opt_cases_some hs)))
  refine h1.trans ?_; rw [har]; exact dite_eq_left hsz

end

end LeanQbe.T.Examples.Sundance.Spec
