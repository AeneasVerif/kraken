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
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Sundance.Ref.Wire
import Init.Omega
import Init.Data.BitVec.Lemmas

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
  fun v' σ' =>
    if h : v' = v ∧ σ' = σ then
      h.2 ▸ x
    else
      ρ v' σ'

/-- Simultaneously bind a list of `(varSymId, sort)` pairs to a heterogeneous `ArgsVal` tuple. -/
def VarEnv.updateList {sig : Sig} {M : Model sig} (ρ : VarEnv M) :
    (vs : List (Nat × SmtSort)) → M.Args (vs.map Prod.snd) → VarEnv M
  | [],            .nil       => ρ
  | (v, σ) :: vs,  .cons x xs => (ρ.update v σ x).updateList vs xs

/-- Quantifier polarity (`forall` or `exists`). -/
inductive QuantKind where
  | qForall
  | qExists
  deriving DecidableEq, Repr, BEq, Inhabited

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
  match qk with
  | .qForall => evalForall M vs body ρ
  | .qExists => evalExists M vs body ρ

/-! ## 2. `ArgsVal` Indexing & Algebraic Datatype Semantics (`DtDecl`, `DtModelAxioms`) -/

/-- Extract the `j`-th argument from a heterogeneous `ArgsVal` tuple. -/
def argsValGet {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → ArgsVal R U D dom → (j : Fin dom.length) →
    Value R U D (dom.get j)
  | _ :: _, .cons x _,  ⟨0, _⟩     => x
  | _ :: _, .cons _ xs, ⟨j + 1, h⟩ => argsValGet xs ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Semantic algebraic datatype constructor declaration (`ctorSym` + positional `selSyms`). -/
structure DtCtorDecl where
  ctorSym : Nat
  selSyms : List Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Semantic algebraic datatype declaration for sort `SmtSort.dt dtId`. -/
structure DtDecl where
  dtId  : Nat
  ctors : List DtCtorDecl
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Cast a typed semantic value across a sort equality `σ₁ = σ₂`. -/
def castSortVal {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort}
    (h : σ₁ = σ₂) (x : M.Val σ₁) : M.Val σ₂ :=
  h ▸ x

/-- Canonical tester predicate `((_ is ctorSym) x)` for `x : M.D dtId`:
holds iff `x` equals `ctorSym(args)` for some well-typed argument tuple `args`. -/
def isCtorVal {sig : Sig} (M : Model sig) (dtId : Nat) (ctorSym : Nat)
    (x : M.D dtId) : Prop :=
  ∃ (hc : ctorSym < sig.funs.length)
    (hret : (sig.funs.get ⟨ctorSym, hc⟩).ret = .dt dtId)
    (args : M.Args (sig.funs.get ⟨ctorSym, hc⟩).args),
    castSortVal hret (M.symApply ⟨ctorSym, hc⟩ args) = x

/-- One direct proper constructor subterm step `sub ≺_dt parent` across datatype sorts. -/
def DtDirectSubterm {sig : Sig} (M : Model sig) (dts : List DtDecl)
    (sub parent : Σ id : Nat, M.D id) : Prop :=
  ∃ d ∈ dts, d.dtId = parent.1 ∧
    ∃ c ∈ d.ctors,
      ∃ (hc : c.ctorSym < sig.funs.length)
        (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt parent.1)
        (args : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args)
        (j : Fin (sig.funs.get ⟨c.ctorSym, hc⟩).args.length)
        (harg : (sig.funs.get ⟨c.ctorSym, hc⟩).args.get j = .dt sub.1),
        (castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ args) = parent.2) ∧
        (castSortVal harg (argsValGet args j) = sub.2)

/-- Nonempty transitive proper subterm chain `x ≺⁺ y` (used for `StepOp.dtCycle`). -/
inductive DtSubtermChain {sig : Sig} (M : Model sig) (dts : List DtDecl) :
    (Σ id : Nat, M.D id) → (Σ id : Nat, M.D id) → Prop where
  | single {x y} : DtDirectSubterm M dts x y → DtSubtermChain M dts x y
  | step {x y z} : DtDirectSubterm M dts x y → DtSubtermChain M dts y z →
      DtSubtermChain M dts x z

/-- SMT-LIB 2.6 algebraic datatype model axioms for `dts` in model `M`:
1. Exhaustiveness (`dtSplit` / `dtTesterSplit`),
2. Constructor injectivity (`dtInjective`),
3. Constructor disjointness (`dtClash`),
4. Selector-over-constructor collapse (`dtCollapseSelector`),
5. Strict `Nat`-valued rank witness guaranteeing well-founded acyclicity (`dtCycle`). -/
structure DtModelAxioms (sig : Sig) (dts : List DtDecl) (M : Model sig) : Prop where
  exhaustive :
    ∀ d ∈ dts, ∀ x : M.D d.dtId, ∃ c ∈ d.ctors, isCtorVal M d.dtId c.ctorSym x
  injective :
    ∀ d ∈ dts, ∀ c ∈ d.ctors,
      ∀ (hc : c.ctorSym < sig.funs.length)
        (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt d.dtId)
        (a₁ a₂ : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args),
        castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ a₁) =
          castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ a₂) →
        a₁ = a₂
  disjoint :
    ∀ d ∈ dts, ∀ c₁ ∈ d.ctors, ∀ c₂ ∈ d.ctors, c₁.ctorSym ≠ c₂.ctorSym →
      ∀ (hc₁ : c₁.ctorSym < sig.funs.length)
        (hr₁ : (sig.funs.get ⟨c₁.ctorSym, hc₁⟩).ret = .dt d.dtId)
        (a₁ : M.Args (sig.funs.get ⟨c₁.ctorSym, hc₁⟩).args)
        (hc₂ : c₂.ctorSym < sig.funs.length)
        (hr₂ : (sig.funs.get ⟨c₂.ctorSym, hc₂⟩).ret = .dt d.dtId)
        (a₂ : M.Args (sig.funs.get ⟨c₂.ctorSym, hc₂⟩).args),
        castSortVal hr₁ (M.symApply ⟨c₁.ctorSym, hc₁⟩ a₁) ≠
          castSortVal hr₂ (M.symApply ⟨c₂.ctorSym, hc₂⟩ a₂)
  selector :
    ∀ d ∈ dts, ∀ c ∈ d.ctors,
      ∀ (hc : c.ctorSym < sig.funs.length)
        (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt d.dtId)
        (j : Fin (sig.funs.get ⟨c.ctorSym, hc⟩).args.length)
        (selSym : Nat),
        c.selSyms[j.val]? = some selSym →
        ∀ (hsel : selSym < sig.funs.length)
          (hdom : (sig.funs.get ⟨selSym, hsel⟩).args = [.dt d.dtId])
          (hcod : (sig.funs.get ⟨selSym, hsel⟩).ret = (sig.funs.get ⟨c.ctorSym, hc⟩).args.get j)
          (args : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args),
          castSortVal hcod (M.symApply ⟨selSym, hsel⟩
            (hdom ▸ ArgsVal.cons (castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ args))
              ArgsVal.nil)) =
            argsValGet args j
  acyclic :
    ∃ rank : (id : Nat) → M.D id → Nat,
      ∀ x y, DtDirectSubterm M dts x y → rank x.1 x.2 < rank y.1 y.2

/-! ## 3. Signature & Model Extension (for `CERT.SYMX` & Skolemization) -/

/-- Append extra function symbols `extraFuns` to signature `sig`. -/
def extendSig (sig : Sig) (extraFuns : List FunSig) : Sig :=
  { sig with funs := sig.funs ++ extraFuns }

/-- Cast a `FunVal` across a `FunSig` equality. -/
def castFunVal {R : Type} {U D : Nat → Type} {f₁ f₂ : FunSig}
    (h : f₁ = f₂) (v : FunVal R U D f₁.args f₁.ret) : FunVal R U D f₂.args f₂.ret :=
  h ▸ v

/-- Extend model `M : Model sig` with interpretations `extraSyms` for `extraFuns`,
leaving `R`, `U`, `D`, `divZ`, `modZ`, `divR`, and all original `sig.funs` untouched. -/
def extendModel {sig : Sig} (M : Model sig) (extraFuns : List FunSig)
    (extraSyms : (j : Fin extraFuns.length) →
      FunVal M.R M.U M.D (extraFuns.get j).args (extraFuns.get j).ret) :
    Model (extendSig sig extraFuns) where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun i =>
    if h : i.val < sig.funs.length then
      have hget : sig.funs.get ⟨i.val, h⟩ = (extendSig sig extraFuns).funs.get i := by
        simp only [extendSig, List.get_eq_getElem]
        exact (List.getElem_append_left h).symm
      castFunVal hget (M.sym ⟨i.val, h⟩)
    else
      have hj : i.val - sig.funs.length < extraFuns.length := by
        have hi := i.isLt
        simp only [extendSig, List.length_append] at hi
        omega
      have hget : extraFuns.get ⟨i.val - sig.funs.length, hj⟩ =
          (extendSig sig extraFuns).funs.get i := by
        simp only [extendSig, List.get_eq_getElem]
        exact (List.getElem_append_right (Nat.le_of_not_lt h)).symm
      castFunVal hget (extraSyms ⟨i.val - sig.funs.length, hj⟩)
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

/-! ## 4. Unified `DagTable`, Sort/Sig Decoding & Strict Topological `DagWf` -/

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

/-- Rebase a `CERT.SYMX` record's 0-based `CERT.POOLX` offset by `poolBase = p.pool.size`. -/
def rebaseCertSym (poolBase : Nat) (sr : SymRec) : SymRec :=
  { sr with argPoolOff := UInt32.ofNat (poolBase + sr.argPoolOff.toNat) }

/-- Rebase a `CERT.NODEX` record's 0-based `CERT.POOLX` or `CERT.LITX` offset into the combined
`PROB ‖ CERT` pool (`poolBase = p.pool.size`) and literal table (`litBase = p.lits.size`). -/
def rebaseCertNode (poolBase litBase : Nat) (n : NodeRec) : NodeRec :=
  match n.ar with
  | .pooled | .symApp => { n with a0 := UInt32.ofNat (poolBase + n.a0.toNat) }
  | .literal          => { n with a0 := UInt32.ofNat (litBase + n.a0.toNat) }
  | _                 => n

/-- Extend `PROB`'s `DagTable` with `CERT.*X` sections (`SORTX`, `SYMX`, `NODEX`, `POOLX`,
`LITX`), rebasing 0-based `CERT.POOLX` / `CERT.LITX` offsets on `c.symsX` and `c.nodesX`. -/
def extendDag (p : SundanceProb) (c : SundanceCert) : DagTable :=
  { sorts := p.sorts ++ c.sortsX
    syms  := p.syms ++ c.symsX.map (rebaseCertSym p.pool.size)
    nodes := p.nodes ++ c.nodesX.map (rebaseCertNode p.pool.size p.lits.size)
    pool  := p.pool ++ c.poolX
    lits  := p.lits ++ c.litX }

/-- Fuel-free topological sort decoder (`a < id`, `b < id` for compound sorts). -/
def resolveSort (sorts : Array SortRec) (id : Nat) : Option SmtSort :=
  match sorts[id]? with
  | none => none
  | some r =>
    match r.kind with
    | .bool   => some .bool
    | .int    => some .int
    | .real   => some .real
    | .bv     => if 0 < r.a.toNat then some (.bv r.a.toNat) else none
    | .array  =>
      if _ : r.a.toNat < id then
        if _ : r.b.toNat < id then
          do
            let si ← resolveSort sorts r.a.toNat
            let se ← resolveSort sorts r.b.toNat
            some (.array si se)
        else none
      else none
    | .usort  => some (.usort r.a.toNat)
    | .seq    =>
      if _ : r.a.toNat < id then
        (resolveSort sorts r.a.toNat).map .seq
      else none
    | .char   => some .char
    | .reglan => some .regLan
    | .dt     => some (.dt r.a.toNat)
termination_by id

/-- Resolve a list of `SortId` words from `pool[off .. off + count)` into `List SmtSort`. -/
def resolveSortList (sorts : Array SortRec) (pool : Array UInt32) (off : Nat) :
    Nat → Option (List SmtSort)
  | 0 => some []
  | k + 1 => do
    let sid ← pool[off]?
    let s ← resolveSort sorts sid.toNat
    let rest ← resolveSortList sorts pool (off + 1) k
    some (s :: rest)

/-- Decode one `SymRec` into a `FunSig` (defaulting to `FunSig.const .bool` on malformed sort). -/
def decodeSymFunSig (sorts : Array SortRec) (pool : Array UInt32) (sr : SymRec) : FunSig :=
  let args := (resolveSortList sorts pool sr.argPoolOff.toNat sr.arity.toNat).getD []
  let ret := (resolveSort sorts sr.retSort.toNat).getD .bool
  { args, ret }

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

/-- Raw conversion of wire `PROB.DT` descriptors into semantic `List DtDecl` (prior to
well-foundedness checking). -/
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

/-- True iff `xs` has no duplicate `Nat` elements. -/
def natListNodupB : List Nat → Bool
  | []      => true
  | x :: xs => !(xs.contains x) && natListNodupB xs

/-- True iff sort `σ` is constructively inhabited given declared datatype IDs `declaredDts` and
currently known-inhabited datatype IDs `inhabDts` (SMT-LIB 2.6 §4.2.3). -/
def sortInhabitedWith (declaredDts inhabDts : List Nat) : SmtSort → Bool
  | .bool | .int | .real | .bv _ | .usort _ | .seq _ | .char | .regLan => true
  | .array _ elem => sortInhabitedWith declaredDts inhabDts elem
  | .dt d         => declaredDts.contains d && inhabDts.contains d

/-- Validate one constructor's symbol & selector records and extract its argument `SmtSort` list. -/
def validateDtCtorSorts? (p : SundanceProb) (dtSortId : SortId) (dtId : Nat)
    (cw : DtCtorWire) : Option (List SmtSort) := do
  let sr ← p.syms[cw.ctorSym.toNat]?
  if decide (sr.kind ≠ .ctorSym) || sr.retSort != dtSortId ||
      sr.arity.toNat != cw.selSyms.size ||
      sr.argPoolOff.toNat + sr.arity.toNat > p.pool.size then
    none
  else do
    let argSorts ← resolveSortList p.sorts p.pool sr.argPoolOff.toNat sr.arity.toNat
    let rec checkSels (j : Nat) : List UInt32 → List SmtSort → Bool
      | [], [] => true
      | selId :: srest, argSort :: arest =>
        match p.syms[selId.toNat]? with
        | none => false
        | some selSr =>
          decide (selSr.kind = .selSym) &&
          selSr.arity == 1 &&
          selSr.argPoolOff.toNat + 1 ≤ p.pool.size &&
          decide (resolveSortList p.sorts p.pool selSr.argPoolOff.toNat 1 = some [.dt dtId]) &&
          decide (resolveSort p.sorts selSr.retSort.toNat = some argSort) &&
          checkSels (j + 1) srest arest
      | _, _ => false
    if checkSels 0 cw.selSyms.toList argSorts then some argSorts else none

/-- Extract `(dtId, List (List SmtSort))` for each datatype declaration in `p.dts`, failing closed
if any declaration has 0 constructors, resolves to a non-`.dt` sort, or fails constructor/selector
typing. -/
def extractValidatedDts? (p : SundanceProb) : List DtDeclWire →
    Option (List (Nat × List (List SmtSort)))
  | [] => some []
  | dw :: rest => do
    if dw.ctors.isEmpty then none
    else
      match resolveSort p.sorts dw.sortId.toNat with
      | some (.dt dtId) => do
        let ctorArgLists ← dw.ctors.toList.mapM (validateDtCtorSorts? p dw.sortId dtId)
        let tail ← extractValidatedDts? p rest
        some ((dtId, ctorArgLists) :: tail)
      | _ => none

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

/-- Computable SMT-LIB 2.6 §4.2.3 datatype declaration well-foundedness check:
1. Every `.dt d` sort in `p.sorts` is declared in `p.dts`,
2. Every `dw ∈ p.dts` resolves to a distinct `.dt dtId`, has `≥ 1` constructors, distinct
   constructor/selector symbols, and well-typed `.ctorSym`/`.selSym` records in `p.syms`,
3. Every declared datatype sort is constructively inhabited via well-founded base/inductive
   constructors (rejecting both 0-constructor empty datatypes and unproductive cycles). -/
def checkDtDeclsWf (p : SundanceProb) : Bool :=
  match extractValidatedDts? p p.dts.toList with
  | none => false
  | some specs =>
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

/-- Constant `FunVal` returning `M.defaultVal cod` for every argument tuple. -/
noncomputable def defaultFunVal {sig : Sig} (M : Model sig) :
    (dom : List SmtSort) → (cod : SmtSort) → FunVal M.R M.U M.D dom cod
  | [],      cod => M.defaultVal cod
  | _ :: ds, cod => fun _ => defaultFunVal M ds cod

/-- Lift a problem model `M : Model (probToSig p)` to `Model (dagToSig (extendDag p c))`,
preserving every original `p.syms` interpretation whose `FunSig` is unchanged and assigning
`defaultFunVal` to `c.symsX` extension symbols. -/
noncomputable def liftCertModel (p : SundanceProb) (c : SundanceCert)
    (M : Model (probToSig p)) : Model (dagToSig (extendDag p c)) where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun i =>
    let sigExt := dagToSig (extendDag p c)
    let fExt := sigExt.funs.get i
    if h : i.val < (probToSig p).funs.length then
      let fOrig := (probToSig p).funs.get ⟨i.val, h⟩
      if heq : fOrig = fExt then
        castFunVal heq (M.sym ⟨i.val, h⟩)
      else
        defaultFunVal M fExt.args fExt.ret
    else
      defaultFunVal M fExt.args fExt.ret
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

/-- Little-endian `u64` limb slice `lits[off .. off + count)` decoded to `Nat`. -/
def decodeLimbsNat (lits : Array UInt64) (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let lo := (lits.getD off 0).toNat
    lo + 2 ^ 64 * decodeLimbsNat lits (off + 1) k

/-- Decode a canonical `CPC1` `NodeOp.realLit` limb slice `lits[off .. off + count)` into `R` via
`Cpc.Wire.limbsToRat?` (failing closed to `none` on out-of-bounds slices, `den = 0`, non-reduced
fractions, or malformed headers). -/
def decodeRealLit? {R : Type} [RealField R] (lits : Array UInt64) (off count : Nat) :
    Option R :=
  if off + count ≤ lits.size then
    let limbs := (lits.extract off (off + count)).toList
    (limbsToRat? limbs).map RealField.ofRat
  else
    none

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
  match n.ar with
  | .inline0 => []
  | .inline1 => [n.a0.toNat]
  | .inline2 => [n.a0.toNat, n.a1.toNat]
  | .pooled  =>
    (dag.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat
  | .literal => []
  | .symRef  => []
  | .symApp  =>
    if 1 ≤ n.a1.toNat then
      (dag.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat
    else []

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
def castVal? {sig : Sig} {M : Model sig} (τ : SmtSort) :
    Option (Σ σ : SmtSort, M.Val σ) → Option (M.Val τ)
  | some ⟨σ, v⟩ => if h : σ = τ then some (h ▸ v) else none
  | none        => none

/-- Build an `ArgsVal` tuple matching `dom` from a list of dynamic evaluated values. -/
def buildArgsVal? {sig : Sig} {M : Model sig} :
    (dom : List SmtSort) → List (Option (Σ σ : SmtSort, M.Val σ)) → Option (M.Args dom)
  | [],      []      => some .nil
  | σ :: σs, v :: vs => do
    let x ← castVal? σ v
    let xs ← buildArgsVal? σs vs
    some (.cons x xs)
  | _,       _       => none

/-- Apply a declared symbol `symId` in `M` to dynamic evaluated arguments `argVals`. -/
def evalSymApply {sig : Sig} (M : Model sig) (symId : Nat)
    (argVals : List (Option (Σ σ : SmtSort, M.Val σ))) : Option (Σ σ : SmtSort, M.Val σ) :=
  if h : symId < sig.funs.length then
    let fs := sig.funs.get ⟨symId, h⟩
    match buildArgsVal? fs.args argVals with
    | some args => some ⟨fs.ret, M.symApply ⟨symId, h⟩ args⟩
    | none      => none
  else
    none

/-- Evaluate a unary DAG operator on evaluated child value `v0` (target sort `resSort`). -/
noncomputable def evalUnaryOp {sig : Sig} (M : Model sig) (op : NodeOp)
    (resSort : SmtSort) (a1 : UInt32) (v0 : Σ σ : SmtSort, M.Val σ) :
    Option (Σ σ : SmtSort, M.Val σ) :=
  letI : RealField M.R := M.realField
  match op, v0 with
  | .not, ⟨.bool, p⟩ => some ⟨.bool, Core.smtNot p⟩
  | .purify, ⟨σ, v⟩ => some ⟨σ, Core.smtPurify v⟩
  | .intNegOp, ⟨.int, a⟩ => some ⟨.int, Ints.intNeg a⟩
  | .intAbs, ⟨.int, a⟩ => some ⟨.int, Ints.intAbs a⟩
  | .intPow2, ⟨.int, a⟩ => some ⟨.int, Ints.intPow2 a⟩
  | .intLog2, ⟨.int, a⟩ => some ⟨.int, Ints.intLog2 a⟩
  | .intIsPow2, ⟨.int, a⟩ => some ⟨.bool, Ints.intIsPow2 a⟩
  | .intDivByZero, ⟨.int, a⟩ => some ⟨.int, M.divZ a⟩
  | .modByZero, ⟨.int, a⟩ => some ⟨.int, M.modZ a⟩
  | .toReal, ⟨.int, a⟩ => some ⟨.real, Reals.toReal a⟩
  | .toInt, ⟨.real, x⟩ => some ⟨.int, Reals.toInt x⟩
  | .isInt, ⟨.real, x⟩ => some ⟨.bool, Reals.isInt x⟩
  | .realNegOp, ⟨.real, x⟩ => some ⟨.real, Reals.realNeg x⟩
  | .realAbs, ⟨.real, x⟩ => some ⟨.real, Reals.realAbs x⟩
  | .realDivByZero, ⟨.real, x⟩ => some ⟨.real, M.divR x⟩
  | .bvnot, ⟨.bv w, x⟩ => some ⟨.bv w, Bv.bvnot x⟩
  | .bvneg, ⟨.bv w, x⟩ => some ⟨.bv w, Bv.bvneg x⟩
  | .bvnego, ⟨.bv _, x⟩ => some ⟨.bool, Bv.bvnego x⟩
  | .ubvToInt, ⟨.bv _, x⟩ => some ⟨.int, Bv.ubvToInt x⟩
  | .sbvToInt, ⟨.bv _, x⟩ => some ⟨.int, Bv.sbvToInt x⟩
  | .bvSize, ⟨.bv _, x⟩ => some ⟨.int, Bv.bvsize x⟩
  | .arrayConst, ⟨e, v⟩ =>
    match resSort with
    | .array i e' =>
      if h : e = e' then some ⟨.array i e', Arrays.constArray (h ▸ v)⟩ else none
    | _ => none
  | .dtTester, ⟨.dt dtId, x⟩ => some ⟨.bool, isCtorVal M dtId a1.toNat x⟩
  | _, _ => none

/-- True iff `op` is a canonical `CPC1` `ArityCode.inline2` indexed operator whose first child
`c0` is a static `NodeOp.intPos` numeral parameter (`dagNatLitAt?`). -/
def isIndexedInline2Op : NodeOp → Bool
  | .intToBv | .bvZeroExtend | .bvSignExtend | .bvRepeat
  | .bvRotateLeft | .bvRotateRight => true
  | _ => false

/-- Evaluate a canonical `CPC1` `ArityCode.inline2` indexed operator (`[k_tid, x_tid]`). -/
noncomputable def evalIndexedInline2Op {sig : Sig} (dag : DagTable) (M : Model sig)
    (op : NodeOp) (resSort : SmtSort) (c0 : Nat) (v1 : Σ σ : SmtSort, M.Val σ) :
    Option (Σ σ : SmtSort, M.Val σ) := do
  let k ← dagNatLitAt? dag c0
  match op, v1 with
  | .intToBv, ⟨.int, n⟩ =>
    if 0 < k && resSort == .bv k then some ⟨.bv k, Bv.intToBv k n⟩ else none
  | .bvZeroExtend, ⟨.bv w, x⟩ =>
    if resSort == .bv (w + k) then some ⟨.bv (w + k), Bv.bvzeroExtend k x⟩ else none
  | .bvSignExtend, ⟨.bv w, x⟩ =>
    if resSort == .bv (w + k) then some ⟨.bv (w + k), Bv.bvsignExtend k x⟩ else none
  | .bvRepeat, ⟨.bv w, x⟩ =>
    if 0 < k && resSort == .bv (w * k) then some ⟨.bv (w * k), Bv.bvrepeat k x⟩ else none
  | .bvRotateLeft, ⟨.bv w, x⟩ =>
    if resSort == .bv w then some ⟨.bv w, Bv.bvrotateLeft k x⟩ else none
  | .bvRotateRight, ⟨.bv w, x⟩ =>
    if resSort == .bv w then some ⟨.bv w, Bv.bvrotateRight k x⟩ else none
  | _, _ => none

/-- Evaluate a binary DAG operator on evaluated children `(v0, v1)`. -/
noncomputable def evalBinaryOp {sig : Sig} (M : Model sig) (op : NodeOp)
    (v0 v1 : Σ σ : SmtSort, M.Val σ) : Option (Σ σ : SmtSort, M.Val σ) :=
  letI : RealField M.R := M.realField
  match op, v0, v1 with
  | .and, ⟨.bool, p⟩, ⟨.bool, q⟩ => some ⟨.bool, Core.smtAnd p q⟩
  | .or, ⟨.bool, p⟩, ⟨.bool, q⟩ => some ⟨.bool, Core.smtOr p q⟩
  | .xor, ⟨.bool, p⟩, ⟨.bool, q⟩ => some ⟨.bool, Core.smtXor p q⟩
  | .implies, ⟨.bool, p⟩, ⟨.bool, q⟩ => some ⟨.bool, Core.smtImp p q⟩
  | .eq, ⟨σ₁, x⟩, ⟨σ₂, y⟩ =>
    if h : σ₁ = σ₂ then some ⟨.bool, Core.smtEq (h ▸ x) y⟩ else none
  | .distinct, ⟨σ₁, x⟩, ⟨σ₂, y⟩ =>
    if h : σ₁ = σ₂ then some ⟨.bool, (h ▸ x) ≠ y⟩ else none
  | .intAdd, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.int, Ints.intAdd a b⟩
  | .intSub, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.int, Ints.intSub a b⟩
  | .intMul, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.int, Ints.intMul a b⟩
  | .intDiv, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.int, Ints.intDiv M a b⟩
  | .intMod, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.int, Ints.intMod M a b⟩
  | .intDivTotal, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.int, Ints.intDivTotal a b⟩
  | .intModTotal, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.int, Ints.intModTotal a b⟩
  | .intLe, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.bool, Ints.intLe a b⟩
  | .intLt, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.bool, Ints.intLt a b⟩
  | .intGe, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.bool, Ints.intGe a b⟩
  | .intGt, ⟨.int, a⟩, ⟨.int, b⟩ => some ⟨.bool, Ints.intGt a b⟩
  | .realAdd, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.real, Reals.realAdd x y⟩
  | .realSub, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.real, Reals.realSub x y⟩
  | .realMul, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.real, Reals.realMul x y⟩
  | .realDiv, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.real, Reals.realDiv M x y⟩
  | .realDivTotal, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.real, Reals.realDivTotal x y⟩
  | .realLe, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.bool, Reals.realLe x y⟩
  | .realLt, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.bool, Reals.realLt x y⟩
  | .realGe, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.bool, Reals.realGe x y⟩
  | .realGt, ⟨.real, x⟩, ⟨.real, y⟩ => some ⟨.bool, Reals.realGt x y⟩
  | .bvand, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvand (h ▸ x) y⟩ else none
  | .bvor, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvor (h ▸ x) y⟩ else none
  | .bvxor, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvxor (h ▸ x) y⟩ else none
  | .bvnand, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvnand (h ▸ x) y⟩ else none
  | .bvnor, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvnor (h ▸ x) y⟩ else none
  | .bvxnor, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvxnor (h ▸ x) y⟩ else none
  | .bvadd, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvadd (h ▸ x) y⟩ else none
  | .bvsub, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvsub (h ▸ x) y⟩ else none
  | .bvmul, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvmul (h ▸ x) y⟩ else none
  | .bvudiv, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvudiv (h ▸ x) y⟩ else none
  | .bvurem, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvurem (h ▸ x) y⟩ else none
  | .bvsdiv, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvsdiv (h ▸ x) y⟩ else none
  | .bvsrem, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvsrem (h ▸ x) y⟩ else none
  | .bvsmod, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvsmod (h ▸ x) y⟩ else none
  | .bvshl, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvshl (h ▸ x) y⟩ else none
  | .bvlshr, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvlshr (h ▸ x) y⟩ else none
  | .bvashr, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv w₂, Bv.bvashr (h ▸ x) y⟩ else none
  | .bvcomp, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bv 1, Bv.bvcomp (h ▸ x) y⟩ else none
  | .bvconcat, ⟨.bv m, x⟩, ⟨.bv n, y⟩ => some ⟨.bv (m + n), Bv.bvconcat x y⟩
  | .bvult, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvult (h ▸ x) y⟩ else none
  | .bvule, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvule (h ▸ x) y⟩ else none
  | .bvugt, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvugt (h ▸ x) y⟩ else none
  | .bvuge, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvuge (h ▸ x) y⟩ else none
  | .bvslt, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvslt (h ▸ x) y⟩ else none
  | .bvsle, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvsle (h ▸ x) y⟩ else none
  | .bvsgt, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvsgt (h ▸ x) y⟩ else none
  | .bvsge, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvsge (h ▸ x) y⟩ else none
  | .bvuaddo, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvuaddo (h ▸ x) y⟩ else none
  | .bvsaddo, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvsaddo (h ▸ x) y⟩ else none
  | .bvumulo, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvumulo (h ▸ x) y⟩ else none
  | .bvsmulo, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvsmulo (h ▸ x) y⟩ else none
  | .bvusubo, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvusubo (h ▸ x) y⟩ else none
  | .bvssubo, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvssubo (h ▸ x) y⟩ else none
  | .bvsdivo, ⟨.bv w₁, x⟩, ⟨.bv w₂, y⟩ =>
    if h : w₁ = w₂ then some ⟨.bool, Bv.bvsdivo (h ▸ x) y⟩ else none
  | .arraySelect, ⟨.array i e, a⟩, ⟨i', idx⟩ =>
    if h : i' = i then some ⟨e, Arrays.select a (h ▸ idx)⟩ else none
  | .arrayDeqDiff, ⟨.array i e, a⟩, ⟨.array i' e', b⟩ =>
    if h : i' = i ∧ e' = e then
      let b' : M.Val i → M.Val e := fun k => h.2 ▸ b (h.1.symm ▸ k)
      some ⟨i, Arrays.deqDiff (M.valNonempty i) a b'⟩
    else none
  | _, _, _ => none

/-- Helper: concatenate a nonempty list of dynamic `BitVec` values left-to-right. -/
def evalBvConcatList? {sig : Sig} {M : Model sig} :
    List (Option (Σ σ : SmtSort, M.Val σ)) → Option (Σ w : Nat, BitVec w)
  | [some ⟨.bv w, x⟩] => some ⟨w, x⟩
  | (some ⟨.bv w₁, x⟩) :: rest => do
    let ⟨w₂, y⟩ ← evalBvConcatList? rest
    some ⟨w₁ + w₂, Bv.bvconcat x y⟩
  | _ => none

/-- Evaluate variadic/pooled operators (`ite`, `arrayStore`, `bvextract`, `and`, `or`, `xor`,
`implies`, `eq`, `distinct`, `intAdd`, `intMul`, `realAdd`, `realMul`, `bvand`, `bvor`, `bvxor`,
`bvadd`, `bvmul`, `bvconcat`) on evaluated child values. -/
noncomputable def evalPooledOp {sig : Sig} (dag : DagTable) (M : Model sig) (op : NodeOp)
    (resSort : SmtSort) (rawIds : List Nat)
    (vals : List (Option (Σ σ : SmtSort, M.Val σ))) : Option (Σ σ : SmtSort, M.Val σ) :=
  letI : RealField M.R := M.realField
  match op, vals with
  | .ite, [some ⟨.bool, c⟩, some ⟨σ₁, t⟩, some ⟨σ₂, e⟩] =>
    if h : σ₁ = σ₂ then some ⟨σ₂, Core.smtIte c (h ▸ t) e⟩ else none
  | .arrayStore, [some ⟨.array i e, a⟩, some ⟨i', idx⟩, some ⟨e', v⟩] =>
    if h : i' = i ∧ e' = e then
      some ⟨.array i e, Arrays.store a (h.1 ▸ idx) (h.2 ▸ v)⟩
    else none
  | .bvextract, [some _, some _, some ⟨.bv w, x⟩] =>
    match rawIds with
    | [cHi, cLo, _] => do
      let hi ← dagNatLitAt? dag cHi
      let lo ← dagNatLitAt? dag cLo
      if lo ≤ hi && hi < w && resSort == .bv (hi - lo + 1) then
        some ⟨.bv (hi - lo + 1), Bv.bvextract hi lo x⟩
      else none
    | _ => none
  | .and, vs =>
    (vs.mapM (castVal? .bool)).map fun ps => ⟨.bool, Core.smtAndN ps⟩
  | .or, vs =>
    (vs.mapM (castVal? .bool)).map fun ps => ⟨.bool, Core.smtOrN ps⟩
  | .xor, vs =>
    (vs.mapM (castVal? .bool)).map fun ps => ⟨.bool, Core.smtXorN ps⟩
  | .implies, vs =>
    if 2 ≤ vs.length then
      (vs.mapM (castVal? .bool)).map fun ps => ⟨.bool, Core.smtImpN ps⟩
    else none
  | .eq, (some ⟨σ, x⟩) :: rest =>
    if 1 ≤ rest.length then
      (rest.mapM (castVal? σ)).map fun xs => ⟨.bool, Core.smtEqChain (x :: xs)⟩
    else none
  | .distinct, (some ⟨σ, x⟩) :: rest =>
    if 1 ≤ rest.length then
      (rest.mapM (castVal? σ)).map fun xs => ⟨.bool, Core.smtDistinct (x :: xs)⟩
    else none
  | .intAdd, vs =>
    (vs.mapM (castVal? .int)).map fun xs => ⟨.int, Ints.intAddN xs⟩
  | .intMul, vs =>
    (vs.mapM (castVal? .int)).map fun xs => ⟨.int, Ints.intMulN xs⟩
  | .realAdd, vs =>
    (vs.mapM (castVal? .real)).map fun xs => ⟨.real, Reals.realAddN xs⟩
  | .realMul, vs =>
    (vs.mapM (castVal? .real)).map fun xs => ⟨.real, Reals.realMulN xs⟩
  | .bvand, (some ⟨.bv w, x⟩) :: rest =>
    (rest.mapM (castVal? (.bv w))).map fun xs => ⟨.bv w, xs.foldl Bv.bvand x⟩
  | .bvor, (some ⟨.bv w, x⟩) :: rest =>
    (rest.mapM (castVal? (.bv w))).map fun xs => ⟨.bv w, xs.foldl Bv.bvor x⟩
  | .bvxor, (some ⟨.bv w, x⟩) :: rest =>
    (rest.mapM (castVal? (.bv w))).map fun xs => ⟨.bv w, xs.foldl Bv.bvxor x⟩
  | .bvadd, (some ⟨.bv w, x⟩) :: rest =>
    (rest.mapM (castVal? (.bv w))).map fun xs => ⟨.bv w, xs.foldl Bv.bvadd x⟩
  | .bvmul, (some ⟨.bv w, x⟩) :: rest =>
    (rest.mapM (castVal? (.bv w))).map fun xs => ⟨.bv w, xs.foldl Bv.bvmul x⟩
  | .bvconcat, vs =>
    if 2 ≤ vs.length then
      (evalBvConcatList? vs).map fun ⟨w, x⟩ => ⟨.bv w, x⟩
    else none
  | _, _ => none

/-- Decode bound `(varSymId, sort)` pairs for `forallOp`/`existsOp` from
`dag.pool[off .. off + cnt)`, requiring each entry to be a canonical `ArityCode.symRef` node
referencing a 0-ary `SymKind.varSym` symbol of matching sort (`CPC1` Ruling 2). -/
def decodeBinderVars (dag : DagTable) (off : Nat) : Nat → Option (List (Nat × SmtSort))
  | 0 => some []
  | k + 1 => do
    let vTid ← dag.pool[off]?
    let vn ← dag.nodes[vTid.toNat]?
    if vn.ar != .symRef || NodeOp.ofUInt16? vn.op != some .symRef || vn.a1 != 0 then
      none
    else do
      let sr ← dag.syms[vn.a0.toNat]?
      if sr.kind != .varSym || sr.arity != 0 || sr.retSort != vn.sortId then
        none
      else do
        let σ ← resolveSort dag.sorts sr.retSort.toNat
        let rest ← decodeBinderVars dag (off + 1) k
        some ((vn.a0.toNat, σ) :: rest)

/-- Non-recursive fuel-free topological DAG evaluator (`termination_by i`).
Every child lookup is guarded by `c < i`, which succeeds automatically under `DagWf dag`. -/
noncomputable def evalDagNode {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (i : Nat) : Option (Σ σ : SmtSort, M.Val σ) :=
  letI : RealField M.R := M.realField
  match dag.nodes[i]? with
  | none => none
  | some n =>
    match NodeOp.ofUInt16? n.op, resolveSort dag.sorts n.sortId.toNat with
    | none, _ => none
    | _, none => none
    | some op, some resSort =>
      match n.ar with
      | .inline0 =>
        match op, resSort with
        | .boolTrue,  .bool => if n.a0 == 0 && n.a1 == 0 then some ⟨.bool, Core.smtTrue⟩ else none
        | .boolFalse, .bool => if n.a0 == 0 && n.a1 == 0 then some ⟨.bool, Core.smtFalse⟩ else none
        | _, _ => none
      | .symRef =>
        if op != .symRef || n.a1 != 0 then none
        else
          match dag.syms[n.a0.toNat]? with
          | some sr =>
            if sr.arity != 0 || sr.retSort != n.sortId then none
            else if sr.kind == .varSym then some ⟨resSort, ρ n.a0.toNat resSort⟩
            else evalSymApply M n.a0.toNat []
          | none => none
      | .literal =>
        if n.a0.toNat + n.a1.toNat ≤ dag.lits.size then
          let mag := decodeLimbsNat dag.lits n.a0.toNat n.a1.toNat
          match op, resSort with
          | .intPos,  .int  => some ⟨.int, (mag : Int)⟩
          | .intNeg,  .int  => if 0 < mag then some ⟨.int, -(mag : Int)⟩ else none
          | .bvLit,   .bv w => some ⟨.bv w, BitVec.ofNat w mag⟩
          | .realLit, .real =>
            (decodeRealLit? dag.lits n.a0.toNat n.a1.toNat).map fun r => ⟨.real, r⟩
          | _, _ => none
        else none
      | .inline1 =>
        if _ : n.a0.toNat < i then
          match evalDagNode dag M ρ n.a0.toNat with
          | some v0 => evalUnaryOp M op resSort n.a1 v0
          | none => none
        else none
      | .inline2 =>
        if _ : n.a0.toNat < i then
          if _ : n.a1.toNat < i then
            if isIndexedInline2Op op then
              match evalDagNode dag M ρ n.a1.toNat with
              | some v1 => evalIndexedInline2Op dag M op resSort n.a0.toNat v1
              | none => none
            else
              match evalDagNode dag M ρ n.a0.toNat, evalDagNode dag M ρ n.a1.toNat with
              | some v0, some v1 => evalBinaryOp M op v0 v1
              | _, _ => none
          else none
        else none
      | .pooled =>
        if n.a0.toNat + n.a1.toNat ≤ dag.pool.size then
          match op with
          | .forallOp =>
            if 2 ≤ n.a1.toNat then
              let nVars := n.a1.toNat - 1
              let bodyId := (dag.pool[n.a0.toNat + nVars]?.getD 0).toNat
              if _ : bodyId < i then
                match decodeBinderVars dag n.a0.toNat nVars with
                | some vs =>
                  if resSort == .bool then
                    some ⟨.bool, evalForall M vs (fun ρ' =>
                      match evalDagNode dag M ρ' bodyId with
                      | some ⟨.bool, p⟩ => p
                      | _ => False) ρ⟩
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
                    some ⟨.bool, evalExists M vs (fun ρ' =>
                      match evalDagNode dag M ρ' bodyId with
                      | some ⟨.bool, p⟩ => p
                      | _ => False) ρ⟩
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
        else none
      | .symApp =>
        if 1 ≤ n.a1.toNat && n.a0.toNat + n.a1.toNat ≤ dag.pool.size then
          let symId := (dag.pool.getD n.a0.toNat 0).toNat
          let argIds := (dag.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList
          let argVals := argIds.map fun cid =>
            if _ : cid.toNat < i then evalDagNode dag M ρ cid.toNat else none
          evalSymApply M symId argVals
        else none
termination_by i

/-- Evaluate a `SmtSort.bool` DAG node `tid` as a Lean `Prop` (`False` if ill-typed/OOB). -/
noncomputable def evalBoolNode {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (tid : TermId) : Prop :=
  match evalDagNode dag M ρ tid.toNat with
  | some ⟨.bool, p⟩ => p
  | _ => False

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
  simp [VarEnv.update]

theorem varEnv_update_ne {sig : Sig} {M : Model sig} (ρ : VarEnv M)
    {v v' : Nat} {σ σ' : SmtSort} (x : M.Val σ) (h : v' ≠ v ∨ σ' ≠ σ) :
    (ρ.update v σ x) v' σ' = ρ v' σ' := by
  unfold VarEnv.update
  have hnot : ¬ (v' = v ∧ σ' = σ) := by
    rintro ⟨hv, hs⟩
    rcases h with hne | hne
    · exact hne hv
    · exact hne hs
  simp [hnot]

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
    (¬ evalForall M vs body ρ) ↔ evalExists M vs (fun ρ' => ¬ body ρ') ρ := by
  unfold evalForall evalExists
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro args
    apply Classical.byContradiction
    intro hnb
    exact hne ⟨args, hnb⟩
  · rintro ⟨args, hnb⟩ hall
    exact hnb (hall args)

/-- Along any nonempty DT subterm chain `x ≺⁺ y`, the rank strictly decreases. -/
theorem dtSubtermChain_rank_lt {sig : Sig} {dts : List DtDecl} {M : Model sig}
    {rank : (id : Nat) → M.D id → Nat}
    (hrank : ∀ a b, DtDirectSubterm M dts a b → rank a.1 a.2 < rank b.1 b.2)
    {x y : Σ id : Nat, M.D id} (hc : DtSubtermChain M dts x y) :
    rank x.1 x.2 < rank y.1 y.2 := by
  induction hc with
  | single h => exact hrank _ _ h
  | step h _ ih => exact Nat.lt_trans (hrank _ _ h) ih

/-- **Algebraic Datatype Acyclicity (`StepOp.dtCycle`):**
No datatype value can be a proper constructor subterm of itself under `DtModelAxioms`. -/
theorem dtSubtermChain_irrefl {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) (x : Σ id : Nat, M.D id) :
    ¬ DtSubtermChain M dts x x := by
  intro hc
  rcases hdt.acyclic with ⟨rank, hrank⟩
  exact Nat.lt_irrefl _ (dtSubtermChain_rank_lt hrank hc)

private theorem castFunVal_apply {R : Type} {U D : Nat → Type} {f₁ f₂ : FunSig}
    (h : f₁ = f₂) (fn : FunVal R U D f₁.args f₁.ret) (args : ArgsVal R U D f₁.args) :
    FunVal.apply (castFunVal h fn) (h ▸ args) =
      (congrArg FunSig.ret h) ▸ FunVal.apply fn args := by
  cases h
  rfl

/-- Extending `M : Model sig` with extra symbols leaves every original `sig` symbol unchanged. -/
theorem extendModel_symApply_orig {sig : Sig} (M : Model sig) (extraFuns : List FunSig)
    (extraSyms : (j : Fin extraFuns.length) →
      FunVal M.R M.U M.D (extraFuns.get j).args (extraFuns.get j).ret)
    (i : Fin sig.funs.length)
    (args : M.Args (sig.funs.get i).args) :
    have hi : i.val < (extendSig sig extraFuns).funs.length := by
      simp [extendSig]; omega
    have hget : sig.funs.get i = (extendSig sig extraFuns).funs.get ⟨i.val, hi⟩ := by
      simp only [extendSig, List.get_eq_getElem]
      exact (List.getElem_append_left i.isLt).symm
    (extendModel M extraFuns extraSyms).symApply ⟨i.val, hi⟩ (hget ▸ args) =
      castSortVal (congrArg FunSig.ret hget) (M.symApply i args) := by
  intro hi hget
  unfold Model.symApply extendModel castSortVal
  dsimp only
  split
  · exact castFunVal_apply hget (M.sym i) args
  · rename_i hge
    exact (hge i.isLt).elim

/-- `DtModelAxioms` is trivially satisfied when no datatypes are declared (`dts = []`). -/
theorem dtModelAxioms_nil (sig : Sig) (M : Model sig) :
    DtModelAxioms sig [] M where
  exhaustive := fun _ hd => by cases hd
  injective := fun _ hd => by cases hd
  disjoint := fun _ hd => by cases hd
  selector := fun _ hd => by cases hd
  acyclic := ⟨fun _ _ => 0, fun _ _ ⟨_, hd, _⟩ => by cases hd⟩

/-- Classical Skolem choice witness: for any `P : A → B → Prop` and nonempty `B`, there is
a Skolem function `sk : A → B` realizing `∃ y, P x y` whenever it holds (`<= std3`). -/
theorem skolem_choice_exists {A B : Type} (hB : Nonempty B) (P : A → B → Prop) :
    ∃ sk : A → B, ∀ x : A, (∃ y : B, P x y) → P x (sk x) := by
  refine ⟨fun x => @Classical.epsilon B hB (P x), fun x hx => ?_⟩
  exact @Classical.epsilon_spec B (P x) hx

/-- **Sort-table extension invariance:** appending `CERT.SORTX` preserves `resolveSort` on
all existing `PROB` sort indices `id < sorts.size`. -/
theorem resolveSort_append {sorts extra : Array SortRec} (id : Nat) (hid : id < sorts.size) :
    resolveSort (sorts ++ extra) id = resolveSort sorts id := by
  induction id using Nat.strongRecOn with
  | ind id ih =>
    unfold resolveSort
    have hget : (sorts ++ extra)[id]? = sorts[id]? := by
      rw [Array.getElem?_append_left hid]
    rw [hget]
    cases hs : sorts[id]? with
    | none => rfl
    | some r =>
      rcases r with ⟨selfId, kind, a, b⟩
      cases kind <;> dsimp only <;> try rfl
      · split
        · rename_i ha
          split
          · rename_i hb
            rw [ih a.toNat ha (Nat.lt_trans ha hid), ih b.toNat hb (Nat.lt_trans hb hid)]
          · rfl
        · rfl
      · split
        · rename_i ha
          rw [ih a.toNat ha (Nat.lt_trans ha hid)]
        · rfl

/-- Unfolding lemma for `resolveSort` on a `SortKind.bool` record. -/
theorem resolveSort_bool {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .bool) :
    resolveSort sorts id = some .bool := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

/-- Unfolding lemma for `resolveSort` on a `SortKind.dt` record. -/
theorem resolveSort_dt {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .dt) :
    resolveSort sorts id = some (.dt r.a.toNat) := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

/-- Unfolding lemma for `evalDagNode` on a canonical `NodeOp.boolTrue` (`ArityCode.inline0`,
`a0 = 0`, `a1 = 0`) node. -/
theorem evalDagNode_boolTrue {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec}
    (hn : dag.nodes[i]? = some n)
    (hop : NodeOp.ofUInt16? n.op = some .boolTrue)
    (har : n.ar = .inline0)
    (hs : resolveSort dag.sorts n.sortId.toNat = some .bool)
    (ha0 : n.a0 = 0 := by decide)
    (ha1 : n.a1 = 0 := by decide) :
    evalDagNode dag M ρ i = some ⟨.bool, Core.smtTrue⟩ := by
  conv => lhs; unfold evalDagNode
  simp [hn, hop, har, hs, ha0, ha1]

/-- Unfolding lemma for `evalDagNode` on a canonical `NodeOp.boolFalse` (`ArityCode.inline0`,
`a0 = 0`, `a1 = 0`) node. -/
theorem evalDagNode_boolFalse {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec}
    (hn : dag.nodes[i]? = some n)
    (hop : NodeOp.ofUInt16? n.op = some .boolFalse)
    (har : n.ar = .inline0)
    (hs : resolveSort dag.sorts n.sortId.toNat = some .bool)
    (ha0 : n.a0 = 0 := by decide)
    (ha1 : n.a1 = 0 := by decide) :
    evalDagNode dag M ρ i = some ⟨.bool, Core.smtFalse⟩ := by
  conv => lhs; unfold evalDagNode
  simp [hn, hop, har, hs, ha0, ha1]

/-- Unfolding lemma for `evalDagNode` on an `ArityCode.inline1` node with `n.a0.toNat < i`. -/
theorem evalDagNode_inline1 {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n)
    (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort)
    (har : n.ar = .inline1)
    (h0 : n.a0.toNat < i) :
    evalDagNode dag M ρ i =
      match evalDagNode dag M ρ n.a0.toNat with
      | some v0 => evalUnaryOp M op resSort n.a1 v0
      | none => none := by
  conv => lhs; unfold evalDagNode
  simp [hn, hop, hs, har, h0]

/-- Unfolding lemma for `evalDagNode` on a non-indexed `ArityCode.inline2` node with
`n.a0.toNat < i` and `n.a1.toNat < i`. -/
theorem evalDagNode_inline2 {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n)
    (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort)
    (har : n.ar = .inline2)
    (h0 : n.a0.toNat < i) (h1 : n.a1.toNat < i)
    (hnidx : isIndexedInline2Op op = false := by decide) :
    evalDagNode dag M ρ i =
      match evalDagNode dag M ρ n.a0.toNat, evalDagNode dag M ρ n.a1.toNat with
      | some v0, some v1 => evalBinaryOp M op v0 v1
      | _, _ => none := by
  conv => lhs; unfold evalDagNode
  simp [hn, hop, hs, har, h0, h1, hnidx]

/-- Unfolding lemma for `resolveSort` on a `SortKind.bv` record with nonzero width. -/
theorem resolveSort_bv {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .bv) (hw : 0 < r.a.toNat) :
    resolveSort sorts id = some (.bv r.a.toNat) := by
  conv => lhs; unfold resolveSort
  simp [hr, hk, hw]

/-- Unfolding lemma for `evalDagNode` on a 0-ary `funSym` `ArityCode.symRef` node. -/
theorem evalDagNode_symRef_fun {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {resSort : SmtSort} {sr : SymRec}
    (hn : dag.nodes[i]? = some n)
    (hop : NodeOp.ofUInt16? n.op = some .symRef)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort)
    (har : n.ar = .symRef)
    (ha1 : n.a1 = 0)
    (hsym : dag.syms[n.a0.toNat]? = some sr)
    (harity : sr.arity = 0)
    (hret : sr.retSort = n.sortId)
    (hkind : (sr.kind == .varSym) = false) :
    evalDagNode dag M ρ i = evalSymApply M n.a0.toNat [] := by
  conv => lhs; unfold evalDagNode
  have hne : (NodeOp.symRef != NodeOp.symRef) = false := by decide
  simp [hn, hop, hs, har, ha1, hsym, harity, hret, hkind, hne]

/-- Unfolding lemma for `evalDagNode` on a `NodeOp.bvLit` (`ArityCode.literal`) node. -/
theorem evalDagNode_bvLit {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {w : Nat}
    (hn : dag.nodes[i]? = some n)
    (hop : NodeOp.ofUInt16? n.op = some .bvLit)
    (hs : resolveSort dag.sorts n.sortId.toNat = some (.bv w))
    (har : n.ar = .literal)
    (hsz : n.a0.toNat + n.a1.toNat ≤ dag.lits.size) :
    evalDagNode dag M ρ i =
      some ⟨.bv w, BitVec.ofNat w (decodeLimbsNat dag.lits n.a0.toNat n.a1.toNat)⟩ := by
  conv => lhs; unfold evalDagNode
  simp [hn, hop, hs, har, hsz]

end

end LeanQbe.T.Examples.Sundance.Spec
