/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv

/-!
# Mutual Non-Nested Inductive Specification (`LeanKernel/Spec/Inductive`)

Real `0`-`sorry` Layer 1A declarative specification of mutual non-nested inductive types matching
`src/kernel/inductive.cpp` and `src/kernel/inductive.h` (filling upstream `lean4lean`'s `sorry`s):
- `VInductCtor`, `VInductType`, `VInductDecl` (parameter telescope, mutual type formers, uniform
  params + indices, common result universe, constructor fields + field sorts + return indices),
- Strict positivity & recursive-argument parsing (`parseRecField`, `IsPosField`, `isRec`,
  `isReflexive`),
- Exact subsingleton / large-elimination criterion (`CanLargeElim`, including index-revealed
  fields as in `Eq`),
- Exact K-like target criterion (`IsKTarget`: non-mutual, `Prop`, 1 constructor, 0 fields),
- Exact non-recursive structure criterion (`isNonRecStruct`),
- Synthesized inductive constants, constructor constants, recursors (`I.rec`), `VRecursorRule`s,
  and closed `VDefEq` entries for:
  1. Regular $\iota$-reduction (`iotaDefEqs`),
  2. K-reduction when `isK` (`kDefEq?`),
  3. Recursor-based structure projections (`mkStructProj`), projection reduction (`projRedDefEqs`),
     and structure $\eta$ (`structEtaDefEq?`) for non-recursive large-eliminating structures,
  4. Unit-like equality (`unitEqDefEq?`) for 0-field non-recursive structures,
- `VInductDecl.WF`, `VInductDecl.addInduct`, plus `le_addInduct` and `closed_addInduct` (`0`
  `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

public section

/-- Pure constructor specification inside a `VInductType`. -/
structure VInductCtor where
  name       : VName
  fields     : List VExpr
  fieldSorts : List VLevel
  indices    : List VExpr
  deriving DecidableEq, Repr

/-- Pure inductive type former specification inside a mutual `VInductDecl`. -/
structure VInductType where
  name    : VName
  indices : List VExpr
  ctors   : List VInductCtor
  deriving DecidableEq, Repr

/-- Pure mutual non-nested inductive declaration. -/
structure VInductDecl where
  uvars     : Nat
  params    : List VExpr
  level     : VLevel
  largeElim : Bool
  isK       : Bool
  types     : List VInductType
  deriving DecidableEq, Repr

/-- Synthesized recursor rule (mirrors `LkRecursorRule` in pure Layer 1A). -/
structure VRecursorRule where
  ctor    : VName
  nfields : Nat
  rhs     : VExpr
  deriving DecidableEq, Repr

/-! ## Basic Queries & Synthesized Type/Constructor Formers -/

/-- Number of uniform parameters of `decl`. -/
@[expose] def VInductDecl.numParams (decl : VInductDecl) : Nat :=
  decl.params.length

/-- Names of all inductive type formers in the mutual block. -/
@[expose] def VInductDecl.indNames (decl : VInductDecl) : List VName :=
  decl.types.map VInductType.name

/-- Canonical universe parameter list `[param 0, ..., param (uvars - 1)]`. -/
@[expose] def VInductDecl.indLvls (decl : VInductDecl) : List VLevel :=
  VLevel.params decl.uvars

/-- Number of universe parameters of the synthesized recursors `I.rec`. -/
@[expose] def VInductDecl.recUvars (decl : VInductDecl) : Nat :=
  if decl.largeElim then decl.uvars + 1 else decl.uvars

/-- Elimination universe level of `I.rec` (`param 0` if `largeElim`, else `zero`). -/
@[expose] def VInductDecl.elimLevel (decl : VInductDecl) : VLevel :=
  if decl.largeElim then .param 0 else .zero

/-- Inductive universe parameters embedded into `I.rec`'s universe scope. -/
@[expose] def VInductDecl.indLvlsInRec (decl : VInductDecl) : List VLevel :=
  if decl.largeElim then (VLevel.params decl.uvars).map (VLevel.shift 1)
  else VLevel.params decl.uvars

/-- Embed an expression from `decl`'s universe scope into `I.rec`'s universe scope. -/
@[expose] def VInductDecl.shiftRec (decl : VInductDecl) (e : VExpr) : VExpr :=
  if decl.largeElim then e.instL decl.indLvlsInRec else e

/-- Whether `e` syntactically mentions any inductive type name in `decl`. -/
@[expose] def VInductDecl.hasIndOcc (decl : VInductDecl) (e : VExpr) : Bool :=
  e.hasConst (fun n => decl.indNames.contains n)

/-- Synthesized type `∀ params indices, Sort level` of inductive type `it`. -/
@[expose] def VInductDecl.indTypeExpr (decl : VInductDecl) (it : VInductType) : VExpr :=
  VExpr.foralls (decl.params ++ it.indices) (.sort decl.level)

/-- Synthesized type `∀ params fields, I params c.indices` of constructor `c` of `it`. -/
@[expose] def VInductDecl.ctorTypeExpr (decl : VInductDecl) (it : VInductType)
    (c : VInductCtor) : VExpr :=
  let indApp := VExpr.apps (.const it.name decl.indLvls)
    (VExpr.bvars decl.numParams c.fields.length ++ c.indices)
  VExpr.foralls (decl.params ++ c.fields) indApp

/-- List of all new constant names declared by `decl` (inductives, ctors, recursors). -/
@[expose] def VInductDecl.allDeclaredNames (decl : VInductDecl) : List VName :=
  decl.types.map VInductType.name ++
  decl.types.flatMap (fun it => it.ctors.map VInductCtor.name) ++
  decl.types.map (fun it => it.name.mkRec)

/-! ## Strict Positivity, Recursive Arguments, Subsingleton, & K-Target -/

/-- Find the index `j` of inductive `nm` in `decl.types`. -/
@[expose] def VInductDecl.findIndIdx (decl : VInductDecl) (nm : VName) : Option Nat :=
  let rec go (i : Nat) : List VInductType → Option Nat
    | [] => none
    | it :: rest => if it.name == nm then some i else go (i + 1) rest
  go 0 decl.types

/-- Check whether `t` is a valid recursive occurrence `I_j params recIndices` at depth `depth`
above `params` (matching `src/kernel/inductive.cpp:is_valid_ind_app`). -/
@[expose] def VInductDecl.parseValidIndApp (decl : VInductDecl) (depth : Nat) (t : VExpr) :
    Option (Nat × List VExpr) :=
  match t.getAppFn with
  | .const nm ls =>
    if ls == decl.indLvls then
      match decl.findIndIdx nm with
      | some j =>
        match decl.types[j]? with
        | some it =>
          let args := t.getAppArgs
          let P := decl.numParams
          let expectedParams := VExpr.bvars P depth
          if args.length == P + it.indices.length &&
             args.take P == expectedParams &&
             (args.drop P).all (fun idx => !decl.hasIndOcc idx) then
            some (j, args.drop P)
          else none
        | none => none
      | none => none
    else none
  | _ => none

/-- Peel strictly-positive recursive argument `∀ (xs : recArgs), I_j params recIndices`
at field depth `fi` above `params` (matching `src/kernel/inductive.cpp:check_positivity`). -/
@[expose] def VInductDecl.parseRecFieldAux (decl : VInductDecl) (fi : Nat)
    (accArgs : List VExpr) : VExpr → Option (List VExpr × Nat × List VExpr)
  | .forallE dom body =>
    if decl.hasIndOcc dom then none
    else decl.parseRecFieldAux fi (accArgs ++ [dom]) body
  | t =>
    match decl.parseValidIndApp (fi + accArgs.length) t with
    | some (j, recIdxs) => some (accArgs, j, recIdxs)
    | none => none

/-- Parse a recursive constructor field at field index `fi`. Returns `some (recArgs, j, recIdxs)`
for valid strictly-positive recursive arguments, and `none` otherwise. -/
@[expose] def VInductDecl.parseRecField (decl : VInductDecl) (fi : Nat) (e : VExpr) :
    Option (List VExpr × Nat × List VExpr) :=
  decl.parseRecFieldAux fi [] e

/-- Strict positivity predicate on constructor field `fi` of type `e`:
either `e` has no occurrence of any inductive in `decl`, or it is a strictly-positive recursive
argument `∀ xs, I_j params recIdxs` with no occurrences in `xs` or `recIdxs`. -/
@[expose] def VInductDecl.IsPosField (decl : VInductDecl) (fi : Nat) (e : VExpr) : Prop :=
  decl.hasIndOcc e = false ∨ (decl.parseRecField fi e).isSome = true

/-- Whether `decl` is recursive (any constructor field mentions any inductive in `decl`). -/
@[expose] def VInductDecl.isRec (decl : VInductDecl) : Bool :=
  decl.types.any (fun it => it.ctors.any (fun c => c.fields.any decl.hasIndOcc))

/-- Whether `decl` is reflexive (any constructor has a function-typed recursive field). -/
@[expose] def VInductDecl.isReflexive (decl : VInductDecl) : Bool :=
  decl.types.any (fun it => it.ctors.any (fun c => c.fields.any (fun f =>
    match f with
    | .forallE _ _ => decl.hasIndOcc f
    | _ => false)))

/-- Exact semantic large-elimination criterion matching
`src/kernel/inductive.cpp:elim_only_at_universe_zero` (`¬ elim_only_at_universe_zero`):
- `decl.level.IsNotZero`, OR
- single inductive with `0` constructors (e.g., `False`), OR
- single inductive with `1` constructor where every field `i` either lives in `Prop`
  (`fieldSorts[i].IsZero`) or is revealed in the return indices (`.bvar (nfields - 1 - i)` occurs
  in `c.indices`). -/
@[expose] def VInductDecl.CanLargeElim (decl : VInductDecl) : Prop :=
  decl.level.IsNotZero ∨
  match decl.types with
  | [it] =>
    match it.ctors with
    | [] => True
    | [c] =>
      ∀ (i : Nat), i < c.fields.length →
        (c.fieldSorts.getD i .zero).IsZero ∨
        .bvar (c.fields.length - 1 - i) ∈ c.indices
    | _ => False
  | _ => False

/-- Exact semantic K-target criterion matching `src/kernel/inductive.cpp:init_K_target`:
non-mutual, lives in `Prop` (`level.IsZero`), 1 constructor, 0 fields. -/
@[expose] def VInductDecl.IsKTarget (decl : VInductDecl) : Prop :=
  decl.level.IsZero ∧
  match decl.types with
  | [it] =>
    match it.ctors with
    | [c] => c.fields = []
    | _ => False
  | _ => False

/-- Non-recursive structure predicate matching `src/kernel/inductive.cpp:is_non_rec_structure`:
1 inductive, non-recursive, 0 indices, 1 constructor. -/
@[expose] def VInductDecl.isNonRecStruct (decl : VInductDecl) : Bool :=
  !decl.isRec &&
  match decl.types with
  | [it] => it.indices.isEmpty && it.ctors.length == 1
  | _ => false

/-- Unit-like 0-field non-recursive structure predicate (e.g., `PUnit`, `True`). -/
@[expose] def VInductDecl.isUnitStruct (decl : VInductDecl) : Bool :=
  !decl.isRec &&
  match decl.types with
  | [it] =>
    it.indices.isEmpty &&
    match it.ctors with
    | [c] => c.fields.isEmpty
    | _ => false
  | _ => false

/-! ## Recursor Synthesis (`I.rec`, `VRecursorRule`s, & Closed `VDefEq`s) -/

/-- All `(indIdx, ctor)` pairs across the mutual block in canonical minor-premise order. -/
@[expose] def VInductDecl.allCtors (decl : VInductDecl) : List (Nat × VInductCtor) :=
  let rec go (d : Nat) : List VInductType → List (Nat × VInductCtor)
    | [] => []
    | it :: rest => it.ctors.map (fun c => (d, c)) ++ go (d + 1) rest
  go 0 decl.types

/-- Global minor-premise index for constructor `ci` of inductive `d` in `decl`. -/
@[expose] def VInductDecl.minorIdxOf (decl : VInductDecl) (d ci : Nat) : Nat :=
  (decl.types.take d).foldl (fun acc it => acc + it.ctors.length) 0 + ci

/-- Motive type `∀ indices (major : I_k params indices), Sort elimLevel` in `params` context. -/
@[expose] def VInductDecl.motiveBase (decl : VInductDecl) (it : VInductType) : VExpr :=
  let idxs := it.indices.map decl.shiftRec
  let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
    (VExpr.bvars decl.numParams idxs.length ++ VExpr.bvars idxs.length 0)
  VExpr.foralls idxs (.forallE majorTy (.sort decl.elimLevel))

/-- Telescope of all `M` motive binder types placed after `params`. -/
@[expose] def VInductDecl.motiveTele (decl : VInductDecl) : List VExpr :=
  decl.types.mapIdx (fun k it => (decl.motiveBase it).liftN k 0)

/-- Collect recursive fields `(fieldIdx, recArgs, targetIndIdx, recIdxs)` of constructor `c`. -/
@[expose] def VInductDecl.recFieldsOf (decl : VInductDecl) (c : VInductCtor) :
    List (Nat × List VExpr × Nat × List VExpr) :=
  let rec go (fi : Nat) : List VExpr → List (Nat × List VExpr × Nat × List VExpr)
    | [] => []
    | f :: fs =>
      let rest := go (fi + 1) fs
      if decl.hasIndOcc f then
        match decl.parseRecField fi f with
        | some (recArgs, j, recIdxs) => (fi, recArgs, j, recIdxs) :: rest
        | none => rest
      else rest
  go 0 c.fields

/-- Build the IH binder type for recursive field `(r, recArgs, j, recIdxs)` in context
`[f_{F-1}..f_0, motives (M), params (P)]`. -/
@[expose] def VInductDecl.ihBase (decl : VInductDecl) (F r : Nat)
    (recArgs : List VExpr) (j : Nat) (recIdxs : List VExpr) : VExpr :=
  let M := decl.types.length
  let A := recArgs.length
  let shiftedArgs := recArgs.mapIdx (fun a dom =>
    ((decl.shiftRec dom).liftN M (r + a)).liftN (F - r) a)
  let shiftedIdxs := recIdxs.map (fun idx =>
    ((decl.shiftRec idx).liftN M (r + A)).liftN (F - r) A)
  let motiveVar := VExpr.bvar (A + F + (M - 1 - j))
  let fieldApp := VExpr.apps (.bvar (A + (F - 1 - r))) (VExpr.bvars A 0)
  VExpr.foralls shiftedArgs (VExpr.apps motiveVar (shiftedIdxs ++ [fieldApp]))

/-- Minor premise type for constructor `c` of inductive `d` in `[motives, params]` context. -/
@[expose] def VInductDecl.minorBase (decl : VInductDecl) (d : Nat) (c : VInductCtor) : VExpr :=
  let M := decl.types.length
  let P := decl.numParams
  let F := c.fields.length
  let shiftedFields := c.fields.mapIdx (fun i fi => (decl.shiftRec fi).liftN M i)
  let recs := decl.recFieldsOf c
  let R := recs.length
  let ihs := recs.mapIdx (fun t entry =>
    let (r, recArgs, j, recIdxs) := entry
    (decl.ihBase F r recArgs j recIdxs).liftN t 0)
  let shiftedCtorIdxs := c.indices.map (fun idx =>
    ((decl.shiftRec idx).liftN M F).liftN R 0)
  let ctorApp := VExpr.apps (.const c.name decl.indLvlsInRec)
    (VExpr.bvars P (R + F + M) ++ VExpr.bvars F R)
  let ret := VExpr.apps (.bvar (R + F + (M - 1 - d))) (shiftedCtorIdxs ++ [ctorApp])
  VExpr.foralls (shiftedFields ++ ihs) ret

/-- Telescope of all `N` minor premise binder types placed after `params ++ motives`. -/
@[expose] def VInductDecl.minorTele (decl : VInductDecl) : List VExpr :=
  decl.allCtors.mapIdx (fun mi entry => (decl.minorBase entry.1 entry.2).liftN mi 0)

/-- Synthesized type of recursor `I_d.rec` matching `src/kernel/inductive.cpp:declare_recursors`. -/
@[expose] def VInductDecl.recTypeExpr (decl : VInductDecl) (d : Nat) (it : VInductType) : VExpr :=
  let P := decl.numParams
  let M := decl.types.length
  let N := decl.allCtors.length
  let J := it.indices.length
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let minors := decl.minorTele
  let shiftedIdxs := it.indices.mapIdx (fun j idx => (decl.shiftRec idx).liftN (M + N) j)
  let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
    (VExpr.bvars P (J + M + N) ++ VExpr.bvars J 0)
  let ret := VExpr.apps (.bvar (1 + J + N + (M - 1 - d))) (VExpr.bvars J 1 ++ [.bvar 0])
  VExpr.foralls (paramsRec ++ motives ++ minors ++ shiftedIdxs ++ [majorTy]) ret

/-- Synthesized recursive call lambda for recursive field `(r, recArgs, j, recIdxs)` in context
`[f_{F-1}..f_0, minors (N), motives (M), params (P)]`. -/
@[expose] def VInductDecl.mkRecCall (decl : VInductDecl) (F r : Nat)
    (recArgs : List VExpr) (j : Nat) (recIdxs : List VExpr) : VExpr :=
  let P := decl.numParams
  let M := decl.types.length
  let N := decl.allCtors.length
  let A := recArgs.length
  let recLvls := VLevel.params decl.recUvars
  let targetRecName := match decl.types[j]? with
    | some it => it.name.mkRec
    | none => .anonymous
  let shiftedArgs := recArgs.mapIdx (fun a dom =>
    ((decl.shiftRec dom).liftN (M + N) (r + a)).liftN (F - r) a)
  let shiftedIdxs := recIdxs.map (fun idx =>
    ((decl.shiftRec idx).liftN (M + N) (r + A)).liftN (F - r) A)
  let paramsVars := VExpr.bvars P (A + F + N + M)
  let motivesVars := VExpr.bvars M (A + F + N)
  let minorsVars := VExpr.bvars N (A + F)
  let fieldApp := VExpr.apps (.bvar (A + (F - 1 - r))) (VExpr.bvars A 0)
  let body := VExpr.apps (.const targetRecName recLvls)
    (paramsVars ++ motivesVars ++ minorsVars ++ shiftedIdxs ++ [fieldApp])
  VExpr.lams shiftedArgs body

/-- Synthesized `VRecursorRule` for constructor `c` (at global minor index `mi`). -/
@[expose] def VInductDecl.mkRecRule (decl : VInductDecl) (mi : Nat) (c : VInductCtor) :
    VRecursorRule :=
  let M := decl.types.length
  let N := decl.allCtors.length
  let F := c.fields.length
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let minors := decl.minorTele
  let shiftedFields := c.fields.mapIdx (fun i fi => (decl.shiftRec fi).liftN (M + N) i)
  let fieldsVars := VExpr.bvars F 0
  let recCalls := (decl.recFieldsOf c).map (fun entry =>
    let (r, recArgs, j, recIdxs) := entry
    decl.mkRecCall F r recArgs j recIdxs)
  let rhsBody := VExpr.apps (.bvar (F + (N - 1 - mi))) (fieldsVars ++ recCalls)
  let rhs := VExpr.lams (paramsRec ++ motives ++ minors ++ shiftedFields) rhsBody
  ⟨c.name, F, rhs⟩

/-- Closed $\iota$-reduction `VDefEq` for constructor `c` of inductive `d` (global minor `mi`). -/
@[expose] def VInductDecl.mkIotaDefEq (decl : VInductDecl) (d mi : Nat) (it : VInductType)
    (c : VInductCtor) : VDefEq :=
  let P := decl.numParams
  let M := decl.types.length
  let N := decl.allCtors.length
  let F := c.fields.length
  let recLvls := VLevel.params decl.recUvars
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let minors := decl.minorTele
  let shiftedFields := c.fields.mapIdx (fun i fi => (decl.shiftRec fi).liftN (M + N) i)
  let tele := paramsRec ++ motives ++ minors ++ shiftedFields
  let paramsVars := VExpr.bvars P (F + N + M)
  let motivesVars := VExpr.bvars M (F + N)
  let minorsVars := VExpr.bvars N F
  let fieldsVars := VExpr.bvars F 0
  let ctorIdxs := c.indices.map (fun idx => (decl.shiftRec idx).liftN (M + N) F)
  let ctorApp := VExpr.apps (.const c.name decl.indLvlsInRec) (paramsVars ++ fieldsVars)
  let lhsBody := VExpr.apps (.const it.name.mkRec recLvls)
    (paramsVars ++ motivesVars ++ minorsVars ++ ctorIdxs ++ [ctorApp])
  let recCalls := (decl.recFieldsOf c).map (fun entry =>
    let (r, recArgs, j, recIdxs) := entry
    decl.mkRecCall F r recArgs j recIdxs)
  let rhsBody := VExpr.apps (.bvar (F + (N - 1 - mi))) (fieldsVars ++ recCalls)
  let tyBody := VExpr.apps (.bvar (F + N + (M - 1 - d))) (ctorIdxs ++ [ctorApp])
  ⟨decl.recUvars, VExpr.lams tele lhsBody, VExpr.lams tele rhsBody, VExpr.foralls tele tyBody⟩

/-- All $\iota$-reduction `VDefEq`s across the mutual block. -/
@[expose] def VInductDecl.iotaDefEqs (decl : VInductDecl) : List VDefEq :=
  let rec go (mi : Nat) : List (Nat × VInductCtor) → List VDefEq
    | [] => []
    | (d, c) :: rest =>
      match decl.types[d]? with
      | some it => decl.mkIotaDefEq d mi it c :: go (mi + 1) rest
      | none => go (mi + 1) rest
  go 0 decl.allCtors

/-- Closed K-reduction `VDefEq` when `decl.isK = true`:
`I.rec params motive minor ctorIdxs major ≡ minor : motive ctorIdxs major`. -/
@[expose] def VInductDecl.kDefEq? (decl : VInductDecl) : Option VDefEq :=
  if !decl.isK then none
  else match decl.types with
  | [it] =>
    match it.ctors with
    | [c] =>
      let P := decl.numParams
      let recLvls := VLevel.params decl.recUvars
      let paramsRec := decl.params.map decl.shiftRec
      let motive0 := decl.motiveBase it
      let minor0 := decl.minorBase 0 c
      let ctorIdxs2 := c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)
      let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars P 2 ++ ctorIdxs2)
      let tele := paramsRec ++ [motive0, minor0, majorTy]
      let ctorIdxs3 := ctorIdxs2.map (fun idx => idx.liftN 1 0)
      let lhsBody := VExpr.apps (.const it.name.mkRec recLvls)
        (VExpr.bvars P 3 ++ [.bvar 2, .bvar 1] ++ ctorIdxs3 ++ [.bvar 0])
      let rhsBody := VExpr.bvar 1
      let tyBody := VExpr.apps (.bvar 2) (ctorIdxs3 ++ [.bvar 0])
      some ⟨decl.recUvars, VExpr.lams tele lhsBody, VExpr.lams tele rhsBody,
        VExpr.foralls tele tyBody⟩
    | _ => none
  | _ => none

/-! ## Recursor-Based Structure Projections, Structure-η, & Unit-Like `VDefEq`s -/

/-- Build the list `[proj_0 s, ..., proj_{n-1} s]` of recursor-based structure projections
for a 1-constructor, 0-index large-eliminating structure `itName`. -/
@[expose] def mkStructProjs (itName : VName) (fields : List VExpr) (fieldSorts : List VLevel)
    (params : List VExpr) (lvls : List VLevel) (s : VExpr) : Nat → List VExpr
  | 0 => []
  | i + 1 =>
    let prev := mkStructProjs itName fields fieldSorts params lvls s i
    let params1 := params.map (fun p => p.liftN 1 0)
    let prev1 := mkStructProjs itName fields fieldSorts params1 lvls (.bvar 0) i
    let f_i := fields.getD i (.sort .zero)
    let u_i := fieldSorts.getD i .zero
    let indApp := VExpr.apps (.const itName lvls) params
    let motiveBody := (f_i.instL lvls).instList (params1 ++ prev1)
    let motive := VExpr.lam indApp motiveBody
    let fieldsAtParams := fields.mapIdx (fun k fk =>
      (fk.instL lvls).instList (params.map (fun p => p.liftN k 0) ++ VExpr.bvars k 0))
    let minor := VExpr.lams fieldsAtParams (.bvar (fields.length - 1 - i))
    let proj_i := VExpr.apps (.const itName.mkRec (u_i.inst lvls :: lvls))
      (params ++ [motive, minor, s])
    prev ++ [proj_i]

/-- Recursor-based projection expression for field `i` of a 0-index large-eliminating structure. -/
@[expose] def mkStructProj (itName : VName) (fields : List VExpr) (fieldSorts : List VLevel)
    (params : List VExpr) (lvls : List VLevel) (s : VExpr) (i : Nat) : VExpr :=
  let params1 := params.map (fun p => p.liftN 1 0)
  let prev1 := mkStructProjs itName fields fieldSorts params1 lvls (.bvar 0) i
  let f_i := fields.getD i (.sort .zero)
  let u_i := fieldSorts.getD i .zero
  let indApp := VExpr.apps (.const itName lvls) params
  let motiveBody := (f_i.instL lvls).instList (params1 ++ prev1)
  let motive := VExpr.lam indApp motiveBody
  let fieldsAtParams := fields.mapIdx (fun k fk =>
    (fk.instL lvls).instList (params.map (fun p => p.liftN k 0) ++ VExpr.bvars k 0))
  let minor := VExpr.lams fieldsAtParams (.bvar (fields.length - 1 - i))
  VExpr.apps (.const itName.mkRec (u_i.inst lvls :: lvls)) (params ++ [motive, minor, s])

/-- Closed structure-$\eta$ `VDefEq` (`s ≡ C.mk params (proj_0 s) ... (proj_{F-1} s)`)
for non-recursive large-eliminating structures (matching `src/kernel/inductive.h:84` and
`type_checker.cpp:try_eta_struct_core`). -/
@[expose] def VInductDecl.structEtaDefEq? (decl : VInductDecl) : Option VDefEq :=
  if !(decl.isNonRecStruct && decl.largeElim) then none
  else match decl.types with
  | [it] =>
    match it.ctors with
    | [c] =>
      let P := decl.numParams
      let lvls := decl.indLvls
      let indApp0 := VExpr.apps (.const it.name lvls) (VExpr.bvars P 0)
      let tele := decl.params ++ [indApp0]
      let params1 := VExpr.bvars P 1
      let projs := mkStructProjs it.name c.fields c.fieldSorts params1 lvls (.bvar 0)
        c.fields.length
      let lhsBody := VExpr.bvar 0
      let rhsBody := VExpr.apps (.const c.name lvls) (params1 ++ projs)
      let tyBody := VExpr.apps (.const it.name lvls) params1
      some ⟨decl.uvars, VExpr.lams tele lhsBody, VExpr.lams tele rhsBody,
        VExpr.foralls tele tyBody⟩
    | _ => none
  | _ => none

/-- Closed projection-reduction `VDefEq`s (`proj_i (C.mk params fields) ≡ fields[i]`)
for non-recursive large-eliminating structures. -/
@[expose] def VInductDecl.projRedDefEqs (decl : VInductDecl) : List VDefEq :=
  if !(decl.isNonRecStruct && decl.largeElim) then []
  else match decl.types with
  | [it] =>
    match it.ctors with
    | [c] =>
      let P := decl.numParams
      let F := c.fields.length
      let lvls := decl.indLvls
      let tele := decl.params ++ c.fields
      let paramsF := VExpr.bvars P F
      let ctorApp := VExpr.apps (.const c.name lvls) (paramsF ++ VExpr.bvars F 0)
      (List.range F).map (fun i =>
        let lhsBody := mkStructProj it.name c.fields c.fieldSorts paramsF lvls ctorApp i
        let rhsBody := VExpr.bvar (F - 1 - i)
        let f_i := c.fields.getD i (.sort .zero)
        let tyBody := f_i.liftN (F - i) 0
        ⟨decl.uvars, VExpr.lams tele lhsBody, VExpr.lams tele rhsBody,
          VExpr.foralls tele tyBody⟩)
    | _ => []
  | _ => []

/-- Closed unit-like equality `VDefEq` (`a ≡ b : I params`) for 0-field non-recursive structures
(such as `PUnit`, `True`). -/
@[expose] def VInductDecl.unitEqDefEq? (decl : VInductDecl) : Option VDefEq :=
  if !decl.isUnitStruct then none
  else match decl.types with
  | [it] =>
    let P := decl.numParams
    let lvls := decl.indLvls
    let indApp0 := VExpr.apps (.const it.name lvls) (VExpr.bvars P 0)
    let indApp1 := VExpr.apps (.const it.name lvls) (VExpr.bvars P 1)
    let indApp2 := VExpr.apps (.const it.name lvls) (VExpr.bvars P 2)
    let tele := decl.params ++ [indApp0, indApp1]
    some ⟨decl.uvars, VExpr.lams tele (.bvar 1), VExpr.lams tele (.bvar 0),
      VExpr.foralls tele indApp2⟩
  | _ => none

/-- All `VDefEq` rules synthesized by `decl`. -/
@[expose] def VInductDecl.allDefEqs (decl : VInductDecl) : List VDefEq :=
  decl.iotaDefEqs ++
  decl.kDefEq?.toList ++
  decl.structEtaDefEq?.toList ++
  decl.projRedDefEqs ++
  decl.unitEqDefEq?.toList

/-! ## Environment Extension (`addIndTypes`, `addInduct`) & Well-Formedness (`VInductDecl.WF`) -/

/-- Intermediate environment with only the inductive type formers `I_0..I_{M-1}` added
(used to check constructor field types and return indices). -/
@[expose] def VInductDecl.addIndTypes (decl : VInductDecl) (env : VEnv) : VEnv :=
  decl.types.foldl (fun acc it =>
    acc.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) env

/-- Add all constructors of `decl` to `env`. -/
@[expose] def VInductDecl.addCtors (decl : VInductDecl) (env : VEnv) : VEnv :=
  decl.types.foldl (fun acc it =>
    it.ctors.foldl (fun acc' c =>
      acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc) env

/-- Add all synthesized recursors `I_d.rec` of `decl` to `env`. -/
@[expose] def VInductDecl.addRecs (decl : VInductDecl) (env : VEnv) : VEnv :=
  let rec go (d : Nat) (acc : VEnv) : List VInductType → VEnv
    | [] => acc
    | it :: rest =>
      go (d + 1) (acc.addConstRaw it.name.mkRec ⟨decl.recUvars, decl.recTypeExpr d it⟩) rest
  go 0 env decl.types

/-- Extend `env` with all inductive type formers, constructors, recursors, and `VDefEq`s of
`decl`. -/
@[expose] def VInductDecl.addInduct (decl : VInductDecl) (env : VEnv) : VEnv :=
  let e1 := decl.addIndTypes env
  let e2 := decl.addCtors e1
  let e3 := decl.addRecs e2
  e3.addDefEqList decl.allDefEqs

/-- Well-typedness of index arguments `args` against index telescope `tele` under `params`
(`VExpr.bvars P F`) in context `Γ`. -/
inductive VIndexArgsWF (env : VEnv) (U P F : Nat) (Γ : List VExpr) :
    List VExpr → List VExpr → List VExpr → Prop where
  | nil {prev : List VExpr} :
      VIndexArgsWF env U P F Γ prev [] []
  | cons {prev : List VExpr} {a : VExpr} {as : List VExpr} {J : VExpr} {Js : List VExpr} :
      env.HasType U Γ a (J.instList (VExpr.bvars P F ++ prev)) →
      VIndexArgsWF env U P F Γ (prev ++ [a]) as Js →
      VIndexArgsWF env U P F Γ prev (a :: as) (J :: Js)

/-- Well-typedness, universe constraints, and strict positivity for a constructor's fields. -/
inductive VCtorFieldsWF (decl : VInductDecl) (envInd : VEnv) :
    Nat → List VExpr → List VExpr → List VLevel → Prop where
  | nil {fi : Nat} {Γ : List VExpr} :
      VCtorFieldsWF decl envInd fi Γ [] []
  | cons {fi : Nat} {Γ : List VExpr} {F : VExpr} {Fs : List VExpr}
      {u : VLevel} {us : List VLevel} :
      u.WF decl.uvars →
      (u.LE decl.level ∨ decl.level.IsZero) →
      envInd.HasType decl.uvars Γ F (.sort u) →
      decl.IsPosField fi F →
      VCtorFieldsWF decl envInd (fi + 1) (F :: Γ) Fs us →
      VCtorFieldsWF decl envInd fi Γ (F :: Fs) (u :: us)

/-- Scope and universe well-formedness of all synthesized constants and `VDefEq`s of `decl`. -/
@[expose] def VInductDecl.SynthClosed (decl : VInductDecl) : Prop :=
  (∀ it ∈ decl.types, (decl.indTypeExpr it).WF decl.uvars 0) ∧
  (∀ it ∈ decl.types, ∀ c ∈ it.ctors, (decl.ctorTypeExpr it c).WF decl.uvars 0) ∧
  (∀ (d : Nat) (hd : d < decl.types.length),
    (decl.recTypeExpr d decl.types[d]).WF decl.recUvars 0) ∧
  (∀ df ∈ decl.allDefEqs,
    df.lhs.WF df.uvars 0 ∧ df.rhs.WF df.uvars 0 ∧ df.type.WF df.uvars 0)

/-- Decidable Boolean checker for `VInductDecl.SynthClosed`. -/
@[expose] def VInductDecl.synthClosedBool (decl : VInductDecl) : Bool :=
  decl.types.all (fun it => (decl.indTypeExpr it).wfBool decl.uvars 0) &&
  decl.types.all (fun it => it.ctors.all (fun c => (decl.ctorTypeExpr it c).wfBool decl.uvars 0)) &&
  (List.range decl.types.length).all (fun d =>
    match decl.types[d]? with
    | some it => (decl.recTypeExpr d it).wfBool decl.recUvars 0
    | none => true) &&
  decl.allDefEqs.all (fun df =>
    df.lhs.wfBool df.uvars 0 && df.rhs.wfBool df.uvars 0 && df.type.wfBool df.uvars 0)

/-- Full declarative well-formedness of a mutual non-nested inductive declaration `decl` over `env`,
matching `src/kernel/inductive.cpp` (`check_inductive_types`, `check_constructors`,
`elim_only_at_universe_zero`, `init_K_target`, and recursor synthesis). -/
structure VInductDecl.WF (env : VEnv) (decl : VInductDecl) : Prop where
  nonempty    : decl.types ≠ []
  level_wf    : decl.level.WF decl.uvars
  names_nodup : decl.allDeclaredNames.Nodup
  names_fresh : ∀ nm ∈ decl.allDeclaredNames, env.constants nm = none
  params_wf   : VTelescopeWF env decl.uvars [] decl.params
  indices_wf  : ∀ it ∈ decl.types, VTelescopeWF env decl.uvars decl.params.reverse it.indices
  ctors_wf    : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
    VCtorFieldsWF decl (decl.addIndTypes env) 0 decl.params.reverse c.fields c.fieldSorts ∧
    (∀ idx ∈ c.indices, decl.hasIndOcc idx = false) ∧
    VIndexArgsWF (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
      (c.fields.reverse ++ decl.params.reverse) [] c.indices it.indices
  largeElim_iff : decl.largeElim = true ↔ decl.CanLargeElim
  isK_iff     : decl.isK = true ↔ decl.IsKTarget
  synth_closed : decl.SynthClosed

/-! ## Soundness Lemmas: `synthClosed_of_bool`, `le_addInduct`, `closed_addInduct` -/

theorem VInductDecl.synthClosed_of_bool {decl : VInductDecl}
    (h : decl.synthClosedBool = true) : decl.SynthClosed := by
  unfold synthClosedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro it hit
    exact VExpr.wf_of_wfBool (h1 it hit)
  · intro it hit c hc
    exact VExpr.wf_of_wfBool (h2 it hit c hc)
  · intro d hd
    have hmem : d ∈ List.range decl.types.length := List.mem_range.mpr hd
    have hd' := h3 d hmem
    rw [List.getElem?_eq_getElem hd] at hd'
    exact VExpr.wf_of_wfBool hd'
  · intro df hdf
    have hdf' := h4 df hdf
    exact ⟨VExpr.wf_of_wfBool hdf'.1.1, VExpr.wf_of_wfBool hdf'.1.2, VExpr.wf_of_wfBool hdf'.2⟩

private theorem addConstRaw_preserves_const {env : VEnv} {nm n : VName} {ci c : VConstant}
    (hne : n ≠ nm) (hc : env.constants n = some c) :
    (env.addConstRaw nm ci).constants n = some c := by
  simp [VEnv.addConstRaw, hne, hc]

private theorem addIndTypes_preserves_const (decl : VInductDecl) (env : VEnv)
    {n : VName} {c : VConstant}
    (hfresh : ∀ it ∈ decl.types, n ≠ it.name)
    (hc : env.constants n = some c) :
    (decl.addIndTypes env).constants n = some c := by
  unfold VInductDecl.addIndTypes
  generalize decl.types = ts at hfresh ⊢
  induction ts generalizing env with
  | nil => exact hc
  | cons it rest ih =>
    simp only [List.foldl_cons]
    exact ih (env.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
      (addConstRaw_preserves_const (hfresh it List.mem_cons_self) hc)
      (fun x hx => hfresh x (List.mem_cons_of_mem it hx))

private theorem addCtors_preserves_const (decl : VInductDecl) (env : VEnv)
    {n : VName} {c : VConstant}
    (hfresh : ∀ it ∈ decl.types, ∀ ct ∈ it.ctors, n ≠ ct.name)
    (hc : env.constants n = some c) :
    (decl.addCtors env).constants n = some c := by
  unfold VInductDecl.addCtors
  generalize decl.types = ts at hfresh ⊢
  induction ts generalizing env with
  | nil => exact hc
  | cons it rest ih =>
    simp only [List.foldl_cons]
    apply ih _ _ (fun x hx => hfresh x (List.mem_cons_of_mem it hx))
    have hct := hfresh it List.mem_cons_self
    generalize it.ctors = cs at hct ⊢
    induction cs generalizing env with
    | nil => exact hc
    | cons ct cs' ihc =>
      simp only [List.foldl_cons]
      exact ihc (env.addConstRaw ct.name ⟨decl.uvars, decl.ctorTypeExpr it ct⟩)
        (addConstRaw_preserves_const (hct ct List.mem_cons_self) hc)
        (fun z hz => hct z (List.mem_cons_of_mem ct hz))

private theorem addRecs_preserves_const (decl : VInductDecl) (env : VEnv)
    {n : VName} {c : VConstant}
    (hfresh : ∀ it ∈ decl.types, n ≠ it.name.mkRec)
    (hc : env.constants n = some c) :
    (decl.addRecs env).constants n = some c := by
  unfold VInductDecl.addRecs
  suffices ∀ (d : Nat) (acc : VEnv) (ts : List VInductType),
      (∀ it ∈ ts, n ≠ it.name.mkRec) → acc.constants n = some c →
      (VInductDecl.addRecs.go decl d acc ts).constants n = some c from
    this 0 env decl.types hfresh hc
  intro d acc ts
  induction ts generalizing d acc with
  | nil => intro _ ha; exact ha
  | cons it rest ih =>
    intro hf ha
    exact ih (d + 1) _ (fun x hx => hf x (List.mem_cons_of_mem it hx))
      (addConstRaw_preserves_const (hf it List.mem_cons_self) ha)

private theorem addIndTypes_defeqs (decl : VInductDecl) (env : VEnv) :
    (decl.addIndTypes env).defeqs = env.defeqs := by
  unfold VInductDecl.addIndTypes
  generalize decl.types = ts
  induction ts generalizing env with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem addCtors_defeqs (decl : VInductDecl) (env : VEnv) :
    (decl.addCtors env).defeqs = env.defeqs := by
  unfold VInductDecl.addCtors
  generalize decl.types = ts
  induction ts generalizing env with
  | nil => rfl
  | cons it _ ih =>
    rw [List.foldl_cons, ih]
    generalize it.ctors = cs
    induction cs generalizing env with
    | nil => rfl
    | cons _ _ ihc => exact ihc _

private theorem addRecs_defeqs (decl : VInductDecl) (env : VEnv) :
    (decl.addRecs env).defeqs = env.defeqs := by
  unfold VInductDecl.addRecs
  suffices ∀ (d : Nat) (acc : VEnv) (ts : List VInductType),
      (VInductDecl.addRecs.go decl d acc ts).defeqs = acc.defeqs from
    this 0 env decl.types
  intro d acc ts
  induction ts generalizing d acc with
  | nil => rfl
  | cons _ _ ih => exact ih (d + 1) _

theorem VInductDecl.le_addIndTypes {env : VEnv} {decl : VInductDecl}
    (hwf : decl.WF env) : env.LE (decl.addIndTypes env) := by
  refine ⟨fun n c hc => ?_, fun df hd => by rw [addIndTypes_defeqs]; exact hd⟩
  apply addIndTypes_preserves_const decl env _ hc
  intro it hit heq
  subst heq
  have hmem : it.name ∈ decl.allDeclaredNames := by
    simp only [allDeclaredNames, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨it, hit, rfl⟩)
  rw [hwf.names_fresh it.name hmem] at hc
  cases hc

theorem VInductDecl.le_addInduct {env : VEnv} {decl : VInductDecl}
    (hwf : decl.WF env) : env.LE (decl.addInduct env) := by
  refine ⟨fun n c hc => ?_, fun df hd => ?_⟩
  · have h1 : (decl.addIndTypes env).constants n = some c :=
      (le_addIndTypes hwf).1 n c hc
    have h2 : (decl.addCtors (decl.addIndTypes env)).constants n = some c := by
      apply addCtors_preserves_const decl _ _ h1
      intro it hit ct hct heq
      subst heq
      have hmem : ct.name ∈ decl.allDeclaredNames := by
        simp only [allDeclaredNames, List.mem_append, List.mem_flatMap, List.mem_map]
        exact Or.inl (Or.inr ⟨it, hit, ct, hct, rfl⟩)
      rw [hwf.names_fresh ct.name hmem] at hc
      cases hc
    have h3 : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).constants n = some c := by
      apply addRecs_preserves_const decl _ _ h2
      intro it hit heq
      subst heq
      have hmem : it.name.mkRec ∈ decl.allDeclaredNames := by
        simp only [allDeclaredNames, List.mem_append, List.mem_map]
        exact Or.inr ⟨it, hit, rfl⟩
      rw [hwf.names_fresh it.name.mkRec hmem] at hc
      cases hc
    exact h3
  · simp only [addInduct, VEnv.addDefEqList]
    left
    rw [addRecs_defeqs, addCtors_defeqs, addIndTypes_defeqs]
    exact hd

theorem VInductDecl.closed_addIndTypes {env : VEnv} {decl : VInductDecl}
    (hcl : env.Closed) (hs : decl.SynthClosed) : (decl.addIndTypes env).Closed := by
  unfold VInductDecl.addIndTypes
  have hts := hs.1
  generalize decl.types = ts at hts ⊢
  induction ts generalizing env with
  | nil => exact hcl
  | cons it rest ih =>
    simp only [List.foldl_cons]
    exact ih (VEnv.closed_addConstRaw hcl (hts it List.mem_cons_self))
      (fun x hx => hts x (List.mem_cons_of_mem it hx))

theorem VInductDecl.closed_addInduct {env : VEnv} {decl : VInductDecl}
    (hcl : env.Closed) (hwf : decl.WF env) : (decl.addInduct env).Closed := by
  have hs := hwf.synth_closed
  have h1 : (decl.addIndTypes env).Closed := closed_addIndTypes hcl hs
  have h2 : (decl.addCtors (decl.addIndTypes env)).Closed := by
    unfold VInductDecl.addCtors
    have hct := hs.2.1
    generalize decl.types = ts at hct ⊢
    generalize decl.addIndTypes env = e at h1 ⊢
    induction ts generalizing e with
    | nil => exact h1
    | cons it rest ih =>
      simp only [List.foldl_cons]
      apply ih (fun x hx => hct x (List.mem_cons_of_mem it hx))
      have hit := hct it List.mem_cons_self
      generalize it.ctors = cs at hit ⊢
      induction cs generalizing e with
      | nil => exact h1
      | cons c cs' ihc =>
        simp only [List.foldl_cons]
        exact ihc (e.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
          (VEnv.closed_addConstRaw h1 (hit c List.mem_cons_self))
          (fun x hx => hit x (List.mem_cons_of_mem c hx))
  have h3 : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).Closed := by
    unfold VInductDecl.addRecs
    suffices ∀ (d : Nat) (acc : VEnv) (ts : List VInductType),
        acc.Closed →
        (∀ (k : Nat) (hk : k < ts.length),
          (decl.recTypeExpr (d + k) ts[k]).WF decl.recUvars 0) →
        (VInductDecl.addRecs.go decl d acc ts).Closed by
      apply this 0 _ decl.types h2
      intro k hk
      simpa using hs.2.2.1 k hk
    intro d acc ts
    induction ts generalizing d acc with
    | nil => intro ha _; exact ha
    | cons it rest ih =>
      intro ha hrec
      have h0 : (decl.recTypeExpr d it).WF decl.recUvars 0 := by
        simpa using hrec 0 (Nat.zero_lt_succ rest.length)
      apply ih (d + 1) (acc.addConstRaw it.name.mkRec ⟨decl.recUvars, decl.recTypeExpr d it⟩)
        (VEnv.closed_addConstRaw ha h0)
      intro k hk
      have h := hrec (k + 1) (Nat.succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
  exact VEnv.closed_addDefEqList h3 hs.2.2.2

end

end LeanQbe.T.Examples.LeanKernel.Spec
