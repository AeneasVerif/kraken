module

public import LeanQbe.T.LeanLCNF.Mono.Basic
public import LeanQbe.T.LeanLCNF.Mono.Sem
import LeanQbe.T.LeanLCNF.Sem.PLemmas

/-!
# Verified `ToMono` Monomorphization & Type/Proof Erasure Pass (`LeanLCNF.Mono.ToMono`)

Formalizes Lean 4's `Phase.base → Phase.mono` pass (`src/Lean/Compiler/LCNF/ToMono.lean`):
1. `BVal.wp`, `BWp`, `BModuleOk`, `BModuleOkIdx`, and executable `BEval` for `LcBaseModule`.
2. `toMono`: erases `Type`/`Prop` parameters (`isIrrelevant = true`) and `.type` / masked arguments
   to `.erased`, unwraps `Quot.mk`, normalizes `Nat.zero` / `Nat.succ` and structural `Nat` cases
   to `Nat.decEq` + `Bool` cases + `Nat.sub`, and lowers `Decidable` constructors and cases to
   `Bool` (`uint8`).
3. `toMono_sim` & `toMono_sim_idx` (`<= std3`): proves `BModuleOk Δb m → MModuleOk (eraseEnv Δb)
   (toMono m)` (and measure-indexed `BModuleOkIdx` preservation for recursive modules).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option genSizeOf false
set_option genInjectivity false

public section

namespace LeanQbe.T.LeanLCNF.Mono

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Base-Phase (`Phase.base`) Weakest Precondition & Oracle -/

/-- Evaluate a single `LcBaseArg` in `ρ` (`.type` and `.erased` both denote `PVal.erased`). -/
@[expose] def evalBaseArg (ρ : PValEnv) : LcBaseArg → Option PVal
  | .erased | .type => some .erased
  | .var x => ρ x

/-- Evaluate a list of `LcBaseArg`s in `ρ`. -/
@[expose] def evalBaseArgs (ρ : PValEnv) : List LcBaseArg → Option (List PVal)
  | [] => some []
  | a :: as =>
    Option.casesOn (evalBaseArg ρ a) none fun v =>
      Option.casesOn (evalBaseArgs ρ as) none fun vs => some (v :: vs)

/-- Replace arguments at `true` positions of `erasedMask` with `PVal.erased`. -/
@[expose] def applyBoolMask (ms : List Bool) (vs : List PVal) : List PVal :=
  match vs with
  | [] => []
  | v :: vs =>
    match ms with
    | [] => v :: vs
    | m :: ms =>
      match m with
      | true => .erased :: applyBoolMask ms vs
      | false => v :: applyBoolMask ms vs
termination_by structural vs

/-- Bind `LcBaseParam`s left-to-right, erasing `isIrrelevant = true` parameters to `.erased`. -/
@[expose] def bindBaseParams (ρ : PValEnv) (ps : List LcBaseParam) (vs : List PVal) : PValEnv :=
  match vs with
  | [] => ρ
  | v :: vs =>
    match ps with
    | [] => ρ
    | p :: ps => bindBaseParams (ρ.set p.id (if p.isIrrelevant then .erased else v)) ps vs
termination_by structural vs

/-- Parameter IDs of `List LcBaseParam`. -/
@[expose] def baseParamIds (ps : List LcBaseParam) : List Nat :=
  ps.map (·.id)

/-- Bind `Alt.alt` constructor-parameter binders at `Phase.base`. -/
@[expose] def bindBaseAltParams (ρ : PValEnv) (xv : PVal) (ci : LcCtor)
    (fs : List LcFieldInfo) (ps : List LcBaseParam) : Option PValEnv :=
  Option.casesOn (evalAltFields ci xv fs) none fun fvs =>
    if fvs.length == ps.length then some (bindBaseParams ρ ps fvs) else none

/-- Weakest precondition of `LcBaseVal` bound at type `ty` in `Phase.base`. -/
@[expose] def BVal.wp (ar : PArity) (Δ : PEnv) (F : MFEnv) (ρ : PValEnv) (ty : LcTy)
    (v : LcBaseVal) (K : PPost) (X : PXPost) : Prop :=
  match v with
  | .lit l =>
    match l with
    | .nat n => K (.nat n)
    | .str s => K (.str s)
    | .scalar n => K (.bits ty.width (BitVec.ofNat ty.width n))
  | .erased => K .erased
  | .copy x => Option.casesOn (ρ x) False K
  | .natZero => K (.nat 0)
  | .natSucc a =>
    Option.casesOn (evalBaseArg ρ a) False fun av =>
      match av with
      | .nat n => K (.nat (n + 1))
      | _ => False
  | .decidableCtor b pArg hArg =>
    Option.casesOn (evalBaseArg ρ pArg) False fun _ =>
      Option.casesOn (evalBaseArg ρ hArg) False fun _ => K (PVal.bool b)
  | .quotMk tArg rArg vArg =>
    Option.casesOn (evalBaseArg ρ tArg) False fun _ =>
      Option.casesOn (evalBaseArg ρ rArg) False fun _ =>
        Option.casesOn (evalBaseArg ρ vArg) False K
  | .ctor layout numTypeParams as =>
    Option.casesOn (evalBaseArgs ρ as) False fun vs =>
      if numTypeParams ≤ vs.length then
        Option.casesOn (mkMonoCtor ty layout (vs.drop numTypeParams)) False K
      else False
  | .proj ci fi x => Option.casesOn ((ρ x).bind (evalMonoProj ci fi)) False K
  | .const f mask as =>
    Option.casesOn (evalBaseArgs ρ as) False fun rawVs =>
      let vs := applyBoolMask mask rawVs
      if f == "outOfBounds._redArg" then
        List.casesOn vs False fun dv tl => List.casesOn tl (K dv) fun _ _ => False
      else if pIsPrimName f then
        Option.casesOn (primP f vs)
          (Option.casesOn (ar f) False fun a => if vs.length < a then K (.clo f a vs) else False)
          K
      else
        Option.casesOn (ar f)
          (∃ (P : PPost) (E : PXPost), Δ f vs P E ∧ (∀ r, P r → K r) ∧ (∀ c, E c → X c))
          fun a =>
            if vs.length < a then K (.clo f a vs)
            else if vs.length = a then
              ∃ (P : PPost) (E : PXPost), Δ f vs P E ∧ (∀ r, P r → K r) ∧ (∀ c, E c → X c)
            else if a = 0 then False
            else
              ∃ (P : PPost) (E : PXPost),
                Δ f (vs.take a) P E ∧
                (∀ r, P r → PApply Δ r (vs.drop a) K X) ∧ (∀ c, E c → X c)
  | .fvar f as =>
    Option.casesOn (evalBaseArgs ρ as) False fun vs =>
      Option.casesOn (F f)
        (Option.casesOn (ρ f) False fun fn => if vs.isEmpty then K fn else PApply Δ fn vs K X)
        fun p =>
          let arity := p.1; let Sf := p.2
          if arity = 0 ∨ vs.length < arity then False
          else if vs.length = arity then
            ∃ (P : PPost) (E : PXPost), Sf vs P E ∧ (∀ r, P r → K r) ∧ (∀ c, E c → X c)
          else
            ∃ (P : PPost) (E : PXPost),
              Sf (vs.take arity) P E ∧
              (∀ r, P r → PApply Δ r (vs.drop arity) K X) ∧ (∀ c, E c → X c)

mutual
/-- Total-correctness weakest precondition of `LcBaseCode` at `Phase.base`. -/
@[expose] def BWp (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (c : LcBaseCode) : Prop :=
  match c with
  | .let_ x ty isIrrel v k =>
    BVal.wp ar Δ F ρ ty v
      (fun r =>
        let r' := if isIrrel then .erased else r
        BWp ar Δ (F.erase x) J (ρ.set x r') Q X k)
      X
  | .fun_ f ps _ body k =>
    if ps.isEmpty then False
    else
      let Sf : PSpec := fun as P E =>
        as.length = ps.length ∧
        BWp ar Δ (F.eraseList (baseParamIds ps)) PJEnv.empty (bindBaseParams ρ ps as) P E body
      BWp ar Δ (F.set f (ps.length, Sf)) J (valEnvErase ρ f) Q X k
  | .jp j ps _ body k =>
    ∀ (Jj : List PVal → Prop),
      (∀ as, as.length = ps.length →
        BWp ar Δ (F.eraseList (baseParamIds ps)) (J.set j Jj) (bindBaseParams ρ ps as) Q X body →
        Jj as) →
      BWp ar Δ F (J.set j Jj) ρ Q X k
  | .jmp j as => Option.casesOn (evalBaseArgs ρ as) False (J j)
  | .cases cs =>
    match cs with
    | .data x _ alts =>
      Option.casesOn (ρ x) False fun xv =>
        Option.casesOn xv.tag? False fun tag =>
          BWpCtorAlts ar Δ F J ρ Q X xv tag alts (BWpDfltAlts ar Δ F J ρ Q X alts)
    | .natCases x _ zeroBody succParam succBody =>
      Option.casesOn (ρ x) False fun xv =>
        match xv with
        | .nat 0 => BWp ar Δ F J ρ Q X zeroBody
        | .nat (m + 1) =>
          let v' := if succParam.isIrrelevant then .erased else PVal.nat m
          BWp ar Δ (F.erase succParam.id) J (ρ.set succParam.id v') Q X succBody
        | _ => False
    | .decidableCases x _ fp fb tp tb =>
      Option.casesOn ((ρ x).bind PVal.tag?) False fun tag =>
        Nat.casesOn tag
          (BWp ar Δ (F.erase fp.id) J (ρ.set fp.id .erased) Q X fb)
          fun t1 => Nat.casesOn t1
            (BWp ar Δ (F.erase tp.id) J (ρ.set tp.id .erased) Q X tb)
            fun _ => False
  | .ret a => Option.casesOn (evalBaseArg ρ a) False Q
  | .unreach _ => X panicUnreachable
termination_by structural c

/-- Pass 1 of `BWp` algebraic `cases` dispatch. -/
@[expose] def BWpCtorAlts (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (xv : PVal) (tag : Nat) (alts : List LcBaseAlt) (kDflt : Prop) :
    Prop :=
  match alts with
  | [] => kDflt
  | a :: rest =>
    match a with
    | .alt layout ps b =>
      if layout.ctor.cidx = tag then
        Option.casesOn (bindBaseAltParams ρ xv layout.ctor layout.fields ps) False fun ρ' =>
          BWp ar Δ (F.eraseList (baseParamIds ps)) J ρ' Q X b
      else
        BWpCtorAlts ar Δ F J ρ Q X xv tag rest kDflt
    | .dflt _ => BWpCtorAlts ar Δ F J ρ Q X xv tag rest kDflt
termination_by structural alts

/-- Pass 2 of `BWp` algebraic `cases` dispatch. -/
@[expose] def BWpDfltAlts (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (alts : List LcBaseAlt) : Prop :=
  match alts with
  | [] => False
  | a :: rest =>
    match a with
    | .dflt b => BWp ar Δ F J ρ Q X b
    | .alt _ _ _ => BWpDfltAlts ar Δ F J ρ Q X rest
termination_by structural alts
end

/-- Closed / acyclic `Phase.base` module correctness. -/
@[expose] def BModuleOk (Δ : PEnv) (m : LcBaseModule) : Prop :=
  ∀ d ∈ m.decls, ∀ as Q X,
    as.length = d.params.length → Δ d.name as Q X →
    BWp m.arityOf Δ MFEnv.empty PJEnv.empty (bindBaseParams PValEnv.empty d.params as) Q X d.body

/-- Measure-indexed `Phase.base` module correctness for recursive modules. -/
@[expose] def BModuleOkIdx (Δ : Nat → PEnv) (m : LcBaseModule) : Prop :=
  (∀ k, PEnv.le (Δ k) (Δ (k + 1))) ∧
  ∀ k, ∀ d ∈ m.decls, ∀ as Q X,
    as.length = d.params.length → Δ k d.name as Q X →
    BWp m.arityOf (match k with | 0 => PEnv.bot | k' + 1 => Δ k')
      MFEnv.empty PJEnv.empty (bindBaseParams PValEnv.empty d.params as) Q X d.body

/-- Environment erasure map from `Phase.base` to `Phase.mono`. -/
@[expose] def eraseEnv (Δb : PEnv) : PEnv := Δb

/-! ## 2. `ToMono` Pass Implementation -/

/-- Update the tracked irrelevant-variable set across a single binder `(id, isIrrel)`. -/
@[expose] def updIrrelOne (irrel : List Nat) (id : Nat) (isIrrel : Bool) : List Nat :=
  if isIrrel then id :: irrel else eraseNats irrel [id]

/-- Update the tracked irrelevant-variable set across a parameter list left-to-right. -/
@[expose] def updIrrelParams (irrel : List Nat) (ps : List LcBaseParam) : List Nat :=
  match ps with
  | [] => irrel
  | p :: ps => updIrrelParams (updIrrelOne irrel p.id p.isIrrelevant) ps
termination_by structural ps

/-- Erase a single `LcBaseArg` to `LcArg` given in-scope `irrel` variable IDs. -/
@[expose] def toMonoArg (irrel : List Nat) : LcBaseArg → LcArg
  | .erased | .type => .erased
  | .var x => if irrel.contains x then .erased else .var x

/-- Erase a list of `LcBaseArg`s. -/
@[expose] def toMonoArgs (irrel : List Nat) (as : List LcBaseArg) : List LcArg :=
  as.map (toMonoArg irrel)

/-- Erase `.const` arguments according to `erasedMask` and `irrel` (`argsToMonoWithFnType`). -/
@[expose] def toMonoConstArgs (irrel : List Nat) (ms : List Bool) (as : List LcBaseArg) :
    List LcArg :=
  match ms with
  | [] => toMonoArgs irrel as
  | m :: ms =>
    match as with
    | [] => []
    | a :: as =>
      match m with
      | true => .erased :: toMonoConstArgs irrel ms as
      | false => toMonoArg irrel a :: toMonoConstArgs irrel ms as
termination_by structural ms

/-- Convert an `LcArg` into an `LcMonoVal` alias (`.erased` or `.copy`). -/
@[expose] def monoArgToVal : LcArg → LcMonoVal
  | .erased => .erased
  | .var x => .copy x

/-- Evaluate and discard a list of erased/dropped `LcBaseArg`s into scratch variable `scratchId`. -/
@[expose] def bindDroppedArgs (irrel : List Nat) (scratchId : Nat) :
    List LcBaseArg → LcMonoCode → LcMonoCode
  | [], inner => inner
  | a :: rest, inner =>
    .let_ scratchId .erased (monoArgToVal (toMonoArg irrel a))
      (bindDroppedArgs irrel scratchId rest inner)

/-- Non-recursive monomorphization of one `.let_ x ty isIrrel v k'` node. -/
@[expose] def toMonoLet (irrel : List Nat) (freshId x : Nat) (ty : LcTy) (isIrrel : Bool)
    (v : LcBaseVal) (k' : LcMonoCode) : LcMonoCode :=
  let mTy := if isIrrel then .erased else ty
  match v with
  | .lit l => .let_ x mTy (if isIrrel then .erased else .lit l) k'
  | .erased => .let_ x .erased .erased k'
  | .copy y => .let_ x mTy (if isIrrel || irrel.contains y then .erased else .copy y) k'
  | .natZero => .let_ x mTy (if isIrrel then .erased else .lit (.nat 0)) k'
  | .natSucc a =>
    let bindRes : LcMonoCode :=
      if isIrrel then .let_ x .erased .erased k'
      else .let_ x .tobject (.copy (freshId + 1)) k'
    .let_ freshId .tobject (.lit (.nat 1))
      (.let_ (freshId + 1) .tobject (.const "Nat.add" [toMonoArg irrel a, .var freshId]) bindRes)
  | .decidableCtor b pArg hArg =>
    let mv : LcMonoVal := if isIrrel then .erased else .lit (.scalar (if b then 1 else 0))
    let resTy : LcTy := if isIrrel then .erased else .uint8
    .let_ freshId .erased (monoArgToVal (toMonoArg irrel pArg))
      (.let_ freshId .erased (monoArgToVal (toMonoArg irrel hArg))
        (.let_ x resTy mv k'))
  | .quotMk tArg rArg vArg =>
    let mv : LcMonoVal := if isIrrel then .erased else monoArgToVal (toMonoArg irrel vArg)
    .let_ freshId .erased (monoArgToVal (toMonoArg irrel tArg))
      (.let_ freshId .erased (monoArgToVal (toMonoArg irrel rArg))
        (.let_ x mTy mv k'))
  | .ctor layout numParams as =>
    if numParams ≤ as.length then
      let fieldArgs := toMonoArgs irrel (as.drop numParams)
      if isIrrel then
        bindDroppedArgs irrel freshId (as.take numParams)
          (.let_ freshId ty (.ctor layout fieldArgs) (.let_ x .erased .erased k'))
      else
        bindDroppedArgs irrel freshId (as.take numParams)
          (.let_ x mTy (.ctor layout fieldArgs) k')
    else
      .fun_ freshId [] .erased (.unreach .erased) (.unreach mTy)
  | .proj ci fi y =>
    if irrel.contains y then
      .let_ freshId .erased .erased
        (.let_ (freshId + 1) ty (.proj ci fi freshId)
          (.let_ x mTy (if isIrrel then .erased else .copy (freshId + 1)) k'))
    else if isIrrel then
      .let_ freshId ty (.proj ci fi y) (.let_ x .erased .erased k')
    else
      .let_ x mTy (.proj ci fi y) k'
  | .const f mask as =>
    let mas := toMonoConstArgs irrel mask as
    if isIrrel then .let_ freshId ty (.const f mas) (.let_ x .erased .erased k')
    else .let_ x mTy (.const f mas) k'
  | .fvar f as =>
    let mas := toMonoArgs irrel as
    if irrel.contains f then
      .let_ freshId .erased .erased
        (.let_ (freshId + 1) ty (.fvar freshId mas)
          (.let_ x mTy (if isIrrel then .erased else .copy (freshId + 1)) k'))
    else if isIrrel then
      .let_ freshId ty (.fvar f mas) (.let_ x .erased .erased k')
    else
      .let_ x mTy (.fvar f mas) k'

/-- Non-recursive monomorphization of `.cases (.natCases ...)`. -/
@[expose] def toMonoNatCases (irrel : List Nat) (freshId x : Nat) (retTy : LcTy)
    (sp : LcBaseParam) (zeroK succK : LcMonoCode) : LcMonoCode :=
  if irrel.contains x then
    .fun_ freshId [] .erased (.unreach .erased) (.unreach retTy)
  else
    let bindSucc : LcMonoCode :=
      if sp.isIrrelevant then .let_ sp.id .erased .erased succK
      else
        .let_ (freshId + 2) .tobject (.lit (.nat 1))
          (.let_ sp.id .tobject (.const "Nat.sub" [.var x, .var (freshId + 2)]) succK)
    .let_ freshId .tobject (.lit (.nat 0))
      (.let_ (freshId + 1) .uint8 (.const "Nat.decEq" [.var x, .var freshId])
        (.cases (freshId + 1) retTy
          [ .alt boolTrueLayout [] zeroK, .alt boolFalseLayout [] bindSucc ]))

/-- Non-recursive monomorphization of `.cases (.decidableCases ...)`. -/
@[expose] def toMonoDecCases (irrel : List Nat) (freshId x : Nat) (retTy : LcTy)
    (fpId tpId : Nat) (fbK tbK : LcMonoCode) : LcMonoCode :=
  let mkCases (dx : Nat) : LcMonoCode :=
    .cases dx retTy
      [ .alt boolFalseLayout [] (.let_ fpId .erased .erased fbK),
        .alt boolTrueLayout [] (.let_ tpId .erased .erased tbK) ]
  if irrel.contains x then .let_ freshId .erased .erased (mkCases freshId) else mkCases x

mutual
/-- Monomorphize `LcBaseCode` under irrelevant-binder set `irrel` and fixed scratch base
`freshId > code.maxId` (`freshId`, `freshId + 1`, `freshId + 2` are strictly fresh temps). -/
@[expose] def toMonoCode (irrel : List Nat) (freshId : Nat) (c : LcBaseCode) : LcMonoCode :=
  match c with
  | .let_ x ty isIrrel v k =>
    toMonoLet irrel freshId x ty isIrrel v (toMonoCode (updIrrelOne irrel x isIrrel) freshId k)
  | .fun_ f ps retTy body k =>
    .fun_ f (ps.map (·.toMonoParam)) retTy
      (toMonoCode (updIrrelParams irrel ps) freshId body)
      (toMonoCode (eraseNats irrel [f]) freshId k)
  | .jp j ps retTy body k =>
    .jp j (ps.map (·.toMonoParam)) retTy
      (toMonoCode (updIrrelParams irrel ps) freshId body)
      (toMonoCode irrel freshId k)
  | .jmp j as => .jmp j (toMonoArgs irrel as)
  | .cases cs =>
    match cs with
    | .data x retTy alts =>
      if irrel.contains x then
        .let_ freshId .erased .erased (.cases freshId retTy (toMonoAlts irrel freshId alts))
      else
        .cases x retTy (toMonoAlts irrel freshId alts)
    | .natCases x retTy zeroBody sp succBody =>
      toMonoNatCases irrel freshId x retTy sp
        (toMonoCode irrel freshId zeroBody)
        (toMonoCode (updIrrelOne irrel sp.id sp.isIrrelevant) freshId succBody)
    | .decidableCases x retTy fp fb tp tb =>
      toMonoDecCases irrel freshId x retTy fp.id tp.id
        (toMonoCode (updIrrelOne irrel fp.id true) freshId fb)
        (toMonoCode (updIrrelOne irrel tp.id true) freshId tb)
  | .ret a => .ret (toMonoArg irrel a)
  | .unreach ty => .unreach ty
termination_by structural c

/-- Monomorphize a list of `LcBaseAlt`s. -/
@[expose] def toMonoAlts (irrel : List Nat) (freshId : Nat) (alts : List LcBaseAlt) :
    List LcMonoAlt :=
  match alts with
  | [] => []
  | a :: rest =>
    match a with
    | .alt layout ps b =>
      .alt layout (ps.map (·.toMonoParam)) (toMonoCode (updIrrelParams irrel ps) freshId b) ::
        toMonoAlts irrel freshId rest
    | .dflt b => .dflt (toMonoCode irrel freshId b) :: toMonoAlts irrel freshId rest
termination_by structural alts
end

/-- Monomorphize one `LcBaseDecl`. -/
@[expose] def toMonoDecl (d : LcBaseDecl) : LcMonoDecl :=
  { name := d.name
    params := d.params.map (·.toMonoParam)
    retTy := d.retTy
    body := toMonoCode (updIrrelParams [] d.params) (d.maxId + 1) d.body
    inline := d.inline }

/-- Top-level `ToMono` pass (`Phase.base → Phase.mono`). -/
@[expose] def toMono (m : LcBaseModule) : LcMonoModule :=
  { name := m.name
    roots := m.roots
    decls := m.decls.map toMonoDecl
    externs := m.externs
    snaps := m.snaps }

/-! ## 3. Simulation Invariant & Compact Environment Helpers -/

/-- Simulation relation between `Phase.base` `(F_b, ρ_b)` and `Phase.mono` `(F_m, ρ_m)` below
the fixed scratch high-water mark `freshId`. -/
private structure ToMonoEnvSim (irrel : List Nat) (freshId : Nat)
    (F_b : MFEnv) (ρ_b : PValEnv) (F_m : MFEnv) (ρ_m : PValEnv) : Prop where
  irrel_val : ∀ x, x < freshId → irrel.contains x = true → ρ_b x = some .erased ∧ F_b x = none
  rel_val   : ∀ x, x < freshId → irrel.contains x = false → ρ_m x = ρ_b x
  funs_le   : ∀ f, f < freshId → MFOptLe (F_b f) (F_m f)

private theorem pvalSet_self (ρ : PValEnv) (x : Nat) (v : PVal) : (ρ.set x v) x = some v := by
  dsimp only [PValEnv.set]; exact ite_eq_left rfl

private theorem pvalSet_ne (ρ : PValEnv) {x y : Nat} (v : PVal) (h : y ≠ x) :
    (ρ.set x v) y = ρ y := by
  dsimp only [PValEnv.set]; exact ite_eq_right h

private theorem mfSet_self (F : MFEnv) (x : Nat) (v : Nat × PSpec) : (F.set x v) x = some v := by
  dsimp only [MFEnv.set]; exact ite_eq_left rfl

private theorem mfSet_ne (F : MFEnv) {x y : Nat} (v : Nat × PSpec) (h : y ≠ x) :
    (F.set x v) y = F y := by
  dsimp only [MFEnv.set]; exact ite_eq_right h

private theorem nat_max_lt_left {a b c : Nat} (h : Nat.max a b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_max_left ..) h

private theorem nat_max_lt_right {a b c : Nat} (h : Nat.max a b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_max_right ..) h

private theorem toMonoEnvSim_set_fresh {irrel : List Nat} {freshId fid : Nat}
    {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv} {v : PVal}
    (hge : freshId ≤ fid) (h : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m) :
    ToMonoEnvSim irrel freshId F_b ρ_b (F_m.erase fid) (ρ_m.set fid v) where
  irrel_val := h.irrel_val
  rel_val := fun x hx hc => by
    rw [pvalSet_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hge))]
    exact h.rel_val x hx hc
  funs_le := fun f hf => by
    rw [MFEnv.erase_ne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hf hge))]
    exact h.funs_le f hf

private theorem contains_eraseNats_single (irrel : List Nat) (x u : Nat) :
    (eraseNats irrel [x]).contains u = (if u = x then false else irrel.contains u) := by
  by_cases hux : u = x
  · subst hux; rw [ite_eq_left rfl]
    cases hc : (eraseNats irrel [u]).contains u with
    | false => rfl
    | true =>
      have hne := (mem_eraseNats_iff.mp (List.contains_iff_mem.mp hc)).2
      rw [List.contains_iff_mem.mpr (List.mem_cons_self ..)] at hne; exact nomatch hne
  · rw [ite_eq_right hux]
    cases hc1 : (eraseNats irrel [x]).contains u with
    | true =>
      exact (List.contains_iff_mem.mpr (mem_eraseNats_iff.mp (List.contains_iff_mem.mp hc1)).1).symm
    | false =>
      cases hc2 : irrel.contains u with
      | false => rfl
      | true =>
        have hnot : u ∉ ([x] : List Nat) := fun hm => hux (List.mem_singleton.mp hm)
        have htr := List.contains_iff_mem.mpr
          (mem_eraseNats_of_not_mem (List.contains_iff_mem.mp hc2) hnot)
        rw [htr] at hc1; exact nomatch hc1

private theorem contains_updIrrelOne (irrel : List Nat) (x : Nat) (isIrrel : Bool) (u : Nat) :
    (updIrrelOne irrel x isIrrel).contains u = (if u = x then isIrrel else irrel.contains u) := by
  dsimp only [updIrrelOne]
  cases isIrrel with
  | true =>
    rw [ite_eq_left rfl]
    by_cases hux : u = x
    · subst hux; rw [ite_eq_left rfl]; exact List.contains_iff_mem.mpr (List.mem_cons_self ..)
    · rw [ite_eq_right hux]
      cases hc : (x :: irrel).contains u with
      | true =>
        rcases List.mem_cons.mp (List.contains_iff_mem.mp hc) with rfl | hm
        · exact False.elim (hux rfl)
        · exact (List.contains_iff_mem.mpr hm).symm
      | false =>
        cases hc2 : irrel.contains u with
        | false => rfl
        | true =>
          have htr := List.contains_iff_mem.mpr
            (List.mem_cons_of_mem x (List.contains_iff_mem.mp hc2))
          rw [htr] at hc; exact nomatch hc
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact contains_eraseNats_single irrel x u

private theorem toMonoEnvSim_bind_let {irrel : List Nat} {freshId x : Nat} {isIrrel : Bool}
    {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv} {rb rm : PVal}
    (hr : isIrrel = false → rm = rb)
    (h : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m) :
    ToMonoEnvSim (updIrrelOne irrel x isIrrel) freshId
      (F_b.erase x) (ρ_b.set x (if isIrrel then .erased else rb))
      (F_m.erase x) (ρ_m.set x rm) where
  irrel_val := fun u hu hc => by
    rw [contains_updIrrelOne] at hc
    by_cases hux : u = x
    · subst hux; rw [ite_eq_left rfl] at hc; subst hc
      rw [ite_eq_left rfl, pvalSet_self, MFEnv.erase_eq_none]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hux] at hc
      rw [pvalSet_ne _ _ hux, MFEnv.erase_ne _ hux]
      exact h.irrel_val u hu hc
  rel_val := fun u hu hc => by
    rw [contains_updIrrelOne] at hc
    by_cases hux : u = x
    · subst hux; rw [ite_eq_left rfl] at hc
      rw [hc, ite_eq_right Bool.false_ne_true, pvalSet_self, pvalSet_self, hr hc]
    · rw [ite_eq_right hux] at hc
      rw [pvalSet_ne _ _ hux, pvalSet_ne _ _ hux]
      exact h.rel_val u hu hc
  funs_le := fun f hf => by
    by_cases hfx : f = x
    · subst hfx; rw [MFEnv.erase_eq_none, MFEnv.erase_eq_none]; trivial
    · rw [MFEnv.erase_ne _ hfx, MFEnv.erase_ne _ hfx]; exact h.funs_le f hf

private theorem toMonoEnvSim_bind_params :
    ∀ (ps : List LcBaseParam) (vs : List PVal) {irrel : List Nat} {freshId : Nat}
      {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv},
      vs.length = ps.length →
      ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m →
      ToMonoEnvSim (updIrrelParams irrel ps) freshId
        (F_b.eraseList (baseParamIds ps)) (bindBaseParams ρ_b ps vs)
        (F_m.eraseList (paramIds (ps.map (·.toMonoParam))))
        (ρ_m.bindAll (ps.map (·.toMonoParam)) vs)
  | [], [], _, _, _, _, _, _, _, h => h
  | _ :: ps, _ :: vs, _, _, _, _, _, _, hlen, h =>
    toMonoEnvSim_bind_params ps vs (Nat.succ.inj hlen) (toMonoEnvSim_bind_let (fun _ => rfl) h)

private theorem toMonoEnvSim_empty (freshId : Nat) :
    ToMonoEnvSim [] freshId MFEnv.empty PValEnv.empty MFEnv.empty PValEnv.empty where
  irrel_val := fun _ _ hc => nomatch hc
  rel_val := fun _ _ _ => rfl
  funs_le := fun _ _ => trivial

private theorem evalMonoArg_sim {irrel : List Nat} {freshId : Nat}
    {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv}
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (a : LcBaseArg) (ha : a.maxId < freshId) :
    ρ_m.evalArg (toMonoArg irrel a) = evalBaseArg ρ_b a := by
  cases a with
  | erased | type => rfl
  | var x =>
    dsimp only [LcBaseArg.maxId, toMonoArg, evalBaseArg] at ha ⊢
    cases hc : irrel.contains x with
    | true => rw [ite_eq_left rfl]; exact (hsim.irrel_val x ha hc).1.symm
    | false => rw [ite_eq_right Bool.false_ne_true]; exact hsim.rel_val x ha hc

private theorem evalMonoArgs_sim {irrel : List Nat} {freshId : Nat}
    {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv}
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m) :
    ∀ (as : List LcBaseArg), LcBaseArg.maxIdList as < freshId →
      ρ_m.evalArgs (toMonoArgs irrel as) = evalBaseArgs ρ_b as
  | [], _ => rfl
  | a :: as, ha => by
    dsimp only [LcBaseArg.maxIdList] at ha
    have ih := evalMonoArgs_sim hsim as (nat_max_lt_right ha)
    dsimp only [toMonoArgs, List.map, PValEnv.evalArgs, evalBaseArgs] at ih ⊢
    rw [evalMonoArg_sim hsim a (nat_max_lt_left ha), ih]
    cases evalBaseArg ρ_b a <;> cases evalBaseArgs ρ_b as <;> rfl

private theorem evalBaseArgs_cons_some {ρ : PValEnv} {a : LcBaseArg} {as : List LcBaseArg}
    {vs : List PVal} (h : evalBaseArgs ρ (a :: as) = some vs) :
    ∃ va vrest, evalBaseArg ρ a = some va ∧ evalBaseArgs ρ as = some vrest ∧ vs = va :: vrest := by
  dsimp only [evalBaseArgs] at h
  cases h1 : evalBaseArg ρ a with
  | none => rw [h1] at h; exact nomatch h
  | some va =>
    rw [h1] at h
    cases h2 : evalBaseArgs ρ as with
    | none => rw [h2] at h; exact nomatch h
    | some vrest =>
      rw [h2] at h; exact ⟨va, vrest, rfl, rfl, (Option.some.inj h).symm⟩

private theorem evalBaseArgs_length {ρ : PValEnv} :
    ∀ {as : List LcBaseArg} {vs : List PVal}, evalBaseArgs ρ as = some vs → vs.length = as.length
  | [], _, h => by cases Option.some.inj h; rfl
  | _ :: rest, _, h => by
    rcases evalBaseArgs_cons_some h with ⟨_, _, _, h2, rfl⟩
    exact congrArg Nat.succ (evalBaseArgs_length h2)

private theorem evalMonoConstArgs_sim {irrel : List Nat} {freshId : Nat}
    {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv}
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m) :
    ∀ (mask : List Bool) (as : List LcBaseArg) (rawVs : List PVal),
      LcBaseArg.maxIdList as < freshId →
      evalBaseArgs ρ_b as = some rawVs →
      ρ_m.evalArgs (toMonoConstArgs irrel mask as) = some (applyBoolMask mask rawVs)
  | [], as, rawVs, ha, hev => by
    dsimp only [toMonoConstArgs]; rw [evalMonoArgs_sim hsim as ha]; cases rawVs <;> exact hev
  | _ :: _, [], _, _, hev => by cases Option.some.inj hev; rfl
  | m :: ms, a :: as, _, ha, hev => by
    dsimp only [LcBaseArg.maxIdList] at ha
    rcases evalBaseArgs_cons_some hev with ⟨va, vrest, h1, h2, rfl⟩
    have ih := evalMonoConstArgs_sim hsim ms as vrest (nat_max_lt_right ha) h2
    cases m with
    | true =>
      dsimp only [toMonoConstArgs, PValEnv.evalArgs, PValEnv.evalArg, applyBoolMask]; rw [ih]
    | false =>
      dsimp only [toMonoConstArgs, PValEnv.evalArgs, applyBoolMask]
      rw [evalMonoArg_sim hsim a (nat_max_lt_left ha), h1, ih]

private theorem monoArgToVal_wp {ar : PArity} {Δ : PEnv} {F : MFEnv} {ρ : PValEnv}
    {ty : LcTy} {ma : LcArg} {K : PPost} {X : PXPost} {v : PVal}
    (hev : ρ.evalArg ma = some v) (hK : K v) :
    MVal.wp ar Δ F ρ ty (monoArgToVal ma) K X := by
  cases ma with
  | erased => cases Option.some.inj hev; exact hK
  | var _ => dsimp only [PValEnv.evalArg, monoArgToVal, MVal.wp] at hev ⊢; rw [hev]; exact hK

private theorem maxIdList_take_le :
    ∀ (n : Nat) (as : List LcBaseArg), LcBaseArg.maxIdList (as.take n) ≤ LcBaseArg.maxIdList as
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.zero_le _
  | k + 1, _ :: rest =>
    Nat.max_le.mpr
      ⟨Nat.le_max_left .., Nat.le_trans (maxIdList_take_le k rest) (Nat.le_max_right ..)⟩

private theorem maxIdList_drop_le :
    ∀ (n : Nat) (as : List LcBaseArg), LcBaseArg.maxIdList (as.drop n) ≤ LcBaseArg.maxIdList as
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.zero_le _
  | k + 1, _ :: rest => Nat.le_trans (maxIdList_drop_le k rest) (Nat.le_max_right ..)

private theorem evalBaseArgs_take :
    ∀ (n : Nat) (as : List LcBaseArg) (vs : List PVal) (ρ : PValEnv),
      evalBaseArgs ρ as = some vs → evalBaseArgs ρ (as.take n) = some (vs.take n)
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, hev => by cases Option.some.inj hev; rfl
  | k + 1, _ :: rest, _, ρ, hev => by
    rcases evalBaseArgs_cons_some hev with ⟨_, vrest, h1, h2, rfl⟩
    dsimp only [List.take, evalBaseArgs]
    rw [h1, evalBaseArgs_take k rest vrest ρ h2]

private theorem evalBaseArgs_drop :
    ∀ (n : Nat) (as : List LcBaseArg) (vs : List PVal) (ρ : PValEnv),
      evalBaseArgs ρ as = some vs → evalBaseArgs ρ (as.drop n) = some (vs.drop n)
  | 0, _, _, _, hev => hev
  | _ + 1, [], _, _, hev => by cases Option.some.inj hev; rfl
  | k + 1, _ :: rest, _, ρ, hev => by
    rcases evalBaseArgs_cons_some hev with ⟨_, vrest, _, h2, rfl⟩
    exact evalBaseArgs_drop k rest vrest ρ h2

private theorem bindDroppedArgs_mwp {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId : Nat} {F_b : MFEnv} {ρ_b : PValEnv} {inner : LcMonoCode} :
    ∀ (args : List LcBaseArg) (vs : List PVal) (F_m : MFEnv) (ρ_m : PValEnv),
      ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m →
      LcBaseArg.maxIdList args < freshId →
      evalBaseArgs ρ_b args = some vs →
      (∀ F_m' ρ_m',
        ToMonoEnvSim irrel freshId F_b ρ_b F_m' ρ_m' →
        MWp ar Δ F_m' J ρ_m' Q X inner) →
      MWp ar Δ F_m J ρ_m Q X (bindDroppedArgs irrel freshId args inner)
  | [], _, F_m, ρ_m, hsim, _, _, hinner => hinner F_m ρ_m hsim
  | a :: rest, _, F_m, ρ_m, hsim, hmax, hev, hinner => by
    dsimp only [LcBaseArg.maxIdList] at hmax
    rcases evalBaseArgs_cons_some hev with ⟨va, vrest, h1, h2, _⟩
    dsimp only [bindDroppedArgs, MWp]
    have hma : ρ_m.evalArg (toMonoArg irrel a) = some va := by
      rw [evalMonoArg_sim hsim a (nat_max_lt_left hmax)]; exact h1
    refine monoArgToVal_wp hma ?_
    exact bindDroppedArgs_mwp rest vrest (F_m.erase freshId) (ρ_m.set freshId va)
      (toMonoEnvSim_set_fresh (Nat.le_refl freshId) hsim) (nat_max_lt_right hmax) h2 hinner

private theorem prim2_const_mwp {ar : PArity} {Δ : PEnv} {F_m : MFEnv} {ρ_m : PValEnv}
    {ty : LcTy} {f : String} {a1 a2 : LcArg} {v1 v2 res : PVal} {K : PPost} {X : PXPost}
    (ha1 : ρ_m.evalArg a1 = some v1) (ha2 : ρ_m.evalArg a2 = some v2)
    (hnoob : ¬ ((f == "outOfBounds._redArg") = true))
    (hprim : pIsPrimName f = true) (hpr : primP f [v1, v2] = some res) (hK : K res) :
    MVal.wp ar Δ F_m ρ_m ty (.const f [a1, a2]) K X := by
  dsimp only [MVal.wp, PValEnv.evalArgs]
  rw [ha1, ha2]; dsimp only
  rw [ite_eq_right hnoob, ite_eq_left hprim, hpr]; exact hK

private theorem const_call_wp_sim {ar : PArity} {Δ : PEnv} {F_m : MFEnv} {ρ_m : PValEnv}
    {ty : LcTy} {f : String} {mas : List LcArg} {vs : List PVal}
    {K₁ K₂ : PPost} {X : PXPost}
    (h : if f == "outOfBounds._redArg" then
           List.casesOn vs False fun dv tl => List.casesOn tl (K₁ dv) fun _ _ => False
         else if pIsPrimName f then
           Option.casesOn (primP f vs)
             (Option.casesOn (ar f) False fun a =>
               if vs.length < a then K₁ (.clo f a vs) else False)
             K₁
         else
           Option.casesOn (ar f)
             (∃ P E, Δ f vs P E ∧ (∀ r, P r → K₁ r) ∧ (∀ c, E c → X c))
             fun a =>
               if vs.length < a then K₁ (.clo f a vs)
               else if vs.length = a then
                 ∃ P E, Δ f vs P E ∧ (∀ r, P r → K₁ r) ∧ (∀ c, E c → X c)
               else if a = 0 then False
               else
                 ∃ P E, Δ f (vs.take a) P E ∧
                   (∀ r, P r → PApply Δ r (vs.drop a) K₁ X) ∧ (∀ c, E c → X c))
    (hmas : ρ_m.evalArgs mas = some vs) (hK : ∀ r, K₁ r → K₂ r) :
    MVal.wp ar Δ F_m ρ_m ty (.const f mas) K₂ X :=
  MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
    (fun u _ => MFOptLe.refl (F_m u)) (fun _ _ => rfl) hK (fun _ hc => hc)
    (by
      dsimp only [MVal.wp]; rw [hmas]; dsimp only
      by_cases ho : (f == "outOfBounds._redArg") = true
      · rw [ite_eq_left ho] at h ⊢; rcases vs with _ | ⟨_, _ | _⟩ <;> exact h
      · rw [ite_eq_right ho] at h ⊢
        by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp] at h ⊢
          cases hpr : primP f vs with
          | some _ => rw [hpr] at h; exact h
          | none => rw [hpr] at h; cases har : ar f <;> rw [har] at h <;> exact h
        · rw [ite_eq_right hp] at h ⊢; cases har : ar f <;> rw [har] at h <;> exact h)

private theorem fvar_call_wp_sim {ar : PArity} {Δ : PEnv} {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    {ty : LcTy} {f : Nat} {mas : List LcArg} {vs : List PVal}
    {K₁ K₂ : PPost} {X : PXPost}
    (hmas : ρ_m.evalArgs mas = some vs) (hF : MFOptLe (F_b f) (F_m f))
    (hρ : ρ_m f = ρ_b f) (hK : ∀ r, K₁ r → K₂ r)
    (h : Option.casesOn (F_b f)
           (Option.casesOn (ρ_b f) False fun fn =>
             if vs.isEmpty then K₁ fn else PApply Δ fn vs K₁ X)
           fun p =>
             if p.1 = 0 ∨ vs.length < p.1 then False
             else if vs.length = p.1 then
               ∃ P E, p.2 vs P E ∧ (∀ r, P r → K₁ r) ∧ (∀ c, E c → X c)
             else
               ∃ P E, p.2 (vs.take p.1) P E ∧
                 (∀ r, P r → PApply Δ r (vs.drop p.1) K₁ X) ∧ (∀ c, E c → X c)) :
    MVal.wp ar Δ F_m ρ_m ty (.fvar f mas) K₂ X := by
  dsimp only [MVal.wp]; rw [hmas]; dsimp only
  cases hf1 : F_b f with
  | some p1 =>
    rw [hf1] at h hF
    cases hf2 : F_m f with
    | none => rw [hf2] at hF; exact False.elim hF
    | some p2 =>
      rw [hf2] at hF; rcases p1 with ⟨a1, S1⟩; rcases p2 with ⟨a2, S2⟩
      rcases hF with ⟨rfl, hSle⟩; dsimp only at h ⊢
      by_cases hbad : a1 = 0 ∨ vs.length < a1
      · rw [ite_eq_left hbad] at h; exact False.elim h
      · rw [ite_eq_right hbad] at h ⊢
        by_cases heq : vs.length = a1
        · rw [ite_eq_left heq] at h ⊢
          rcases h with ⟨P, E, hS, hP, hE⟩
          exact ⟨P, E, hSle vs P E hS, fun r hr => hK r (hP r hr), hE⟩
        · rw [ite_eq_right heq] at h ⊢
          rcases h with ⟨P, E, hS, hP, hE⟩
          exact ⟨P, E, hSle (vs.take a1) P E hS,
            fun r hr => PApply_conseq (PEnv.le_refl Δ) hK (fun _ hc => hc) r
              (vs.drop a1) (hP r hr), hE⟩
  | none =>
    rw [hf1] at h hF
    cases hf2 : F_m f with
    | some _ => rw [hf2] at hF; exact False.elim hF
    | none =>
      dsimp only at h ⊢; rw [hρ]
      cases hrf : ρ_b f with
      | none => rw [hrf] at h; exact False.elim h
      | some fn =>
        rw [hrf] at h; dsimp only at h ⊢
        by_cases hemp : vs.isEmpty = true
        · rw [ite_eq_left hemp] at h ⊢; exact hK fn h
        · rw [ite_eq_right hemp] at h ⊢
          exact PApply_conseq (PEnv.le_refl Δ) hK (fun _ hc => hc) fn vs h

/-! ## 4. Factored `toMonoLet` Simulation Helpers -/

private theorem letBind_copy_irrel {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x fid : Nat} {ty : LcTy} {isIrrel : Bool} {k' : LcMonoCode}
    {K_b : PPost} {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv} {r : PVal}
    (hge : freshId ≤ fid) (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihk : ∀ F_m' ρ_m' r',
      ToMonoEnvSim (updIrrelOne irrel x isIrrel) freshId
        (F_b.erase x) (ρ_b.set x (if isIrrel then .erased else r')) F_m' ρ_m' →
      K_b r' → MWp ar Δ F_m' J ρ_m' Q X k')
    (hk : K_b r) :
    MWp ar Δ (F_m.erase fid) J (ρ_m.set fid r) Q X
      (.let_ x (if isIrrel then .erased else ty) (if isIrrel then .erased else .copy fid) k') := by
  have hsim1 := toMonoEnvSim_set_fresh (v := r) hge hsim
  cases isIrrel with
  | true =>
    dsimp only [MWp]; rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [MVal.wp]
    exact ihk _ _ r (toMonoEnvSim_bind_let (fun h0 => nomatch h0) hsim1) hk
  | false =>
    dsimp only [MWp]; rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    dsimp only [MVal.wp]; rw [pvalSet_self]
    exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim1) hk

private theorem letBind_erased_fresh {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x : Nat} {isIrrel : Bool} {k' : LcMonoCode} {K_b : PPost}
    {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv} {r : PVal}
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihk : ∀ F_m' ρ_m' r',
      ToMonoEnvSim (updIrrelOne irrel x isIrrel) freshId
        (F_b.erase x) (ρ_b.set x (if isIrrel then .erased else r')) F_m' ρ_m' →
      K_b r' → MWp ar Δ F_m' J ρ_m' Q X k')
    (hk : K_b r) :
    isIrrel = true →
    MWp ar Δ (F_m.erase freshId) J (ρ_m.set freshId r) Q X (.let_ x .erased .erased k') :=
  fun hir => by
    subst hir; dsimp only [MWp, MVal.wp]
    exact ihk _ _ r (toMonoEnvSim_bind_let (fun h0 => nomatch h0)
      (toMonoEnvSim_set_fresh (Nat.le_refl freshId) hsim)) hk

private theorem toMonoLet_natSucc_sim {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x : Nat} {ty : LcTy} {isIrrel : Bool} {a : LcBaseArg}
    {k' : LcMonoCode} {K_b : PPost} {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    (hv : a.maxId < freshId) (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihk : ∀ F_m' ρ_m' r,
      ToMonoEnvSim (updIrrelOne irrel x isIrrel) freshId
        (F_b.erase x) (ρ_b.set x (if isIrrel then .erased else r)) F_m' ρ_m' →
      K_b r → MWp ar Δ F_m' J ρ_m' Q X k')
    (h : BVal.wp ar Δ F_b ρ_b ty (.natSucc a) K_b X) :
    MWp ar Δ F_m J ρ_m Q X (toMonoLet irrel freshId x ty isIrrel (.natSucc a) k') := by
  dsimp only [BVal.wp] at h
  cases ha : evalBaseArg ρ_b a with
  | none => rw [ha] at h; exact False.elim h
  | some av =>
    rw [ha] at h
    cases av with
    | nat n =>
      dsimp only [toMonoLet, MWp]
      have hsim1 := toMonoEnvSim_set_fresh (v := .nat 1) (Nat.le_refl freshId) hsim
      have hma : (ρ_m.set freshId (.nat 1)).evalArg (toMonoArg irrel a) = some (.nat n) := by
        rw [evalMonoArg_sim hsim1 a hv]; exact ha
      have h1 : (ρ_m.set freshId (.nat 1)).evalArg (.var freshId) = some (.nat 1) :=
        pvalSet_self _ _ _
      dsimp only [MVal.wp]
      refine prim2_const_mwp (F_m := F_m.erase freshId) (ty := .tobject)
        hma h1 (by decide) rfl rfl ?_
      have hsim2 := toMonoEnvSim_set_fresh (v := .nat (n + 1)) (Nat.le_succ freshId) hsim1
      cases isIrrel with
      | true =>
        rw [ite_eq_left rfl]; dsimp only [MWp, MVal.wp]
        exact ihk _ _ (.nat (n + 1)) (toMonoEnvSim_bind_let (fun h0 => nomatch h0) hsim2) h
      | false =>
        rw [ite_eq_right Bool.false_ne_true]; dsimp only [MWp, MVal.wp]; rw [pvalSet_self]
        exact ihk _ _ (.nat (n + 1)) (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) h
    | _ => exact False.elim h

private theorem toMonoLet_ctor_sim {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x numParams : Nat} {ty : LcTy} {isIrrel : Bool}
    {layout : LcCtorLayout} {as : List LcBaseArg} {k' : LcMonoCode} {K_b : PPost}
    {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    (hv : LcBaseArg.maxIdList as < freshId) (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihk : ∀ F_m' ρ_m' r,
      ToMonoEnvSim (updIrrelOne irrel x isIrrel) freshId
        (F_b.erase x) (ρ_b.set x (if isIrrel then .erased else r)) F_m' ρ_m' →
      K_b r → MWp ar Δ F_m' J ρ_m' Q X k')
    (h : BVal.wp ar Δ F_b ρ_b ty (.ctor layout numParams as) K_b X) :
    MWp ar Δ F_m J ρ_m Q X
      (toMonoLet irrel freshId x ty isIrrel (.ctor layout numParams as) k') := by
  dsimp only [BVal.wp] at h
  cases has : evalBaseArgs ρ_b as with
  | none => rw [has] at h; exact False.elim h
  | some vs =>
    rw [has] at h; dsimp only at h
    have hlenEq := evalBaseArgs_length has
    dsimp only [toMonoLet]
    by_cases hle : numParams ≤ as.length
    · rw [ite_eq_left (hlenEq ▸ hle)] at h; rw [ite_eq_left hle]
      cases hmk : mkMonoCtor ty layout (vs.drop numParams) with
      | none => rw [hmk] at h; exact False.elim h
      | some r =>
        rw [hmk] at h
        have htakeMax := Nat.lt_of_le_of_lt (maxIdList_take_le numParams as) hv
        have hdropMax := Nat.lt_of_le_of_lt (maxIdList_drop_le numParams as) hv
        have htakeEv := evalBaseArgs_take numParams as vs ρ_b has
        have hdropEv := evalBaseArgs_drop numParams as vs ρ_b has
        cases isIrrel with
        | true =>
          rw [ite_eq_left rfl]
          refine bindDroppedArgs_mwp (as.take numParams) (vs.take numParams)
            F_m ρ_m hsim htakeMax htakeEv fun F_m1 ρ_m1 hsim1 => ?_
          dsimp only [MWp, MVal.wp]
          rw [evalMonoArgs_sim hsim1 (as.drop numParams) hdropMax, hdropEv]; dsimp only
          rw [hmk]; exact letBind_erased_fresh hsim1 ihk h rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          refine bindDroppedArgs_mwp (as.take numParams) (vs.take numParams)
            F_m ρ_m hsim htakeMax htakeEv fun F_m1 ρ_m1 hsim1 => ?_
          dsimp only [MWp, MVal.wp]
          rw [evalMonoArgs_sim hsim1 (as.drop numParams) hdropMax, hdropEv]; dsimp only
          rw [ite_eq_right Bool.false_ne_true, hmk]
          exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim1) h
    · rw [ite_eq_right (hlenEq ▸ hle)] at h; exact False.elim h

private theorem toMonoLet_fvar_sim {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x f : Nat} {ty : LcTy} {isIrrel : Bool} {as : List LcBaseArg}
    {k' : LcMonoCode} {K_b : PPost} {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    (hv : Nat.max f (LcBaseArg.maxIdList as) < freshId)
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihk : ∀ F_m' ρ_m' r,
      ToMonoEnvSim (updIrrelOne irrel x isIrrel) freshId
        (F_b.erase x) (ρ_b.set x (if isIrrel then .erased else r)) F_m' ρ_m' →
      K_b r → MWp ar Δ F_m' J ρ_m' Q X k')
    (h : BVal.wp ar Δ F_b ρ_b ty (.fvar f as) K_b X) :
    MWp ar Δ F_m J ρ_m Q X (toMonoLet irrel freshId x ty isIrrel (.fvar f as) k') := by
  dsimp only [BVal.wp] at h
  have hfMax := nat_max_lt_left hv; have hasMax := nat_max_lt_right hv
  cases has : evalBaseArgs ρ_b as with
  | none => rw [has] at h; exact False.elim h
  | some vs =>
    rw [has] at h; dsimp only at h
    have hmas : ρ_m.evalArgs (toMonoArgs irrel as) = some vs := by
      rw [evalMonoArgs_sim hsim as hasMax]; exact has
    dsimp only [toMonoLet]
    cases hcf : irrel.contains f with
    | true =>
      rw [ite_eq_left rfl]
      rcases hsim.irrel_val f hfMax hcf with ⟨hrf, hFf⟩
      rw [hFf, hrf] at h; dsimp only at h
      dsimp only [MWp, MVal.wp]
      have hsim1 := toMonoEnvSim_set_fresh (v := .erased) (Nat.le_refl freshId) hsim
      have hmas1 : (ρ_m.set freshId .erased).evalArgs (toMonoArgs irrel as) = some vs := by
        rw [evalMonoArgs_sim hsim1 as hasMax]; exact has
      rw [hmas1, MFEnv.erase_eq_none, pvalSet_self]; dsimp only
      by_cases hemp : vs.isEmpty = true
      · rw [ite_eq_left hemp] at h ⊢
        exact letBind_copy_irrel (Nat.le_succ freshId) hsim1 ihk h
      · rw [ite_eq_right hemp] at h ⊢
        exact PApply_conseq (PEnv.le_refl Δ)
          (fun r hk => letBind_copy_irrel (Nat.le_succ freshId) hsim1 ihk hk)
          (fun _ hc => hc) .erased vs h
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have hrf_eq := hsim.rel_val f hfMax hcf; have hFf_le := hsim.funs_le f hfMax
      cases isIrrel with
      | true =>
        rw [ite_eq_left rfl]; dsimp only [MWp]
        exact fvar_call_wp_sim hmas hFf_le hrf_eq
          (fun r hk => letBind_erased_fresh hsim ihk hk rfl) h
      | false =>
        rw [ite_eq_right Bool.false_ne_true]; dsimp only [MWp]
        exact fvar_call_wp_sim hmas hFf_le hrf_eq
          (fun r hk => ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim) hk) h

private theorem toMonoLet_sim {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x : Nat} {ty : LcTy} {isIrrel : Bool} {v : LcBaseVal}
    {k' : LcMonoCode} {K_b : PPost} {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    (hv : v.maxId < freshId) (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihk : ∀ F_m' ρ_m' r,
      ToMonoEnvSim (updIrrelOne irrel x isIrrel) freshId
        (F_b.erase x) (ρ_b.set x (if isIrrel then .erased else r)) F_m' ρ_m' →
      K_b r → MWp ar Δ F_m' J ρ_m' Q X k')
    (h : BVal.wp ar Δ F_b ρ_b ty v K_b X) :
    MWp ar Δ F_m J ρ_m Q X (toMonoLet irrel freshId x ty isIrrel v k') := by
  cases v with
  | lit l =>
    dsimp only [toMonoLet, MWp, BVal.wp] at h ⊢
    cases isIrrel with
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [MVal.wp]
      cases l <;> exact ihk _ _ _ (toMonoEnvSim_bind_let (fun h0 => nomatch h0) hsim) h
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      cases l <;> exact ihk _ _ _ (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | erased =>
    dsimp only [toMonoLet, MWp, MVal.wp, BVal.wp] at h ⊢
    exact ihk _ _ .erased (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | copy y =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases hby : ρ_b y with
    | none => rw [hby] at h; exact False.elim h
    | some r =>
      rw [hby] at h; dsimp only [toMonoLet, MWp]
      cases isIrrel with
      | true =>
        rw [ite_eq_left rfl, Bool.true_or, ite_eq_left rfl]; dsimp only [MVal.wp]
        exact ihk _ _ r (toMonoEnvSim_bind_let (fun h0 => nomatch h0) hsim) h
      | false =>
        cases hcy : irrel.contains y with
        | true =>
          have he := (hsim.irrel_val y hv hcy).1; rw [hby] at he
          cases Option.some.inj he
          rw [ite_eq_right Bool.false_ne_true, Bool.false_or, ite_eq_left rfl]; dsimp only [MVal.wp]
          exact ihk _ _ .erased (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
        | false =>
          rw [ite_eq_right Bool.false_ne_true, Bool.false_or, ite_eq_right Bool.false_ne_true]
          dsimp only [MVal.wp]; rw [hsim.rel_val y hv hcy, hby]
          exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | natZero =>
    dsimp only [toMonoLet, MWp, BVal.wp] at h ⊢
    cases isIrrel with
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [MVal.wp]
      exact ihk _ _ (.nat 0) (toMonoEnvSim_bind_let (fun h0 => nomatch h0) hsim) h
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; dsimp only [MVal.wp]
      exact ihk _ _ (.nat 0) (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | natSucc a => exact toMonoLet_natSucc_sim hv hsim ihk h
  | decidableCtor b pArg hArg =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases hp : evalBaseArg ρ_b pArg with
    | none => rw [hp] at h; exact False.elim h
    | some pv =>
      rw [hp] at h
      cases hh : evalBaseArg ρ_b hArg with
      | none => rw [hh] at h; exact False.elim h
      | some hv' =>
        rw [hh] at h; dsimp only [toMonoLet, MWp]
        have hmp : ρ_m.evalArg (toMonoArg irrel pArg) = some pv := by
          rw [evalMonoArg_sim hsim pArg (nat_max_lt_left hv)]; exact hp
        refine monoArgToVal_wp hmp ?_
        have hsim1 := toMonoEnvSim_set_fresh (v := pv) (Nat.le_refl freshId) hsim
        have hmh : (ρ_m.set freshId pv).evalArg (toMonoArg irrel hArg) = some hv' := by
          rw [evalMonoArg_sim hsim1 hArg (nat_max_lt_right hv)]; exact hh
        refine monoArgToVal_wp hmh ?_
        have hsim2 := toMonoEnvSim_set_fresh (v := hv') (Nat.le_refl freshId) hsim1
        cases isIrrel with
        | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [MVal.wp]
          exact ihk _ _ (PVal.bool b) (toMonoEnvSim_bind_let (fun h0 => nomatch h0) hsim2) h
        | false =>
          rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
          dsimp only [MVal.wp]
          have hbool : PVal.bits LcTy.uint8.width
              (BitVec.ofNat LcTy.uint8.width (if b then 1 else 0)) = PVal.bool b := by
            cases b <;> rfl
          rw [hbool]
          exact ihk _ _ (PVal.bool b) (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) h
  | quotMk tArg rArg vArg =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    have hrvMax := nat_max_lt_right hv
    cases ht : evalBaseArg ρ_b tArg with
    | none => rw [ht] at h; exact False.elim h
    | some tv =>
      rw [ht] at h
      cases hr : evalBaseArg ρ_b rArg with
      | none => rw [hr] at h; exact False.elim h
      | some rv =>
        rw [hr] at h
        cases hval : evalBaseArg ρ_b vArg with
        | none => rw [hval] at h; exact False.elim h
        | some vv =>
          rw [hval] at h; dsimp only [toMonoLet, MWp]
          have hmt : ρ_m.evalArg (toMonoArg irrel tArg) = some tv := by
            rw [evalMonoArg_sim hsim tArg (nat_max_lt_left hv)]; exact ht
          refine monoArgToVal_wp hmt ?_
          have hsim1 := toMonoEnvSim_set_fresh (v := tv) (Nat.le_refl freshId) hsim
          have hmr : (ρ_m.set freshId tv).evalArg (toMonoArg irrel rArg) = some rv := by
            rw [evalMonoArg_sim hsim1 rArg (nat_max_lt_left hrvMax)]; exact hr
          refine monoArgToVal_wp hmr ?_
          have hsim2 := toMonoEnvSim_set_fresh (v := rv) (Nat.le_refl freshId) hsim1
          cases isIrrel with
          | true =>
            rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [MVal.wp]
            exact ihk _ _ vv (toMonoEnvSim_bind_let (fun h0 => nomatch h0) hsim2) h
          | false =>
            rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
            have hmv : ((ρ_m.set freshId tv).set freshId rv).evalArg (toMonoArg irrel vArg) =
                some vv := by
              rw [evalMonoArg_sim hsim2 vArg (nat_max_lt_right hrvMax)]; exact hval
            exact monoArgToVal_wp hmv (ihk _ _ vv (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) h)
  | ctor layout numParams as => exact toMonoLet_ctor_sim hv hsim ihk h
  | proj ci fi y =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases hp : (ρ_b y).bind (evalMonoProj ci fi) with
    | none => rw [hp] at h; exact False.elim h
    | some r =>
      rw [hp] at h; dsimp only [toMonoLet]
      cases hcy : irrel.contains y with
      | true =>
        rw [ite_eq_left rfl]
        have hy_er := (hsim.irrel_val y hv hcy).1; rw [hy_er] at hp
        dsimp only [MWp, MVal.wp]; rw [pvalSet_self]; dsimp only [Option.bind] at hp ⊢; rw [hp]
        exact letBind_copy_irrel (Nat.le_succ freshId)
          (toMonoEnvSim_set_fresh (v := .erased) (Nat.le_refl freshId) hsim) ihk h
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        have hy_eq := hsim.rel_val y hv hcy
        cases isIrrel with
        | true =>
          rw [ite_eq_left rfl]; dsimp only [MWp, MVal.wp]; rw [hy_eq, hp]
          exact letBind_erased_fresh hsim ihk h rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true]; dsimp only [MWp, MVal.wp]; rw [hy_eq, hp]
          exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | const f mask as =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases has : evalBaseArgs ρ_b as with
    | none => rw [has] at h; exact False.elim h
    | some rawVs =>
      rw [has] at h; dsimp only at h
      have hmas := evalMonoConstArgs_sim hsim mask as rawVs hv has
      dsimp only [toMonoLet]
      cases isIrrel with
      | true =>
        rw [ite_eq_left rfl]; dsimp only [MWp]
        exact const_call_wp_sim h hmas (fun r hk => letBind_erased_fresh hsim ihk hk rfl)
      | false =>
        rw [ite_eq_right Bool.false_ne_true]; dsimp only [MWp]
        exact const_call_wp_sim h hmas
          (fun r hk => ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim) hk)
  | fvar f as => exact toMonoLet_fvar_sim hv hsim ihk h

/-! ## 5. Factored `cases` / `fun_` Simulation & Main Theorems (`<= std3`) -/

private theorem toMonoNatCases_sim {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x : Nat} {retTy : LcTy} {sp : LcBaseParam}
    {zeroK succK : LcMonoCode} {Pz : Prop} {Ps : Nat → Prop}
    {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    (hxMax : x < freshId) (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihz : ∀ F_m' ρ_m', ToMonoEnvSim irrel freshId F_b ρ_b F_m' ρ_m' → Pz →
      MWp ar Δ F_m' J ρ_m' Q X zeroK)
    (ihs : ∀ F_m' ρ_m' m,
      ToMonoEnvSim (updIrrelOne irrel sp.id sp.isIrrelevant) freshId
        (F_b.erase sp.id) (ρ_b.set sp.id (if sp.isIrrelevant then .erased else .nat m)) F_m' ρ_m' →
      Ps m → MWp ar Δ F_m' J ρ_m' Q X succK)
    (h : Option.casesOn (ρ_b x) False fun xv =>
      match xv with | .nat 0 => Pz | .nat (m + 1) => Ps m | _ => False) :
    MWp ar Δ F_m J ρ_m Q X (toMonoNatCases irrel freshId x retTy sp zeroK succK) := by
  dsimp only [toMonoNatCases]
  cases hcx : irrel.contains x with
  | true => rw [(hsim.irrel_val x hxMax hcx).1] at h; exact False.elim h
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    cases hbx : ρ_b x with
    | none => rw [hbx] at h; exact False.elim h
    | some xv =>
      rw [hbx] at h
      cases xv with
      | nat n =>
        have hsim1 := toMonoEnvSim_set_fresh (v := .nat 0) (Nat.le_refl freshId) hsim
        have hx1 : (ρ_m.set freshId (.nat 0)).evalArg (.var x) = some (.nat n) := by
          dsimp only [PValEnv.evalArg]; rw [hsim1.rel_val x hxMax hcx, hbx]
        have hz1 : (ρ_m.set freshId (.nat 0)).evalArg (.var freshId) = some (.nat 0) :=
          pvalSet_self _ _ _
        have hlen0 : ((([] : List PVal).length == ([] : List LcParam).length) = true) := rfl
        cases n with
        | zero =>
          dsimp only [MWp, MVal.wp] at *
          refine prim2_const_mwp (F_m := F_m.erase freshId) (ty := .uint8)
            (res := PVal.bool true) hx1 hz1 (by decide) rfl rfl ?_
          rw [pvalSet_self]
          dsimp only [PVal.bool, PVal.tag?, MWpCtorAlts, boolTrueLayout,
            bindAltParams, evalAltFields]
          rw [ite_eq_left rfl, ite_eq_left hlen0]
          exact ihz _ _ (toMonoEnvSim_set_fresh (Nat.le_succ freshId) hsim1) h
        | succ m =>
          dsimp only [MWp, MVal.wp] at *
          refine prim2_const_mwp (F_m := F_m.erase freshId) (ty := .uint8)
            (res := PVal.bool false) hx1 hz1 (by decide) rfl rfl ?_
          rw [pvalSet_self]; dsimp only
          have hftag : (PVal.bool false).tag? = some 0 := rfl; rw [hftag]
          dsimp only [MWpCtorAlts, boolTrueLayout, boolFalseLayout, bindAltParams, evalAltFields]
          rw [ite_eq_right (by decide : ¬ ((1 : Nat) = 0)), ite_eq_left rfl, ite_eq_left hlen0]
          dsimp only [PValEnv.bindAll, paramIds, MFEnv.eraseList]
          have hsim2 := toMonoEnvSim_set_fresh (v := PVal.bool false) (Nat.le_succ freshId) hsim1
          cases hspIr : sp.isIrrelevant with
          | true =>
            rw [hspIr] at ihs; rw [ite_eq_left rfl]; dsimp only [MWp, MVal.wp]
            exact ihs _ _ m (toMonoEnvSim_bind_let (isIrrel := true) (fun h0 => nomatch h0) hsim2) h
          | false =>
            rw [hspIr] at ihs; rw [ite_eq_right Bool.false_ne_true]; dsimp only [MWp]
            have hsim3 := toMonoEnvSim_set_fresh (v := .nat 1)
              (Nat.le_succ_of_le (Nat.le_succ freshId)) hsim2
            have hx3 : (((ρ_m.set freshId (.nat 0)).set (freshId + 1) (PVal.bool false)).set
                (freshId + 2) (.nat 1)).evalArg (.var x) = some (.nat (m + 1)) := by
              dsimp only [PValEnv.evalArg]; rw [hsim3.rel_val x hxMax hcx, hbx]
            have ho3 : (((ρ_m.set freshId (.nat 0)).set (freshId + 1) (PVal.bool false)).set
                (freshId + 2) (.nat 1)).evalArg (.var (freshId + 2)) = some (.nat 1) :=
              pvalSet_self _ _ _
            refine prim2_const_mwp
              (F_m := ((F_m.erase freshId).erase (freshId + 1)).erase (freshId + 2))
              (ty := .tobject) (res := .nat m) hx3 ho3 (by decide) rfl rfl ?_
            exact ihs _ _ m (toMonoEnvSim_bind_let (isIrrel := false) (fun _ => rfl) hsim3) h
      | _ => exact False.elim h

private theorem toMonoDecCases_sim {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x fpId tpId : Nat} {retTy : LcTy}
    {fbK tbK : LcMonoCode} {Pf Pt : Prop} {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    (hxMax : x < freshId) (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihf : ∀ F_m' ρ_m',
      ToMonoEnvSim (updIrrelOne irrel fpId true) freshId
        (F_b.erase fpId) (ρ_b.set fpId .erased) F_m' ρ_m' → Pf → MWp ar Δ F_m' J ρ_m' Q X fbK)
    (iht : ∀ F_m' ρ_m',
      ToMonoEnvSim (updIrrelOne irrel tpId true) freshId
        (F_b.erase tpId) (ρ_b.set tpId .erased) F_m' ρ_m' → Pt → MWp ar Δ F_m' J ρ_m' Q X tbK)
    (h : Option.casesOn ((ρ_b x).bind PVal.tag?) False fun tag =>
      Nat.casesOn tag Pf fun t1 => Nat.casesOn t1 Pt fun _ => False) :
    MWp ar Δ F_m J ρ_m Q X (toMonoDecCases irrel freshId x retTy fpId tpId fbK tbK) := by
  dsimp only [toMonoDecCases]
  have hlen0 : ((([] : List PVal).length == ([] : List LcParam).length) = true) := rfl
  cases hcx : irrel.contains x with
  | true =>
    rw [(hsim.irrel_val x hxMax hcx).1] at h; rw [ite_eq_left rfl]
    dsimp only [Option.bind, PVal.tag?] at h
    have hsim1 := toMonoEnvSim_set_fresh (v := .erased) (Nat.le_refl freshId) hsim
    dsimp only [MWp, MVal.wp]; rw [pvalSet_self]
    dsimp only [PVal.tag?, MWpCtorAlts, boolFalseLayout, bindAltParams, evalAltFields]
    rw [ite_eq_left rfl, ite_eq_left hlen0]
    dsimp only [PValEnv.bindAll, paramIds, MFEnv.eraseList, MWp, MVal.wp]
    exact ihf _ _ (toMonoEnvSim_bind_let (isIrrel := true) (rb := .erased)
      (fun h0 => nomatch h0) hsim1) h
  | false =>
    rw [ite_eq_right Bool.false_ne_true]; dsimp only [MWp]
    rw [hsim.rel_val x hxMax hcx]
    cases hbx : ρ_b x with
    | none => rw [hbx] at h; exact False.elim h
    | some xv =>
      rw [hbx] at h; dsimp only [Option.bind] at h ⊢
      cases htag : xv.tag? with
      | none => rw [htag] at h; exact False.elim h
      | some tag =>
        rw [htag] at h
        cases tag with
        | zero =>
          dsimp only [MWpCtorAlts, boolFalseLayout, bindAltParams, evalAltFields]
          rw [ite_eq_left rfl, ite_eq_left hlen0]
          dsimp only [PValEnv.bindAll, paramIds, MFEnv.eraseList, MWp, MVal.wp]
          exact ihf _ _ (toMonoEnvSim_bind_let (isIrrel := true) (rb := .erased)
            (fun h0 => nomatch h0) hsim) h
        | succ t1 =>
          cases t1 with
          | zero =>
            dsimp only [MWpCtorAlts, boolFalseLayout, boolTrueLayout, bindAltParams, evalAltFields]
            rw [ite_eq_right (by decide : ¬ ((0 : Nat) = 1)), ite_eq_left rfl, ite_eq_left hlen0]
            dsimp only [PValEnv.bindAll, paramIds, MFEnv.eraseList, MWp, MVal.wp]
            exact iht _ _ (toMonoEnvSim_bind_let (isIrrel := true) (rb := .erased)
              (fun h0 => nomatch h0) hsim) h
          | succ _ => exact False.elim h

private theorem toMonoEnvSim_bind_fun {ar : PArity} {Δ : PEnv} {irrel : List Nat}
    {freshId f : Nat} {ps : List LcBaseParam} {body : LcBaseCode}
    {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihBody : ∀ as P E, as.length = ps.length →
      BWp ar Δ (F_b.eraseList (baseParamIds ps)) PJEnv.empty (bindBaseParams ρ_b ps as) P E body →
      MWp ar Δ (F_m.eraseList (paramIds (ps.map (·.toMonoParam)))) PJEnv.empty
        (ρ_m.bindAll (ps.map (·.toMonoParam)) as) P E
        (toMonoCode (updIrrelParams irrel ps) freshId body)) :
    let Sb : PSpec := fun as P E => as.length = ps.length ∧
      BWp ar Δ (F_b.eraseList (baseParamIds ps)) PJEnv.empty (bindBaseParams ρ_b ps as) P E body
    let Sm : PSpec := fun as P E => as.length = (ps.map (·.toMonoParam)).length ∧
      MWp ar Δ (F_m.eraseList (paramIds (ps.map (·.toMonoParam)))) PJEnv.empty
        (ρ_m.bindAll (ps.map (·.toMonoParam)) as) P E
        (toMonoCode (updIrrelParams irrel ps) freshId body)
    ToMonoEnvSim (eraseNats irrel [f]) freshId
      (F_b.set f (ps.length, Sb)) (valEnvErase ρ_b f)
      (F_m.set f ((ps.map (·.toMonoParam)).length, Sm)) (valEnvErase ρ_m f) :=
  { irrel_val := fun u hu hc => by
      rw [contains_eraseNats_single] at hc
      by_cases huf : u = f
      · rw [ite_eq_left huf] at hc; exact nomatch hc
      · rw [ite_eq_right huf] at hc
        rw [valEnvErase_ne _ huf, mfSet_ne _ _ huf]; exact hsim.irrel_val u hu hc
    rel_val := fun u hu hc => by
      rw [contains_eraseNats_single] at hc
      by_cases huf : u = f
      · subst huf; rw [valEnvErase_eq_none, valEnvErase_eq_none]
      · rw [ite_eq_right huf] at hc
        rw [valEnvErase_ne _ huf, valEnvErase_ne _ huf]; exact hsim.rel_val u hu hc
    funs_le := fun g hg => by
      by_cases hgf : g = f
      · subst hgf; rw [mfSet_self, mfSet_self]
        refine ⟨(List.length_map ..).symm, fun as P E h =>
          ⟨h.1.trans (List.length_map ..).symm, ihBody as P E h.1 h.2⟩⟩
      · rw [mfSet_ne _ _ hgf, mfSet_ne _ _ hgf]; exact hsim.funs_le g hg }

mutual
/-- Code-level simulation theorem for `toMonoCode`. -/
private theorem toMonoCode_sim {ar : PArity} {Δ : PEnv} {freshId : Nat}
    (c : LcBaseCode) {irrel : List Nat} {F_b F_m : MFEnv} {J : PJEnv}
    {ρ_b ρ_m : PValEnv} {Q : PPost} {X : PXPost}
    (hmax : c.maxId < freshId) (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (h : BWp ar Δ F_b J ρ_b Q X c) :
    MWp ar Δ F_m J ρ_m Q X (toMonoCode irrel freshId c) := by
  cases c with
  | let_ x ty isIrrel v k =>
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode] at hmax h ⊢
    have hvk := nat_max_lt_right hmax
    exact toMonoLet_sim (nat_max_lt_left hvk) hsim
      (fun _ _ _ hsim' hbk => toMonoCode_sim k (nat_max_lt_right hvk) hsim' hbk) h
  | fun_ f ps retTy body k =>
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode, MWp] at hmax h ⊢
    have h1 := nat_max_lt_right (nat_max_lt_right hmax)
    have hempEq : (ps.map (·.toMonoParam)).isEmpty = ps.isEmpty := by cases ps <;> rfl
    rw [hempEq]
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp] at h ⊢
      exact toMonoCode_sim k (nat_max_lt_right h1)
        (toMonoEnvSim_bind_fun hsim fun as _ _ hlen hbody =>
          toMonoCode_sim body (nat_max_lt_left h1) (toMonoEnvSim_bind_params ps as hlen hsim) hbody)
        h
  | jp j ps retTy body k =>
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode, MWp] at hmax h ⊢
    have h1 := nat_max_lt_right (nat_max_lt_right hmax)
    intro Jj hcl
    refine toMonoCode_sim k (nat_max_lt_right h1) hsim (h Jj fun as hlen hbody => ?_)
    exact hcl as (hlen.trans (List.length_map ..).symm)
      (toMonoCode_sim body (nat_max_lt_left h1) (toMonoEnvSim_bind_params ps as hlen hsim) hbody)
  | jmp j as =>
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode, MWp] at hmax h ⊢
    rw [evalMonoArgs_sim hsim as (nat_max_lt_right hmax)]
    cases hev : evalBaseArgs ρ_b as <;> rw [hev] at h <;> exact h
  | cases cs =>
    cases cs with
    | data x retTy alts =>
      dsimp only [LcBaseCode.maxId, LcBaseCases.maxId, BWp, toMonoCode] at hmax h ⊢
      have hxMax := nat_max_lt_left hmax; have haltsMax := nat_max_lt_right hmax
      cases hcx : irrel.contains x with
      | true =>
        rw [(hsim.irrel_val x hxMax hcx).1] at h; rw [ite_eq_left rfl]
        dsimp only [PVal.tag?, MWp, MVal.wp] at h ⊢; rw [pvalSet_self]
        have hsim1 := toMonoEnvSim_set_fresh (v := .erased) (Nat.le_refl freshId) hsim
        exact toMonoCtorAlts_sim .erased 0 alts haltsMax hsim1
          (toMonoDfltAlts_sim alts haltsMax hsim1) h
      | false =>
        rw [ite_eq_right Bool.false_ne_true]; dsimp only [MWp]
        rw [hsim.rel_val x hxMax hcx]
        cases hxv : ρ_b x with
        | none => rw [hxv] at h; exact False.elim h
        | some xv =>
          rw [hxv] at h; dsimp only at h ⊢
          cases htag : xv.tag? with
          | none => rw [htag] at h; exact False.elim h
          | some tag =>
            rw [htag] at h; dsimp only at h ⊢
            exact toMonoCtorAlts_sim xv tag alts haltsMax hsim
              (toMonoDfltAlts_sim alts haltsMax hsim) h
    | natCases x retTy zeroBody sp succBody =>
      dsimp only [LcBaseCode.maxId, LcBaseCases.maxId, BWp, toMonoCode] at hmax h ⊢
      have h2 := nat_max_lt_right (nat_max_lt_right hmax)
      exact toMonoNatCases_sim (nat_max_lt_left hmax) hsim
        (fun _ _ hsim' hz => toMonoCode_sim zeroBody (nat_max_lt_left h2) hsim' hz)
        (fun _ _ _ hsim' hs => toMonoCode_sim succBody (nat_max_lt_right h2) hsim' hs) h
    | decidableCases x retTy fp fb tp tb =>
      dsimp only [LcBaseCode.maxId, LcBaseCases.maxId, BWp, toMonoCode] at hmax h ⊢
      have h3 := nat_max_lt_right (nat_max_lt_right (nat_max_lt_right hmax))
      exact toMonoDecCases_sim (nat_max_lt_left hmax) hsim
        (fun _ _ hsim' hfb => toMonoCode_sim fb (nat_max_lt_left h3) hsim' hfb)
        (fun _ _ hsim' htb => toMonoCode_sim tb (nat_max_lt_right h3) hsim' htb) h
  | ret a =>
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode, MWp] at hmax h ⊢
    rw [evalMonoArg_sim hsim a hmax]
    cases hev : evalBaseArg ρ_b a <;> rw [hev] at h <;> exact h
  | unreach _ => exact h
termination_by structural c

/-- `cases` constructor-alternatives simulation for `toMonoAlts`. -/
private theorem toMonoCtorAlts_sim {ar : PArity} {Δ : PEnv} {freshId : Nat}
    (xv : PVal) (tag : Nat) (alts : List LcBaseAlt)
    {irrel : List Nat} {F_b F_m : MFEnv} {J : PJEnv}
    {ρ_b ρ_m : PValEnv} {Q : PPost} {X : PXPost} {kD_b kD_m : Prop}
    (hmax : LcBaseAlt.maxIdList alts < freshId)
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (hkD : kD_b → kD_m) (h : BWpCtorAlts ar Δ F_b J ρ_b Q X xv tag alts kD_b) :
    MWpCtorAlts ar Δ F_m J ρ_m Q X xv tag (toMonoAlts irrel freshId alts) kD_m := by
  cases alts with
  | nil => exact hkD h
  | cons a rest =>
    cases a with
    | alt layout ps b =>
      dsimp only [LcBaseAlt.maxIdList, LcBaseAlt.maxId, BWpCtorAlts, toMonoAlts, MWpCtorAlts]
        at hmax h ⊢
      have hbMax := nat_max_lt_right (nat_max_lt_left hmax)
      by_cases hci : layout.ctor.cidx = tag
      · rw [ite_eq_left hci] at h ⊢
        dsimp only [bindBaseAltParams, bindAltParams] at h ⊢
        cases hfs : evalAltFields layout.ctor xv layout.fields with
        | none => rw [hfs] at h; exact False.elim h
        | some fvs =>
          rw [hfs] at h; dsimp only at h ⊢; rw [List.length_map]
          by_cases hlen : (fvs.length == ps.length) = true
          · rw [ite_eq_left hlen] at h ⊢
            exact toMonoCode_sim b hbMax
              (toMonoEnvSim_bind_params ps fvs (LawfulBEq.eq_of_beq hlen) hsim) h
          · rw [ite_eq_right hlen] at h; exact False.elim h
      · rw [ite_eq_right hci] at h ⊢
        exact toMonoCtorAlts_sim xv tag rest (nat_max_lt_right hmax) hsim hkD h
    | dflt _ =>
      dsimp only [LcBaseAlt.maxIdList, BWpCtorAlts, toMonoAlts, MWpCtorAlts] at hmax h ⊢
      exact toMonoCtorAlts_sim xv tag rest (nat_max_lt_right hmax) hsim hkD h
termination_by structural alts

/-- `cases` default-alternative simulation for `toMonoAlts`. -/
private theorem toMonoDfltAlts_sim {ar : PArity} {Δ : PEnv} {freshId : Nat}
    (alts : List LcBaseAlt) {irrel : List Nat} {F_b F_m : MFEnv} {J : PJEnv}
    {ρ_b ρ_m : PValEnv} {Q : PPost} {X : PXPost}
    (hmax : LcBaseAlt.maxIdList alts < freshId)
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (h : BWpDfltAlts ar Δ F_b J ρ_b Q X alts) :
    MWpDfltAlts ar Δ F_m J ρ_m Q X (toMonoAlts irrel freshId alts) := by
  cases alts with
  | nil => exact False.elim h
  | cons a rest =>
    cases a with
    | dflt b =>
      dsimp only [LcBaseAlt.maxIdList, LcBaseAlt.maxId, BWpDfltAlts, toMonoAlts, MWpDfltAlts]
        at hmax h ⊢
      exact toMonoCode_sim b (nat_max_lt_left hmax) hsim h
    | alt _ _ _ =>
      dsimp only [LcBaseAlt.maxIdList, BWpDfltAlts, toMonoAlts, MWpDfltAlts] at hmax h ⊢
      exact toMonoDfltAlts_sim rest (nat_max_lt_right hmax) hsim h
termination_by structural alts
end

private theorem toMono_arityOf_eq (m : LcBaseModule) :
    (toMono m).arityOf = m.arityOf := by
  funext f
  dsimp only [toMono, LcMonoModule.arityOf, LcBaseModule.arityOf]
  induction m.decls with
  | nil => rfl
  | cons d ds ih =>
    dsimp only [List.map, List.find?, toMonoDecl]
    cases d.name == f with
    | true => exact congrArg some (List.length_map ..)
    | false => exact ih

private theorem toMonoDecl_sim {ar : PArity} {Δ : PEnv} {d : LcBaseDecl}
    {as : List PVal} {Q : PPost} {X : PXPost}
    (hlen : as.length = d.params.length)
    (hb : BWp ar Δ MFEnv.empty PJEnv.empty (bindBaseParams PValEnv.empty d.params as) Q X d.body) :
    MWp ar Δ MFEnv.empty PJEnv.empty
      (PValEnv.empty.bindAll (d.params.map (·.toMonoParam)) as) Q X (toMonoDecl d).body := by
  have hsim0 := toMonoEnvSim_bind_params d.params as hlen (toMonoEnvSim_empty (d.maxId + 1))
  rw [MFEnv.eraseList_empty, MFEnv.eraseList_empty] at hsim0
  exact toMonoCode_sim d.body (Nat.lt_succ_of_le (Nat.le_max_right ..)) hsim0 hb

/-- Whole-module `ToMono` soundness theorem (`Phase.base → Phase.mono`, `<= std3`). -/
theorem toMono_sim {Δb : PEnv} {m : LcBaseModule} (hok : BModuleOk Δb m) :
    MModuleOk (eraseEnv Δb) (toMono m) := by
  intro d' hd' as Q X hlen hΔ
  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
  dsimp only [toMonoDecl] at hlen
  rw [List.length_map] at hlen
  rw [toMono_arityOf_eq]
  exact toMonoDecl_sim hlen (hok d hd as Q X hlen hΔ)

/-- Measure-indexed `ToMono` soundness theorem for recursive modules (`<= std3`). -/
theorem toMono_sim_idx {Δb : Nat → PEnv} {m : LcBaseModule} (hok : BModuleOkIdx Δb m) :
    MModuleOkIdx (fun k => eraseEnv (Δb k)) (toMono m) := by
  refine ⟨hok.1, fun k d' hd' as Q X hlen hΔ => ?_⟩
  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
  dsimp only [toMonoDecl] at hlen
  rw [List.length_map] at hlen
  rw [toMono_arityOf_eq]
  cases k <;> exact toMonoDecl_sim hlen (hok.2 _ d hd as Q X hlen hΔ)

end LeanQbe.T.LeanLCNF.Mono
