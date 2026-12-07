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
    match evalBaseArg ρ a, evalBaseArgs ρ as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Replace arguments at `true` positions of `erasedMask` with `PVal.erased`. -/
@[expose] def applyBoolMask : List Bool → List PVal → List PVal
  | true :: ms, _ :: vs => .erased :: applyBoolMask ms vs
  | false :: ms, v :: vs => v :: applyBoolMask ms vs
  | _, vs => vs

/-- Bind `LcBaseParam`s left-to-right, erasing `isIrrelevant = true` parameters to `.erased`. -/
@[expose] def bindBaseParams (ρ : PValEnv) : List LcBaseParam → List PVal → PValEnv
  | p :: ps, v :: vs =>
    bindBaseParams (ρ.set p.id (if p.isIrrelevant then .erased else v)) ps vs
  | _, _ => ρ

/-- Parameter IDs of `List LcBaseParam`. -/
@[expose] def baseParamIds (ps : List LcBaseParam) : List Nat :=
  ps.map (·.id)

/-- Bind `Alt.alt` constructor-parameter binders at `Phase.base`. -/
@[expose] def bindBaseAltParams (ρ : PValEnv) (xv : PVal) (ci : LcCtor)
    (fs : List LcFieldInfo) (ps : List LcBaseParam) : Option PValEnv :=
  match evalAltFields ci xv fs with
  | some fvs => if fvs.length == ps.length then some (bindBaseParams ρ ps fvs) else none
  | none => none

/-- Weakest precondition of `LcBaseVal` bound at type `ty` in `Phase.base`. -/
@[expose] def BVal.wp (ar : PArity) (Δ : PEnv) (F : MFEnv) (ρ : PValEnv) (ty : LcTy)
    (v : LcBaseVal) (K : PPost) (X : PXPost) : Prop :=
  match v with
  | .lit (.nat n) => K (.nat n)
  | .lit (.str s) => K (.str s)
  | .lit (.scalar n) => K (.bits ty.width (BitVec.ofNat ty.width n))
  | .erased => K .erased
  | .copy x =>
    match ρ x with
    | some r => K r
    | none => False
  | .natZero => K (.nat 0)
  | .natSucc a =>
    match evalBaseArg ρ a with
    | some (.nat n) => K (.nat (n + 1))
    | _ => False
  | .decidableCtor b pArg hArg =>
    match evalBaseArg ρ pArg, evalBaseArg ρ hArg with
    | some _, some _ => K (PVal.bool b)
    | _, _ => False
  | .quotMk tArg rArg vArg =>
    match evalBaseArg ρ tArg, evalBaseArg ρ rArg, evalBaseArg ρ vArg with
    | some _, some _, some r => K r
    | _, _, _ => False
  | .ctor layout numTypeParams as =>
    match evalBaseArgs ρ as with
    | some vs =>
      if numTypeParams ≤ vs.length then
        match mkMonoCtor ty layout (vs.drop numTypeParams) with
        | some r => K r
        | none => False
      else
        False
    | none => False
  | .proj ci fi x =>
    match (ρ x).bind (evalMonoProj ci fi) with
    | some r => K r
    | none => False
  | .const f mask as =>
    match evalBaseArgs ρ as with
    | none => False
    | some rawVs =>
      let vs := applyBoolMask mask rawVs
      if f == "outOfBounds._redArg" then
        match vs with
        | [dv] => K dv
        | _ => False
      else if pIsPrimName f then
        match primP f vs with
        | some r => K r
        | none =>
          match ar f with
          | some a => if vs.length < a then K (.clo f a vs) else False
          | none => False
      else
        match ar f with
        | some a =>
          if vs.length < a then
            K (.clo f a vs)
          else if vs.length = a then
            ∃ (P : PPost) (E : PXPost),
              Δ f vs P E ∧ (∀ r, P r → K r) ∧ (∀ c, E c → X c)
          else if a = 0 then
            False
          else
            ∃ (P : PPost) (E : PXPost),
              Δ f (vs.take a) P E ∧
              (∀ r, P r → PApply Δ r (vs.drop a) K X) ∧ (∀ c, E c → X c)
        | none =>
          ∃ (P : PPost) (E : PXPost),
            Δ f vs P E ∧ (∀ r, P r → K r) ∧ (∀ c, E c → X c)
  | .fvar f as =>
    match evalBaseArgs ρ as with
    | none => False
    | some vs =>
      match F f with
      | some (arity, Sf) =>
        if arity = 0 ∨ vs.length < arity then
          False
        else if vs.length = arity then
          ∃ (P : PPost) (E : PXPost),
            Sf vs P E ∧ (∀ r, P r → K r) ∧ (∀ c, E c → X c)
        else
          ∃ (P : PPost) (E : PXPost),
            Sf (vs.take arity) P E ∧
            (∀ r, P r → PApply Δ r (vs.drop arity) K X) ∧ (∀ c, E c → X c)
      | none =>
        match ρ f with
        | some fn => if vs.isEmpty then K fn else PApply Δ fn vs K X
        | none => False

mutual
/-- Total-correctness weakest precondition of `LcBaseCode` at `Phase.base`. -/
@[expose] def BWp (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) : LcBaseCode → Prop
  | .let_ x ty isIrrel v k =>
    BVal.wp ar Δ F ρ ty v
      (fun r =>
        let r' := if isIrrel then .erased else r
        BWp ar Δ (F.erase x) J (ρ.set x r') Q X k)
      X
  | .fun_ f ps _ body k =>
    if ps.isEmpty then
      False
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
  | .jmp j as =>
    match evalBaseArgs ρ as with
    | some vs => J j vs
    | none => False
  | .cases (.data x _ alts) =>
    match ρ x with
    | some xv =>
      match xv.tag? with
      | some tag => BWpCtorAlts ar Δ F J ρ Q X xv tag alts (BWpDfltAlts ar Δ F J ρ Q X alts)
      | none => False
    | none => False
  | .cases (.natCases x _ zeroBody succParam succBody) =>
    match ρ x with
    | some (.nat 0) => BWp ar Δ F J ρ Q X zeroBody
    | some (.nat (m + 1)) =>
      let v' := if succParam.isIrrelevant then .erased else PVal.nat m
      BWp ar Δ (F.erase succParam.id) J (ρ.set succParam.id v') Q X succBody
    | _ => False
  | .cases (.decidableCases x _ fp fb tp tb) =>
    match (ρ x).bind PVal.tag? with
    | some 0 => BWp ar Δ (F.erase fp.id) J (ρ.set fp.id .erased) Q X fb
    | some 1 => BWp ar Δ (F.erase tp.id) J (ρ.set tp.id .erased) Q X tb
    | _ => False
  | .ret a =>
    match evalBaseArg ρ a with
    | some v => Q v
    | none => False
  | .unreach _ => X panicUnreachable

/-- Pass 1 of `BWp` algebraic `cases` dispatch. -/
@[expose] def BWpCtorAlts (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (xv : PVal) (tag : Nat) : List LcBaseAlt → Prop → Prop
  | [], kDflt => kDflt
  | .alt layout ps b :: rest, kDflt =>
    if layout.ctor.cidx = tag then
      match bindBaseAltParams ρ xv layout.ctor layout.fields ps with
      | some ρ' => BWp ar Δ (F.eraseList (baseParamIds ps)) J ρ' Q X b
      | none => False
    else
      BWpCtorAlts ar Δ F J ρ Q X xv tag rest kDflt
  | .dflt _ :: rest, kDflt => BWpCtorAlts ar Δ F J ρ Q X xv tag rest kDflt

/-- Pass 2 of `BWp` algebraic `cases` dispatch. -/
@[expose] def BWpDfltAlts (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) : List LcBaseAlt → Prop
  | [] => False
  | .dflt b :: _ => BWp ar Δ F J ρ Q X b
  | .alt _ _ _ :: rest => BWpDfltAlts ar Δ F J ρ Q X rest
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
@[expose] def updIrrelParams (irrel : List Nat) : List LcBaseParam → List Nat
  | [] => irrel
  | p :: ps => updIrrelParams (updIrrelOne irrel p.id p.isIrrelevant) ps

/-- Erase a single `LcBaseArg` to `LcArg` given in-scope `irrel` variable IDs. -/
@[expose] def toMonoArg (irrel : List Nat) : LcBaseArg → LcArg
  | .erased | .type => .erased
  | .var x => if irrel.contains x then .erased else .var x

/-- Erase a list of `LcBaseArg`s. -/
@[expose] def toMonoArgs (irrel : List Nat) (as : List LcBaseArg) : List LcArg :=
  as.map (toMonoArg irrel)

/-- Erase `.const` arguments according to `erasedMask` and `irrel` (`argsToMonoWithFnType`). -/
@[expose] def toMonoConstArgs (irrel : List Nat) : List Bool → List LcBaseArg → List LcArg
  | true :: ms, _ :: as => .erased :: toMonoConstArgs irrel ms as
  | false :: ms, a :: as => toMonoArg irrel a :: toMonoConstArgs irrel ms as
  | _, as => toMonoArgs irrel as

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

mutual
/-- Monomorphize `LcBaseCode` under irrelevant-binder set `irrel` and fixed scratch base
`freshId > code.maxId` (`freshId`, `freshId + 1`, `freshId + 2` are strictly fresh temps). -/
@[expose] def toMonoCode (irrel : List Nat) (freshId : Nat) : LcBaseCode → LcMonoCode
  | .let_ x ty isIrrel v k =>
    let irrel' := updIrrelOne irrel x isIrrel
    let mTy := if isIrrel then .erased else ty
    let k' := toMonoCode irrel' freshId k
    match v with
    | .lit l =>
      .let_ x mTy (if isIrrel then .erased else .lit l) k'
    | .erased =>
      .let_ x .erased .erased k'
    | .copy y =>
      .let_ x mTy (if isIrrel || irrel.contains y then .erased else .copy y) k'
    | .natZero =>
      .let_ x mTy (if isIrrel then .erased else .lit (.nat 0)) k'
    | .natSucc a =>
      let oneId := freshId
      let addId := freshId + 1
      let ma := toMonoArg irrel a
      let bindRes : LcMonoCode :=
        if isIrrel then .let_ x .erased .erased k'
        else .let_ x .tobject (.copy addId) k'
      .let_ oneId .tobject (.lit (.nat 1))
        (.let_ addId .tobject (.const "Nat.add" [ma, .var oneId]) bindRes)
    | .decidableCtor b pArg hArg =>
      let tmpId := freshId
      let mv : LcMonoVal := if isIrrel then .erased else .lit (.scalar (if b then 1 else 0))
      let resTy : LcTy := if isIrrel then .erased else .uint8
      .let_ tmpId .erased (monoArgToVal (toMonoArg irrel pArg))
        (.let_ tmpId .erased (monoArgToVal (toMonoArg irrel hArg))
          (.let_ x resTy mv k'))
    | .quotMk tArg rArg vArg =>
      let tmpId := freshId
      let mv : LcMonoVal := if isIrrel then .erased else monoArgToVal (toMonoArg irrel vArg)
      .let_ tmpId .erased (monoArgToVal (toMonoArg irrel tArg))
        (.let_ tmpId .erased (monoArgToVal (toMonoArg irrel rArg))
          (.let_ x mTy mv k'))
    | .ctor layout numParams as =>
      if numParams ≤ as.length then
        let fieldArgs := toMonoArgs irrel (as.drop numParams)
        if isIrrel then
          bindDroppedArgs irrel freshId (as.take numParams)
            (.let_ freshId ty (.ctor layout fieldArgs)
              (.let_ x .erased .erased k'))
        else
          bindDroppedArgs irrel freshId (as.take numParams)
            (.let_ x mTy (.ctor layout fieldArgs) k')
      else
        -- Malformed `numParams > as.length`: force `False` in `MWp` via 0-param `.fun_`.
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
      if isIrrel then
        .let_ freshId ty (.const f mas) (.let_ x .erased .erased k')
      else
        .let_ x mTy (.const f mas) k'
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
  | .fun_ f ps retTy body k =>
    let mps := ps.map (·.toMonoParam)
    .fun_ f mps retTy
      (toMonoCode (updIrrelParams irrel ps) freshId body)
      (toMonoCode (eraseNats irrel [f]) freshId k)
  | .jp j ps retTy body k =>
    let mps := ps.map (·.toMonoParam)
    .jp j mps retTy
      (toMonoCode (updIrrelParams irrel ps) freshId body)
      (toMonoCode irrel freshId k)
  | .jmp j as =>
    .jmp j (toMonoArgs irrel as)
  | .cases (.data x retTy alts) =>
    if irrel.contains x then
      .let_ freshId .erased .erased
        (.cases freshId retTy (toMonoAlts irrel freshId alts))
    else
      .cases x retTy (toMonoAlts irrel freshId alts)
  | .cases (.natCases x retTy zeroBody sp succBody) =>
    if irrel.contains x then
      .fun_ freshId [] .erased (.unreach .erased) (.unreach retTy)
    else
      let zId := freshId
      let eqId := freshId + 1
      let oneId := freshId + 2
      let spIrrel := updIrrelOne irrel sp.id sp.isIrrelevant
      let succK := toMonoCode spIrrel freshId succBody
      let bindSucc : LcMonoCode :=
        if sp.isIrrelevant then
          .let_ sp.id .erased .erased succK
        else
          .let_ oneId .tobject (.lit (.nat 1))
            (.let_ sp.id .tobject (.const "Nat.sub" [.var x, .var oneId]) succK)
      .let_ zId .tobject (.lit (.nat 0))
        (.let_ eqId .uint8 (.const "Nat.decEq" [.var x, .var zId])
          (.cases eqId retTy
            [ .alt boolTrueLayout [] (toMonoCode irrel freshId zeroBody),
              .alt boolFalseLayout [] bindSucc ]))
  | .cases (.decidableCases x retTy fp fb tp tb) =>
    let mkCases (dx : Nat) : LcMonoCode :=
      .cases dx retTy
        [ .alt boolFalseLayout []
            (.let_ fp.id .erased .erased
              (toMonoCode (updIrrelOne irrel fp.id true) freshId fb)),
          .alt boolTrueLayout []
            (.let_ tp.id .erased .erased
              (toMonoCode (updIrrelOne irrel tp.id true) freshId tb)) ]
    if irrel.contains x then
      .let_ freshId .erased .erased (mkCases freshId)
    else
      mkCases x
  | .ret a =>
    .ret (toMonoArg irrel a)
  | .unreach ty =>
    .unreach ty

/-- Monomorphize a list of `LcBaseAlt`s. -/
@[expose] def toMonoAlts (irrel : List Nat) (freshId : Nat) : List LcBaseAlt → List LcMonoAlt
  | [] => []
  | .alt layout ps b :: rest =>
    .alt layout (ps.map (·.toMonoParam)) (toMonoCode (updIrrelParams irrel ps) freshId b) ::
      toMonoAlts irrel freshId rest
  | .dflt b :: rest =>
    .dflt (toMonoCode irrel freshId b) :: toMonoAlts irrel freshId rest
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

/-! ## 3. Simulation Invariant & Helper Lemmas -/

/-- Simulation relation between `Phase.base` `(F_b, ρ_b)` and `Phase.mono` `(F_m, ρ_m)` below
the fixed scratch high-water mark `freshId`. -/
structure ToMonoEnvSim (irrel : List Nat) (freshId : Nat)
    (F_b : MFEnv) (ρ_b : PValEnv) (F_m : MFEnv) (ρ_m : PValEnv) : Prop where
  irrel_val : ∀ x, x < freshId → irrel.contains x = true → ρ_b x = some .erased ∧ F_b x = none
  rel_val   : ∀ x, x < freshId → irrel.contains x = false → ρ_m x = ρ_b x
  funs_le   : ∀ f, f < freshId → MFOptLe (F_b f) (F_m f)

private theorem toMonoEnvSim_set_fresh {irrel : List Nat} {freshId fid : Nat}
    {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv} {v : PVal}
    (hge : freshId ≤ fid) (h : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m) :
    ToMonoEnvSim irrel freshId F_b ρ_b (F_m.erase fid) (ρ_m.set fid v) where
  irrel_val := h.irrel_val
  rel_val := fun x hx hc => by
    have hne : x ≠ fid := by omega
    simp [PValEnv.set, hne, h.rel_val x hx hc]
  funs_le := fun f hf => by
    have hne : f ≠ fid := by omega
    simp [MFEnv.erase, hne]
    exact h.funs_le f hf

private theorem contains_eraseNats_single (irrel : List Nat) (x u : Nat) :
    (eraseNats irrel [x]).contains u = (if u = x then false else irrel.contains u) := by
  by_cases hux : u = x
  · subst hux
    rw [ite_eq_left rfl]
    cases hc : (eraseNats irrel [u]).contains u with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      rw [mem_eraseNats_iff] at hm
      have hm2 := hm.2
      simp at hm2
  · rw [ite_eq_right hux]
    cases hc1 : (eraseNats irrel [x]).contains u with
    | true =>
      have hm := List.contains_iff_mem.mp hc1
      rw [mem_eraseNats_iff] at hm
      exact (List.contains_iff_mem.mpr hm.1).symm
    | false =>
      cases hc2 : irrel.contains u with
      | false => rfl
      | true =>
        have hnot : u ∉ ([x] : List Nat) := fun hmem => hux (List.mem_singleton.mp hmem)
        have hm := mem_eraseNats_of_not_mem (List.contains_iff_mem.mp hc2) hnot
        rw [List.contains_iff_mem.mpr hm] at hc1
        contradiction

private theorem contains_updIrrelOne (irrel : List Nat) (x : Nat) (isIrrel : Bool) (u : Nat) :
    (updIrrelOne irrel x isIrrel).contains u = (if u = x then isIrrel else irrel.contains u) := by
  dsimp only [updIrrelOne]
  cases isIrrel with
  | true =>
    by_cases hux : u = x
    · subst hux; simp
    · simp [hux]
  | false =>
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
    · subst hux
      simp only [↓reduceIte] at hc
      subst hc
      simp [PValEnv.set, MFEnv.erase]
    · simp only [hux, ↓reduceIte] at hc
      simp only [PValEnv.set, MFEnv.erase, hux, ↓reduceIte]
      exact h.irrel_val u hu hc
  rel_val := fun u hu hc => by
    rw [contains_updIrrelOne] at hc
    by_cases hux : u = x
    · subst hux
      simp only [↓reduceIte] at hc
      simp [PValEnv.set, hc, hr hc]
    · simp only [hux, ↓reduceIte] at hc
      simp only [PValEnv.set, hux, ↓reduceIte]
      exact h.rel_val u hu hc
  funs_le := fun f hf => by
    by_cases hfx : f = x
    · subst hfx; simp [MFEnv.erase, MFOptLe]
    · simp only [MFEnv.erase, hfx, ↓reduceIte]
      exact h.funs_le f hf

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
  | p :: ps, v :: vs, irrel, freshId, F_b, ρ_b, F_m, ρ_m, hlen, h => by
    dsimp only [updIrrelParams, baseParamIds, List.map, MFEnv.eraseList, bindBaseParams,
      paramIds, PValEnv.bindAll, LcBaseParam.toMonoParam]
    exact toMonoEnvSim_bind_params ps vs (Nat.succ.inj hlen)
      (toMonoEnvSim_bind_let (fun _ => rfl) h)

private theorem toMonoEnvSim_empty (freshId : Nat) :
    ToMonoEnvSim [] freshId MFEnv.empty PValEnv.empty MFEnv.empty PValEnv.empty where
  irrel_val := fun _ _ hc => by simp at hc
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
    | true =>
      dsimp only [PValEnv.evalArg]
      exact (hsim.irrel_val x ha hc).1.symm
    | false =>
      dsimp only [PValEnv.evalArg]
      exact hsim.rel_val x ha hc

private theorem evalMonoArgs_sim {irrel : List Nat} {freshId : Nat}
    {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv}
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m) :
    ∀ (as : List LcBaseArg), LcBaseArg.maxIdList as < freshId →
      ρ_m.evalArgs (toMonoArgs irrel as) = evalBaseArgs ρ_b as
  | [], _ => rfl
  | a :: as, ha => by
    dsimp only [LcBaseArg.maxIdList] at ha
    have ha1 : a.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) ha
    have ha2 : LcBaseArg.maxIdList as < freshId := Nat.lt_of_le_of_lt (Nat.le_max_right ..) ha
    have ih := evalMonoArgs_sim hsim as ha2
    dsimp only [toMonoArgs, List.map, PValEnv.evalArgs, evalBaseArgs] at ih ⊢
    rw [evalMonoArg_sim hsim a ha1, ih]
    cases evalBaseArg ρ_b a <;> cases evalBaseArgs ρ_b as <;> rfl

private theorem evalMonoConstArgs_sim {irrel : List Nat} {freshId : Nat}
    {F_b : MFEnv} {ρ_b : PValEnv} {F_m : MFEnv} {ρ_m : PValEnv}
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m) :
    ∀ (mask : List Bool) (as : List LcBaseArg) (rawVs : List PVal),
      LcBaseArg.maxIdList as < freshId →
      evalBaseArgs ρ_b as = some rawVs →
      ρ_m.evalArgs (toMonoConstArgs irrel mask as) = some (applyBoolMask mask rawVs)
  | [], as, rawVs, ha, hev => by
    dsimp only [toMonoConstArgs, applyBoolMask]
    rw [evalMonoArgs_sim hsim as ha]
    exact hev
  | b :: _, [], rawVs, _, hev => by
    dsimp only [evalBaseArgs] at hev
    injection hev with h'; subst h'
    cases b <;> rfl
  | true :: ms, a :: as, rawVs, ha, hev => by
    dsimp only [LcBaseArg.maxIdList] at ha
    have ha2 : LcBaseArg.maxIdList as < freshId := Nat.lt_of_le_of_lt (Nat.le_max_right ..) ha
    dsimp only [evalBaseArgs] at hev
    cases h1 : evalBaseArg ρ_b a <;> cases h2 : evalBaseArgs ρ_b as <;> simp [h1, h2] at hev
    subst hev
    dsimp only [toMonoConstArgs, PValEnv.evalArgs, PValEnv.evalArg, applyBoolMask]
    rw [evalMonoConstArgs_sim hsim ms as _ ha2 h2]
  | false :: ms, a :: as, rawVs, ha, hev => by
    dsimp only [LcBaseArg.maxIdList] at ha
    have ha1 : a.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) ha
    have ha2 : LcBaseArg.maxIdList as < freshId := Nat.lt_of_le_of_lt (Nat.le_max_right ..) ha
    dsimp only [evalBaseArgs] at hev
    cases h1 : evalBaseArg ρ_b a <;> cases h2 : evalBaseArgs ρ_b as <;> simp [h1, h2] at hev
    subst hev
    dsimp only [toMonoConstArgs, PValEnv.evalArgs, applyBoolMask]
    rw [evalMonoArg_sim hsim a ha1, h1, evalMonoConstArgs_sim hsim ms as _ ha2 h2]

private theorem monoArgToVal_wp {ar : PArity} {Δ : PEnv} {F : MFEnv} {ρ : PValEnv}
    {ty : LcTy} {ma : LcArg} {K : PPost} {X : PXPost} {v : PVal}
    (hev : ρ.evalArg ma = some v) (hK : K v) :
    MVal.wp ar Δ F ρ ty (monoArgToVal ma) K X := by
  cases ma with
  | erased =>
    dsimp only [PValEnv.evalArg] at hev
    injection hev with h'; subst h'
    exact hK
  | var y =>
    dsimp only [PValEnv.evalArg, monoArgToVal, MVal.wp] at hev ⊢
    rw [hev]
    exact hK

private theorem maxIdList_take_le (n : Nat) :
    ∀ (as : List LcBaseArg), LcBaseArg.maxIdList (as.take n) ≤ LcBaseArg.maxIdList as := by
  induction n with
  | zero => intro _; simp [LcBaseArg.maxIdList]
  | succ k ih =>
    intro as
    cases as with
    | nil => simp [LcBaseArg.maxIdList]
    | cons a rest =>
      dsimp only [List.take, LcBaseArg.maxIdList]
      exact Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans (ih rest) (Nat.le_max_right ..)⟩

private theorem maxIdList_drop_le (n : Nat) :
    ∀ (as : List LcBaseArg), LcBaseArg.maxIdList (as.drop n) ≤ LcBaseArg.maxIdList as := by
  induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro as
    cases as with
    | nil => simp [LcBaseArg.maxIdList]
    | cons a rest =>
      dsimp only [List.drop, LcBaseArg.maxIdList]
      exact Nat.le_trans (ih rest) (Nat.le_max_right ..)

private theorem evalBaseArgs_take :
    ∀ (n : Nat) (as : List LcBaseArg) (vs : List PVal) (ρ : PValEnv),
      evalBaseArgs ρ as = some vs → evalBaseArgs ρ (as.take n) = some (vs.take n)
  | 0, _, _, _, _ => rfl
  | _ + 1, [], vs, _, hev => by
    dsimp only [evalBaseArgs] at hev
    injection hev with h'; subst h'; rfl
  | k + 1, a :: rest, vs, ρ, hev => by
    dsimp only [evalBaseArgs] at hev
    cases h1 : evalBaseArg ρ a <;> cases h2 : evalBaseArgs ρ rest <;> simp [h1, h2] at hev
    subst hev
    dsimp only [List.take, evalBaseArgs]
    rw [h1, evalBaseArgs_take k rest _ ρ h2]

private theorem evalBaseArgs_drop :
    ∀ (n : Nat) (as : List LcBaseArg) (vs : List PVal) (ρ : PValEnv),
      evalBaseArgs ρ as = some vs → evalBaseArgs ρ (as.drop n) = some (vs.drop n)
  | 0, as, vs, ρ, hev => hev
  | _ + 1, [], vs, _, hev => by
    dsimp only [evalBaseArgs] at hev
    injection hev with h'; subst h'; rfl
  | k + 1, a :: rest, vs, ρ, hev => by
    dsimp only [evalBaseArgs] at hev
    cases h1 : evalBaseArg ρ a <;> cases h2 : evalBaseArgs ρ rest <;> simp [h1, h2] at hev
    subst hev
    exact evalBaseArgs_drop k rest _ ρ h2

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
  | a :: rest, vs, F_m, ρ_m, hsim, hmax, hev, hinner => by
    dsimp only [LcBaseArg.maxIdList] at hmax
    have ha1 : a.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hmax
    have ha2 : LcBaseArg.maxIdList rest < freshId := Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax
    dsimp only [evalBaseArgs] at hev
    cases h1 : evalBaseArg ρ_b a <;> cases h2 : evalBaseArgs ρ_b rest <;> simp [h1, h2] at hev
    rename_i va vrest
    dsimp only [bindDroppedArgs, MWp]
    have hma : ρ_m.evalArg (toMonoArg irrel a) = some va := by
      rw [evalMonoArg_sim hsim a ha1]; exact h1
    refine monoArgToVal_wp hma ?_
    exact bindDroppedArgs_mwp rest vrest (F_m.erase freshId) (ρ_m.set freshId va)
      (toMonoEnvSim_set_fresh (Nat.le_refl freshId) hsim) ha2 h2 hinner

private theorem const_call_wp_sim {ar : PArity} {Δ : PEnv} {F_m : MFEnv} {ρ_m : PValEnv}
    {ty : LcTy} {f : String} {mas : List LcArg} {vs : List PVal}
    {K₁ K₂ : PPost} {X : PXPost}
    (hmas : ρ_m.evalArgs mas = some vs)
    (hK : ∀ r, K₁ r → K₂ r)
    (h : if f == "outOfBounds._redArg" then
           match id vs with
           | [dv] => K₁ dv
           | _ => False
         else if pIsPrimName f then
           match primP f vs with
           | some r => K₁ r
           | none =>
             match ar f with
             | some a => if vs.length < a then K₁ (.clo f a vs) else False
             | none => False
         else
           match ar f with
           | some a =>
             if vs.length < a then K₁ (.clo f a vs)
             else if vs.length = a then
               ∃ P E, Δ f vs P E ∧ (∀ r, P r → K₁ r) ∧ (∀ c, E c → X c)
             else if a = 0 then False
             else
               ∃ P E, Δ f (vs.take a) P E ∧
                 (∀ r, P r → PApply Δ r (vs.drop a) K₁ X) ∧ (∀ c, E c → X c)
           | none =>
             ∃ P E, Δ f vs P E ∧ (∀ r, P r → K₁ r) ∧ (∀ c, E c → X c)) :
    MVal.wp ar Δ F_m ρ_m ty (.const f mas) K₂ X := by
  have h1 : MVal.wp ar Δ F_m ρ_m ty (.const f mas) K₁ X := by
    dsimp only [MVal.wp]; rw [hmas]; exact h
  exact MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
    (fun u _ => MFOptLe.refl (F_m u)) (fun _ _ => rfl) hK (fun _ hc => hc) h1

private theorem fvar_call_wp_sim {ar : PArity} {Δ : PEnv} {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    {ty : LcTy} {f : Nat} {mas : List LcArg} {vs : List PVal}
    {K₁ K₂ : PPost} {X : PXPost}
    (hmas : ρ_m.evalArgs mas = some vs)
    (hF : MFOptLe (F_b f) (F_m f))
    (hρ : ρ_m f = ρ_b f)
    (hK : ∀ r, K₁ r → K₂ r)
    (h : match F_b f with
         | some (arity, Sf) =>
           if arity = 0 ∨ vs.length < arity then False
           else if vs.length = arity then
             ∃ P E, Sf vs P E ∧ (∀ r, P r → K₁ r) ∧ (∀ c, E c → X c)
           else
             ∃ P E, Sf (vs.take arity) P E ∧
               (∀ r, P r → PApply Δ r (vs.drop arity) K₁ X) ∧ (∀ c, E c → X c)
         | none =>
           match ρ_b f with
           | some fn => if vs.isEmpty then K₁ fn else PApply Δ fn vs K₁ X
           | none => False) :
    MVal.wp ar Δ F_m ρ_m ty (.fvar f mas) K₂ X := by
  dsimp only [MVal.wp]
  rw [hmas]
  dsimp only
  cases hf1 : F_b f with
  | some p1 =>
    rw [hf1] at h hF
    cases hf2 : F_m f with
    | none => rw [hf2] at hF; exact False.elim hF
    | some p2 =>
      rw [hf2] at hF
      rcases p1 with ⟨a1, S1⟩
      rcases p2 with ⟨a2, S2⟩
      rcases hF with ⟨rfl, hSle⟩
      dsimp only at h ⊢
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
              (vs.drop a1) (hP r hr),
            hE⟩
  | none =>
    rw [hf1] at h hF
    cases hf2 : F_m f with
    | some _ => rw [hf2] at hF; exact False.elim hF
    | none =>
      dsimp only at h ⊢
      rw [hρ]
      cases hrf : ρ_b f with
      | none => rw [hrf] at h; exact False.elim h
      | some fn =>
        rw [hrf] at h
        dsimp only at h ⊢
        by_cases hemp : vs.isEmpty = true
        · rw [ite_eq_left hemp] at h ⊢; exact hK fn h
        · rw [ite_eq_right hemp] at h ⊢
          exact PApply_conseq (PEnv.le_refl Δ) hK (fun _ hc => hc) fn vs h

/-! ## 4. Main `toMonoCode_sim` & `toMono_sim` Theorems (`<= std3`) -/

private theorem toMonoLet_sim {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {irrel : List Nat} {freshId x : Nat} {ty : LcTy} {isIrrel : Bool} {v : LcBaseVal}
    {k : LcBaseCode} {F_b F_m : MFEnv} {ρ_b ρ_m : PValEnv}
    (_hx : x < freshId) (hv : v.maxId < freshId)
    (hsim : ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m)
    (ihk : ∀ (F_m' : MFEnv) (ρ_m' : PValEnv) (r : PVal),
      ToMonoEnvSim (updIrrelOne irrel x isIrrel) freshId
        (F_b.erase x) (ρ_b.set x (if isIrrel then .erased else r)) F_m' ρ_m' →
      BWp ar Δ (F_b.erase x) J (ρ_b.set x (if isIrrel then .erased else r)) Q X k →
      MWp ar Δ F_m' J ρ_m' Q X (toMonoCode (updIrrelOne irrel x isIrrel) freshId k))
    (h : BVal.wp ar Δ F_b ρ_b ty v
      (fun r => BWp ar Δ (F_b.erase x) J (ρ_b.set x (if isIrrel then .erased else r)) Q X k) X) :
    MWp ar Δ F_m J ρ_m Q X (toMonoCode irrel freshId (.let_ x ty isIrrel v k)) := by
  cases v with
  | lit l =>
    dsimp only [toMonoCode, MWp]
    cases isIrrel with
    | true =>
      dsimp only [MVal.wp]
      cases l <;> exact ihk _ _ _ (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim) h
    | false =>
      cases l <;> exact ihk _ _ _ (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | erased =>
    dsimp only [toMonoCode, MWp, MVal.wp, BVal.wp] at h ⊢
    exact ihk _ _ .erased
      (toMonoEnvSim_bind_let (fun _ => rfl) hsim)
      (by cases isIrrel <;> exact h)
  | copy y =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases hby : ρ_b y with
    | none => simp [hby] at h
    | some r =>
      simp only [hby] at h
      dsimp only [toMonoCode, MWp]
      cases isIrrel with
      | true =>
        simp only [Bool.true_or, ↓reduceIte]
        dsimp only [MVal.wp]
        exact ihk _ _ r (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim) h
      | false =>
        cases hcy : irrel.contains y with
        | true =>
          have he := (hsim.irrel_val y hv hcy).1
          rw [hby] at he
          injection he with hr_eq
          subst hr_eq
          simp only [Bool.false_or, ↓reduceIte]
          dsimp only [MVal.wp]
          exact ihk _ _ .erased (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
        | false =>
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          dsimp only [MVal.wp]
          rw [hsim.rel_val y hv hcy, hby]
          exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | natZero =>
    dsimp only [toMonoCode, MWp, BVal.wp] at h ⊢
    cases isIrrel with
    | true =>
      dsimp only [↓reduceIte, MVal.wp]
      exact ihk _ _ (.nat 0) (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim) h
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte, MVal.wp]
      exact ihk _ _ (.nat 0) (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | natSucc a =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases ha : evalBaseArg ρ_b a with
    | none => simp [ha] at h
    | some av =>
      simp only [ha] at h
      cases av with
      | nat n =>
        dsimp only at h
        dsimp only [toMonoCode, MWp, MVal.wp]
        have hsim1 := toMonoEnvSim_set_fresh (v := .nat 1) (Nat.le_refl freshId) hsim
        have hma : (ρ_m.set freshId (.nat 1)).evalArg (toMonoArg irrel a) = some (.nat n) := by
          rw [evalMonoArg_sim hsim1 a hv]; exact ha
        have hargs : (ρ_m.set freshId (.nat 1)).evalArgs
            [toMonoArg irrel a, .var freshId] = some [.nat n, .nat 1] := by
          dsimp only [PValEnv.evalArgs]
          rw [hma]
          simp [PValEnv.evalArg, PValEnv.set]
        rw [hargs]
        dsimp only
        have hnoob : ¬ (("Nat.add" == "outOfBounds._redArg") = true) := by decide
        have hprim : pIsPrimName "Nat.add" = true := rfl
        have hpr : primP "Nat.add" [.nat n, .nat 1] = some (.nat (n + 1)) := rfl
        rw [ite_eq_right hnoob, ite_eq_left hprim, hpr]
        dsimp only
        have hsim2 := toMonoEnvSim_set_fresh (v := .nat (n + 1))
          (by omega : freshId ≤ freshId + 1) hsim1
        cases isIrrel with
        | true =>
          simp only [↓reduceIte]
          dsimp only [MWp, MVal.wp]
          exact ihk _ _ (.nat (n + 1)) (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim2) h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [MWp, MVal.wp]
          simp only [PValEnv.set, ↓reduceIte]
          exact ihk _ _ (.nat (n + 1)) (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) h
      | _ => simp at h
  | decidableCtor b pArg hArg =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    have hpMax : pArg.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hv
    have hhMax : hArg.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_right ..) hv
    cases hp : evalBaseArg ρ_b pArg <;> cases hh : evalBaseArg ρ_b hArg <;> simp [hp, hh] at h
    rename_i pv hv'
    dsimp only [toMonoCode, MWp]
    have hmp : ρ_m.evalArg (toMonoArg irrel pArg) = some pv := by
      rw [evalMonoArg_sim hsim pArg hpMax]; exact hp
    refine monoArgToVal_wp hmp ?_
    have hsim1 := toMonoEnvSim_set_fresh (v := pv) (Nat.le_refl freshId) hsim
    have hmh : (ρ_m.set freshId pv).evalArg (toMonoArg irrel hArg) = some hv' := by
      rw [evalMonoArg_sim hsim1 hArg hhMax]; exact hh
    refine monoArgToVal_wp hmh ?_
    have hsim2 := toMonoEnvSim_set_fresh (v := hv') (Nat.le_refl freshId) hsim1
    cases isIrrel with
    | true =>
      simp only [↓reduceIte]
      dsimp only [MVal.wp]
      exact ihk _ _ (PVal.bool b) (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim2) h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [MVal.wp]
      have hbool : PVal.bits (LcTy.uint8.width)
          (BitVec.ofNat LcTy.uint8.width (if b then 1 else 0)) = PVal.bool b := by
        cases b <;> rfl
      rw [hbool]
      exact ihk _ _ (PVal.bool b) (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) h
  | quotMk tArg rArg vArg =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    have htMax : tArg.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hv
    have hrvMax : Nat.max rArg.maxId vArg.maxId < freshId :=
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) hv
    have hrMax : rArg.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hrvMax
    have hvMax : vArg.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_right ..) hrvMax
    cases ht : evalBaseArg ρ_b tArg <;> cases hr : evalBaseArg ρ_b rArg <;>
      cases hval : evalBaseArg ρ_b vArg <;> simp [ht, hr, hval] at h
    rename_i tv rv vv
    dsimp only [toMonoCode, MWp]
    have hmt : ρ_m.evalArg (toMonoArg irrel tArg) = some tv := by
      rw [evalMonoArg_sim hsim tArg htMax]; exact ht
    refine monoArgToVal_wp hmt ?_
    have hsim1 := toMonoEnvSim_set_fresh (v := tv) (Nat.le_refl freshId) hsim
    have hmr : (ρ_m.set freshId tv).evalArg (toMonoArg irrel rArg) = some rv := by
      rw [evalMonoArg_sim hsim1 rArg hrMax]; exact hr
    refine monoArgToVal_wp hmr ?_
    have hsim2 := toMonoEnvSim_set_fresh (v := rv) (Nat.le_refl freshId) hsim1
    cases isIrrel with
    | true =>
      simp only [↓reduceIte]
      dsimp only [MVal.wp]
      exact ihk _ _ vv (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim2) h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmv : ((ρ_m.set freshId tv).set freshId rv).evalArg (toMonoArg irrel vArg) =
          some vv := by
        rw [evalMonoArg_sim hsim2 vArg hvMax]; exact hval
      refine monoArgToVal_wp hmv ?_
      exact ihk _ _ vv (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) h
  | ctor layout numParams as =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases has : evalBaseArgs ρ_b as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h
      have hlenEq : vs.length = as.length := by
        clear h hv
        induction as generalizing vs with
        | nil =>
          dsimp only [evalBaseArgs] at has
          injection has with h'; subst h'; rfl
        | cons a rest ih =>
          dsimp only [evalBaseArgs] at has
          cases h1 : evalBaseArg ρ_b a <;> cases h2 : evalBaseArgs ρ_b rest <;>
            simp [h1, h2] at has
          subst has
          simp [ih _ h2]
      dsimp only [toMonoCode]
      by_cases hle : numParams ≤ as.length
      · have hleVs : numParams ≤ vs.length := hlenEq ▸ hle
        rw [ite_eq_left hleVs] at h
        rw [ite_eq_left hle]
        cases hmk : mkMonoCtor ty layout (vs.drop numParams) with
        | none => simp [hmk] at h
        | some r =>
          simp only [hmk] at h
          have htakeMax : LcBaseArg.maxIdList (as.take numParams) < freshId :=
            Nat.lt_of_le_of_lt (maxIdList_take_le numParams as) hv
          have hdropMax : LcBaseArg.maxIdList (as.drop numParams) < freshId :=
            Nat.lt_of_le_of_lt (maxIdList_drop_le numParams as) hv
          have htakeEv := evalBaseArgs_take numParams as vs ρ_b has
          have hdropEv := evalBaseArgs_drop numParams as vs ρ_b has
          cases isIrrel with
          | true =>
            simp only [↓reduceIte]
            refine bindDroppedArgs_mwp (as.take numParams) (vs.take numParams)
              F_m ρ_m hsim htakeMax htakeEv fun F_m1 ρ_m1 hsim1 => ?_
            dsimp only [MWp, MVal.wp]
            rw [evalMonoArgs_sim hsim1 (as.drop numParams) hdropMax, hdropEv]
            dsimp only
            rw [hmk]
            dsimp only [MWp, MVal.wp]
            have hsim2 := toMonoEnvSim_set_fresh (v := r) (Nat.le_refl freshId) hsim1
            exact ihk _ _ r (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim2) h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine bindDroppedArgs_mwp (as.take numParams) (vs.take numParams)
              F_m ρ_m hsim htakeMax htakeEv fun F_m1 ρ_m1 hsim1 => ?_
            dsimp only [MWp, MVal.wp]
            rw [evalMonoArgs_sim hsim1 (as.drop numParams) hdropMax, hdropEv]
            dsimp only
            rw [hmk]
            exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim1) h
      · have hnleVs : ¬ (numParams ≤ vs.length) := hlenEq ▸ hle
        rw [ite_eq_right hnleVs] at h
        exact False.elim h
  | proj ci fi y =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases hp : (ρ_b y).bind (evalMonoProj ci fi) with
    | none => simp [hp] at h
    | some r =>
      simp only [hp] at h
      dsimp only [toMonoCode]
      cases hcy : irrel.contains y with
      | true =>
        simp only [↓reduceIte]
        have hy_er : ρ_b y = some .erased := (hsim.irrel_val y hv hcy).1
        rw [hy_er] at hp
        dsimp only [Option.bind] at hp
        dsimp only [MWp, MVal.wp]
        simp only [PValEnv.set, ↓reduceIte, Option.bind]
        rw [hp]
        dsimp only [MWp, MVal.wp]
        have hsim1 := toMonoEnvSim_set_fresh (v := .erased) (Nat.le_refl freshId) hsim
        have hsim2 := toMonoEnvSim_set_fresh (v := r) (by omega : freshId ≤ freshId + 1) hsim1
        cases isIrrel with
        | true =>
          simp only [↓reduceIte]
          exact ihk _ _ r (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim2) h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hy_eq : ρ_m y = ρ_b y := hsim.rel_val y hv hcy
        cases isIrrel with
        | true =>
          simp only [↓reduceIte]
          dsimp only [MWp, MVal.wp]
          rw [hy_eq, hp]
          dsimp only [MWp, MVal.wp]
          have hsim1 := toMonoEnvSim_set_fresh (v := r) (Nat.le_refl freshId) hsim
          exact ihk _ _ r (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim1) h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [MWp, MVal.wp]
          rw [hy_eq, hp]
          exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim) h
  | const f mask as =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    cases has : evalBaseArgs ρ_b as with
    | none => simp [has] at h
    | some rawVs =>
      simp only [has] at h
      have hmas : ρ_m.evalArgs (toMonoConstArgs irrel mask as) =
          some (applyBoolMask mask rawVs) :=
        evalMonoConstArgs_sim hsim mask as rawVs hv has
      dsimp only [toMonoCode]
      cases isIrrel with
      | true =>
        simp only [↓reduceIte]
        dsimp only [MWp]
        refine const_call_wp_sim hmas (fun r hk => ?_) h
        dsimp only [MWp, MVal.wp]
        have hsim1 := toMonoEnvSim_set_fresh (v := r) (Nat.le_refl freshId) hsim
        exact ihk _ _ r (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim1) hk
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [MWp]
        exact const_call_wp_sim hmas
          (fun r hk => ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim) hk) h
  | fvar f as =>
    dsimp only [BVal.wp, LcBaseVal.maxId] at h hv
    have hfMax : f < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hv
    have hasMax : LcBaseArg.maxIdList as < freshId :=
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) hv
    cases has : evalBaseArgs ρ_b as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h
      have hmas : ρ_m.evalArgs (toMonoArgs irrel as) = some vs := by
        rw [evalMonoArgs_sim hsim as hasMax]; exact has
      dsimp only [toMonoCode]
      cases hcf : irrel.contains f with
      | true =>
        simp only [↓reduceIte]
        rcases hsim.irrel_val f hfMax hcf with ⟨hrf, hFf⟩
        rw [hFf, hrf] at h
        dsimp only at h
        dsimp only [MWp, MVal.wp]
        have hsim1 := toMonoEnvSim_set_fresh (v := .erased) (Nat.le_refl freshId) hsim
        have hmas1 : (ρ_m.set freshId .erased).evalArgs (toMonoArgs irrel as) = some vs := by
          rw [evalMonoArgs_sim hsim1 as hasMax]; exact has
        rw [hmas1]
        simp only [MFEnv.erase, ↓reduceIte, PValEnv.set]
        by_cases hemp : vs.isEmpty = true
        · rw [ite_eq_left hemp] at h ⊢
          have hsim2 := toMonoEnvSim_set_fresh (v := .erased)
            (by omega : freshId ≤ freshId + 1) hsim1
          cases isIrrel with
          | true =>
            simp only [↓reduceIte]
            exact ihk _ _ .erased (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim2) h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ihk _ _ .erased (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) h
        · rw [ite_eq_right hemp] at h ⊢
          exact PApply_conseq (PEnv.le_refl Δ)
            (fun r hk => by
              have hsim2 := toMonoEnvSim_set_fresh (v := r)
                (by omega : freshId ≤ freshId + 1) hsim1
              cases isIrrel with
              | true =>
                simp only [↓reduceIte]
                exact ihk _ _ r (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim2) hk
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim2) hk)
            (fun _ hc => hc) .erased vs h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrf_eq : ρ_m f = ρ_b f := hsim.rel_val f hfMax hcf
        have hFf_le : MFOptLe (F_b f) (F_m f) := hsim.funs_le f hfMax
        cases isIrrel with
        | true =>
          simp only [↓reduceIte]
          dsimp only [MWp]
          refine fvar_call_wp_sim hmas hFf_le hrf_eq (fun r hk => ?_) h
          dsimp only [MWp, MVal.wp]
          have hsim1 := toMonoEnvSim_set_fresh (v := r) (Nat.le_refl freshId) hsim
          exact ihk _ _ r (toMonoEnvSim_bind_let (by intro h0; contradiction) hsim1) hk
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [MWp]
          exact fvar_call_wp_sim hmas hFf_le hrf_eq
            (fun r hk => ihk _ _ r (toMonoEnvSim_bind_let (fun _ => rfl) hsim) hk) h

mutual
/-- Code-level simulation theorem for `toMonoCode`. -/
theorem toMonoCode_sim {ar : PArity} {Δ : PEnv} {freshId : Nat} :
    ∀ (c : LcBaseCode) {irrel : List Nat} {F_b F_m : MFEnv} {J : PJEnv}
      {ρ_b ρ_m : PValEnv} {Q : PPost} {X : PXPost},
      c.maxId < freshId →
      ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m →
      BWp ar Δ F_b J ρ_b Q X c →
      MWp ar Δ F_m J ρ_m Q X (toMonoCode irrel freshId c)
  | .let_ x ty isIrrel v k, irrel, F_b, F_m, J, ρ_b, ρ_m, Q, X, hmax, hsim, h => by
    dsimp only [LcBaseCode.maxId] at hmax
    have hx : x < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hmax
    have hvk : Nat.max v.maxId k.maxId < freshId :=
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax
    have hv : v.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hvk
    have hk : k.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_right ..) hvk
    exact toMonoLet_sim hx hv hsim
      (fun F_m' ρ_m' _ hsim' hbk => toMonoCode_sim k hk hsim' hbk) h
  | .fun_ f ps retTy body k, irrel, F_b, F_m, J, ρ_b, ρ_m, Q, X, hmax, hsim, h => by
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hbodyMax : body.maxId < freshId := hmax.2.2.1
    have hkMax : k.maxId < freshId := hmax.2.2.2
    have hempEq : (ps.map (·.toMonoParam)).isEmpty = ps.isEmpty := by cases ps <;> rfl
    rw [hempEq]
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp] at h ⊢
      refine toMonoCode_sim k hkMax ?_ h
      refine { irrel_val := ?_, rel_val := ?_, funs_le := ?_ }
      · intro u hu hc
        rw [contains_eraseNats_single] at hc
        by_cases huf : u = f
        · subst huf; simp at hc
        · simp only [huf, ↓reduceIte] at hc
          simp only [valEnvErase, MFEnv.set, huf, ↓reduceIte]
          exact hsim.irrel_val u hu hc
      · intro u hu hc
        rw [contains_eraseNats_single] at hc
        by_cases huf : u = f
        · subst huf; simp [valEnvErase]
        · simp only [huf, ↓reduceIte] at hc
          simp only [valEnvErase, huf, ↓reduceIte]
          exact hsim.rel_val u hu hc
      · intro g hg
        by_cases hgf : g = f
        · subst hgf
          simp only [MFEnv.set, ↓reduceIte, MFOptLe, List.length_map, true_and]
          intro as P E ⟨hlen, hbody⟩
          refine ⟨by simp [hlen], ?_⟩
          exact toMonoCode_sim body hbodyMax (toMonoEnvSim_bind_params ps as hlen hsim) hbody
        · simp only [MFEnv.set, hgf, ↓reduceIte]
          exact hsim.funs_le g hg
  | .jp j ps retTy body k, irrel, F_b, F_m, J, ρ_b, ρ_m, Q, X, hmax, hsim, h => by
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hbodyMax : body.maxId < freshId := hmax.2.2.1
    have hkMax : k.maxId < freshId := hmax.2.2.2
    intro Jj hcl
    refine toMonoCode_sim k hkMax hsim (h Jj fun as hlen hbody => ?_)
    have hlen' : as.length = (ps.map (·.toMonoParam)).length := by simp [hlen]
    exact hcl as hlen'
      (toMonoCode_sim body hbodyMax (toMonoEnvSim_bind_params ps as hlen hsim) hbody)
  | .jmp j as, irrel, F_b, F_m, J, ρ_b, ρ_m, _, _, hmax, hsim, h => by
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode, MWp] at hmax h ⊢
    have hasMax : LcBaseArg.maxIdList as < freshId :=
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax
    rw [evalMonoArgs_sim hsim as hasMax]
    exact h
  | .cases (.data x retTy alts), irrel, F_b, F_m, J, ρ_b, ρ_m, Q, X, hmax, hsim, h => by
    dsimp only [LcBaseCode.maxId, LcBaseCases.maxId, BWp, toMonoCode] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hxMax : x < freshId := hmax.1
    have haltsMax : LcBaseAlt.maxIdList alts < freshId := hmax.2
    cases hcx : irrel.contains x with
    | true =>
      simp only [↓reduceIte]
      have hx_er : ρ_b x = some .erased := (hsim.irrel_val x hxMax hcx).1
      rw [hx_er] at h
      dsimp only [PVal.tag?] at h
      dsimp only [MWp, MVal.wp]
      simp only [PValEnv.set, ↓reduceIte]
      dsimp only [PVal.tag?]
      have hsim1 := toMonoEnvSim_set_fresh (v := .erased) (Nat.le_refl freshId) hsim
      exact toMonoCtorAlts_sim .erased 0 alts haltsMax hsim1
        (toMonoDfltAlts_sim alts haltsMax hsim1) h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [MWp]
      rw [hsim.rel_val x hxMax hcx]
      cases hxv : ρ_b x with
      | none => simp [hxv] at h
      | some xv =>
        simp only [hxv] at h ⊢
        cases htag : xv.tag? with
        | none => simp [htag] at h
        | some tag =>
          simp only [htag] at h ⊢
          exact toMonoCtorAlts_sim xv tag alts haltsMax hsim
            (toMonoDfltAlts_sim alts haltsMax hsim) h
  | .cases (.natCases x retTy zeroBody sp succBody),
    irrel, F_b, F_m, J, ρ_b, ρ_m, Q, X, hmax, hsim, h => by
    dsimp only [LcBaseCode.maxId, LcBaseCases.maxId, BWp, toMonoCode] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hxMax : x < freshId := hmax.1
    have hzbMax : zeroBody.maxId < freshId := hmax.2.2.1
    have hsbMax : succBody.maxId < freshId := hmax.2.2.2
    cases hcx : irrel.contains x with
    | true =>
      have hx_er : ρ_b x = some .erased := (hsim.irrel_val x hxMax hcx).1
      rw [hx_er] at h
      exact False.elim h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbx : ρ_b x with
      | none => simp [hbx] at h
      | some xv =>
        rw [hbx] at h
        cases xv with
        | nat n =>
          have hsim1 := toMonoEnvSim_set_fresh (v := .nat 0) (Nat.le_refl freshId) hsim
          have hx1 : (ρ_m.set freshId (.nat 0)) x = some (.nat n) := by
            rw [hsim1.rel_val x hxMax hcx, hbx]
          cases n with
          | zero =>
            dsimp only at h
            dsimp only [MWp, MVal.wp]
            have hargs : (ρ_m.set freshId (.nat 0)).evalArgs [.var x, .var freshId] =
                some [.nat 0, .nat 0] := by
              dsimp only [PValEnv.evalArgs, PValEnv.evalArg]
              rw [hx1]
              simp [PValEnv.set]
            rw [hargs]
            dsimp only
            have hnoob : ¬ (("Nat.decEq" == "outOfBounds._redArg") = true) := by decide
            have hprim : pIsPrimName "Nat.decEq" = true := rfl
            have hpr : primP "Nat.decEq" [.nat 0, .nat 0] = some (PVal.bool true) := rfl
            rw [ite_eq_right hnoob, ite_eq_left hprim, hpr]
            dsimp only [MWp]
            have hsim2 := toMonoEnvSim_set_fresh (v := PVal.bool true)
              (by omega : freshId ≤ freshId + 1) hsim1
            simp only [PValEnv.set, ↓reduceIte]
            dsimp only [PVal.bool, PVal.tag?, MWpCtorAlts, boolTrueLayout,
              bindAltParams, evalAltFields]
            simp only [↓reduceIte, PValEnv.bindAll]
            exact toMonoCode_sim zeroBody hzbMax hsim2 h
          | succ m =>
            dsimp only at h
            dsimp only [MWp, MVal.wp]
            have hargs : (ρ_m.set freshId (.nat 0)).evalArgs [.var x, .var freshId] =
                some [.nat (m + 1), .nat 0] := by
              dsimp only [PValEnv.evalArgs, PValEnv.evalArg]
              rw [hx1]
              simp [PValEnv.set]
            rw [hargs]
            dsimp only
            have hnoob : ¬ (("Nat.decEq" == "outOfBounds._redArg") = true) := by decide
            have hprim : pIsPrimName "Nat.decEq" = true := rfl
            have hpr : primP "Nat.decEq" [.nat (m + 1), .nat 0] = some (PVal.bool false) := rfl
            rw [ite_eq_right hnoob, ite_eq_left hprim, hpr]
            dsimp only [MWp]
            have hsim2 := toMonoEnvSim_set_fresh (v := PVal.bool false)
              (by omega : freshId ≤ freshId + 1) hsim1
            simp only [PValEnv.set, ↓reduceIte]
            have hftag : (PVal.bool false).tag? = some 0 := rfl
            rw [hftag]
            dsimp only [MWpCtorAlts, boolTrueLayout, boolFalseLayout,
              bindAltParams, evalAltFields]
            have h10 : ¬ ((1 : Nat) = 0) := by decide
            rw [ite_eq_right h10]
            have h0len : ((([] : List PVal).length == ([] : List LcParam).length) = true) := rfl
            rw [ite_eq_left rfl, ite_eq_left h0len]
            dsimp only [PValEnv.bindAll, paramIds, MFEnv.eraseList]
            cases hspIr : sp.isIrrelevant with
            | true =>
              rw [hspIr] at h
              simp only [↓reduceIte]
              dsimp only [MWp, MVal.wp]
              exact toMonoCode_sim succBody hsbMax
                (toMonoEnvSim_bind_let (isIrrel := true) (by intro h0; contradiction) hsim2) h
            | false =>
              rw [hspIr] at h
              simp only [Bool.false_eq_true, ↓reduceIte]
              dsimp only [MWp, MVal.wp]
              have hsim3 := toMonoEnvSim_set_fresh (v := .nat 1)
                (by omega : freshId ≤ freshId + 2) hsim2
              have hx3 : (((ρ_m.set freshId (.nat 0)).set (freshId + 1) (PVal.bool false)).set
                  (freshId + 2) (.nat 1)) x = some (.nat (m + 1)) := by
                rw [hsim3.rel_val x hxMax hcx, hbx]
              have hsubArgs :
                  (((ρ_m.set freshId (.nat 0)).set (freshId + 1) (PVal.bool false)).set
                    (freshId + 2) (.nat 1)).evalArgs [.var x, .var (freshId + 2)] =
                  some [.nat (m + 1), .nat 1] := by
                dsimp only [PValEnv.evalArgs, PValEnv.evalArg]
                rw [hx3]
                simp [PValEnv.set]
              rw [hsubArgs]
              dsimp only
              have hnoob2 : ¬ (("Nat.sub" == "outOfBounds._redArg") = true) := by decide
              have hprim2 : pIsPrimName "Nat.sub" = true := rfl
              have hpr2 : primP "Nat.sub" [.nat (m + 1), .nat 1] = some (.nat m) := rfl
              rw [ite_eq_right hnoob2, ite_eq_left hprim2, hpr2]
              dsimp only
              exact toMonoCode_sim succBody hsbMax
                (toMonoEnvSim_bind_let (isIrrel := false) (fun _ => rfl) hsim3) h
        | _ => simp at h
  | .cases (.decidableCases x retTy fp fb tp tb),
    irrel, F_b, F_m, J, ρ_b, ρ_m, Q, X, hmax, hsim, h => by
    dsimp only [LcBaseCode.maxId, LcBaseCases.maxId, BWp, toMonoCode] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hxMax : x < freshId := hmax.1
    have hfbMax : fb.maxId < freshId := hmax.2.2.2.1
    have htbMax : tb.maxId < freshId := hmax.2.2.2.2
    cases hcx : irrel.contains x with
    | true =>
      simp only [↓reduceIte]
      have hx_er : ρ_b x = some .erased := (hsim.irrel_val x hxMax hcx).1
      rw [hx_er] at h
      dsimp only [Option.bind, PVal.tag?] at h
      have hsim1 := toMonoEnvSim_set_fresh (v := .erased) (Nat.le_refl freshId) hsim
      dsimp only [MWp, MVal.wp]
      simp only [PValEnv.set, ↓reduceIte]
      dsimp only [PVal.tag?, MWpCtorAlts, boolFalseLayout, bindAltParams, evalAltFields]
      simp only [↓reduceIte, PValEnv.bindAll, MWp, MVal.wp]
      exact toMonoCode_sim fb hfbMax
        (toMonoEnvSim_bind_let (isIrrel := true) (rb := .erased) (by intro h0; contradiction) hsim1)
        h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [MWp]
      rw [hsim.rel_val x hxMax hcx]
      cases hbx : ρ_b x with
      | none => simp [hbx] at h
      | some xv =>
        rw [hbx] at h
        dsimp only [Option.bind] at h ⊢
        cases htag : xv.tag? with
        | none => simp [htag] at h
        | some tag =>
          rw [htag] at h
          dsimp only at h ⊢
          cases tag with
          | zero =>
            dsimp only [MWpCtorAlts, boolFalseLayout, bindAltParams, evalAltFields]
            simp only [↓reduceIte, PValEnv.bindAll, MWp, MVal.wp]
            exact toMonoCode_sim fb hfbMax
              (toMonoEnvSim_bind_let (isIrrel := true) (rb := .erased)
                (by intro h0; contradiction) hsim) h
          | succ t1 =>
            cases t1 with
            | zero =>
              dsimp only [MWpCtorAlts, boolFalseLayout, boolTrueLayout,
                bindAltParams, evalAltFields]
              have h01 : ¬ ((0 : Nat) = 1) := by decide
              rw [ite_eq_right h01]
              simp only [↓reduceIte, PValEnv.bindAll, MWp, MVal.wp]
              exact toMonoCode_sim tb htbMax
                (toMonoEnvSim_bind_let (isIrrel := true) (rb := .erased)
                  (by intro h0; contradiction) hsim) h
            | succ _ => exact False.elim h
  | .ret a, irrel, F_b, F_m, _, ρ_b, ρ_m, Q, _, hmax, hsim, h => by
    dsimp only [LcBaseCode.maxId, BWp, toMonoCode, MWp] at hmax h ⊢
    rw [evalMonoArg_sim hsim a hmax]
    exact h
  | .unreach _, _, _, _, _, _, _, _, _, _, _, h => h

/-- `cases` constructor-alternatives simulation for `toMonoAlts`. -/
theorem toMonoCtorAlts_sim {ar : PArity} {Δ : PEnv} {freshId : Nat}
    (xv : PVal) (tag : Nat) :
    ∀ (alts : List LcBaseAlt) {irrel : List Nat} {F_b F_m : MFEnv} {J : PJEnv}
      {ρ_b ρ_m : PValEnv} {Q : PPost} {X : PXPost} {kD_b kD_m : Prop},
      LcBaseAlt.maxIdList alts < freshId →
      ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m →
      (kD_b → kD_m) →
      BWpCtorAlts ar Δ F_b J ρ_b Q X xv tag alts kD_b →
      MWpCtorAlts ar Δ F_m J ρ_m Q X xv tag (toMonoAlts irrel freshId alts) kD_m
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, irrel, F_b, F_m, J, ρ_b, ρ_m, Q, X, _, _, hmax, hsim, hkD, h => by
    dsimp only [LcBaseAlt.maxIdList, LcBaseAlt.maxId, BWpCtorAlts, toMonoAlts, MWpCtorAlts]
      at hmax h ⊢
    have hbMax : b.maxId < freshId :=
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hmax)
    have hrestMax : LcBaseAlt.maxIdList rest < freshId :=
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢
      dsimp only [bindBaseAltParams, bindAltParams] at h ⊢
      cases hfs : evalAltFields layout.ctor xv layout.fields with
      | none => simp [hfs] at h
      | some fvs =>
        simp only [hfs, List.length_map] at h ⊢
        by_cases hlen : (fvs.length == ps.length) = true
        · rw [ite_eq_left hlen] at h ⊢
          have hlenEq : fvs.length = ps.length := LawfulBEq.eq_of_beq hlen
          exact toMonoCode_sim b hbMax (toMonoEnvSim_bind_params ps fvs hlenEq hsim) h
        · rw [ite_eq_right hlen] at h; exact False.elim h
    · rw [ite_eq_right hci] at h ⊢
      exact toMonoCtorAlts_sim xv tag rest hrestMax hsim hkD h
  | .dflt _ :: rest, _, _, _, _, _, _, _, _, _, _, hmax, hsim, hkD, h => by
    dsimp only [LcBaseAlt.maxIdList, BWpCtorAlts, toMonoAlts, MWpCtorAlts] at hmax h ⊢
    have hrestMax : LcBaseAlt.maxIdList rest < freshId :=
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax
    exact toMonoCtorAlts_sim xv tag rest hrestMax hsim hkD h

/-- `cases` default-alternative simulation for `toMonoAlts`. -/
theorem toMonoDfltAlts_sim {ar : PArity} {Δ : PEnv} {freshId : Nat} :
    ∀ (alts : List LcBaseAlt) {irrel : List Nat} {F_b F_m : MFEnv} {J : PJEnv}
      {ρ_b ρ_m : PValEnv} {Q : PPost} {X : PXPost},
      LcBaseAlt.maxIdList alts < freshId →
      ToMonoEnvSim irrel freshId F_b ρ_b F_m ρ_m →
      BWpDfltAlts ar Δ F_b J ρ_b Q X alts →
      MWpDfltAlts ar Δ F_m J ρ_m Q X (toMonoAlts irrel freshId alts)
  | [], _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: _, _, _, _, _, _, _, _, _, hmax, hsim, h => by
    dsimp only [LcBaseAlt.maxIdList, LcBaseAlt.maxId, BWpDfltAlts, toMonoAlts, MWpDfltAlts]
      at hmax h ⊢
    have hbMax : b.maxId < freshId := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hmax
    exact toMonoCode_sim b hbMax hsim h
  | .alt _ _ _ :: rest, _, _, _, _, _, _, _, _, hmax, hsim, h => by
    dsimp only [LcBaseAlt.maxIdList, BWpDfltAlts, toMonoAlts, MWpDfltAlts] at hmax h ⊢
    have hrestMax : LcBaseAlt.maxIdList rest < freshId :=
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax
    exact toMonoDfltAlts_sim rest hrestMax hsim h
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
    | true => simp
    | false => exact ih

/-- Whole-module `ToMono` soundness theorem (`Phase.base → Phase.mono`, `<= std3`). -/
theorem toMono_sim {Δb : PEnv} {m : LcBaseModule} (hok : BModuleOk Δb m) :
    MModuleOk (eraseEnv Δb) (toMono m) := by
  intro d' hd' as Q X hlen hΔ
  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
  dsimp only [toMonoDecl] at hlen ⊢
  rw [List.length_map] at hlen
  rw [toMono_arityOf_eq]
  have hb := hok d hd as Q X hlen hΔ
  have hbodyMax : d.body.maxId < d.maxId + 1 :=
    Nat.lt_succ_of_le (Nat.le_max_right ..)
  have hsim0 := toMonoEnvSim_bind_params d.params as hlen (toMonoEnvSim_empty (d.maxId + 1))
  have hF0 : MFEnv.empty.eraseList (baseParamIds d.params) = MFEnv.empty := by
    funext i
    by_cases hi : i ∈ baseParamIds d.params
    · exact MFEnv.eraseList_eq_none_of_mem MFEnv.empty _ hi
    · exact MFEnv.eraseList_eq_of_not_mem MFEnv.empty _ hi
  have hFm0 : MFEnv.empty.eraseList (paramIds (d.params.map (·.toMonoParam))) = MFEnv.empty := by
    funext i
    by_cases hi : i ∈ paramIds (d.params.map (·.toMonoParam))
    · exact MFEnv.eraseList_eq_none_of_mem MFEnv.empty _ hi
    · exact MFEnv.eraseList_eq_of_not_mem MFEnv.empty _ hi
  rw [hF0, hFm0] at hsim0
  exact toMonoCode_sim d.body hbodyMax hsim0 hb

/-- Measure-indexed `ToMono` soundness theorem for recursive modules (`<= std3`). -/
theorem toMono_sim_idx {Δb : Nat → PEnv} {m : LcBaseModule} (hok : BModuleOkIdx Δb m) :
    MModuleOkIdx (fun k => eraseEnv (Δb k)) (toMono m) := by
  refine ⟨hok.1, fun k d' hd' as Q X hlen hΔ => ?_⟩
  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
  dsimp only [toMonoDecl] at hlen ⊢
  rw [List.length_map] at hlen
  rw [toMono_arityOf_eq]
  have hb := hok.2 k d hd as Q X hlen hΔ
  have hbodyMax : d.body.maxId < d.maxId + 1 :=
    Nat.lt_succ_of_le (Nat.le_max_right ..)
  have hsim0 := toMonoEnvSim_bind_params d.params as hlen (toMonoEnvSim_empty (d.maxId + 1))
  have hF0 : MFEnv.empty.eraseList (baseParamIds d.params) = MFEnv.empty := by
    funext i
    by_cases hi : i ∈ baseParamIds d.params
    · exact MFEnv.eraseList_eq_none_of_mem MFEnv.empty _ hi
    · exact MFEnv.eraseList_eq_of_not_mem MFEnv.empty _ hi
  have hFm0 : MFEnv.empty.eraseList (paramIds (d.params.map (·.toMonoParam))) = MFEnv.empty := by
    funext i
    by_cases hi : i ∈ paramIds (d.params.map (·.toMonoParam))
    · exact MFEnv.eraseList_eq_none_of_mem MFEnv.empty _ hi
    · exact MFEnv.eraseList_eq_of_not_mem MFEnv.empty _ hi
  rw [hF0, hFm0] at hsim0
  cases k <;> exact toMonoCode_sim d.body hbodyMax hsim0 hb

end LeanQbe.T.LeanLCNF.Mono
