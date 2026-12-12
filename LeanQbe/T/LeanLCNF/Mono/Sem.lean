module

public import LeanQbe.T.LeanLCNF.Mono.Basic
public import LeanQbe.T.LeanLCNF.Sem.P
import LeanQbe.T.LeanLCNF.Sem.PLemmas

/-!
# Pure Monomorphic `LCNF` Semantics, Metatheory, & Oracle (`LeanLCNF.Mono.Sem`)

Total weakest-precondition semantics (`MVal.wp`, `MWp`, `MModuleOk`, `MModuleOkIdx`) and
executable fuel-indexed big-step oracle (`MEval`) for `LcMonoModule`, reusing `PVal`, `PSpec`,
`PEnv`, `PJEnv`, `PValEnv`, `PApply`, and `primP` from `LeanQbe.T.LeanLCNF.Sem.P`.

Also provides the unified frame/consequence metatheory (`MWp_frame_conseq`, `MWp_conseq`,
`MWp_env_agree`, `MWp_arity_agree`) shared across `ToMono`, `PullFunDecls`, `InlineSpecialize`,
and `LambdaLifting`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Mono

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Local Function & Value Environments -/

/-- Erase one variable binding from a `PValEnv`. -/
@[expose] def valEnvErase (ρ : PValEnv) (x : Nat) : PValEnv :=
  fun i => if i = x then none else ρ i

/-- Erase a list of variable IDs from a `PValEnv`. -/
@[expose] def valEnvEraseList (ρ : PValEnv) : List Nat → PValEnv
  | [] => ρ
  | x :: xs => valEnvEraseList (valEnvErase ρ x) xs

/-- Local function specification entry: `(arity, spec)`. -/
abbrev MFSpec : Type := Nat × PSpec

/-- Lexical local-function environment (`Code.fun` / `LcMonoCode.fun_`). -/
abbrev MFEnv : Type := Nat → Option MFSpec

@[expose] def MFEnv.empty : MFEnv := fun _ => none

@[expose] def MFEnv.set (F : MFEnv) (f : Nat) (S : MFSpec) : MFEnv :=
  fun i => if i = f then some S else F i

@[expose] def MFEnv.erase (F : MFEnv) (x : Nat) : MFEnv :=
  fun i => if i = x then none else F i

@[expose] def MFEnv.eraseList (F : MFEnv) : List Nat → MFEnv
  | [] => F
  | x :: xs => (F.erase x).eraseList xs

/-- Domain-preserving refinement order on optional local-function specs (`none` matches `none`
so local functions never shadow closure variables in `ρ`). -/
@[expose] def MFOptLe : Option MFSpec → Option MFSpec → Prop
  | none, none => True
  | some (a₁, S₁), some (a₂, S₂) => a₁ = a₂ ∧ PSpec.le S₁ S₂
  | _, _ => False

/-- Pointwise domain-preserving refinement order on `MFEnv`. -/
@[expose] def MFEnv.le (F₁ F₂ : MFEnv) : Prop :=
  ∀ f, MFOptLe (F₁ f) (F₂ f)

/-! ## 2. Constructor, Projection, and `Alt.alt` Helpers -/

/-- Collect `.object` field values in declaration order. -/
@[expose] def collectObjFields : List LcFieldInfo → List PVal → List PVal
  | .object _ _ :: fs, v :: vs => v :: collectObjFields fs vs
  | _ :: fs, _ :: vs => collectObjFields fs vs
  | _, _ => []

/-- Write `.usize` and `.scalar` fields into an initialized `PVal.ctor`. -/
@[expose] def writeScalarFields (ci : LcCtor) (cur : PVal) :
    List LcFieldInfo → List PVal → Option PVal
  | [], [] => some cur
  | .usize uIdx :: fs, v :: vs =>
    match cur.setUsize uIdx v with
    | some nxt => writeScalarFields ci nxt fs vs
    | none => none
  | .scalar _ off fty :: fs, v :: vs =>
    match cur.setScalar (ci.size + ci.usize) off fty v with
    | some nxt => writeScalarFields ci nxt fs vs
    | none => none
  | _ :: fs, _ :: vs => writeScalarFields ci cur fs vs
  | _, _ => none

/-- Construct a `PVal` from an `LcCtorLayout` and evaluated post-param field arguments `vs`. -/
@[expose] def mkMonoCtor (ty : LcTy) (layout : LcCtorLayout) (vs : List PVal) : Option PVal :=
  if vs.length != layout.fields.length then
    none
  else if layout.ctor.isScalar then
    PVal.mkCtor ty layout.ctor []
  else
    let objs := collectObjFields layout.fields vs
    if objs.length == layout.ctor.size then
      let init := PVal.ctor layout.ctor.cidx objs
        (List.replicate (8 * layout.ctor.usize + layout.ctor.ssize) 0)
      writeScalarFields layout.ctor init layout.fields vs
    else
      none

/-- Evaluate a single structure/constructor field projection on `xv` (matching `ToImpure`). -/
@[expose] def evalMonoProj (ci : LcCtor) (field : LcFieldInfo) (xv : PVal) : Option PVal :=
  match field with
  | .erased | .void => some .erased
  | .object i _ => xv.getObj? i
  | .usize i => xv.getUsize? i
  | .scalar _ off fty => xv.getScalar? (ci.size + ci.usize) off fty

/-- Extract all constructor fields of `xv` according to `fs`. -/
@[expose] def evalAltFields (ci : LcCtor) (xv : PVal) : List LcFieldInfo → Option (List PVal)
  | [] => some []
  | f :: fs =>
    match evalMonoProj ci f xv, evalAltFields ci xv fs with
    | some fv, some fvs => some (fv :: fvs)
    | _, _ => none

/-- Bind `Alt.alt` constructor-parameter binders on `ρ` from `xv`. -/
@[expose] def bindAltParams (ρ : PValEnv) (xv : PVal) (ci : LcCtor)
    (fs : List LcFieldInfo) (ps : List LcParam) : Option PValEnv :=
  match evalAltFields ci xv fs with
  | some fvs => if fvs.length == ps.length then some (ρ.bindAll ps fvs) else none
  | none => none

/-! ## 3. Monomorphic Weakest Precondition (`MVal.wp`, `MWp`) -/

/-- Weakest precondition of `LcMonoVal` bound at type `ty`. -/
@[expose] def MVal.wp (ar : PArity) (Δ : PEnv) (F : MFEnv) (ρ : PValEnv) (ty : LcTy)
    (v : LcMonoVal) (K : PPost) (X : PXPost) : Prop :=
  match v with
  | .lit (.nat n) => K (.nat n)
  | .lit (.str s) => K (.str s)
  | .lit (.scalar n) => K (.bits ty.width (BitVec.ofNat ty.width n))
  | .erased => K .erased
  | .copy x =>
    match ρ x with
    | some r => K r
    | none => False
  | .ctor layout as =>
    match ρ.evalArgs as with
    | some vs =>
      match mkMonoCtor ty layout vs with
      | some r => K r
      | none => False
    | none => False
  | .proj ci fi x =>
    match (ρ x).bind (evalMonoProj ci fi) with
    | some r => K r
    | none => False
  | .const f as =>
    match ρ.evalArgs as with
    | none => False
    | some vs =>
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
    match ρ.evalArgs as with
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
  | .box t x =>
    match (ρ x).bind (PVal.box t) with
    | some r => K r
    | none => False
  | .unbox x =>
    match (ρ x).bind (PVal.unbox ty) with
    | some r => K r
    | none => False

mutual
/-- Total-correctness weakest precondition of monomorphic `LcMonoCode`. -/
@[expose] def MWp (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) : LcMonoCode → Prop
  | .let_ x ty v k =>
    MVal.wp ar Δ F ρ ty v (fun r => MWp ar Δ (F.erase x) J (ρ.set x r) Q X k) X
  | .fun_ f ps _ body k =>
    if ps.isEmpty then
      False
    else
      let Sf : PSpec := fun as P E =>
        as.length = ps.length ∧
        MWp ar Δ (F.eraseList (paramIds ps)) PJEnv.empty (ρ.bindAll ps as) P E body
      MWp ar Δ (F.set f (ps.length, Sf)) J (valEnvErase ρ f) Q X k
  | .jp j ps _ body k =>
    ∀ (Jj : List PVal → Prop),
      (∀ as, as.length = ps.length →
        MWp ar Δ (F.eraseList (paramIds ps)) (J.set j Jj) (ρ.bindAll ps as) Q X body → Jj as) →
      MWp ar Δ F (J.set j Jj) ρ Q X k
  | .jmp j as =>
    match ρ.evalArgs as with
    | some vs => J j vs
    | none => False
  | .cases x _ alts =>
    match ρ x with
    | some xv =>
      match xv.tag? with
      | some tag => MWpCtorAlts ar Δ F J ρ Q X xv tag alts (MWpDfltAlts ar Δ F J ρ Q X alts)
      | none => False
    | none => False
  | .ret a =>
    match ρ.evalArg a with
    | some v => Q v
    | none => False
  | .unreach _ => X panicUnreachable

/-- Pass 1 of `MWp` `cases` dispatch: match the first `.alt` with `cidx = tag`, else `kDflt`. -/
@[expose] def MWpCtorAlts (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (xv : PVal) (tag : Nat) : List LcMonoAlt → Prop → Prop
  | [], kDflt => kDflt
  | .alt layout ps b :: rest, kDflt =>
    if layout.ctor.cidx = tag then
      match bindAltParams ρ xv layout.ctor layout.fields ps with
      | some ρ' => MWp ar Δ (F.eraseList (paramIds ps)) J ρ' Q X b
      | none => False
    else
      MWpCtorAlts ar Δ F J ρ Q X xv tag rest kDflt
  | .dflt _ :: rest, kDflt => MWpCtorAlts ar Δ F J ρ Q X xv tag rest kDflt

/-- Pass 2 of `MWp` `cases` dispatch: enter the first `.dflt` alternative, else `False`. -/
@[expose] def MWpDfltAlts (ar : PArity) (Δ : PEnv) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) : List LcMonoAlt → Prop
  | [] => False
  | .dflt b :: _ => MWp ar Δ F J ρ Q X b
  | .alt _ _ _ :: rest => MWpDfltAlts ar Δ F J ρ Q X rest
end

/-! ## 4. Module Correctness (`MModuleOk`, `MModuleOkIdx`) -/

/-- Closed / acyclic monomorphic module correctness. -/
@[expose] def MModuleOk (Δ : PEnv) (m : LcMonoModule) : Prop :=
  ∀ d ∈ m.decls, ∀ as Q X,
    as.length = d.params.length → Δ d.name as Q X →
    MWp m.arityOf Δ MFEnv.empty PJEnv.empty (PValEnv.empty.bindAll d.params as) Q X d.body

/-- Measure-indexed monomorphic module correctness for recursive / mutually recursive modules. -/
@[expose] def MModuleOkIdx (Δ : Nat → PEnv) (m : LcMonoModule) : Prop :=
  (∀ k, PEnv.le (Δ k) (Δ (k + 1))) ∧
  ∀ k, ∀ d ∈ m.decls, ∀ as Q X,
    as.length = d.params.length → Δ k d.name as Q X →
    MWp m.arityOf (match k with | 0 => PEnv.bot | k' + 1 => Δ k')
      MFEnv.empty PJEnv.empty (PValEnv.empty.bindAll d.params as) Q X d.body

/-! ## 5. Executable Fuel-Indexed Oracle (`MEval`) -/

/-- Lexical local-function entry for `MEval`: `(id, params, body, funEnvAtDef, valEnvAtDef)`. -/
inductive MFEntry where
  | mk (id : Nat) (ps : List LcParam) (body : LcMonoCode) (funs : List MFEntry) (ρ : PValEnv)

/-- Lexical join-point entry for `MEval`: `(id, params, body, funEnvAtDef, valEnvAtDef)`. -/
abbrev MJEntry : Type := Nat × List LcParam × LcMonoCode × List MFEntry × PValEnv

/-- Look up a local function in `funs` (returning `none` if shadowed by an erased `[]`
tombstone). -/
@[expose] def findLocalFun : List MFEntry → Nat → Option MFEntry
  | [], _ => none
  | .mk id ps body fs ρ :: rest, target =>
    if id == target then
      if ps.isEmpty then none else some (.mk id ps body fs ρ)
    else
      findLocalFun rest target

/-- Shadow one variable ID in `funs` via a 0-param tombstone entry. -/
@[expose] def shadowFun (funs : List MFEntry) (x : Nat) : List MFEntry :=
  .mk x [] (.unreach .erased) [] PValEnv.empty :: funs

/-- Shadow a list of parameter IDs in `funs`. -/
@[expose] def shadowFuns (funs : List MFEntry) : List Nat → List MFEntry
  | [] => funs
  | x :: xs => shadowFuns (shadowFun funs x) xs

/-- Evaluate one `LcMonoVal` in `MEval`. -/
@[expose] def MEvalVal (m : LcMonoModule)
    (callFn : String → List PVal → Option POutcome)
    (callLocal : MFEntry → List PVal → Option POutcome)
    (funs : List MFEntry) (ρ : PValEnv) (ty : LcTy) : LcMonoVal → Option POutcome
  | .lit (.nat n) => some (.ret (.nat n))
  | .lit (.str s) => some (.ret (.str s))
  | .lit (.scalar n) => some (.ret (.bits ty.width (BitVec.ofNat ty.width n)))
  | .erased => some (.ret .erased)
  | .copy x => (ρ x).map .ret
  | .ctor layout as => (ρ.evalArgs as).bind fun vs => (mkMonoCtor ty layout vs).map .ret
  | .proj ci fi x => ((ρ x).bind (evalMonoProj ci fi)).map .ret
  | .const f as =>
    (ρ.evalArgs as).bind fun vs =>
      if f == "outOfBounds._redArg" then
        match vs with
        | [dv] => some (.ret dv)
        | _ => none
      else if pIsPrimName f then
        match primP f vs with
        | some r => some (.ret r)
        | none =>
          match m.arityOf f with
          | some a => if vs.length < a then some (.ret (.clo f a vs)) else none
          | none => none
      else
        match m.arityOf f with
        | some a =>
          if vs.length < a then
            some (.ret (.clo f a vs))
          else if vs.length == a then
            callFn f vs
          else if a == 0 then
            none
          else
            match callFn f (vs.take a) with
            | some (.ret r) => PEvalApply callFn r (vs.drop a)
            | other => other
        | none => callFn f vs
  | .fvar f as =>
    (ρ.evalArgs as).bind fun vs =>
      match findLocalFun funs f with
      | some entry =>
        let .mk _ ps _ _ _ := entry
        if ps.isEmpty || vs.length < ps.length then
          none
        else if vs.length == ps.length then
          callLocal entry vs
        else
          match callLocal entry (vs.take ps.length) with
          | some (.ret r) => PEvalApply callFn r (vs.drop ps.length)
          | other => other
      | none =>
        match ρ f with
        | some fn => if vs.isEmpty then some (.ret fn) else PEvalApply callFn fn vs
        | none => none
  | .box t x => ((ρ x).bind (PVal.box t)).map .ret
  | .unbox x => ((ρ x).bind (PVal.unbox ty)).map .ret

mutual
/-- Structurally recursive single-frame evaluator for `LcMonoCode`. -/
@[expose] def MEvalStep (m : LcMonoModule)
    (callFn : String → List PVal → Option POutcome)
    (callLocal : MFEntry → List PVal → Option POutcome)
    (jmpFn : List MFEntry → List MJEntry → PValEnv → LcMonoCode → Option POutcome)
    (funs : List MFEntry) (jps : List MJEntry) (ρ : PValEnv) : LcMonoCode → Option POutcome
  | .let_ x ty v k =>
    match MEvalVal m callFn callLocal funs ρ ty v with
    | some (.ret r) => MEvalStep m callFn callLocal jmpFn (shadowFun funs x) jps (ρ.set x r) k
    | other => other
  | .fun_ f ps _ body k =>
    if ps.isEmpty then
      none
    else
      let entry := MFEntry.mk f ps body funs ρ
      MEvalStep m callFn callLocal jmpFn (entry :: funs) jps (valEnvErase ρ f) k
  | .jp j ps _ body k =>
    MEvalStep m callFn callLocal jmpFn funs ((j, ps, body, funs, ρ) :: jps) ρ k
  | .jmp j as =>
    match jps.dropWhile (fun e => e.1 != j), ρ.evalArgs as with
    | (_, ps, body, fs0, ρ0) :: outer, some vs =>
      if vs.length == ps.length then
        jmpFn (shadowFuns fs0 (paramIds ps)) ((j, ps, body, fs0, ρ0) :: outer)
          (ρ0.bindAll ps vs) body
      else
        none
    | _, _ => none
  | .cases x _ alts =>
    match ρ x with
    | some xv =>
      match xv.tag? with
      | some tag =>
        MEvalCtorAlts m callFn callLocal jmpFn funs jps ρ xv tag alts
          (MEvalDfltAlts m callFn callLocal jmpFn funs jps ρ alts)
      | none => none
    | none => none
  | .ret a => (ρ.evalArg a).map .ret
  | .unreach _ => some (.panic panicUnreachable)

/-- Pass 1 of `MEvalStep` `cases` dispatch. -/
@[expose] def MEvalCtorAlts (m : LcMonoModule)
    (callFn : String → List PVal → Option POutcome)
    (callLocal : MFEntry → List PVal → Option POutcome)
    (jmpFn : List MFEntry → List MJEntry → PValEnv → LcMonoCode → Option POutcome)
    (funs : List MFEntry) (jps : List MJEntry) (ρ : PValEnv) (xv : PVal) (tag : Nat) :
    List LcMonoAlt → Option POutcome → Option POutcome
  | [], dflt => dflt
  | .alt layout ps b :: rest, dflt =>
    if layout.ctor.cidx == tag then
      match bindAltParams ρ xv layout.ctor layout.fields ps with
      | some ρ' =>
        MEvalStep m callFn callLocal jmpFn (shadowFuns funs (paramIds ps)) jps ρ' b
      | none => none
    else
      MEvalCtorAlts m callFn callLocal jmpFn funs jps ρ xv tag rest dflt
  | .dflt _ :: rest, dflt =>
    MEvalCtorAlts m callFn callLocal jmpFn funs jps ρ xv tag rest dflt

/-- Pass 2 of `MEvalStep` `cases` dispatch. -/
@[expose] def MEvalDfltAlts (m : LcMonoModule)
    (callFn : String → List PVal → Option POutcome)
    (callLocal : MFEntry → List PVal → Option POutcome)
    (jmpFn : List MFEntry → List MJEntry → PValEnv → LcMonoCode → Option POutcome)
    (funs : List MFEntry) (jps : List MJEntry) (ρ : PValEnv) : List LcMonoAlt → Option POutcome
  | [] => none
  | .dflt b :: _ => MEvalStep m callFn callLocal jmpFn funs jps ρ b
  | .alt _ _ _ :: rest => MEvalDfltAlts m callFn callLocal jmpFn funs jps ρ rest
end

/-- Fuel-indexed big-step evaluator for `LcMonoCode`. -/
@[expose] def MEvalCode (fuel : Nat) (m : LcMonoModule)
    (funs : List MFEntry) (jps : List MJEntry) (ρ : PValEnv) (code : LcMonoCode) :
    Option POutcome :=
  match fuel with
  | 0 => none
  | f + 1 =>
    let callFn (fn : String) (args : List PVal) : Option POutcome :=
      match m.decls.find? (·.name == fn) with
      | some d =>
        if args.length == d.params.length then
          MEvalCode f m [] [] (PValEnv.empty.bindAll d.params args) d.body
        else
          none
      | none => none
    let callLocal (entry : MFEntry) (args : List PVal) : Option POutcome :=
      let .mk _ ps body fs0 ρ0 := entry
      if args.length == ps.length then
        MEvalCode f m (shadowFuns fs0 (paramIds ps)) [] (ρ0.bindAll ps args) body
      else
        none
    MEvalStep m callFn callLocal (MEvalCode f m) funs jps ρ code

/-- Top-level executable fuel-indexed oracle for monomorphic declaration `fn` in `m`. -/
@[expose] def MEval (fuel : Nat) (m : LcMonoModule) (fn : String) (args : List PVal) :
    Option POutcome :=
  match m.decls.find? (·.name == fn) with
  | some d =>
    if args.length == d.params.length then
      MEvalCode fuel m [] [] (PValEnv.empty.bindAll d.params args) d.body
    else
      none
  | none => none

/-! ## 6. Environment & Free-Variable Lookup Lemmas -/

theorem MFOptLe.refl (o : Option MFSpec) : MFOptLe o o := by
  cases o with
  | none => trivial
  | some p => exact ⟨rfl, PSpec.le_refl p.2⟩

theorem MFOptLe.trans {o₁ o₂ o₃ : Option MFSpec}
    (h12 : MFOptLe o₁ o₂) (h23 : MFOptLe o₂ o₃) : MFOptLe o₁ o₃ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact h23
    | some _ => exact False.elim h12
  | some p₁ =>
    cases o₂ with
    | none => exact False.elim h12
    | some p₂ =>
      cases o₃ with
      | none => exact False.elim h23
      | some p₃ =>
        exact ⟨h12.1.trans h23.1, PSpec.le_trans h12.2 h23.2⟩

theorem MFEnv.le_refl (F : MFEnv) : MFEnv.le F F := fun f => MFOptLe.refl (F f)

theorem mem_eraseNats_iff {x : Nat} {xs rem : List Nat} :
    x ∈ eraseNats xs rem ↔ x ∈ xs ∧ !rem.contains x = true := by
  simp [eraseNats]

theorem mem_eraseNats_of_not_mem {x : Nat} {xs rem : List Nat}
    (hx : x ∈ xs) (hn : x ∉ rem) : x ∈ eraseNats xs rem := by
  rw [mem_eraseNats_iff]
  refine ⟨hx, ?_⟩
  cases hc : rem.contains x
  · rfl
  · exact False.elim (hn (List.contains_iff_mem.mp hc))

theorem valEnvErase_eq_none (ρ : PValEnv) (x : Nat) : valEnvErase ρ x x = none := by
  simp [valEnvErase]

theorem valEnvErase_ne (ρ : PValEnv) {x y : Nat} (h : y ≠ x) : valEnvErase ρ x y = ρ y := by
  simp [valEnvErase, h]

theorem MFEnv.erase_eq_none (F : MFEnv) (x : Nat) : (F.erase x) x = none := by
  simp [MFEnv.erase]

theorem MFEnv.erase_ne (F : MFEnv) {x y : Nat} (h : y ≠ x) : (F.erase x) y = F y := by
  simp [MFEnv.erase, h]

theorem MFEnv.eraseList_eq_none_of_mem (F : MFEnv) :
    ∀ (xs : List Nat) {x : Nat}, x ∈ xs → (F.eraseList xs) x = none
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    dsimp only [MFEnv.eraseList]
    rcases List.mem_cons.mp h with rfl | hmem
    · clear h
      induction ys generalizing F with
      | nil => exact MFEnv.erase_eq_none F x
      | cons z zs ih =>
        dsimp only [MFEnv.eraseList]
        by_cases hxz : x = z
        · subst hxz; exact ih (F.erase x)
        · have heq : (F.erase x).erase z = (F.erase z).erase x := by
            funext i; dsimp only [MFEnv.erase]
            by_cases h1 : i = z <;> by_cases h2 : i = x <;> simp [h1, h2]
          rw [heq]
          exact ih (F.erase z)
    · exact MFEnv.eraseList_eq_none_of_mem (F.erase y) ys hmem

theorem MFEnv.eraseList_eq_of_not_mem (F : MFEnv) :
    ∀ (xs : List Nat) {x : Nat}, x ∉ xs → (F.eraseList xs) x = F x
  | [], _, _ => rfl
  | y :: ys, x, hn => by
    dsimp only [MFEnv.eraseList]
    have hxy : x ≠ y := fun h => hn (List.mem_cons.mpr (.inl h))
    have hnys : x ∉ ys := fun h => hn (List.mem_cons.mpr (.inr h))
    rw [MFEnv.eraseList_eq_of_not_mem (F.erase y) ys hnys, MFEnv.erase_ne F hxy]

theorem PValEnv.bindAll_eq_of_not_mem (ρ : PValEnv) :
    ∀ (ps : List LcParam) (vs : List PVal) {x : Nat},
      x ∉ paramIds ps → (ρ.bindAll ps vs) x = ρ x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | p :: ps, v :: vs, x, hn => by
    dsimp only [PValEnv.bindAll]
    have hxp : x ≠ p.id := fun h => hn (List.mem_cons.mpr (.inl h))
    have hnps : x ∉ paramIds ps := fun h => hn (List.mem_cons.mpr (.inr h))
    rw [PValEnv.bindAll_eq_of_not_mem (ρ.set p.id v) ps vs hnps]
    simp [PValEnv.set, hxp]

theorem PValEnv.bindAll_mem_agree :
    ∀ (ps : List LcParam) (vs : List PVal) (ρ₁ ρ₂ : PValEnv) {x : Nat},
      vs.length = ps.length → x ∈ paramIds ps →
      (ρ₁.bindAll ps vs) x = (ρ₂.bindAll ps vs) x
  | [], [], _, _, _, _, h => nomatch h
  | p :: ps, v :: vs, ρ₁, ρ₂, x, hlen, hmem => by
    dsimp only [PValEnv.bindAll]
    have hlen' : vs.length = ps.length := Nat.succ.inj hlen
    by_cases hps : x ∈ paramIds ps
    · exact PValEnv.bindAll_mem_agree ps vs (ρ₁.set p.id v) (ρ₂.set p.id v) hlen' hps
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · rw [PValEnv.bindAll_eq_of_not_mem _ ps vs hps,
            PValEnv.bindAll_eq_of_not_mem _ ps vs hps]
        simp [PValEnv.set]
      · exact False.elim (hps hrest)

theorem evalArg_agree {ρ₁ ρ₂ : PValEnv} (a : LcArg)
    (h : ∀ x ∈ argFreeVars a, ρ₁ x = ρ₂ x) :
    ρ₁.evalArg a = ρ₂.evalArg a := by
  cases a with
  | erased => rfl
  | var x => exact h x (List.mem_singleton.mpr rfl)

theorem evalArgs_agree {ρ₁ ρ₂ : PValEnv} :
    ∀ (as : List LcArg), (∀ x ∈ argsFreeVars as, ρ₁ x = ρ₂ x) →
      ρ₁.evalArgs as = ρ₂.evalArgs as
  | [], _ => rfl
  | a :: as, h => by
    dsimp only [PValEnv.evalArgs, argsFreeVars] at h ⊢
    rw [evalArg_agree a (fun x hx => h x (List.mem_append_left _ hx)),
        evalArgs_agree as (fun x hx => h x (List.mem_append_right _ hx))]

theorem evalAltFields_length :
    ∀ (ci : LcCtor) (xv : PVal) (fs : List LcFieldInfo) (fvs : List PVal),
      evalAltFields ci xv fs = some fvs → fvs.length = fs.length
  | _, _, [], fvs, h => by
    dsimp only [evalAltFields] at h
    injection h with h'; subst h'; rfl
  | ci, xv, f :: fs, fvs, h => by
    dsimp only [evalAltFields] at h
    cases h1 : evalMonoProj ci f xv <;> cases h2 : evalAltFields ci xv fs <;>
      simp [h1, h2] at h
    subst h
    simp [evalAltFields_length ci xv fs _ h2]

/-! ## 7. Unified Frame, Consequence, and Arity-Extension Theorems -/

/-- Arity agreement on `.const` symbols referenced by an `LcMonoVal`. -/
@[expose] def valConsts : LcMonoVal → List String
  | .const f _ => [f]
  | _ => []

mutual
/-- All `.const` symbols appearing in `LcMonoCode`. -/
@[expose] def codeConsts : LcMonoCode → List String
  | .let_ _ _ v k => valConsts v ++ codeConsts k
  | .fun_ _ _ _ b k | .jp _ _ _ b k => codeConsts b ++ codeConsts k
  | .cases _ _ alts => altsConsts alts
  | .jmp _ _ | .ret _ | .unreach _ => []

/-- All `.const` symbols appearing in `LcMonoAlt`. -/
@[expose] def altConsts : LcMonoAlt → List String
  | .alt _ _ b | .dflt b => codeConsts b

/-- All `.const` symbols appearing in `List LcMonoAlt`. -/
@[expose] def altsConsts : List LcMonoAlt → List String
  | [] => []
  | a :: as => altConsts a ++ altsConsts as
end

theorem MVal.wp_frame_conseq {ar₁ ar₂ : PArity} {Δ₁ Δ₂ : PEnv} {F₁ F₂ : MFEnv}
    {ρ₁ ρ₂ : PValEnv} {ty : LcTy} {v : LcMonoVal} {K₁ K₂ : PPost} {X₁ X₂ : PXPost}
    (har : ∀ g ∈ valConsts v, ar₁ g = ar₂ g)
    (hΔ : PEnv.le Δ₁ Δ₂)
    (hF : ∀ f ∈ v.freeVars, MFOptLe (F₁ f) (F₂ f))
    (hρ : ∀ x ∈ v.freeVars, ρ₁ x = ρ₂ x)
    (hK : ∀ r, K₁ r → K₂ r) (hX : ∀ c, X₁ c → X₂ c)
    (h : MVal.wp ar₁ Δ₁ F₁ ρ₁ ty v K₁ X₁) :
    MVal.wp ar₂ Δ₂ F₂ ρ₂ ty v K₂ X₂ := by
  cases v with
  | lit l => cases l <;> exact hK _ h
  | erased => exact hK _ h
  | copy x =>
    dsimp only [MVal.wp, LcMonoVal.freeVars] at h hρ ⊢
    rw [← hρ x (List.mem_singleton.mpr rfl)]
    cases hx : ρ₁ x with
    | none => simp [hx] at h
    | some r => simp only [hx] at h ⊢; exact hK r h
  | ctor layout as =>
    dsimp only [MVal.wp, LcMonoVal.freeVars] at h hρ ⊢
    rw [← evalArgs_agree as hρ]
    cases has : ρ₁.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h ⊢
      cases hmk : mkMonoCtor ty layout vs with
      | none => simp [hmk] at h
      | some r => simp only [hmk] at h ⊢; exact hK r h
  | proj ci fi x =>
    dsimp only [MVal.wp, LcMonoVal.freeVars] at h hρ ⊢
    rw [← hρ x (List.mem_singleton.mpr rfl)]
    cases hp : (ρ₁ x).bind (evalMonoProj ci fi) with
    | none => simp [hp] at h
    | some r => simp only [hp] at h ⊢; exact hK r h
  | const g as =>
    dsimp only [MVal.wp, LcMonoVal.freeVars, valConsts] at h har hρ ⊢
    rw [← evalArgs_agree as hρ, ← har g (List.mem_singleton.mpr rfl)]
    cases has : ρ₁.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h ⊢
      by_cases hoob : (g == "outOfBounds._redArg") = true
      · rw [ite_eq_left hoob] at h ⊢
        cases vs with
        | nil => exact False.elim h
        | cons dv tl =>
          cases tl with
          | nil => exact hK dv h
          | cons _ _ => exact False.elim h
      · rw [ite_eq_right hoob] at h ⊢
        by_cases hprim : pIsPrimName g = true
        · rw [ite_eq_left hprim] at h ⊢
          cases hpr : primP g vs with
          | some r => simp only [hpr] at h ⊢; exact hK r h
          | none =>
            simp only [hpr] at h ⊢
            cases hga : ar₁ g with
            | none => simp [hga] at h
            | some a =>
              simp only [hga] at h ⊢
              by_cases hlt : vs.length < a
              · rw [ite_eq_left hlt] at h ⊢; exact hK _ h
              · rw [ite_eq_right hlt] at h; exact False.elim h
        · rw [ite_eq_right hprim] at h ⊢
          cases hga : ar₁ g with
          | none =>
            simp only [hga] at h ⊢
            rcases h with ⟨P, E, hcall, hP, hE⟩
            exact ⟨P, E, hΔ g vs P E hcall, fun r hr => hK r (hP r hr),
              fun c hc => hX c (hE c hc)⟩
          | some a =>
            simp only [hga] at h ⊢
            by_cases hlt : vs.length < a
            · rw [ite_eq_left hlt] at h ⊢; exact hK _ h
            · rw [ite_eq_right hlt] at h ⊢
              by_cases heq : vs.length = a
              · rw [ite_eq_left heq] at h ⊢
                rcases h with ⟨P, E, hcall, hP, hE⟩
                exact ⟨P, E, hΔ g vs P E hcall, fun r hr => hK r (hP r hr),
                  fun c hc => hX c (hE c hc)⟩
              · rw [ite_eq_right heq] at h ⊢
                by_cases ha0 : a = 0
                · rw [ite_eq_left ha0] at h; exact False.elim h
                · rw [ite_eq_right ha0] at h ⊢
                  rcases h with ⟨P, E, hcall, hP, hE⟩
                  exact ⟨P, E, hΔ g (vs.take a) P E hcall,
                    fun r hr => PApply_conseq hΔ hK hX r (vs.drop a) (hP r hr),
                    fun c hc => hX c (hE c hc)⟩
  | fvar f as =>
    dsimp only [MVal.wp, LcMonoVal.freeVars] at h hF hρ ⊢
    rw [← evalArgs_agree as (fun x hx => hρ x (List.mem_cons_of_mem f hx))]
    cases has : ρ₁.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h ⊢
      have hFf := hF f (List.mem_cons_self ..)
      cases hf1 : F₁ f with
      | some p1 =>
        rw [hf1] at h hFf
        cases hf2 : F₂ f with
        | none => rw [hf2] at hFf; exact False.elim hFf
        | some p2 =>
          rw [hf2] at hFf
          rcases p1 with ⟨a1, S1⟩
          rcases p2 with ⟨a2, S2⟩
          rcases hFf with ⟨rfl, hSle⟩
          dsimp only at h ⊢
          by_cases hbad : a1 = 0 ∨ vs.length < a1
          · rw [ite_eq_left hbad] at h; exact False.elim h
          · rw [ite_eq_right hbad] at h ⊢
            by_cases heq : vs.length = a1
            · rw [ite_eq_left heq] at h ⊢
              rcases h with ⟨P, E, hS, hP, hE⟩
              exact ⟨P, E, hSle vs P E hS, fun r hr => hK r (hP r hr),
                fun c hc => hX c (hE c hc)⟩
            · rw [ite_eq_right heq] at h ⊢
              rcases h with ⟨P, E, hS, hP, hE⟩
              exact ⟨P, E, hSle (vs.take a1) P E hS,
                fun r hr => PApply_conseq hΔ hK hX r (vs.drop a1) (hP r hr),
                fun c hc => hX c (hE c hc)⟩
      | none =>
        rw [hf1] at h hFf
        cases hf2 : F₂ f with
        | some _ => rw [hf2] at hFf; exact False.elim hFf
        | none =>
          dsimp only at h ⊢
          rw [← hρ f (List.mem_cons_self ..)]
          cases hrf : ρ₁ f with
          | none => simp [hrf] at h
          | some fn =>
            simp only [hrf] at h ⊢
            by_cases hemp : vs.isEmpty = true
            · rw [ite_eq_left hemp] at h ⊢; exact hK fn h
            · rw [ite_eq_right hemp] at h ⊢; exact PApply_conseq hΔ hK hX fn vs h
  | box t x =>
    dsimp only [MVal.wp, LcMonoVal.freeVars] at h hρ ⊢
    rw [← hρ x (List.mem_singleton.mpr rfl)]
    cases hb : (ρ₁ x).bind (PVal.box t) with
    | none => simp [hb] at h
    | some r => simp only [hb] at h ⊢; exact hK r h
  | unbox x =>
    dsimp only [MVal.wp, LcMonoVal.freeVars] at h hρ ⊢
    rw [← hρ x (List.mem_singleton.mpr rfl)]
    cases hu : (ρ₁ x).bind (PVal.unbox ty) with
    | none => simp [hu] at h
    | some r => simp only [hu] at h ⊢; exact hK r h

private theorem bindAll_frame_F {F₁ F₂ : MFEnv} {ps : List LcParam} {vs : List Nat}
    (hF : ∀ u ∈ eraseNats vs (paramIds ps), MFOptLe (F₁ u) (F₂ u)) :
    ∀ u ∈ vs, MFOptLe ((F₁.eraseList (paramIds ps)) u) ((F₂.eraseList (paramIds ps)) u) := by
  intro u hu
  by_cases hmem : u ∈ paramIds ps
  · rw [MFEnv.eraseList_eq_none_of_mem F₁ _ hmem, MFEnv.eraseList_eq_none_of_mem F₂ _ hmem]
    trivial
  · rw [MFEnv.eraseList_eq_of_not_mem F₁ _ hmem, MFEnv.eraseList_eq_of_not_mem F₂ _ hmem]
    exact hF u (mem_eraseNats_of_not_mem hu hmem)

private theorem bindAll_frame_ρ {ρ₁ ρ₂ : PValEnv} {ps : List LcParam} {as : List PVal}
    {vs : List Nat} (hlen : as.length = ps.length)
    (hρ : ∀ u ∈ eraseNats vs (paramIds ps), ρ₁ u = ρ₂ u) :
    ∀ u ∈ vs, (ρ₁.bindAll ps as) u = (ρ₂.bindAll ps as) u := by
  intro u hu
  by_cases hmem : u ∈ paramIds ps
  · exact PValEnv.bindAll_mem_agree ps as ρ₁ ρ₂ hlen hmem
  · rw [PValEnv.bindAll_eq_of_not_mem ρ₁ ps as hmem,
        PValEnv.bindAll_eq_of_not_mem ρ₂ ps as hmem]
    exact hρ u (mem_eraseNats_of_not_mem hu hmem)

mutual
/-- Unified frame, consequence, and arity-agreement theorem for `MWp`. -/
theorem MWp_frame_conseq {ar₁ ar₂ : PArity} {Δ₁ Δ₂ : PEnv} (hΔ : PEnv.le Δ₁ Δ₂) :
    ∀ (c : LcMonoCode) {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv}
      {Q₁ Q₂ : PPost} {X₁ X₂ : PXPost},
      (∀ g ∈ codeConsts c, ar₁ g = ar₂ g) →
      (∀ f ∈ c.freeVars, MFOptLe (F₁ f) (F₂ f)) →
      (∀ j ∈ c.freeJps, ∀ vs, J₁ j vs → J₂ j vs) →
      (∀ x ∈ c.freeVars, ρ₁ x = ρ₂ x) →
      (∀ r, Q₁ r → Q₂ r) →
      (∀ err, X₁ err → X₂ err) →
      MWp ar₁ Δ₁ F₁ J₁ ρ₁ Q₁ X₁ c →
      MWp ar₂ Δ₂ F₂ J₂ ρ₂ Q₂ X₂ c
  | .let_ x ty v k, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q₁, Q₂, X₁, X₂, har, hF, hJ, hρ, hQ, hX, h => by
    dsimp only [MWp, LcMonoCode.freeVars, LcMonoCode.freeJps, codeConsts] at h har hF hJ hρ ⊢
    refine MVal.wp_frame_conseq
      (fun g hg => har g (List.mem_append_left _ hg)) hΔ
      (fun f hf => hF f (List.mem_append_left _ hf))
      (fun u hu => hρ u (List.mem_append_left _ hu))
      (fun r hk => ?_) hX h
    refine MWp_frame_conseq hΔ k
      (fun g hg => har g (List.mem_append_right _ hg))
      (fun f hf => ?_) hJ (fun u hu => ?_) hQ hX hk
    · by_cases hfx : f = x
      · subst hfx; simp [MFEnv.erase, MFOptLe]
      · simp only [MFEnv.erase, hfx, ↓reduceIte]
        exact hF f (List.mem_append_right _ (mem_eraseNats_of_not_mem hf (by simp [hfx])))
    · by_cases hux : u = x
      · subst hux; simp [PValEnv.set]
      · simp only [PValEnv.set, hux, ↓reduceIte]
        exact hρ u (List.mem_append_right _ (mem_eraseNats_of_not_mem hu (by simp [hux])))
  | .fun_ f ps _ body k, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q₁, Q₂, X₁, X₂, har, hF, hJ, hρ, hQ, hX, h => by
    dsimp only [MWp, LcMonoCode.freeVars, LcMonoCode.freeJps, codeConsts] at h har hF hJ hρ ⊢
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp] at h ⊢
      refine MWp_frame_conseq hΔ k
        (fun g hg => har g (List.mem_append_right _ hg))
        (fun u hu => ?_) hJ (fun u hu => ?_) hQ hX h
      · by_cases huf : u = f
        · subst huf
          simp only [MFEnv.set, ↓reduceIte, MFOptLe, true_and]
          intro as P E ⟨hlen, hbody⟩
          refine ⟨hlen, ?_⟩
          exact MWp_frame_conseq hΔ body
            (fun g hg => har g (List.mem_append_left _ hg))
            (bindAll_frame_F fun z hz => hF z (List.mem_append_left _ hz))
            (fun _ _ _ h0 => h0)
            (bindAll_frame_ρ hlen fun z hz => hρ z (List.mem_append_left _ hz))
            (fun _ hr => hr) (fun _ hc => hc) hbody
        · simp only [MFEnv.set, huf, ↓reduceIte]
          exact hF u (List.mem_append_right _ (mem_eraseNats_of_not_mem hu (by simp [huf])))
      · by_cases huf : u = f
        · subst huf; simp [valEnvErase]
        · simp only [valEnvErase, huf, ↓reduceIte]
          exact hρ u (List.mem_append_right _ (mem_eraseNats_of_not_mem hu (by simp [huf])))
  | .jp j ps _ body k, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q₁, Q₂, X₁, X₂, har, hF, hJ, hρ, hQ, hX, h => by
    dsimp only [MWp, LcMonoCode.freeVars, LcMonoCode.freeJps, codeConsts] at h har hF hJ hρ ⊢
    intro Jj hcl
    refine MWp_frame_conseq hΔ k
      (fun g hg => har g (List.mem_append_right _ hg))
      (fun u hu => hF u (List.mem_append_right _ hu))
      (fun i hi vs hJi => ?_)
      (fun u hu => hρ u (List.mem_append_right _ hu))
      hQ hX (h Jj fun as hlen hbody => hcl as hlen ?_)
    · dsimp only [PJEnv.set] at hJi ⊢
      by_cases hij : i = j
      · simp [hij] at hJi ⊢; exact hJi
      · simp only [hij, ↓reduceIte] at hJi ⊢
        exact hJ i (List.mem_append_right _ (mem_eraseNats_of_not_mem hi (by simp [hij]))) vs hJi
    · refine MWp_frame_conseq hΔ body
        (fun g hg => har g (List.mem_append_left _ hg))
        (bindAll_frame_F fun z hz => hF z (List.mem_append_left _ hz))
        (fun i hi vs hJi => ?_)
        (bindAll_frame_ρ hlen fun z hz => hρ z (List.mem_append_left _ hz))
        hQ hX hbody
      dsimp only [PJEnv.set] at hJi ⊢
      by_cases hij : i = j
      · simp [hij] at hJi ⊢; exact hJi
      · simp only [hij, ↓reduceIte] at hJi ⊢
        exact hJ i (List.mem_append_left _ (mem_eraseNats_of_not_mem hi (by simp [hij]))) vs hJi
  | .jmp j as, _, _, J₁, J₂, ρ₁, ρ₂, _, _, _, _, _, _, hJ, hρ, _, _, h => by
    dsimp only [MWp, LcMonoCode.freeVars, LcMonoCode.freeJps] at h hJ hρ ⊢
    rw [← evalArgs_agree as hρ]
    cases has : ρ₁.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h ⊢
      exact hJ j (List.mem_singleton.mpr rfl) vs h
  | .cases x _ alts, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q₁, Q₂, X₁, X₂, har, hF, hJ, hρ, hQ, hX, h => by
    dsimp only [MWp, LcMonoCode.freeVars, LcMonoCode.freeJps, codeConsts] at h har hF hJ hρ ⊢
    rw [← hρ x (List.mem_cons_self ..)]
    cases hxv : ρ₁ x with
    | none => simp [hxv] at h
    | some xv =>
      simp only [hxv] at h ⊢
      cases htag : xv.tag? with
      | none => simp [htag] at h
      | some tag =>
        simp only [htag] at h ⊢
        refine MWpCtorAlts_frame_conseq hΔ xv tag alts
          (MWpDfltAlts_frame_conseq hΔ alts har
            (fun u hu => hF u (List.mem_cons_of_mem x hu)) hJ
            (fun u hu => hρ u (List.mem_cons_of_mem x hu)) hQ hX)
          har (fun u hu => hF u (List.mem_cons_of_mem x hu)) hJ
          (fun u hu => hρ u (List.mem_cons_of_mem x hu)) hQ hX h
  | .ret a, _, _, _, _, ρ₁, ρ₂, Q₁, Q₂, _, _, _, _, _, hρ, hQ, _, h => by
    dsimp only [MWp, LcMonoCode.freeVars] at h hρ ⊢
    rw [← evalArg_agree a hρ]
    cases ha : ρ₁.evalArg a with
    | none => simp [ha] at h
    | some v => simp only [ha] at h ⊢; exact hQ v h
  | .unreach _, _, _, _, _, _, _, _, _, X₁, X₂, _, _, _, _, _, hX, h => hX _ h

/-- Frame/consequence for `MWpCtorAlts`. -/
theorem MWpCtorAlts_frame_conseq {ar₁ ar₂ : PArity} {Δ₁ Δ₂ : PEnv} (hΔ : PEnv.le Δ₁ Δ₂)
    (xv : PVal) (tag : Nat) :
    ∀ (alts : List LcMonoAlt) {kD₁ kD₂ : Prop} (_ : kD₁ → kD₂)
      {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv}
      {Q₁ Q₂ : PPost} {X₁ X₂ : PXPost},
      (∀ g ∈ altsConsts alts, ar₁ g = ar₂ g) →
      (∀ f ∈ LcMonoAlt.freeVarsList alts, MFOptLe (F₁ f) (F₂ f)) →
      (∀ j ∈ LcMonoAlt.freeJpsList alts, ∀ vs, J₁ j vs → J₂ j vs) →
      (∀ u ∈ LcMonoAlt.freeVarsList alts, ρ₁ u = ρ₂ u) →
      (∀ r, Q₁ r → Q₂ r) →
      (∀ err, X₁ err → X₂ err) →
      MWpCtorAlts ar₁ Δ₁ F₁ J₁ ρ₁ Q₁ X₁ xv tag alts kD₁ →
      MWpCtorAlts ar₂ Δ₂ F₂ J₂ ρ₂ Q₂ X₂ xv tag alts kD₂
  | [], _, _, hkD, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => hkD h
  | .alt layout ps b :: rest, _, _, hkD, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q₁, Q₂, X₁, X₂,
    har, hF, hJ, hρ, hQ, hX, h => by
    dsimp only [MWpCtorAlts, LcMonoAlt.freeVarsList, LcMonoAlt.freeVars,
      LcMonoAlt.freeJpsList, LcMonoAlt.freeJps, altsConsts, altConsts] at h har hF hJ hρ ⊢
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢
      dsimp only [bindAltParams] at h ⊢
      cases hfs : evalAltFields layout.ctor xv layout.fields with
      | none => simp [hfs] at h
      | some fvs =>
        simp only [hfs] at h ⊢
        by_cases hlen : (fvs.length == ps.length) = true
        · rw [ite_eq_left hlen] at h ⊢
          have hlenEq : fvs.length = ps.length := LawfulBEq.eq_of_beq hlen
          exact MWp_frame_conseq hΔ b
            (fun g hg => har g (List.mem_append_left _ hg))
            (bindAll_frame_F fun z hz => hF z (List.mem_append_left _ hz))
            (fun j hj => hJ j (List.mem_append_left _ hj))
            (bindAll_frame_ρ hlenEq fun z hz => hρ z (List.mem_append_left _ hz))
            hQ hX h
        · rw [ite_eq_right hlen] at h; exact False.elim h
    · rw [ite_eq_right hci] at h ⊢
      exact MWpCtorAlts_frame_conseq hΔ xv tag rest hkD
        (fun g hg => har g (List.mem_append_right _ hg))
        (fun f hf => hF f (List.mem_append_right _ hf))
        (fun j hj => hJ j (List.mem_append_right _ hj))
        (fun u hu => hρ u (List.mem_append_right _ hu))
        hQ hX h
  | .dflt _ :: rest, _, _, hkD, _, _, _, _, _, _, _, _, _, _, har, hF, hJ, hρ, hQ, hX, h => by
    dsimp only [MWpCtorAlts, LcMonoAlt.freeVarsList, LcMonoAlt.freeJpsList, altsConsts]
      at h har hF hJ hρ ⊢
    exact MWpCtorAlts_frame_conseq hΔ xv tag rest hkD
      (fun g hg => har g (List.mem_append_right _ hg))
      (fun f hf => hF f (List.mem_append_right _ hf))
      (fun j hj => hJ j (List.mem_append_right _ hj))
      (fun u hu => hρ u (List.mem_append_right _ hu))
      hQ hX h

/-- Frame/consequence for `MWpDfltAlts`. -/
theorem MWpDfltAlts_frame_conseq {ar₁ ar₂ : PArity} {Δ₁ Δ₂ : PEnv} (hΔ : PEnv.le Δ₁ Δ₂) :
    ∀ (alts : List LcMonoAlt) {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv}
      {Q₁ Q₂ : PPost} {X₁ X₂ : PXPost},
      (∀ g ∈ altsConsts alts, ar₁ g = ar₂ g) →
      (∀ f ∈ LcMonoAlt.freeVarsList alts, MFOptLe (F₁ f) (F₂ f)) →
      (∀ j ∈ LcMonoAlt.freeJpsList alts, ∀ vs, J₁ j vs → J₂ j vs) →
      (∀ u ∈ LcMonoAlt.freeVarsList alts, ρ₁ u = ρ₂ u) →
      (∀ r, Q₁ r → Q₂ r) →
      (∀ err, X₁ err → X₂ err) →
      MWpDfltAlts ar₁ Δ₁ F₁ J₁ ρ₁ Q₁ X₁ alts →
      MWpDfltAlts ar₂ Δ₂ F₂ J₂ ρ₂ Q₂ X₂ alts
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: _, _, _, _, _, _, _, _, _, _, _, har, hF, hJ, hρ, hQ, hX, h => by
    dsimp only [MWpDfltAlts, LcMonoAlt.freeVarsList, LcMonoAlt.freeVars,
      LcMonoAlt.freeJpsList, LcMonoAlt.freeJps, altsConsts, altConsts] at h har hF hJ hρ ⊢
    exact MWp_frame_conseq hΔ b
      (fun g hg => har g (List.mem_append_left _ hg))
      (fun f hf => hF f (List.mem_append_left _ hf))
      (fun j hj => hJ j (List.mem_append_left _ hj))
      (fun u hu => hρ u (List.mem_append_left _ hu))
      hQ hX h
  | .alt _ _ _ :: rest, _, _, _, _, _, _, _, _, _, _, har, hF, hJ, hρ, hQ, hX, h => by
    dsimp only [MWpDfltAlts, LcMonoAlt.freeVarsList, LcMonoAlt.freeJpsList, altsConsts]
      at h har hF hJ hρ ⊢
    exact MWpDfltAlts_frame_conseq hΔ rest
      (fun g hg => har g (List.mem_append_right _ hg))
      (fun f hf => hF f (List.mem_append_right _ hf))
      (fun j hj => hJ j (List.mem_append_right _ hj))
      (fun u hu => hρ u (List.mem_append_right _ hu))
      hQ hX h
end

/-- Standard consequence theorem for `MWp` (same `ar` and `ρ`). -/
theorem MWp_conseq {ar : PArity} {Δ₁ Δ₂ : PEnv} {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv}
    {ρ : PValEnv} {Q₁ Q₂ : PPost} {X₁ X₂ : PXPost} {c : LcMonoCode}
    (hΔ : PEnv.le Δ₁ Δ₂) (hF : MFEnv.le F₁ F₂) (hJ : PJEnv.le J₁ J₂)
    (hQ : ∀ r, Q₁ r → Q₂ r) (hX : ∀ err, X₁ err → X₂ err)
    (h : MWp ar Δ₁ F₁ J₁ ρ Q₁ X₁ c) :
    MWp ar Δ₂ F₂ J₂ ρ Q₂ X₂ c :=
  MWp_frame_conseq hΔ c (fun _ _ => rfl) (fun f _ => hF f) (fun j _ vs => hJ j vs)
    (fun _ _ => rfl) hQ hX h

/-- Environment agreement on free variables and free join points of `c`. -/
theorem MWp_env_agree {ar : PArity} {Δ : PEnv} {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv}
    {ρ₁ ρ₂ : PValEnv} {Q : PPost} {X : PXPost} {c : LcMonoCode}
    (hF : ∀ f ∈ c.freeVars, F₁ f = F₂ f)
    (hJ : ∀ j ∈ c.freeJps, ∀ vs, J₁ j vs → J₂ j vs)
    (hρ : ∀ x ∈ c.freeVars, ρ₁ x = ρ₂ x)
    (h : MWp ar Δ F₁ J₁ ρ₁ Q X c) :
    MWp ar Δ F₂ J₂ ρ₂ Q X c :=
  MWp_frame_conseq (PEnv.le_refl Δ) c (fun _ _ => rfl)
    (fun f hf => by rw [hF f hf]; exact MFOptLe.refl _)
    hJ hρ (fun _ hr => hr) (fun _ hc => hc) h

/-- Arity-map extension agreement for `MWp`. -/
theorem MWp_arity_agree {ar₁ ar₂ : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {c : LcMonoCode}
    (har : ∀ g ∈ codeConsts c, ar₁ g = ar₂ g)
    (h : MWp ar₁ Δ F J ρ Q X c) :
    MWp ar₂ Δ F J ρ Q X c :=
  MWp_frame_conseq (PEnv.le_refl Δ) c har (fun f _ => MFOptLe.refl (F f))
    (fun _ _ _ hj => hj) (fun _ _ => rfl) (fun _ hr => hr) (fun _ hc => hc) h

/-! ## 8. Shared `MonoSimKit` Argument, Environment, & Lookup Lemmas (`<= std3`) -/

theorem lcTy_eq_of_beq {a b : LcTy} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem lcTyList_eq_of_beq : ∀ {a b : List LcTy}, (a == b) = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h
    rw [lcTy_eq_of_beq h1, lcTyList_eq_of_beq h2]

theorem lcArg_eq_of_beq {a b : LcArg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h | (congr 1; exact LawfulBEq.eq_of_beq h)

theorem find_none_of_forall_false {α : Type} {p : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, p x = false) → xs.find? p = none
  | [], _ => rfl
  | x :: xs, h => by
    dsimp only [List.find?]; rw [h x (List.mem_cons_self ..)]
    exact find_none_of_forall_false xs fun y hy => h y (List.mem_cons_of_mem x hy)

theorem mem_dedupStr_iff {x : String} {xs : List String} : x ∈ dedupStr xs ↔ x ∈ xs := by
  dsimp only [dedupStr]; suffices ∀ acc,
      x ∈ xs.foldl (fun a y => if a.contains y then a else a ++ [y]) acc ↔ x ∈ acc ∨ x ∈ xs by
    simpa using this []
  induction xs with
  | nil => intro _; simp
  | cons y _ ih =>
    intro acc; dsimp only [List.foldl]; rw [ih]; by_cases hc : acc.contains y = true
    · rw [ite_eq_left hc]; have hy := List.contains_iff_mem.mp hc
      exact ⟨fun h => h.elim .inl (fun h => .inr (List.mem_cons_of_mem y h)), fun h =>
        h.elim .inl fun h => (List.mem_cons.mp h).elim (fun e => e ▸ .inl hy) .inr⟩
    · rw [ite_eq_right hc]
      exact ⟨fun h => h.elim (fun h => (List.mem_append.mp h).elim .inl fun h =>
          (List.mem_singleton.mp h) ▸ .inr (List.mem_cons_self ..))
          (fun h => .inr (List.mem_cons_of_mem y h)),
        fun h => h.elim (fun h => .inl (List.mem_append_left _ h)) fun h =>
          (List.mem_cons.mp h).elim
            (fun e => e ▸ .inl (List.mem_append_right _ (List.mem_singleton.mpr rfl))) .inr⟩

theorem evalArgs_length : ∀ {ρ : PValEnv} {as : List LcArg} {vs : List PVal},
    ρ.evalArgs as = some vs → vs.length = as.length
  | _, [], _, h => by cases h; rfl
  | ρ, a :: as, _, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; exact congrArg Nat.succ (evalArgs_length has)

theorem evalArgs_take (ρ : PValEnv) : ∀ (as : List LcArg) (vs : List PVal) (n : Nat),
    ρ.evalArgs as = some vs → ρ.evalArgs (as.take n) = some (vs.take n)
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => by cases h; rfl
  | a :: as, _, n + 1, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; dsimp only [List.take_succ_cons, PValEnv.evalArgs]; rw [ha, evalArgs_take ρ as _ n has]

theorem evalArgs_drop (ρ : PValEnv) : ∀ (as : List LcArg) (vs : List PVal) (n : Nat),
    ρ.evalArgs as = some vs → ρ.evalArgs (as.drop n) = some (vs.drop n)
  | _, _, 0, h => h
  | [], _, _ + 1, h => by cases h; rfl
  | a :: as, _, n + 1, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; exact evalArgs_drop ρ as _ n has

theorem evalArgs_append (ρ : PValEnv) : ∀ (as₁ as₂ : List LcArg) (vs₁ vs₂ : List PVal),
    ρ.evalArgs as₁ = some vs₁ → ρ.evalArgs as₂ = some vs₂ →
      ρ.evalArgs (as₁ ++ as₂) = some (vs₁ ++ vs₂)
  | [], _, _, _, h1, h2 => by cases h1; exact h2
  | a :: as₁, as₂, _, vs₂, h1, h2 => by
    dsimp only [PValEnv.evalArgs] at h1
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as₁ <;> simp [ha, has] at h1
    subst h1; dsimp only [List.cons_append, PValEnv.evalArgs]
    rw [ha, evalArgs_append ρ as₁ as₂ _ vs₂ has h2]

theorem evalArgs_agree_lt {ρ₁ ρ₂ : PValEnv} {bound : Nat} (hag : ∀ u < bound, ρ₁ u = ρ₂ u) :
    ∀ {as : List LcArg}, argsMaxId as < bound → ρ₁.evalArgs as = ρ₂.evalArgs as
  | [], _ => rfl
  | a :: as, hm => by
    dsimp only [argsMaxId] at hm; dsimp only [PValEnv.evalArgs]
    have h1 : ρ₁.evalArg a = ρ₂.evalArg a := by
      cases a with
      | erased => rfl
      | var x => exact hag x (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hm)
    rw [h1, evalArgs_agree_lt hag (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hm)]

theorem argsMaxId_take_le : ∀ as n, argsMaxId (as.take n) ≤ argsMaxId as
  | _, 0 | [], _ + 1 => Nat.zero_le _
  | _ :: as, n + 1 =>
    Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans (argsMaxId_take_le as n) (Nat.le_max_right ..)⟩

theorem argsMaxId_drop_le : ∀ as n, argsMaxId (as.drop n) ≤ argsMaxId as
  | _, 0 => Nat.le_refl _
  | [], _ + 1 => Nat.zero_le _
  | _ :: as, n + 1 => Nat.le_trans (argsMaxId_drop_le as n) (Nat.le_max_right ..)

theorem MFEnv.erase_empty (x : Nat) : MFEnv.empty.erase x = MFEnv.empty := by
  funext i; dsimp only [MFEnv.erase, MFEnv.empty]; by_cases h : i = x
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem MFEnv.eraseList_empty : ∀ xs, MFEnv.empty.eraseList xs = MFEnv.empty
  | [] => rfl
  | _ :: xs => by dsimp only [MFEnv.eraseList]; rw [MFEnv.erase_empty, MFEnv.eraseList_empty xs]

theorem set_agree_lt {ρ₁ ρ₂ : PValEnv} {bound x : Nat} {v : PVal}
    (hag : ∀ u < bound, ρ₁ u = ρ₂ u) (u : Nat) (hu : u < bound) :
    (ρ₁.set x v) u = (ρ₂.set x v) u := by
  by_cases hux : u = x; subst hux; simp [PValEnv.set]; simp [PValEnv.set, hux, hag u hu]

theorem lookup_cons_ne {α : Type} {x u : Nat} {a : α} {xs : List (Nat × α)} (hne : u ≠ x) :
    ((x, a) :: xs).lookup u = xs.lookup u := by
  dsimp only [List.lookup]; rw [beq_eq_false_iff_ne.mpr hne]

theorem mval_conseq {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy} {v : LcMonoVal}
    {K₁ K₂ : PPost} {X : PXPost} (hK : ∀ r, K₁ r → K₂ r)
    (h : MVal.wp ar Δ MFEnv.empty ρ ty v K₁ X) : MVal.wp ar Δ MFEnv.empty ρ ty v K₂ X :=
  MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl _) (fun _ _ => MFOptLe.refl _)
    (fun _ _ => rfl) hK (fun _ hc => hc) h

theorem pEnv_le_of_mono {Δ : Nat → PEnv} (hmono : ∀ k, PEnv.le (Δ k) (Δ (k + 1)))
    {i j : Nat} (h : i ≤ j) : PEnv.le (Δ i) (Δ j) := by
  induction h with | refl => exact PEnv.le_refl _ | step _ ih => exact PEnv.le_trans ih (hmono _)

/-! ## 6. `BoxTyped` & `boxPVal` Algebra -/

@[expose] def BoxTyped (ty : LcTy) (v : PVal) : Prop :=
  ty.isScalar = true → ∃ bv : BitVec ty.width, v = .bits ty.width bv
@[expose] def ParamsBoxTyped : List LcTy → List PVal → Prop
  | [], [] => True | t :: ts, v :: vs => BoxTyped t v ∧ ParamsBoxTyped ts vs | _, _ => False
mutual
@[expose] def boxPVal (w : String → String) : PVal → PVal
  | .erased => .erased | .bits n v => .bits n v | .nat n => .nat n | .int z => .int z
  | .ctor cidx objs scal => .ctor cidx (boxPValList w objs) scal
  | .str s => .str s | .arr xs => .arr (boxPValList w xs) | .barr bs => .barr bs
  | .clo f arity fixed => .clo (w f) arity (boxPValList w fixed)
@[expose] def boxPValList (w : String → String) : List PVal → List PVal
  | [] => [] | v :: vs => boxPVal w v :: boxPValList w vs
end

theorem bv_setWidth_self {n : Nat} (bv : BitVec n) : bv.setWidth n = bv := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt bv.isLt
theorem boxTyped_nonScalar {ty : LcTy} (h : ty.isScalar = false) (v : PVal) :
    BoxTyped ty v := fun ht => by rw [h] at ht; cases ht
theorem PVal.box_of_boxTyped {t : LcTy} {v : PVal} (h : BoxTyped t v) :
    PVal.box t v = some v := by
  cases t with
  | uint8 | uint16 | uint32 | uint64 | usize | float =>
    rcases h rfl with ⟨bv, rfl⟩; dsimp only [PVal.box]; dsimp only [LcTy.width] at bv ⊢
    rw [bv_setWidth_self]
  | object | tobject | tagged | erased | void => rfl
theorem PVal.unbox_of_boxTyped {t : LcTy} {v : PVal} (ht : t.isScalar = true)
    (h : BoxTyped t v) : PVal.unbox t v = some v := by
  rcases h ht with ⟨bv, rfl⟩; dsimp only [PVal.unbox]; rw [bv_setWidth_self]
theorem boxPValList_eq_map (w : String → String) :
    ∀ vs, boxPValList w vs = vs.map (boxPVal w)
  | [] => rfl | _ :: vs => by dsimp only [boxPValList, List.map]; rw [boxPValList_eq_map w vs]
theorem boxPValList_length (w : String → String) (vs : List PVal) :
    (boxPValList w vs).length = vs.length := by rw [boxPValList_eq_map, List.length_map]
theorem boxPValList_append (w : String → String) (vs₁ vs₂ : List PVal) :
    boxPValList w (vs₁ ++ vs₂) = boxPValList w vs₁ ++ boxPValList w vs₂ := by
  rw [boxPValList_eq_map, boxPValList_eq_map, boxPValList_eq_map, List.map_append]
theorem boxPValList_take (w : String → String) (n : Nat) (vs : List PVal) :
    boxPValList w (vs.take n) = (boxPValList w vs).take n := by
  rw [boxPValList_eq_map, boxPValList_eq_map, List.map_take]
theorem boxPValList_drop (w : String → String) (n : Nat) (vs : List PVal) :
    boxPValList w (vs.drop n) = (boxPValList w vs).drop n := by
  rw [boxPValList_eq_map, boxPValList_eq_map, List.map_drop]
theorem boxTyped_boxPVal {w : String → String} {ty : LcTy} {v : PVal} (h : BoxTyped ty v) :
    BoxTyped ty (boxPVal w v) := fun ht => by rcases h ht with ⟨bv, rfl⟩; exact ⟨bv, rfl⟩
theorem paramsBoxTyped_boxPVal {w : String → String} : ∀ {ts : List LcTy} {vs : List PVal},
    ParamsBoxTyped ts vs → ParamsBoxTyped ts (boxPValList w vs)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨boxTyped_boxPVal h1, paramsBoxTyped_boxPVal h2⟩
theorem paramsBoxTyped_length : ∀ {ts : List LcTy} {vs : List PVal}, ParamsBoxTyped ts vs →
    vs.length = ts.length
  | [], [], _ => rfl | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (paramsBoxTyped_length h)
theorem boxPVal_tag? (w : String → String) (v : PVal) : (boxPVal w v).tag? = v.tag? := by
  cases v <;> rfl
theorem boxPVal_toNat? (w : String → String) (v : PVal) :
    (boxPVal w v).toNat? = v.toNat? := by
  cases v with | ctor _ o s => cases o <;> cases s <;> rfl | _ => rfl
theorem boxPVal_toBits? (w : String → String) (n : Nat) (v : PVal) :
    (boxPVal w v).toBits? n = v.toBits? n := by cases v <;> rfl
theorem boxPVal_getObj? (w : String → String) (v : PVal) (i : Nat) :
    (boxPVal w v).getObj? i = (v.getObj? i).map (boxPVal w) := by
  cases v <;> try rfl
  dsimp only [boxPVal, PVal.getObj?]; rw [boxPValList_eq_map, List.getElem?_map]
theorem boxPVal_getUsize? (w : String → String) (v : PVal) (i : Nat) :
    (boxPVal w v).getUsize? i = (v.getUsize? i).map (boxPVal w) := by
  cases v <;> try rfl
  rename_i _ objs scal; dsimp only [boxPVal, PVal.getUsize?]; rw [boxPValList_length]
  by_cases h1 : objs.length ≤ i
  · rw [ite_eq_left h1]; by_cases h2 : 8 * (i - objs.length) + 8 ≤ scal.length
    · rw [ite_eq_left h2]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl
theorem boxPVal_getScalar? (w : String → String) (v : PVal) (n off : Nat) (ty : LcTy) :
    (boxPVal w v).getScalar? n off ty = (v.getScalar? n off ty).map (boxPVal w) := by
  cases v <;> try rfl
  rename_i _ objs scal; dsimp only [boxPVal, PVal.getScalar?]; rw [boxPValList_length]
  by_cases h1 : objs.length ≤ n
  · rw [ite_eq_left h1]
    by_cases h2 : 8 * (n - objs.length) + off + ty.toTTy.bytes ≤ scal.length
    · rw [ite_eq_left h2]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl
theorem boxPVal_setUsize (w : String → String) (v : PVal) (i : Nat) (y : PVal) :
    (boxPVal w v).setUsize i (boxPVal w y) = (v.setUsize i y).map (boxPVal w) := by
  cases v <;> try (cases y.toBits? 64 <;> rfl)
  rename_i _ objs scal; dsimp only [boxPVal, PVal.setUsize]; rw [boxPVal_toBits?]
  cases y.toBits? 64 with
  | none => rfl
  | some _ =>
    dsimp only; rw [boxPValList_length]; by_cases h1 : objs.length ≤ i
    · by_cases h2 : 8 * (i - objs.length) + 8 ≤ scal.length
      · simp only [ite_eq_left h1, ite_eq_left h2]; rfl
      · simp only [ite_eq_left h1, ite_eq_right h2]; rfl
    · simp only [ite_eq_right h1]; rfl
theorem boxPVal_setScalar (w : String → String) (v : PVal) (n off : Nat) (ty : LcTy)
    (y : PVal) : (boxPVal w v).setScalar n off ty (boxPVal w y) =
      (v.setScalar n off ty y).map (boxPVal w) := by
  cases v <;> try (cases y.toNat? <;> rfl)
  rename_i _ objs scal; dsimp only [boxPVal, PVal.setScalar]; rw [boxPVal_toNat?]
  cases y.toNat? with
  | none => rfl
  | some _ =>
    dsimp only; rw [boxPValList_length]; by_cases h1 : objs.length ≤ n
    · by_cases h2 : 8 * (n - objs.length) + off + ty.toTTy.bytes ≤ scal.length
      · simp only [ite_eq_left h1, ite_eq_left h2]; rfl
      · simp only [ite_eq_left h1, ite_eq_right h2]; rfl
    · simp only [ite_eq_right h1]; rfl
theorem boxPVal_collectObjFields (w : String → String) : ∀ fs vs,
    collectObjFields fs (boxPValList w vs) = boxPValList w (collectObjFields fs vs)
  | [], _ => rfl | fi :: _, [] => by cases fi <;> rfl
  | .object _ _ :: fs, _ :: vs => by
    dsimp only [collectObjFields, boxPValList]; rw [boxPVal_collectObjFields w fs vs]
  | .erased :: fs, _ :: vs | .void :: fs, _ :: vs
  | .usize _ :: fs, _ :: vs | .scalar _ _ _ :: fs, _ :: vs => boxPVal_collectObjFields w fs vs
theorem boxPVal_writeScalarFields (w : String → String) (ci : LcCtor) : ∀ fs vs cur,
    writeScalarFields ci (boxPVal w cur) fs (boxPValList w vs) =
      (writeScalarFields ci cur fs vs).map (boxPVal w)
  | [], [], _ | [], _ :: _, _ => rfl | fi :: _, [], _ => by cases fi <;> rfl
  | .usize uIdx :: fs, _ :: vs, cur => by
    dsimp only [writeScalarFields, boxPValList]; rw [boxPVal_setUsize]
    cases cur.setUsize uIdx _ with
    | none => rfl | some nxt => exact boxPVal_writeScalarFields w ci fs vs nxt
  | .scalar _ off fty :: fs, _ :: vs, cur => by
    dsimp only [writeScalarFields, boxPValList]; rw [boxPVal_setScalar]
    cases cur.setScalar (ci.size + ci.usize) off fty _ with
    | none => rfl | some nxt => exact boxPVal_writeScalarFields w ci fs vs nxt
  | .erased :: fs, _ :: vs, cur | .void :: fs, _ :: vs, cur
  | .object _ _ :: fs, _ :: vs, cur => boxPVal_writeScalarFields w ci fs vs cur
theorem boxPVal_mkMonoCtor (w : String → String) (ty : LcTy) (layout : LcCtorLayout)
    (vs : List PVal) :
    mkMonoCtor ty layout (boxPValList w vs) = (mkMonoCtor ty layout vs).map (boxPVal w) := by
  unfold mkMonoCtor; rw [boxPValList_length]
  cases (vs.length != layout.fields.length); rotate_left; · rfl
  unfold PVal.mkCtor; cases layout.ctor.isScalar
  · dsimp only; rw [boxPVal_collectObjFields, boxPValList_length]
    cases ((collectObjFields layout.fields vs).length == layout.ctor.size)
    · rfl
    · exact boxPVal_writeScalarFields w layout.ctor layout.fields vs
        (.ctor layout.ctor.cidx (collectObjFields layout.fields vs) _)
  · cases ty.isScalar <;> rfl
theorem boxPVal_evalMonoProj (w : String → String) (ci : LcCtor) (fi : LcFieldInfo)
    (xv : PVal) : evalMonoProj ci fi (boxPVal w xv) = (evalMonoProj ci fi xv).map (boxPVal w) := by
  cases fi with
  | erased | void => rfl | object i _ => exact boxPVal_getObj? w xv i
  | usize i => exact boxPVal_getUsize? w xv i
  | scalar _ off fty => exact boxPVal_getScalar? w xv (ci.size + ci.usize) off fty
theorem boxPVal_evalAltFields (w : String → String) (ci : LcCtor) (xv : PVal) :
    ∀ fs, evalAltFields ci (boxPVal w xv) fs = (evalAltFields ci xv fs).map (boxPValList w)
  | [] => rfl
  | fi :: fs => by
    dsimp only [evalAltFields]; rw [boxPVal_evalMonoProj, boxPVal_evalAltFields w ci xv fs]
    cases evalMonoProj ci fi xv <;> cases evalAltFields ci xv fs <;> rfl
theorem boxPVal_box (w : String → String) (t : LcTy) (v : PVal) :
    PVal.box t (boxPVal w v) = (PVal.box t v).map (boxPVal w) := by
  cases t with
  | uint8 | uint16 | uint32 | uint64 | usize | float =>
    cases v with | ctor _ o s => cases o <;> cases s <;> rfl | _ => rfl
  | object | tobject | tagged | erased | void => rfl
theorem boxPVal_unbox (w : String → String) (ty : LcTy) (v : PVal) :
    PVal.unbox ty (boxPVal w v) = (PVal.unbox ty v).map (boxPVal w) := by
  cases v with | ctor _ o s => cases o <;> cases s <;> rfl | _ => rfl

end LeanQbe.T.LeanLCNF.Mono
