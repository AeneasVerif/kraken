module
public import LeanQbe.T.LeanLCNF.Mono.Basic
public import LeanQbe.T.LeanLCNF.Mono.Sem
import LeanQbe.T.LeanLCNF.Sem.PLemmas
/-! # Verified `ExplicitBoxing` Pass (`LeanQbe.T.LeanLCNF.Mono.ExplicitBoxing`) -/
set_option autoImplicit false
public section
namespace LeanQbe.T.LeanLCNF.Mono
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem
@[expose] def boxedTy : LcTy → LcTy
  | .object | .uint64 | .float => .object
  | .void | .tagged | .uint8 | .uint16 => .tagged | _ => .tobject
@[expose] def hasBoxPrefix (s : String) : Bool :=
  match s.toList with | '_' :: 'b' :: 'o' :: 'x' :: '.' :: _ => true | _ => false
@[expose] def needsBoxPrefix (f : String) : Bool :=
  let c := f ++ "._boxed"; pIsPrimName c || c == "outOfBounds._redArg" || hasBoxPrefix f
@[expose] def mkBoxedSym (f : String) : String :=
  if needsBoxPrefix f then "_box." ++ f ++ "._boxed" else f ++ "._boxed"
@[expose] def LcMonoModule.sigOf (m : LcMonoModule) (f : String) : Option (List LcTy × LcTy) :=
  match m.decls.find? (·.name == f) with
  | some d => some (d.params.map (·.ty), d.retTy)
  | none => (m.externs.find? (·.name == f)).map fun e => (e.params, e.retTy)
@[expose] def isConstPap (ar : PArity) (f : String) (n : Nat) : Bool :=
  if f == "outOfBounds._redArg" then false
  else match ar f with | some a => decide (n < a) | _ => false
@[expose] def valPapTargets (ar : PArity) : LcMonoVal → List String
  | .const f as => if isConstPap ar f as.length then [f] else [] | _ => []
mutual
@[expose] def codePapTargets (ar : PArity) : LcMonoCode → List String
  | .let_ _ _ v k => valPapTargets ar v ++ codePapTargets ar k
  | .fun_ _ _ _ b k | .jp _ _ _ b k => codePapTargets ar b ++ codePapTargets ar k
  | .cases _ _ alts => altsPapTargets ar alts | .jmp _ _ | .ret _ | .unreach _ => []
@[expose] def altPapTargets (ar : PArity) : LcMonoAlt → List String
  | .alt _ _ b | .dflt b => codePapTargets ar b
@[expose] def altsPapTargets (ar : PArity) : List LcMonoAlt → List String
  | [] => [] | a :: as => altPapTargets ar a ++ altsPapTargets ar as
end
@[expose] def collectPapTargets (m : LcMonoModule) : List String :=
  dedupStr (m.decls.flatMap fun d => codePapTargets m.arityOf d.body)
@[expose] def wrapOf (m : LcMonoModule) (f : String) : String :=
  if (collectPapTargets m).contains f then mkBoxedSym f else f
@[expose] def boxModuleNames (m : LcMonoModule) : List String :=
  m.decls.map (·.name) ++ m.externs.map (·.name) ++ m.decls.flatMap (fun d => codeConsts d.body)
@[expose] def declsSigConsistent (m : LcMonoModule) : Bool := m.decls.all fun d =>
  match m.decls.find? (·.name == d.name) with
  | some d' => d'.params.map (·.ty) == d.params.map (·.ty) && d'.retTy == d.retTy | none => false
/-- Decidable freshness & signature-consistency check for `ExplicitBoxing`. -/
@[expose] def LcMonoModule.boxedNamesFresh (m : LcMonoModule) : Bool :=
  (collectPapTargets m).all (fun f => !(boxModuleNames m).contains (mkBoxedSym f)) &&
    declsSigConsistent m
/-! ## 2. `_boxed` Wrapper Synthesis & `.box` / `.unbox` Coercion Insertion -/
@[expose] def mkBoxedParams (i : Nat) : List LcTy → List LcParam
  | [] => [] | t :: ts => { id := i, ty := boxedTy t } :: mkBoxedParams (i + 1) ts
@[expose] def mkBoxedCallArgs (n i : Nat) : List LcTy → List LcArg
  | [] => []
  | t :: ts =>
    (if t.isScalar then .var (n + 1 + i) else .var (i + 1)) :: mkBoxedCallArgs n (i + 1) ts
@[expose] def mkBoxedUnboxes (n i : Nat) : List LcTy → LcMonoCode → LcMonoCode
  | [], tail => tail
  | t :: ts, tail =>
    let rest := mkBoxedUnboxes n (i + 1) ts tail
    if t.isScalar then .let_ (n + 1 + i) t (.unbox (i + 1)) rest else rest
/-- Synthesize the all-boxed wrapper declaration `mkBoxedSym f` for `f : pts → rty`. -/
@[expose] def mkBoxedWrapper (f : String) (pts : List LcTy) (rty : LcTy) : LcMonoDecl :=
  let n := pts.length; let res := 2 * n + 1
  let tail : LcMonoCode := if rty.isScalar then .let_ (res + 1) (boxedTy rty) (.box rty res) (.ret
    (.var (res + 1))) else .ret (.var res)
  { name := mkBoxedSym f, params := mkBoxedParams 1 pts, retTy := boxedTy rty,
    body := mkBoxedUnboxes n 0 pts (.let_ res rty (.const f (mkBoxedCallArgs n 0 pts)) tail),
    inline := false }
/-- Synthesize all `_boxed` wrappers for `pap` targets of `m`. -/
@[expose] def synthBoxedWrappers (m : LcMonoModule) : List LcMonoDecl :=
  (collectPapTargets m).filterMap fun f => (m.sigOf f).map fun (ps, rt) => mkBoxedWrapper f ps rt
@[expose] def lookupTy (vTys : List (Nat × LcTy)) (x : Nat) : LcTy := (vTys.lookup x).getD .tobject
@[expose] def bindTys (vTys : List (Nat × LcTy)) : List LcParam → List (Nat × LcTy)
  | [] => vTys | p :: ps => bindTys ((p.id, p.ty) :: vTys) ps
@[expose] def fieldRawTy : LcFieldInfo → LcTy
  | .erased => .erased | .void => .void | .object _ _ => .tobject
  | .usize _ => .usize | .scalar _ _ fty => fty
@[expose] def ctorFieldExpTys : List LcFieldInfo → List LcTy
  | [] => [] | fi :: fs => fieldRawTy fi :: ctorFieldExpTys fs
@[expose] def castArgTo (vTys : List (Nat × LcTy)) (nextId : Nat) (a : LcArg) (expTy : LcTy) (k :
    LcArg → Nat → LcMonoCode) : LcMonoCode :=
  match a with
  | .erased => k .erased nextId
  | .var y =>
    let actTy := lookupTy vTys y
    if actTy.isScalar && !expTy.isScalar then
      .let_ nextId (boxedTy actTy) (.box actTy y) (k (.var nextId) (nextId + 1))
    else if !actTy.isScalar && expTy.isScalar then
      .let_ nextId expTy (.unbox y) (k (.var nextId) (nextId + 1))
    else k (.var y) nextId
@[expose] def castArgsTo (vTys : List (Nat × LcTy)) (nextId : Nat) : List LcArg → List LcTy → (List
    LcArg → Nat → LcMonoCode) → LcMonoCode
  | a :: as, t :: ts, k => castArgTo vTys nextId a t fun a' nxt1 =>
      castArgsTo vTys nxt1 as ts fun as' nxt2 => k (a' :: as') nxt2
  | as, _, k => k as nextId
@[expose] def castResult (x : Nat) (rawTy expTy : LcTy) (rhs : LcMonoVal) (nextId : Nat) (k : Nat →
    LcMonoCode) : LcMonoCode :=
  if rawTy.isScalar && !expTy.isScalar then
    .let_ nextId rawTy rhs (.let_ x expTy (.box rawTy nextId) (k (nextId + 1)))
  else if !rawTy.isScalar && expTy.isScalar then
    .let_ nextId (boxedTy rawTy) rhs (.let_ x expTy (.unbox nextId) (k (nextId + 1)))
  else .let_ x expTy rhs (k nextId)
@[expose] def altNeedsBox : List LcFieldInfo → List LcParam → Bool
  | fi :: fs, p :: ps => ((fieldRawTy fi).isScalar != p.ty.isScalar) || altNeedsBox fs ps
  | _, _ => false
@[expose] def boxAltBindersAll : List LcFieldInfo → List LcParam → Nat → List LcParam × (LcMonoCode
    → LcMonoCode) × Nat
  | fi :: fs, p :: ps, nextId =>
    let rawTy := fieldRawTy fi; let (ps', wrap, nxt) := boxAltBindersAll fs ps (nextId + 1)
    let rhs : LcMonoVal := if rawTy.isScalar && !p.ty.isScalar then .box rawTy nextId else if
      !rawTy.isScalar && p.ty.isScalar then .unbox nextId else .copy nextId
    ({ id := nextId, ty := if rawTy.isScalar then rawTy else boxedTy rawTy,
       borrow := p.borrow } :: ps', fun b => .let_ p.id p.ty rhs (wrap b), nxt)
  | _, ps, nextId => (ps, id, nextId)
@[expose] def boxConstLet (m : LcMonoModule) (vTys : List (Nat × LcTy)) (nextId x : Nat) (ty : LcTy)
    (f : String) (as : List LcArg) (kCont : Nat → LcMonoCode) : LcMonoCode :=
  if f == "outOfBounds._redArg" then .let_ x ty (.const f as) (kCont nextId)
  else if isConstPap m.arityOf f as.length then castArgsTo vTys nextId as (List.replicate as.length
    .tobject) fun as' nxt => .let_ x ty (.const (mkBoxedSym f) as') (kCont nxt)
  else if pIsPrimName f then
    match m.sigOf f with
    | some (pts, rty) =>
      if as.length == pts.length then
        castArgsTo vTys nextId as pts fun as' nxt => castResult x rty ty (.const f as') nxt kCont
      else .let_ x ty (.const f as) (kCont nextId)
    | none => .let_ x ty (.const f as) (kCont nextId)
  else match m.sigOf f with
    | some (pts, rty) =>
      if as.length == pts.length then
        castArgsTo vTys nextId as pts fun as' nxt => castResult x rty ty (.const f as') nxt kCont
      else if pts.length > 0 then castArgsTo vTys nextId (as.take pts.length) pts fun as1 nxt1 =>
        castArgsTo vTys nxt1 (as.drop pts.length) (List.replicate (as.drop pts.length).length
        .tobject) fun as2 nxt2 => castResult x .tobject ty (.const f (as1 ++ as2)) nxt2 kCont
      else .unreach ty
    | none => .let_ x ty (.const f as) (kCont nextId)
@[expose] def boxCopyVal (vTys : List (Nat × LcTy)) (y : Nat) (ty : LcTy) (orig : LcMonoVal) :
    LcMonoVal :=
  let actTy := lookupTy vTys y
  if actTy.isScalar && !ty.isScalar then .box actTy y
  else if !actTy.isScalar && ty.isScalar then .unbox y else orig
mutual
@[expose] def boxCode (m : LcMonoModule) (vTys : List (Nat × LcTy)) (jpTys : List (Nat × List LcTy))
    (retTy : LcTy) (nextId : Nat) : LcMonoCode → LcMonoCode
  | .let_ x ty v k =>
    let kCont (nxt : Nat) : LcMonoCode := boxCode m ((x, ty) :: vTys) jpTys retTy nxt k
    match v with
    | .lit _ | .erased | .box _ _ | .unbox _ => .let_ x ty v (kCont nextId)
    | .copy y => .let_ x ty (boxCopyVal vTys y ty (.copy y)) (kCont nextId)
    | .ctor layout as =>
      if layout.ctor.isScalar then .let_ x ty (.ctor layout as) (kCont nextId)
      else if as.length == layout.fields.length then castArgsTo vTys nextId as (ctorFieldExpTys
        layout.fields) fun as' nxt => .let_ x ty (.ctor layout as') (kCont nxt)
      else .unreach ty
    | .proj ci fi y => castResult x (fieldRawTy fi) ty (.proj ci fi y) nextId kCont
    | .const f as => boxConstLet m vTys nextId x ty f as kCont
    | .fvar f as =>
      if as.isEmpty then .let_ x ty (boxCopyVal vTys f ty (.fvar f [])) (kCont nextId)
      else castArgsTo vTys nextId as (List.replicate as.length .tobject) fun as' nxt =>
        castResult x .tobject ty (.fvar f as') nxt kCont
  | .fun_ _ _ rTy _ _ => .unreach rTy
  | .jp j ps rTy body k =>
    let jpTys' := (j, ps.map (·.ty)) :: jpTys
    .jp j ps rTy (boxCode m (bindTys vTys ps) jpTys' retTy nextId body)
      (boxCode m vTys jpTys' retTy nextId k)
  | .jmp j as => match jpTys.lookup j with
    | some pts => castArgsTo vTys nextId as pts fun as' _ => .jmp j as' | none => .jmp j as
  | .cases x rTy alts => .cases x rTy (boxAlts m vTys jpTys retTy nextId alts)
  | .ret a => castArgTo vTys nextId a retTy fun a' _ => .ret a'
  | .unreach ty => .unreach ty
@[expose] def boxAlts (m : LcMonoModule) (vTys : List (Nat × LcTy)) (jpTys : List (Nat × List LcTy))
    (retTy : LcTy) (nextId : Nat) : List LcMonoAlt → List LcMonoAlt
  | [] => []
  | .alt layout ps b :: rest =>
    let (ps', wrap, nxt) := if layout.fields.length == ps.length && altNeedsBox layout.fields ps
      then boxAltBindersAll layout.fields ps nextId else (ps, id, nextId)
    .alt layout ps' (wrap (boxCode m (bindTys vTys ps) jpTys retTy nxt b)) ::
      boxAlts m vTys jpTys retTy nextId rest
  | .dflt b :: rest =>
    .dflt (boxCode m vTys jpTys retTy nextId b) :: boxAlts m vTys jpTys retTy nextId rest
end
@[expose] def boxDecl (m : LcMonoModule) (d : LcMonoDecl) : LcMonoDecl :=
  { d with body := boxCode m (bindTys [] d.params) [] d.retTy (d.maxId + 1) d.body }
/-- Full `ExplicitBoxing` pass on `LcMonoModule`. -/
@[expose] def explicitBoxing (m : LcMonoModule) : LcMonoModule :=
  { m with decls := m.decls.map (boxDecl m) ++ synthBoxedWrappers m }
/-! ## 3. `BoxTyped`, `boxPVal`, Transformed Environments, & Static Typing Checks -/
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
@[expose] def boxSpec (w : String → String) (S : PSpec) : PSpec :=
  fun as' Q' X' => ∃ as Q, as' = boxPValList w as ∧ S as Q X' ∧ (∀ r, Q r → Q' (boxPVal w r))
def boxEnv (m : LcMonoModule) (Δ : PEnv) : PEnv :=
  let paps := collectPapTargets m; let w := wrapOf m
  fun g => match paps.find? (fun f => mkBoxedSym f == g) with
    | some f => boxSpec w (Δ f) | none => boxSpec w (Δ g)
def boxEnvIdx (m : LcMonoModule) (Δ : Nat → PEnv) (k : Nat) : PEnv :=
  let paps := collectPapTargets m; let w := wrapOf m
  fun g => match paps.find? (fun f => mkBoxedSym f == g) with
    | some f => match k with
      | 0 => if pIsPrimName f then boxSpec w (Δ 0 f) else PEnv.bot g
      | k' + 1 => boxSpec w (Δ (k' / 2) f)
    | none => boxSpec w (Δ (k / 2) g)
@[expose] def BoxFreshEnv (m : LcMonoModule) (Δ : PEnv) : Prop :=
  ∀ f ∈ collectPapTargets m, ∀ as Q X, ¬ Δ (mkBoxedSym f) as Q X
@[expose] def PrimSigOk (m : LcMonoModule) : Prop :=
  ∀ f pts rty, pIsPrimName f = true → m.sigOf f = some (pts, rty) →
    ∀ vs r, vs.length = pts.length → primP f vs = some r → ParamsBoxTyped pts vs ∧ BoxTyped rty r
@[expose] def PrimPapOk (m : LcMonoModule) (Δ : PEnv) : Prop :=
  ∀ f ∈ collectPapTargets m, pIsPrimName f = true →
    (∀ a vs, m.arityOf f = some a → vs.length < a → primP f vs = none) ∧
    (∀ as Q X, Δ f as Q X → ∃ r, primP f as = some r ∧ Q r)
@[expose] def EnvBoxTyped (m : LcMonoModule) (Δ : PEnv) : Prop :=
  ∀ f pts rty, m.sigOf f = some (pts, rty) →
    ∀ as Q X, Δ f as Q X → ParamsBoxTyped pts as ∧ Δ f as (fun r => BoxTyped rty r ∧ Q r) X
@[expose] def argsBoxWf (vTys : List (Nat × LcTy)) : List LcArg → List LcTy → Bool
  | a :: as, pt :: pts =>
    (if !pt.isScalar then true
     else match a with
       | .erased => false
       | .var y => let act := lookupTy vTys y; act.isScalar && act.width == pt.width) &&
    argsBoxWf vTys as pts
  | _, _ => true
@[expose] def valBoxWf (m : LcMonoModule) (vTys : List (Nat × LcTy)) (ty : LcTy) (v : LcMonoVal) :
    Bool :=
  let ctorOk := match v with
    | .ctor layout as =>
      if layout.ctor.isScalar then true else argsBoxWf vTys as (ctorFieldExpTys layout.fields)
    | _ => true
  let resOk :=
    if !ty.isScalar then true
    else match v with
      | .lit (.scalar _) | .unbox _ => true
      | .lit _ | .erased | .box _ _ => false
      | .copy y => let act := lookupTy vTys y; act.isScalar && act.width == ty.width
      | .ctor layout _ => layout.ctor.isScalar
      | .proj _ fi _ => match fi with
        | .usize _ => ty.width == 64
        | .scalar _ _ fty => fty.isScalar && fty.width == ty.width | _ => false
      | .const f as =>
        if f == "outOfBounds._redArg" then match as with
          | [.var y] => let act := lookupTy vTys y; act.isScalar && act.width == ty.width
          | _ => false
        else match m.sigOf f with
          | some (pts, rty) => as.length == pts.length && rty.isScalar && rty.width == ty.width
          | none => false
      | .fvar f as =>
        if as.isEmpty then let act := lookupTy vTys f; act.isScalar && act.width == ty.width
        else false
  ctorOk && resOk
@[expose] def varDemandedScalar (m : LcMonoModule) (x : Nat) (ty retTy : LcTy) : LcMonoCode → Bool
  | .ret (.var y) => x == y && retTy.isScalar && retTy.width == ty.width
  | .let_ _ _ (.const f as) _ =>
    if f == "outOfBounds._redArg" then false
    else match m.sigOf f with
      | some (pts, _) =>
        as.length == pts.length &&
        (as.zip pts).any fun (a, pt) => a == .var x && pt.isScalar && pt.width == ty.width
      | none => false
  | _ => false
@[expose] def altParamsBoxWf : List LcFieldInfo → List LcParam → Bool
  | fi :: fs, p :: ps =>
    (if !p.ty.isScalar then true
     else match fi with
       | .usize _ => p.ty.width == 64
       | .scalar _ _ fty => fty.isScalar && fty.width == p.ty.width
       | _ => false) &&
    altParamsBoxWf fs ps
  | _, _ => true
mutual
@[expose] def codeBoxTypedWf (m : LcMonoModule) (vTys : List (Nat × LcTy)) (jpTys : List (Nat × List
    LcTy)) (retTy : LcTy) : LcMonoCode → Bool
  | .let_ x ty v k =>
    (valBoxWf m vTys ty v ||
      (match v with | .ctor _ _ => false | _ => varDemandedScalar m x ty retTy k)) &&
      codeBoxTypedWf m ((x, ty) :: vTys) jpTys retTy k
  | .fun_ _ _ _ _ _ => false
  | .jp j ps _ body k =>
    let jpTys' := (j, ps.map (·.ty)) :: jpTys
    codeBoxTypedWf m (bindTys vTys ps) jpTys' retTy body && codeBoxTypedWf m vTys jpTys' retTy k
  | .jmp j as => match jpTys.lookup j with | some pts => argsBoxWf vTys as pts | none => true
  | .cases _ _ alts => altsBoxTypedWf m vTys jpTys retTy alts | .ret _ | .unreach _ => true
@[expose] def altsBoxTypedWf (m : LcMonoModule) (vTys : List (Nat × LcTy)) (jpTys : List (Nat × List
    LcTy)) (retTy : LcTy) : List LcMonoAlt → Bool
  | [] => true
  | .alt layout ps b :: rest =>
    altParamsBoxWf layout.fields ps && codeBoxTypedWf m (bindTys vTys ps) jpTys retTy b &&
      altsBoxTypedWf m vTys jpTys retTy rest
  | .dflt b :: rest => codeBoxTypedWf m vTys jpTys retTy b && altsBoxTypedWf m vTys jpTys retTy rest
end
@[expose] def LcMonoModule.boxTypedWf (m : LcMonoModule) : Bool :=
  m.decls.all fun d => codeBoxTypedWf m (bindTys [] d.params) [] d.retTy d.body
mutual
@[expose] def codeIsAllBoxed : LcMonoCode → Bool
  | .let_ _ ty v k =>
    let ctorOk := match v with
      | .ctor layout _ =>
        if layout.ctor.isScalar then true else layout.fields.all fun fi => !(fieldRawTy fi).isScalar
      | _ => true
    !ty.isScalar && ctorOk && codeIsAllBoxed k
  | .fun_ _ _ _ _ _ => false
  | .jp _ ps _ body k => ps.all (fun p => !p.ty.isScalar) && codeIsAllBoxed body && codeIsAllBoxed k
  | .jmp _ _ | .ret _ | .unreach _ => true | .cases _ _ alts => altsIsAllBoxed alts
@[expose] def altsIsAllBoxed : List LcMonoAlt → Bool
  | [] => true
  | .alt _ ps b :: rest =>
    ps.all (fun p => !p.ty.isScalar) && codeIsAllBoxed b && altsIsAllBoxed rest
  | .dflt b :: rest => codeIsAllBoxed b && altsIsAllBoxed rest
end
@[expose] def LcMonoModule.isAllBoxed (m : LcMonoModule) : Bool :=
  m.decls.all (fun d =>
    d.params.all (fun p => !p.ty.isScalar) && !d.retTy.isScalar && codeIsAllBoxed d.body) &&
  m.externs.all (fun e => e.params.all (fun t => !t.isScalar) && !e.retTy.isScalar)
/-! ## 4. Structural, Naming, & `hasNoLocalFuns` Metatheory (`<= std3`) -/
private theorem lcTy_eq_of_beq {a b : LcTy} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
private theorem lcTyList_eq_of_beq : ∀ {a b : List LcTy}, (a == b) = true → a = b
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h; rw [lcTy_eq_of_beq h1, lcTyList_eq_of_beq h2]
private theorem lcArg_eq_of_beq {a b : LcArg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h | (congr 1; exact LawfulBEq.eq_of_beq h)
theorem boxedTy_not_scalar (t : LcTy) : (boxedTy t).isScalar = false := by cases t <;> rfl
private theorem splitDot_boxPrefix (s : String) : splitDot ("_box." ++ s) = "_box" :: splitDot.go
    s.toList [] := by
  unfold splitDot; rw [show ("_box." ++ s).toList = '_' :: 'b' :: 'o' :: 'x' :: '.' :: s.toList by
    simp [String.toList_append]]
  simp only [splitDot.go, show ('_' == '.') = false by decide, show ('b' == '.') = false by decide,
    show ('o' == '.') = false by decide, show ('x' == '.') = false by decide,
    show ('.' == '.') = true by decide, Bool.false_eq_true, ↓reduceIte,
    List.reverse_cons, List.reverse_nil, List.nil_append]; rfl
theorem pIsPrimName_boxPrefix (s : String) : pIsPrimName ("_box." ++ s) = false := by
  unfold pIsPrimName; rw [splitDot_boxPrefix]
  cases splitDot.go s.toList [] with | nil => rfl | cons _ rest => cases rest <;> rfl
theorem mkBoxedSym_not_prim (f : String) : pIsPrimName (mkBoxedSym f) = false := by
  unfold mkBoxedSym; cases h : needsBoxPrefix f with
  | true =>
    simp only [↓reduceIte]
    rw [show "_box." ++ f ++ "._boxed" = "_box." ++ (f ++ "._boxed") by simp [String.append_assoc]]
    exact pIsPrimName_boxPrefix _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold needsBoxPrefix at h
    cases hp : pIsPrimName (f ++ "._boxed") with | false => rfl | true => simp [hp] at h
theorem mkBoxedSym_ne_oob (f : String) : (mkBoxedSym f == "outOfBounds._redArg") = false := by
  unfold mkBoxedSym; cases h : needsBoxPrefix f with
  | true =>
    simp only [↓reduceIte, beq_eq_false_iff_ne]; intro heq
    have hl := congrArg String.toList heq; simp [String.toList_append] at hl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold needsBoxPrefix at h
    cases ho : (f ++ "._boxed" == "outOfBounds._redArg") with | false => rfl | _ => simp [ho] at h
theorem mkBoxedSym_inj {f₁ f₂ : String} (h : mkBoxedSym f₁ = mkBoxedSym f₂) : f₁ = f₂ := by
  unfold mkBoxedSym at h
  cases h1 : needsBoxPrefix f₁ <;> cases h2 : needsBoxPrefix f₂ <;> simp [h1, h2] at h
  · exact h
  · have hp : hasBoxPrefix f₁ = true := by unfold hasBoxPrefix; rw [h]; simp [String.toList_append]
    unfold needsBoxPrefix at h1; simp [hp] at h1
  · have hp : hasBoxPrefix f₂ := by unfold hasBoxPrefix; rw [← h]; simp [String.toList_append]
    unfold needsBoxPrefix at h2; simp [hp] at h2
  · exact h
theorem sigOf_arityOf (m : LcMonoModule) (f : String) : (m.sigOf f).map (·.1.length) = m.arityOf f
    := by
  unfold LcMonoModule.sigOf LcMonoModule.arityOf; cases m.decls.find? (·.name == f) with
  | some _ => simp | none => cases m.externs.find? (·.name == f) <;> simp
theorem mkBoxedParams_length (i : Nat) (pts : List LcTy) : (mkBoxedParams i pts).length = pts.length
    := by
  induction pts generalizing i with | nil => rfl | cons _ _ ih => simp [mkBoxedParams, ih]
theorem mkBoxedCallArgs_length (n i : Nat) (pts : List LcTy) : (mkBoxedCallArgs n i pts).length =
    pts.length := by
  induction pts generalizing i with | nil => rfl | cons _ _ ih => simp [mkBoxedCallArgs, ih]
theorem mkBoxedWrapper_params_length (f : String) (pts : List LcTy) (rty : LcTy) : (mkBoxedWrapper f
    pts rty).params.length = pts.length := mkBoxedParams_length 1 pts
theorem mkBoxedWrapper_noLocalFuns (f : String) (pts : List LcTy) (rty : LcTy) : (mkBoxedWrapper f
    pts rty).body.hasNoLocalFuns = true := by
  unfold mkBoxedWrapper; suffices ∀ (n i : Nat) (ts : List LcTy) (tail : LcMonoCode),
      tail.hasNoLocalFuns = true → (mkBoxedUnboxes n i ts tail).hasNoLocalFuns = true from
    this _ 0 pts _ (by dsimp only [LcMonoCode.hasNoLocalFuns]; cases rty.isScalar <;> rfl)
  intro n i ts tail htail; induction ts generalizing i with
  | nil => exact htail
  | cons t _ ih => dsimp only [mkBoxedUnboxes]; cases t.isScalar <;> exact ih (i + 1)
private theorem castArgTo_noLocalFuns (vTys : List (Nat × LcTy)) (nextId : Nat) (a : LcArg) (expTy :
    LcTy) (k : LcArg → Nat → LcMonoCode) (hk : ∀ a' n, (k a' n).hasNoLocalFuns = true) : (castArgTo
    vTys nextId a expTy k).hasNoLocalFuns = true := by
  unfold castArgTo; cases a with
  | erased => exact hk _ _ | var _ => dsimp only; split; exact hk _ _; split <;> exact hk _ _
private theorem castArgsTo_noLocalFuns (vTys : List (Nat × LcTy)) (nextId : Nat) (as : List LcArg)
    (ts : List LcTy) (k : List LcArg → Nat → LcMonoCode) (hk : ∀ as' n, (k as' n).hasNoLocalFuns =
    true) : (castArgsTo vTys nextId as ts k).hasNoLocalFuns = true := by
  induction as generalizing ts nextId k with
  | nil => exact hk _ _
  | cons _ _ ih =>
    cases ts with
    | nil => exact hk _ _
    | cons _ _ => exact castArgTo_noLocalFuns _ _ _ _ _ fun _ n => ih n _ _ fun _ _ => hk _ _
private theorem castResult_noLocalFuns (x : Nat) (rawTy expTy : LcTy) (rhs : LcMonoVal) (nextId :
    Nat) (k : Nat → LcMonoCode) (hk : ∀ n, (k n).hasNoLocalFuns = true) : (castResult x rawTy expTy
    rhs nextId k).hasNoLocalFuns = true := by
  unfold castResult; split; exact hk _; split <;> exact hk _
private theorem boxAltBindersAll_noLocalFuns : ∀ (fs : List LcFieldInfo) (ps : List LcParam) (nextId
    : Nat) (b : LcMonoCode), b.hasNoLocalFuns = true → ((boxAltBindersAll fs ps nextId).2.1
    b).hasNoLocalFuns = true
  | [], _, _, _, hb | _ :: _, [], _, _, hb => hb
  | _ :: fs, _ :: ps, nextId, b, hb => boxAltBindersAll_noLocalFuns fs ps (nextId + 1) b hb
private theorem boxConstLet_noLocalFuns (m : LcMonoModule) (vTys : List (Nat × LcTy)) (nextId x :
    Nat) (ty : LcTy) (f : String) (as : List LcArg) (kCont : Nat → LcMonoCode) (hk : ∀ n, (kCont
    n).hasNoLocalFuns = true) : (boxConstLet m vTys nextId x ty f as kCont).hasNoLocalFuns = true :=
    by
  unfold boxConstLet; split; exact hk _; split
  · exact castArgsTo_noLocalFuns _ _ _ _ _ fun _ _ => hk _
  split <;> cases m.sigOf f with
  | none => exact hk _
  | some _ =>
    dsimp only; split
    · exact castArgsTo_noLocalFuns _ _ _ _ _ fun _ _ => castResult_noLocalFuns _ _ _ _ _ _ hk
    · first | exact hk _ | (split; exact castArgsTo_noLocalFuns _ _ _ _ _ fun _ _ =>
        castArgsTo_noLocalFuns _ _ _ _ _ fun _ _ => castResult_noLocalFuns _ _ _ _ _ _ hk; rfl)
mutual
private theorem boxCode_noLocalFuns (m : LcMonoModule) : ∀ (c : LcMonoCode) (vTys : List (Nat ×
    LcTy)) (jpTys : List (Nat × List LcTy)) (retTy : LcTy) (nextId : Nat), (boxCode m vTys jpTys
    retTy nextId c).hasNoLocalFuns = true
  | .let_ _ _ v k, vTys, jpTys, retTy, nextId => by
    dsimp only [boxCode]; cases v with
    | lit _ | erased | box _ _ | unbox _ | copy _ => exact boxCode_noLocalFuns m k _ jpTys retTy _
    | ctor _ _ =>
      dsimp only; split; exact boxCode_noLocalFuns m k _ jpTys retTy _
      split; exact castArgsTo_noLocalFuns _ _ _ _ _ fun _ n => boxCode_noLocalFuns m k _ _ _ n; rfl
    | proj _ _ _ =>
      exact castResult_noLocalFuns _ _ _ _ _ _ fun n => boxCode_noLocalFuns m k _ _ _ n
    | const _ _ =>
      exact boxConstLet_noLocalFuns m vTys _ _ _ _ _ _ fun n => boxCode_noLocalFuns m k _ _ _ n
    | fvar _ _ =>
      dsimp only; split; exact boxCode_noLocalFuns m k _ jpTys retTy _
      exact castArgsTo_noLocalFuns _ _ _ _ _ fun _ _ =>
        castResult_noLocalFuns _ _ _ _ _ _ fun n => boxCode_noLocalFuns m k _ jpTys retTy n
  | .fun_ _ _ _ _ _, _, _, _, _ | .unreach _, _, _, _, _ => rfl
  | .jp _ _ _ b k, _, _, _, _ => by
    simp [boxCode, LcMonoCode.hasNoLocalFuns, boxCode_noLocalFuns m b, boxCode_noLocalFuns m k]
  | .jmp j _, _, jpTys, _, _ => by
    dsimp only [boxCode]; cases jpTys.lookup j with
    | none => rfl | some _ => exact castArgsTo_noLocalFuns _ _ _ _ _ fun _ _ => rfl
  | .cases _ _ alts, vTys, jpTys, retTy, n => boxAlts_noLocalFuns m alts vTys jpTys retTy n
  | .ret _, _, _, _, _ => castArgTo_noLocalFuns _ _ _ _ _ fun _ _ => rfl
private theorem boxAlts_noLocalFuns (m : LcMonoModule) : ∀ (alts : List LcMonoAlt) (vTys : List (Nat
    × LcTy)) (jpTys : List (Nat × List LcTy)) (retTy : LcTy) (nextId : Nat),
    LcMonoAlt.hasNoLocalFunsList (boxAlts m vTys jpTys retTy nextId alts) = true
  | [], _, _, _, _ => rfl
  | .alt layout ps b :: rest, vTys, jpTys, retTy, nextId => by
    dsimp only [boxAlts, LcMonoAlt.hasNoLocalFunsList, LcMonoAlt.hasNoLocalFuns]
    rw [boxAlts_noLocalFuns m rest vTys jpTys retTy nextId, Bool.and_true]; split
    · exact boxAltBindersAll_noLocalFuns layout.fields ps nextId _ (boxCode_noLocalFuns m b ..)
    · exact boxCode_noLocalFuns m b _ jpTys retTy nextId
  | .dflt b :: rest, _, _, _, _ => by
    simp [boxAlts, LcMonoAlt.hasNoLocalFunsList, LcMonoAlt.hasNoLocalFuns,
      boxCode_noLocalFuns m b, boxAlts_noLocalFuns m rest]
end
/-- `explicitBoxing` produces a module with zero local `.fun_` declarations (`<= std3`). -/
theorem explicitBoxing_noLocalFuns (m : LcMonoModule) : (explicitBoxing m).hasNoLocalFuns = true :=
    by
  dsimp only [explicitBoxing, LcMonoModule.hasNoLocalFuns]; rw [List.all_eq_true]; intro d hd
  rcases List.mem_append.mp hd with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨d₀, _, rfl⟩; exact boxCode_noLocalFuns m d₀.body _ [] d₀.retTy _
  · rcases List.mem_filterMap.mp h2 with ⟨f, _, hmap⟩
    cases hs : m.sigOf f <;> simp [hs] at hmap; subst hmap; exact mkBoxedWrapper_noLocalFuns f _ _
/-! ## 5. `BoxTyped` & `boxPVal` Commutation Lemmas -/
private theorem bv_setWidth_self {n : Nat} (bv : BitVec n) : bv.setWidth n = bv := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt bv.isLt
theorem boxTyped_nonScalar {ty : LcTy} (h : ty.isScalar = false) (v : PVal) : BoxTyped ty v :=
  fun ht => by rw [h] at ht; cases ht
theorem PVal.box_of_boxTyped {t : LcTy} {v : PVal} (h : BoxTyped t v) : PVal.box t v = some v := by
  cases t with
  | uint8 | uint16 | uint32 | uint64 | usize | float =>
    rcases h rfl with ⟨bv, rfl⟩; dsimp only [PVal.box]; dsimp only [LcTy.width] at bv ⊢
    rw [bv_setWidth_self]
  | object | tobject | tagged | erased | void => rfl
theorem PVal.unbox_of_boxTyped {t : LcTy} {v : PVal} (ht : t.isScalar = true) (h : BoxTyped t v) :
    PVal.unbox t v = some v := by
  rcases h ht with ⟨bv, rfl⟩; dsimp only [PVal.unbox]; rw [bv_setWidth_self]
theorem boxPValList_eq_map (w : String → String) : ∀ vs, boxPValList w vs = vs.map (boxPVal w)
  | [] => rfl | _ :: vs => by simp [boxPValList, boxPValList_eq_map w vs]
theorem boxPValList_length (w : String → String) (vs : List PVal) : (boxPValList w vs).length =
    vs.length := by rw [boxPValList_eq_map, List.length_map]
theorem boxPValList_append (w : String → String) (vs₁ vs₂ : List PVal) : boxPValList w (vs₁ ++ vs₂)
    = boxPValList w vs₁ ++ boxPValList w vs₂ := by
  simp [boxPValList_eq_map]
theorem boxPValList_take (w : String → String) (n : Nat) (vs : List PVal) : boxPValList w (vs.take
    n) = (boxPValList w vs).take n := by simp [boxPValList_eq_map]
theorem boxPValList_drop (w : String → String) (n : Nat) (vs : List PVal) : boxPValList w (vs.drop
    n) = (boxPValList w vs).drop n := by simp [boxPValList_eq_map]
theorem boxTyped_boxPVal {w : String → String} {ty : LcTy} {v : PVal} (h : BoxTyped ty v) : BoxTyped
    ty (boxPVal w v) := fun ht => by rcases h ht with ⟨bv, rfl⟩; exact ⟨bv, rfl⟩
theorem paramsBoxTyped_boxPVal {w : String → String} : ∀ {ts : List LcTy} {vs : List PVal},
    ParamsBoxTyped ts vs → ParamsBoxTyped ts (boxPValList w vs)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨boxTyped_boxPVal h1, paramsBoxTyped_boxPVal h2⟩
theorem paramsBoxTyped_length : ∀ {ts : List LcTy} {vs : List PVal}, ParamsBoxTyped ts vs →
    vs.length = ts.length
  | [], [], _ => rfl | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (paramsBoxTyped_length h)
theorem boxPVal_tag? (w : String → String) (v : PVal) : (boxPVal w v).tag? = v.tag? := by cases v
    <;> rfl
theorem boxPVal_toNat? (w : String → String) (v : PVal) : (boxPVal w v).toNat? = v.toNat? := by
  cases v with | ctor _ o s => cases o <;> cases s <;> rfl | _ => rfl
theorem boxPVal_toBits? (w : String → String) (n : Nat) (v : PVal) : (boxPVal w v).toBits? n =
    v.toBits? n := by cases v <;> rfl
theorem boxPVal_getObj? (w : String → String) (v : PVal) (i : Nat) : (boxPVal w v).getObj? i =
    (v.getObj? i).map (boxPVal w) := by
  cases v <;> try rfl
  dsimp only [boxPVal, PVal.getObj?]; rw [boxPValList_eq_map, List.getElem?_map]
theorem boxPVal_getUsize? (w : String → String) (v : PVal) (i : Nat) : (boxPVal w v).getUsize? i =
    (v.getUsize? i).map (boxPVal w) := by
  cases v <;> try rfl
  dsimp only [boxPVal, PVal.getUsize?]; rw [boxPValList_length]; split; split <;> rfl; rfl
theorem boxPVal_getScalar? (w : String → String) (v : PVal) (n off : Nat) (ty : LcTy) : (boxPVal w
    v).getScalar? n off ty = (v.getScalar? n off ty).map (boxPVal w) := by
  cases v <;> try rfl
  dsimp only [boxPVal, PVal.getScalar?]; rw [boxPValList_length]; split; split <;> rfl; rfl
theorem boxPVal_setUsize (w : String → String) (v : PVal) (i : Nat) (y : PVal) : (boxPVal w
    v).setUsize i (boxPVal w y) = (v.setUsize i y).map (boxPVal w) := by
  cases v <;> try (cases y.toBits? 64 <;> rfl)
  dsimp only [boxPVal, PVal.setUsize]; rw [boxPVal_toBits?]; cases y.toBits? 64 with
  | none => rfl | some _ => dsimp only; rw [boxPValList_length]; split; split <;> rfl; rfl
theorem boxPVal_setScalar (w : String → String) (v : PVal) (n off : Nat) (ty : LcTy) (y : PVal) :
    (boxPVal w v).setScalar n off ty (boxPVal w y) = (v.setScalar n off ty y).map (boxPVal w) := by
  cases v <;> try (cases y.toNat? <;> rfl)
  dsimp only [boxPVal, PVal.setScalar]; rw [boxPVal_toNat?]; cases y.toNat? with
  | none => rfl | some _ => dsimp only; rw [boxPValList_length]; split; split <;> rfl; rfl
theorem boxPVal_collectObjFields (w : String → String) : ∀ fs vs, collectObjFields fs (boxPValList w
    vs) = boxPValList w (collectObjFields fs vs)
  | [], _ => rfl | fi :: _, [] => by cases fi <;> rfl
  | .object _ _ :: fs, _ :: vs => by
    simp [collectObjFields, boxPValList, boxPVal_collectObjFields w fs vs]
  | .erased :: fs, _ :: vs | .void :: fs, _ :: vs
  | .usize _ :: fs, _ :: vs | .scalar _ _ _ :: fs, _ :: vs => boxPVal_collectObjFields w fs vs
theorem boxPVal_writeScalarFields (w : String → String) (ci : LcCtor) : ∀ fs vs cur,
    writeScalarFields ci (boxPVal w cur) fs (boxPValList w vs) = (writeScalarFields ci cur fs
    vs).map (boxPVal w)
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
theorem boxPVal_mkMonoCtor (w : String → String) (ty : LcTy) (layout : LcCtorLayout) (vs : List
    PVal) : mkMonoCtor ty layout (boxPValList w vs) = (mkMonoCtor ty layout vs).map (boxPVal w) :=
    by
  unfold mkMonoCtor; rw [boxPValList_length]; split; rfl; split
  · unfold PVal.mkCtor; split; split <;> rfl; split <;> rfl
  · dsimp only; rw [boxPVal_collectObjFields, boxPValList_length]; split
    · exact boxPVal_writeScalarFields w layout.ctor layout.fields vs
        (.ctor layout.ctor.cidx (collectObjFields layout.fields vs) _)
    · rfl
theorem boxPVal_evalMonoProj (w : String → String) (ci : LcCtor) (fi : LcFieldInfo) (xv : PVal) :
    evalMonoProj ci fi (boxPVal w xv) = (evalMonoProj ci fi xv).map (boxPVal w) := by
  cases fi with
  | erased | void => rfl | object i _ => exact boxPVal_getObj? w xv i
  | usize i => exact boxPVal_getUsize? w xv i
  | scalar _ off fty => exact boxPVal_getScalar? w xv (ci.size + ci.usize) off fty
theorem boxPVal_evalAltFields (w : String → String) (ci : LcCtor) (xv : PVal) : ∀ fs, evalAltFields
    ci (boxPVal w xv) fs = (evalAltFields ci xv fs).map (boxPValList w)
  | [] => rfl
  | fi :: fs => by
    dsimp only [evalAltFields]; rw [boxPVal_evalMonoProj, boxPVal_evalAltFields w ci xv fs]
    cases evalMonoProj ci fi xv <;> cases evalAltFields ci xv fs <;> rfl
theorem boxPVal_box (w : String → String) (t : LcTy) (v : PVal) : PVal.box t (boxPVal w v) =
    (PVal.box t v).map (boxPVal w) := by
  cases t with
  | uint8 | uint16 | uint32 | uint64 | usize | float =>
    cases v with | ctor _ o s => cases o <;> cases s <;> rfl | _ => rfl
  | object | tobject | tagged | erased | void => rfl
theorem boxPVal_unbox (w : String → String) (ty : LcTy) (v : PVal) : PVal.unbox ty (boxPVal w v) =
    (PVal.unbox ty v).map (boxPVal w) := by
  cases v with | ctor _ o s => cases o <;> cases s <;> rfl | _ => rfl
private theorem evalMonoProj_boxTyped {ci : LcCtor} {fi : LcFieldInfo} {xv r : PVal} (h :
    evalMonoProj ci fi xv = some r) : (fieldRawTy fi).isScalar = true → BoxTyped (fieldRawTy fi) r
    := by
  intro hsc; cases fi with
  | erased | void | object _ _ => cases hsc
  | usize idx =>
    cases xv <;> try (cases h; done)
    rename_i _ objs scal; dsimp only [evalMonoProj, PVal.getUsize?] at h
    by_cases h1 : objs.length ≤ idx
    · rw [ite_eq_left h1] at h; by_cases h2 : 8 * (idx - objs.length) + 8 ≤ scal.length
      · rw [ite_eq_left h2] at h; injection h with h'; subst h'; exact fun _ => ⟨_, rfl⟩
      · rw [ite_eq_right h2] at h; cases h
    · rw [ite_eq_right h1] at h; cases h
  | scalar _ off ty =>
    cases xv <;> try (cases h; done)
    rename_i _ objs scal; dsimp only [evalMonoProj, PVal.getScalar?] at h
    by_cases h1 : objs.length ≤ ci.size + ci.usize
    · rw [ite_eq_left h1] at h
      by_cases h2 : 8 * (ci.size + ci.usize - objs.length) + off + ty.toTTy.bytes ≤ scal.length
      · rw [ite_eq_left h2] at h; injection h with h'; subst h'; exact fun _ => ⟨_, rfl⟩
      · rw [ite_eq_right h2] at h; cases h
    · rw [ite_eq_right h1] at h; cases h
/-! ## 6. Linear-Time `primP` Commutation With `boxPVal` (`<= std3`) -/
private theorem boxPVal_ofList (w : String → String) : ∀ xs, PVal.ofList (boxPValList w xs) =
    boxPVal w (PVal.ofList xs)
  | [] => rfl
  | _ :: xs => by simp [PVal.ofList, boxPVal, boxPValList, boxPVal_ofList w xs]
private theorem boxPVal_toList? (w : String → String) : ∀ v, PVal.toList? (boxPVal w v) =
    (PVal.toList? v).map (boxPValList w)
  | .ctor 0 [] _ => rfl
  | .ctor 1 [_, xs] _ => by
    simp only [boxPVal, boxPValList, PVal.toList?]; rw [boxPVal_toList? w xs]
    cases PVal.toList? xs <;> rfl
  | .ctor 0 (_ :: _) _ | .ctor 1 [] _ | .ctor 1 [_] _ | .ctor 1 (_ :: _ :: _ :: _) _
  | .ctor (_ + 2) _ _ | .erased | .bits _ _ | .nat _ | .int _ | .str _
  | .arr _ | .barr _ | .clo _ _ _ => rfl
private theorem mapM_toNat_boxPVal {α : Type} (w : String → String) (g : Nat → α) (xs : List PVal) :
    (boxPValList w xs).mapM (fun v => v.toNat?.map g) = xs.mapM (fun v => v.toNat?.map g) := by
  suffices ∀ ys acc, List.mapM.loop (fun v => v.toNat?.map g) (boxPValList w ys) acc =
      List.mapM.loop (fun v => v.toNat?.map g) ys acc from this xs []
  intro ys; induction ys with
  | nil => intro _; rfl
  | cons y _ ih =>
    intro acc; dsimp only [boxPValList, List.mapM.loop]; rw [boxPVal_toNat?]
    cases y.toNat?.map g with | none => rfl | some a => exact ih (a :: acc)
private theorem getD_boxPValList (w : String → String) : ∀ (xs : List PVal) (i : Nat) (d : PVal),
    (boxPValList w xs).getD i (boxPVal w d) = boxPVal w (xs.getD i d)
  | [], _, _ | _ :: _, 0, _ => rfl | _ :: xs, i + 1, d => getD_boxPValList w xs i d
private theorem getD_erased_boxPValList (w : String → String) (xs : List PVal) (i : Nat) :
    (boxPValList w xs).getD i .erased = boxPVal w (xs.getD i .erased) :=
  getD_boxPValList w xs i .erased
private theorem set_boxPValList (w : String → String) : ∀ (xs : List PVal) (i : Nat) (v : PVal),
    (boxPValList w xs).set i (boxPVal w v) = boxPValList w (xs.set i v)
  | [], _, _ | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => by simp [boxPValList, set_boxPValList w xs i v]
private theorem dropLast_boxPValList (w : String → String) : ∀ xs, (boxPValList w xs).dropLast =
    boxPValList w xs.dropLast
  | [] | [_] => rfl
  | _ :: y :: rest => by simpa [boxPValList, List.dropLast] using dropLast_boxPValList w (y :: rest)
private theorem replicate_boxPValList (w : String → String) (n : Nat) (v : PVal) : List.replicate n
    (boxPVal w v) = boxPValList w (List.replicate n v) := by
  induction n with | zero => rfl | succ _ ih => simp [List.replicate, boxPValList, ih]
private theorem primUintP_un {w : String → String} {bw : Nat} {vs : List PVal} {r : PVal}
    {f : BitVec bw → PVal} (hf : ∀ x, boxPVal w (f x) = f x)
    (hm : (match vs with | [a] => (a.toBits? bw).map f | _ => none) = some r) :
    (match boxPValList w vs with | [a] => (a.toBits? bw).map f | _ => none) =
      some (boxPVal w r) := by
  rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩; cases hm
  · dsimp only [boxPValList]; rw [boxPVal_toBits?]
    cases ha : a.toBits? bw <;> simp [ha] at hm ⊢; subst hm; exact (hf _).symm
  · cases hm
private theorem primUintP_bin {w : String → String} {bw : Nat} {vs : List PVal} {r : PVal}
    {f : BitVec bw → BitVec bw → PVal} (hf : ∀ x y, boxPVal w (f x y) = f x y) (hm : (match vs with
      | [a, b] => match a.toBits? bw, b.toBits? bw with
        | some av, some bv => some (f av bv) | _, _ => none
      | _ => none) = some r) :
    (match boxPValList w vs with
      | [a, b] => match a.toBits? bw, b.toBits? bw with
        | some av, some bv => some (f av bv) | _, _ => none
      | _ => none) = some (boxPVal w r) := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩; cases hm; cases hm
  · dsimp only [boxPValList]; rw [boxPVal_toBits?, boxPVal_toBits?]
    cases ha : a.toBits? bw <;> cases hb : b.toBits? bw <;> simp [ha, hb] at hm ⊢
    subst hm; exact (hf _ _).symm
  · cases hm
private theorem boxPVal_bool (w : String → String) (b : Bool) : boxPVal w (PVal.bool b) = PVal.bool
    b := by cases b <;> rfl
private theorem swapList_boxPValList (w : String → String) (xs : List PVal) (i j : Nat) :
    (match (boxPValList w xs)[i]?, (boxPValList w xs)[j]? with
     | some vi, some vj => ((boxPValList w xs).set i vj).set j vi | _, _ => boxPValList w xs) =
    boxPValList w (match xs[i]?, xs[j]? with
     | some vi, some vj => (xs.set i vj).set j vi | _, _ => xs) := by
  rw [boxPValList_eq_map, List.getElem?_map, List.getElem?_map, ← boxPValList_eq_map]
  cases xs[i]? <;> cases xs[j]? <;> simp only [Option.map_some, Option.map_none, set_boxPValList]
private def PBox (w : String → String) (e : List PVal → Option PVal) (vs : List PVal)
    (r : PVal) : Prop := e vs = some r → e (boxPValList w vs) = some (boxPVal w r)
private theorem eqBox {α : Type} [DecidableEq α] (w : String → String) (vs : List PVal) (r : PVal)
    (F : α → List PVal → Option PVal) (x s : α) (ht : PBox w (F s) vs r) (he : x ≠ s → PBox w (F x)
    vs r) : PBox w (F x) vs r :=
  if h : x = s then h ▸ ht else he h
private theorem pbox_none {w : String → String} {e : List PVal → Option PVal} {vs : List PVal} {r :
    PVal} (hn : e vs = none) : PBox w e vs r := fun h => by rw [hn] at h; cases h
private theorem dite_step_eq {P : Prop} [Decidable P] {α : Type} {a : P → α} {b : ¬ P → α} {r : α}
    (h : ¬ P) (hb : ∀ h', b h' = r) : dite P a b = r := (dite_eq_right h).trans (hb h)
local macro "fin_box " h:ident : tactic =>
  `(tactic| (injection $h with hr; subst hr; (try rw [boxPVal_bool]); rfl))
local macro "p_end " l:ident h:ident "(" k:tacticSeq ")" : tactic =>
  `(tactic| (cases $l:ident with | cons _ _ => cases $h:term | nil => ($k)))
local macro "p_any " l:ident a:ident l2:ident h:ident "(" k:tacticSeq ")" : tactic =>
  `(tactic| (cases $l:ident with | nil => cases $h:term | cons $a $l2 => ($k)))
local macro "p_c " c:ident v:ident l:ident l2:ident h:ident "(" k:tacticSeq ")" : tactic =>
  `(tactic| (cases $l:ident with
    | nil => cases $h:term
    | cons x $l2 => cases x with | $c:ident $v => ($k) | _ => cases $h:term))
local macro "p_bits " fn:ident fnM:ident bw:num l:ident l2:ident h:ident "(" k:tacticSeq ")" :
    tactic => `(tactic| (cases $l:ident with
  | nil => cases $h:term
  | cons x $l2 =>
    cases x with
    | bits nw _ =>
      by_cases hw : nw = $bw
      · subst hw; ($k)
      · unfold $fn $fnM at $h:ident; dsimp (config := { failIfUnchanged := false }) only
          [PVal.beqList._sparseCasesOn_1, PVal.beqList._sparseCasesOn_2, PVal.beq._sparseCasesOn_1,
           PVal.beq._sparseCasesOn_2, PVal.beq._sparseCasesOn_3, PVal.beq._sparseCasesOn_6,
           PVal.beq._sparseCasesOn_7, PVal.beq._sparseCasesOn_8] at $h:ident
        simp only [String.reduceEq, hw, dite_false, dite_true, reduceCtorEq] at $h:ident
    | _ => cases $h:term))
local macro "kill_m " fn:ident fnM:ident : tactic => `(tactic| (
  refine pbox_none ?_; unfold $fn $fnM; dsimp (config := { failIfUnchanged := false }) only
    [PVal.beqList._sparseCasesOn_1, PVal.beqList._sparseCasesOn_2]
  try simp only [String.reduceEq, dite_false, dite_true]
  repeat (refine dite_step_eq ‹_› fun _ => ?_)
  rfl))
private theorem dite_dead_eq {P : Prop} [Decidable P] {α : Type} {r : α} {a : P → α} {b : ¬ P → α}
    (ha : ∀ h, a h = r) (hb : ∀ h, b h = r) : dite P a b = r :=
  if h : P then (dite_eq_left h).trans (ha h) else (dite_eq_right h).trans (hb h)
local macro "pc1 " c:ident vs:ident : term =>
  `(by intro h; p_c $c a $vs r1 h (p_end r1 h (fin_box h)))
local macro "pc2 " c1:ident c2:ident vs:ident : term =>
  `(by intro h; p_c $c1 a $vs r1 h (p_c $c2 b r1 r2 h (p_end r2 h (fin_box h))))
local macro "pb1 " fn:ident fnM:ident bw:num vs:ident : term =>
  `(by intro h; p_bits $fn $fnM $bw $vs r1 h (p_end r1 h (fin_box h)))
local macro "pb2 " fn:ident fnM:ident bw:num vs:ident : term => `(by
  intro h; p_bits $fn $fnM $bw $vs r1 h (p_bits $fn $fnM $bw r1 r2 h (p_end r2 h (fin_box h))))
local macro "fl0 " vs:ident : term => `(by intro h; p_any $vs u r1 h (p_end r1 h (cases h; rfl)))
local macro "fl1 " vs:ident : term => `(pb1 primFloatP primFloatP.match_1 64 $vs)
local macro "fl2 " vs:ident : term => `(pb2 primFloatP primFloatP.match_1 64 $vs)
private theorem primUintP_boxPVal {w : String → String} {bw : Nat} {op : String} {vs : List PVal} {r
    : PVal} (h : primUintP bw op vs = some r) : primUintP bw op (boxPValList w vs) = some (boxPVal w
    r) := by
  revert h; change PBox w (primUintP bw op) vs r; let g := eqBox w vs r (primUintP bw ·) op
  have ub {f : BitVec bw → BitVec bw → BitVec bw} :
      PBox w (fun vs => match vs with
        | [a, b] => (match a.toBits? bw, b.toBits? bw with
          | some av, some bv => some (.bits bw (f av bv)) | _, _ => none)
        | _ => none) vs r := fun h => primUintP_bin (fun _ _ => rfl) h
  have uc {p : BitVec bw → BitVec bw → Bool} :
      PBox w (fun vs => match vs with
        | [a, b] => (match a.toBits? bw, b.toBits? bw with
          | some av, some bv => some (PVal.bool (p av bv)) | _, _ => none)
        | _ => none) vs r := fun h => primUintP_bin (fun _ _ => boxPVal_bool _ _) h
  have u0 {f : BitVec bw → PVal} (hf : ∀ x, boxPVal w (f x) = f x := by intro; rfl) :
      PBox w (fun vs => match vs with | [a] => (a.toBits? bw).map f | _ => none) vs r :=
    fun h => primUintP_un hf h
  refine g "add" ub fun _ => g "sub" ub fun _ => g "mul" ub fun _ => g "land" ub fun _ =>
    g "lor" ub fun _ => g "xor" ub fun _ => g "shiftLeft" ub fun _ => g "shiftRight" ub fun _ =>
    g "div" ub fun _ => g "mod" ub fun _ => g "complement" u0 fun _ => g "neg" u0 fun _ =>
    g "decEq" uc fun _ => g "beq" uc fun _ => g "decLt" uc fun _ => g "blt" uc fun _ =>
    g "decLe" uc fun _ => g "ble" uc fun _ => g "ofNat" (pc1 nat vs) fun _ =>
    g "ofBitVec" (pc1 nat vs) fun _ => g "ofNatLT" ?_ fun _ => g "toNat" u0 fun _ =>
    g "toBitVec" u0 fun _ => g "repr" u0 fun _ => g "toUInt8" u0 fun _ => g "toUInt16" u0 fun _ =>
    g "toUInt32" u0 fun _ => g "toUInt64" u0 fun _ => g "toUSize" u0 fun _ =>
    g "toFloat" u0 fun _ => by kill_m primUintP primUintP.match_11
  intro h; dsimp only [primUintP] at h ⊢
  p_c nat i vs r1 h (cases r1 with | nil => fin_box h | cons _ r2 => p_end r2 h (fin_box h))
private theorem primFloatP_boxPVal {w : String → String} {op : String} {vs : List PVal} {r : PVal}
    (h : primFloatP op vs = some r) : primFloatP op (boxPValList w vs) = some (boxPVal w r) := by
  revert h; change PBox w (primFloatP op) vs r; let g := eqBox w vs r primFloatP op
  refine g "toBits" (fl0 vs) fun _ => g "ofBits" (fl0 vs) fun _ => g "toModel" (fl0 vs) fun _ => g
    "ofModel" (fl0 vs) fun _ => g "ofScientific" ?_ fun _ => g "neg" (fl1 vs) fun _ => g "abs" (fl1
    vs) fun _ => g "sqrt" (fl1 vs) fun _ => g "isNaN" (fl1 vs) fun _ => g "isInf" (fl1 vs) fun _ =>
    g "isFinite" (fl1 vs) fun _ => g "toUInt64" (fl1 vs) fun _ => g "toUInt32" (fl1 vs) fun _ => g
    "toUInt16" (fl1 vs) fun _ => g "toUInt8" (fl1 vs) fun _ => g "toInt64" (fl1 vs) fun _ => g "add"
    (fl2 vs) fun _ => g "sub" (fl2 vs) fun _ => g "mul" (fl2 vs) fun _ => g "div" (fl2 vs) fun _ =>
    g "beq" (fl2 vs) fun _ => g "decLt" (fl2 vs) fun _ => g "lt" (fl2 vs) fun _ => g "decLe" (fl2
    vs) fun _ => g "le" (fl2 vs) fun _ => by kill_m primFloatP primFloatP.match_1
  intro h; p_c nat m vs r1 h (p_bits primFloatP primFloatP.match_1 8 r1 r2 h
    (p_c nat e r2 r3 h (p_end r3 h (fin_box h))))
local macro "st3n " vs:ident : term =>
  `(by intro h; p_c str s $vs a h (p_c nat i a b h (p_c nat j b c h (p_end c h (fin_box h)))))
local macro "st3u " vs:ident : term =>
  `(by intro h; p_c str s $vs a h (p_c nat i a b h (p_any b u c h (p_end c h (fin_box h)))))
local macro "st_l " vs:ident hb:ident : term =>
  `(by intro h; p_c str s $vs a h (p_end a h (injection h with hr; subst hr; rw [$hb:term]; rfl)))
local macro "kill_str" : tactic => `(tactic| (
  refine pbox_none ?_; unfold primStringP primStringP.match_3
  dsimp only [PVal.beqList._sparseCasesOn_1, PVal.beqList._sparseCasesOn_2]
  try simp only [String.reduceEq, dite_false, dite_true]
  repeat (first | refine dite_step_eq ‹_› fun _ => ?_
                | refine dite_dead_eq (fun h => by subst h; rfl) fun _ => ?_)
  rfl))
private theorem primStringP_boxPVal {w : String → String} {parts : List String} {vs : List PVal} {r
    : PVal} (h : primStringP parts vs = some r) : primStringP parts (boxPValList w vs) = some
    (boxPVal w r) := by
  have hbitsList : ∀ (cs : List Char),
      boxPVal w (PVal.ofList (cs.map fun c => PVal.bits 32 (BitVec.ofNat 32 c.toNat))) =
        PVal.ofList (cs.map fun c => PVal.bits 32 (BitVec.ofNat 32 c.toNat)) := by
    intro cs; induction cs with
    | nil => rfl | cons _ _ ih => simp [PVal.ofList, boxPVal, boxPValList, ih]
  have hmk {p : List String}
      (heq : ∀ a, primStringP p [a] = (a.toList?.bind fun xs =>
        (xs.mapM fun (v : PVal) => v.toNat?.map Char.ofNat).map fun chs =>
          .str (String.ofList chs)))
      (h0 : primStringP p [] = none) (h2 : ∀ a b bs, primStringP p (a :: b :: bs) = none) :
      PBox w (primStringP p) vs r := fun h => by
    cases vs with
    | nil => rw [h0] at h; cases h
    | cons a r1 =>
      cases r1 with
      | cons _ _ => rw [h2] at h; cases h
      | nil =>
        dsimp only [boxPValList]; rw [heq] at h ⊢; rw [boxPVal_toList?]
        cases hl : PVal.toList? a <;> simp [hl] at h ⊢; rw [mapM_toNat_boxPVal]
        cases hm : (_ : List PVal).mapM (fun v => v.toNat?.map Char.ofNat) <;> simp [hm] at h ⊢
        subst h; rfl
  let no {p} (hn : primStringP p vs = none := by rfl) : PBox w (primStringP p) vs r := pbox_none hn
  revert h; change PBox w (primStringP parts) vs r
  rcases parts with _ | ⟨p0, tl⟩; · exact no
  cases tl with
  | nil =>
    let g := eqBox w vs r (fun s => primStringP [s]) p0
    refine g "ofList" (hmk (fun _ => rfl) rfl (fun _ _ _ => rfl)) fun _ => g "mk" (hmk (fun _ =>
      rfl) rfl (fun _ _ _ => rfl)) fun _ => g "toListImpl" (st_l vs hbitsList) fun _ => g "data"
      (st_l vs hbitsList) fun _ => g "propagateMark" ?_ fun _ => g "push" ?_ fun _ => g "length"
      (pc1 str vs) fun _ => g "utf8ByteSize" (pc1 str vs) fun _ => g "append" (pc2 str str vs) fun _
      => g "decEq" (pc2 str str vs) fun _ => g "decidableLT" (pc2 str str vs) fun _ => g "compare"
      (pc2 str str vs) fun _ => g "get" (pc2 str nat vs) fun _ => g "get!" (pc2 str nat vs) fun _ =>
      g "next" (pc2 str nat vs) fun _ => g "atEnd" (pc2 str nat vs) fun _ => g "extract" (st3n vs)
      fun _ => g "get'" (st3u vs) fun _ => g "decodeChar" (st3u vs) fun _ => g "getUTF8Byte" (st3u
      vs) fun _ => g "getUtf8Byte" (st3u vs) fun _ => g "Internal" no fun _ => g "Pos" no fun _ =>
      by kill_m primStringP primStringP.match_3
    · intro h; p_any vs u1 r1 h (p_any r1 u2 r2 h (p_end r2 h (cases h; rfl)))
    · intro h; p_c str s vs r1 h (p_bits primStringP primStringP.match_3 32 r1 r2 h
        (p_end r2 h (fin_box h)))
  | cons p1 tl1 =>
    by_cases hi : p0 = "Internal"
    · subst hi; cases tl1 with
      | nil =>
        let gi := eqBox w vs r (fun s => primStringP ["Internal", s]) p1
        exact gi "length" (pc1 str vs) fun _ => gi "append" (pc2 str str vs) fun _ =>
          gi "get" (pc2 str nat vs) fun _ => gi "next" (pc2 str nat vs) fun _ =>
          gi "atEnd" (pc2 str nat vs) fun _ => gi "extract" (st3n vs) fun _ =>
          gi "getUTF8Byte" (st3u vs) fun _ => by kill_m primStringP primStringP.match_3
      | cons _ _ => kill_str
    by_cases hp : p0 = "Pos"
    · subst hp; let gp := eqBox w vs r (fun s => primStringP ("Pos" :: s :: tl1)) p1
      refine gp "next" ?_ fun _ => gp "Raw" ?_ fun _ => by kill_m primStringP primStringP.match_3
      · cases tl1 with | cons _ _ => exact no | nil => exact st3u vs
      · rcases tl1 with _ | ⟨p2, _ | ⟨_, _⟩⟩; · exact no
        · let gr := eqBox w vs r (fun s => primStringP ["Pos", "Raw", s]) p2
          exact gr "get" (pc2 str nat vs) fun _ => gr "get!" (pc2 str nat vs) fun _ =>
            gr "next" (pc2 str nat vs) fun _ => gr "atEnd" (pc2 str nat vs) fun _ =>
            gr "isValid" (pc2 str nat vs) fun _ => gr "extract" (st3n vs) fun _ =>
            gr "get'" (st3u vs) fun _ => gr "next'" (st3u vs) fun _ =>
              by kill_m primStringP primStringP.match_3
        · kill_str
    kill_str
local macro "ar_e2 " vs:ident : term =>
  `(by intro h; p_any $vs u r1 h (p_c nat n r1 r2 h (p_end r2 h (cases h; rfl))))
local macro "ar_sz " vs:ident w:ident : term =>
  `(by intro h; p_any $vs u r1 h (p_c arr xs r1 r2 h (p_end r2 h (
      injection h with hr; subst hr; dsimp only [boxPVal]; rw [← boxPValList_length $w]; rfl))))
local macro "ar_gd " vs:ident : term =>
  `(by intro h; p_any $vs u r1 h (p_any r1 dv r2 h (p_c arr xs r2 r3 h
      (p_c nat i r3 r4 h (p_end r4 h (
        injection h with hr; subst hr; rw [← getD_boxPValList]; rfl))))))
local macro "ar_ge " vs:ident : term =>
  `(by intro h; p_any $vs u r1 h (p_c arr xs r1 r2 h (p_c nat i r2 r3 h
      (p_any r3 q r4 h (p_end r4 h (
        injection h with hr; subst hr; rw [← getD_erased_boxPValList]; rfl))))))
local macro "ar_ug " vs:ident : term =>
  `(by intro h; p_any $vs u r1 h (p_c arr xs r1 r2 h
      (p_bits primArrayP primArrayP.match_3 64 r2 r3 h (p_any r3 q r4 h (p_end r4 h (
        injection h with hr; subst hr; rw [← getD_erased_boxPValList]; rfl))))))
local macro "ar_st " h:ident : tactic =>
  `(tactic| (injection $h with hr; subst hr; dsimp only [boxPVal]; rw [← set_boxPValList]; rfl))
local macro "ar_sw " w:ident xs:ident i:ident j:ident h:ident : tactic => `(tactic| (
  injection $h with hr; subst hr
  change _ = some (PVal.arr (boxPValList $w (match ($xs:term)[$i:term]?, ($xs:term)[$j:term]? with
    | some vi, some vj => List.set (List.set $xs $i vj) $j vi | _, _ => $xs)))
  rw [← swapList_boxPValList]; rfl))
private theorem primArrayP_boxPVal {w : String → String} {op : String} {vs : List PVal} {r : PVal}
    (h : primArrayP op vs = some r) : primArrayP op (boxPValList w vs) = some (boxPVal w r) := by
  revert h; change PBox w (primArrayP op) vs r; let g := eqBox w vs r primArrayP op
  refine g "empty" (by intro h; p_any vs u r1 h (p_end r1 h (cases h; rfl))) fun _ =>
    g "mkEmpty" (ar_e2 vs) fun _ => g "emptyWithCapacity" (ar_e2 vs) fun _ => g "mk" ?_ fun _ =>
    g "toList" ?_ fun _ => g "size" (ar_sz vs w) fun _ => g "usize" (ar_sz vs w) fun _ =>
    g "pop" ?_ fun _ => g "push" ?_ fun _ => g "replicate" ?_ fun _ =>
    g "get!Internal" (ar_gd vs) fun _ => g "get!InternalBorrowed" (ar_gd vs) fun _ =>
    g "getInternal" (ar_ge vs) fun _ => g "getInternalBorrowed" (ar_ge vs) fun _ =>
    g "uget" (ar_ug vs) fun _ => g "ugetBorrowed" (ar_ug vs) fun _ =>
    g "set!" ?_ fun _ => g "set" ?_ fun _ => g "uset" ?_ fun _ =>
    g "swap" ?_ fun _ => g "swapIfInBounds" ?_ fun _ => g "propagateMark" ?_ fun _ =>
    by kill_m primArrayP primArrayP.match_3
  · intro h; p_any vs u r1 h (p_any r1 a r2 h (p_end r2 h (
      change (a.toList?.map .arr) = some r at h
      change ((boxPVal w a).toList?.map .arr) = some (boxPVal w r)
      rw [boxPVal_toList?]; cases hl : PVal.toList? a <;> simp [hl] at h ⊢; subst h; rfl)))
  · intro h; p_any vs u r1 h (p_c arr xs r1 r2 h (p_end r2 h (
      injection h with hr; subst hr; rw [← boxPVal_ofList]; rfl)))
  · intro h; p_any vs u r1 h (p_c arr xs r1 r2 h (p_end r2 h (
      injection h with hr; subst hr; dsimp only [boxPVal]; rw [← dropLast_boxPValList]; rfl)))
  · intro h; p_any vs u r1 h (p_c arr xs r1 r2 h (p_any r2 v r3 h (p_end r3 h (
      injection h with hr; subst hr; dsimp only [boxPVal]; rw [boxPValList_append]; rfl))))
  · intro h; p_any vs u r1 h (p_c nat n r1 r2 h (p_any r2 v r3 h (p_end r3 h (
      injection h with hr; subst hr; dsimp only [boxPVal]; rw [← replicate_boxPValList]; rfl))))
  · intro h; p_any vs u r1 h (p_c arr xs r1 r2 h (p_c nat i r2 r3 h (p_any r3 v r4 h
      (p_end r4 h (ar_st h)))))
  · intro h; p_any vs u r1 h (p_c arr xs r1 r2 h (p_c nat i r2 r3 h (p_any r3 v r4 h
      (p_any r4 q r5 h (p_end r5 h (ar_st h))))))
  · intro h; p_any vs u r1 h (p_c arr xs r1 r2 h
      (p_bits primArrayP primArrayP.match_3 64 r2 r3 h (p_any r3 v r4 h
        (p_any r4 q r5 h (p_end r5 h (ar_st h))))))
  · intro h; p_any vs u r1 h (p_c arr xs r1 r2 h (p_c nat i r2 r3 h (p_c nat j r3 r4 h
      (p_any r4 q1 r5 h (p_any r5 q2 r6 h (p_end r6 h (ar_sw w xs i j h)))))))
  · intro h; p_any vs u r1 h (p_c arr xs r1 r2 h (p_c nat i r2 r3 h (p_c nat j r3 r4 h
      (p_end r4 h (ar_sw w xs i j h)))))
  · intro h; p_any vs u1 r1 h (p_any r1 u2 r2 h (p_any r2 u3 r3 h (p_any r3 u4 r4 h
      (p_end r4 h (cases h; rfl)))))
private theorem primByteArrayP_boxPVal {w : String → String} {op : String} {vs : List PVal} {r :
    PVal} (h : primByteArrayP op vs = some r) : primByteArrayP op (boxPValList w vs) = some (boxPVal
    w r) := by
  revert h; change PBox w (primByteArrayP op) vs r; let g := eqBox w vs r primByteArrayP op
  refine g "empty" (by intro h; p_end vs h (fin_box h)) fun _ =>
    g "emptyWithCapacity" (pc1 nat vs) fun _ => g "mk" ?_ fun _ => g "data" ?_ fun _ =>
    g "propagateMark" (by intro h; p_any vs u1 r1 h (p_any r1 u2 r2 h (p_end r2 h (cases h; rfl))))
      fun _ => g "size" (pc1 barr vs) fun _ => g "usize" (pc1 barr vs) fun _ => g "push" ?_ fun _ =>
    g "get!" (pc2 barr nat vs) fun _ => g "beq" (pc2 barr barr vs) fun _ =>
    g "decEq" (pc2 barr barr vs) fun _ => g "decidableLT" (pc2 barr barr vs) fun _ =>
    g "compare" (pc2 barr barr vs) fun _ => g "get" ?_ fun _ => g "uget" ?_ fun _ =>
    g "set!" ?_ fun _ => g "set" ?_ fun _ => g "uset" ?_ fun _ =>
      by kill_m primByteArrayP primByteArrayP.match_1
  · intro h; p_c arr xs vs r1 h (p_end r1 h (
      change ((xs.mapM fun (v : PVal) => v.toNat?.map UInt8.ofNat).map .barr) = some r at h
      change (((boxPValList w xs).mapM fun (v : PVal) => v.toNat?.map UInt8.ofNat).map .barr) =
        some (boxPVal w r); rw [mapM_toNat_boxPVal]
      cases hm : xs.mapM (fun v => v.toNat?.map UInt8.ofNat) <;> simp [hm] at h ⊢; subst h; rfl))
  · intro h; p_c barr bs vs r1 h (p_end r1 h (
      dsimp only [primByteArrayP, boxPValList, boxPVal] at h ⊢; injection h with hr; subst hr
      dsimp only [boxPVal, Option.some.injEq]; congr 1; rw [boxPValList_eq_map, List.map_map]; rfl))
  · intro h; p_c barr bs vs r1 h
      (p_bits primByteArrayP primByteArrayP.match_1 8 r1 r2 h (p_end r2 h (fin_box h)))
  · intro h; p_c barr bs vs r1 h (p_c nat i r1 r2 h (p_any r2 u r3 h (p_end r3 h (fin_box h))))
  · intro h; p_c barr bs vs r1 h (p_bits primByteArrayP primByteArrayP.match_1 64 r1 r2 h
      (p_any r2 u r3 h (p_end r3 h (fin_box h))))
  · intro h; p_c barr bs vs r1 h (p_c nat i r1 r2 h
      (p_bits primByteArrayP primByteArrayP.match_1 8 r2 r3 h (p_end r3 h (fin_box h))))
  · intro h; p_c barr bs vs a h (p_c nat i a b h
    (p_bits primByteArrayP primByteArrayP.match_1 8 b c h (p_any c u d h (p_end d h (fin_box h)))))
  · intro h; p_c barr bs vs a h (p_bits primByteArrayP primByteArrayP.match_1 64 a b h
    (p_bits primByteArrayP primByteArrayP.match_1 8 b c h (p_any c u d h (p_end d h (fin_box h)))))
private theorem primNatP_boxPVal {w : String → String} {op : String} {vs : List PVal} {r : PVal} (h
    : primNatP op vs = some r) : primNatP op (boxPValList w vs) = some (boxPVal w r) := by
  revert h; change PBox w (primNatP op) vs r; let g := eqBox w vs r primNatP op
  exact g "pred" (pc1 nat vs) fun _ => g "log2" (pc1 nat vs) fun _ => g "reprFast" (pc1 nat vs) fun
    _ => g "add" (pc2 nat nat vs) fun _ => g "sub" (pc2 nat nat vs) fun _ => g "mul" (pc2 nat nat
    vs) fun _ => g "div" (pc2 nat nat vs) fun _ => g "mod" (pc2 nat nat vs) fun _ => g "decEq" (pc2
    nat nat vs) fun _ => g "beq" (pc2 nat nat vs) fun _ => g "decLt" (pc2 nat nat vs) fun _ => g
    "blt" (pc2 nat nat vs) fun _ => g "decLe" (pc2 nat nat vs) fun _ => g "ble" (pc2 nat nat vs) fun
    _ => g "shiftRight" (pc2 nat nat vs) fun _ => g "shiftLeft" (pc2 nat nat vs) fun _ => g "land"
    (pc2 nat nat vs) fun _ => g "lor" (pc2 nat nat vs) fun _ => g "xor" (pc2 nat nat vs) fun _ => g
    "pow" (pc2 nat nat vs) fun _ => g "gcd" (pc2 nat nat vs) fun _ => by kill_m primNatP
    primNatP.match_1
private theorem primCharP_boxPVal {w : String → String} {op : String} {vs : List PVal} {r : PVal} (h
    : primCharP op vs = some r) : primCharP op (boxPValList w vs) = some (boxPVal w r) := by
  revert h; change PBox w (primCharP op) vs r; let g := eqBox w vs r primCharP op
  exact g "ofNat" (by intro h; p_c nat n vs r1 h (p_end r1 h (fin_box h))) fun _ =>
    g "ofNatAux" (by intro h; p_c nat n vs r1 h (p_any r1 u r2 h (p_end r2 h (fin_box h)))) fun _ =>
    g "utf8Size" (by intro h; p_bits primCharP primCharP.match_1 32 vs r1 h
      (p_end r1 h (fin_box h))) fun _ => by kill_m primCharP primCharP.match_1
private theorem primIntP_boxPVal {w : String → String} {op : String} {vs : List PVal} {r : PVal} (h
    : primIntP op vs = some r) : primIntP op (boxPValList w vs) = some (boxPVal w r) := by
  revert h; change PBox w (primIntP op) vs r; let g := eqBox w vs r primIntP op
  exact g "ofNat" (pc1 nat vs) fun _ => g "negSucc" (pc1 nat vs) fun _ =>
    g "neg" (pc1 int vs) fun _ => g "natAbs" (pc1 int vs) fun _ =>
    g "decNonneg" (pc1 int vs) fun _ =>
    g "divExact" (by intro h; p_c int a vs r1 h (p_c int b r1 r2 h
      (p_any r2 u r3 h (p_end r3 h (fin_box h))))) fun _ =>
    g "add" (pc2 int int vs) fun _ => g "sub" (pc2 int int vs) fun _ =>
    g "mul" (pc2 int int vs) fun _ => g "ediv" (pc2 int int vs) fun _ =>
    g "emod" (pc2 int int vs) fun _ => g "tdiv" (pc2 int int vs) fun _ =>
    g "tmod" (pc2 int int vs) fun _ => g "decEq" (pc2 int int vs) fun _ =>
    g "decLt" (pc2 int int vs) fun _ => g "decLe" (pc2 int int vs) fun _ =>
      by kill_m primIntP primIntP.match_1
private theorem primInt64P_boxPVal {w : String → String} {op : String} {vs : List PVal} {r : PVal}
    (h : primInt64P op vs = some r) : primInt64P op (boxPValList w vs) = some (boxPVal w r) := by
  revert h; change PBox w (primInt64P op) vs r; let g := eqBox w vs r primInt64P op
  have hu {s : String} (hs : primInt64P s = primUintP 64 s := by rfl) :
      PBox w (primInt64P s) vs r := fun h => by rw [hs] at h ⊢; exact primUintP_boxPVal h
  exact g "add" hu fun _ => g "sub" hu fun _ => g "mul" hu fun _ => g "land" hu fun _ =>
    g "lor" hu fun _ => g "xor" hu fun _ => g "neg" hu fun _ => g "complement" hu fun _ =>
    g "ofNat" (pc1 nat vs) fun _ => g "toInt" (pb1 primInt64P primInt64P.match_1 64 vs) fun _ =>
    g "decEq" (pb2 primInt64P primInt64P.match_1 64 vs) fun _ =>
    g "decLt" (pb2 primInt64P primInt64P.match_1 64 vs) fun _ =>
    g "decLe" (pb2 primInt64P primInt64P.match_1 64 vs) fun _ =>
      by kill_m primInt64P primInt64P.match_1
private theorem dite_hd1 {α : Type} {f : List String → α} {x y : String} {tl : List String}
    {b : ¬ (x = y) → α} (hb : ∀ h', b h' = f (x :: tl)) :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (y :: tl)) h else b h) =
      f (x :: tl) :=
  if h : x = y then by subst h; exact dite_eq_left rfl else (dite_eq_right h).trans (hb h)
private theorem dite_f2_1 {α : Type} {f : String → String → α} {x y s : String}
    {b : ¬ (x = y) → α} (hb : ∀ h', b h' = f x s) :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f y s) h else b h) = f x s :=
  if h : x = y then by subst h; exact dite_eq_left rfl else (dite_eq_right h).trans (hb h)
local macro "kill_pm5 " sp:term:max h:ident : tactic => `(tactic| (
  have h0 {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12} :
      primP.match_5 (fun _ => α) $sp f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 = f12 $sp := by
    unfold primP.match_5; dsimp only [PVal.beqList._sparseCasesOn_1, PVal.beqList._sparseCasesOn_2]
    repeat (first | refine dite_step_eq ‹_› fun _ => ?_ | refine dite_hd1 fun _ => ?_)
    rfl
  rw [h0] at $h:ident; cases $h:term))
/-- Every pure primitive in `primP` commutes with `boxPVal w` (`<= std3`). -/
theorem primP_boxPVal_some {w : String → String} {f : String} {vs : List PVal} {r : PVal} (h : primP
    f vs = some r) : primP f (boxPValList w vs) = some (boxPVal w r) := by
  unfold primP at h ⊢; generalize splitDot f = sp at h ⊢
  rcases sp with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, ps⟩⟩⟩⟩; · cases h
  · by_cases h0 : p0 = "String"; · subst h0; exact primStringP_boxPVal h
    by_cases h1 : p0 = "getObjTagNat"
    · subst h1; have htag (u : PVal) (hu : (u.tag?.map .nat) = some r) :
          ((boxPVal w u).tag?.map .nat) = some (boxPVal w r) := by
        rw [boxPVal_tag?]; cases ht : u.tag? <;> simp [ht] at hu ⊢; subst hu; rfl
      rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try (cases h; done)
      · exact htag x h
      · exact htag y h
    · kill_pm5 [p0] h
  · by_cases h0 : p0 = "Nat"; · subst h0; exact primNatP_boxPVal h
    by_cases h1 : p0 = "Array"; · subst h1; exact primArrayP_boxPVal h
    by_cases h2 : p0 = "String"; · subst h2; exact primStringP_boxPVal h
    by_cases h3 : p0 = "ByteArray"; · subst h3; exact primByteArrayP_boxPVal h
    by_cases h4 : p0 = "Float"; · subst h4; exact primFloatP_boxPVal h
    by_cases h5 : p0 = "Char"; · subst h5; exact primCharP_boxPVal h
    by_cases h6 : p0 = "Int"; · subst h6; exact primIntP_boxPVal h
    by_cases h7 : p0 = "Int64"; · subst h7; exact primInt64P_boxPVal h
    have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12} :
        primP.match_5 (fun _ => α) [p0, p1] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 = f11 p0 p1 := by
      unfold primP.match_5
      dsimp only [PVal.beqList._sparseCasesOn_1, PVal.beqList._sparseCasesOn_2]
      by_cases hs : p0 = "System"
      · subst hs; simp only [String.reduceEq, dite_false, dite_true]
        by_cases hp : p1 = "Platform"; · subst hp; rw [dite_eq_left rfl]
        exact dite_eq_right hp
      · repeat (first | refine dite_step_eq ‹_› fun _ => ?_ | refine dite_f2_1 fun _ => ?_)
        rfl
    rw [hm] at h ⊢; cases hw : uintWidth? p0 <;> simp [hw] at h ⊢; exact primUintP_boxPVal h
  · by_cases h0 : p0 = "String"; · subst h0; exact primStringP_boxPVal h
    by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
    · rcases hsys with ⟨rfl, rfl, rfl⟩; injection h with hr; subst hr; rfl
    · by_cases hs1 : p0 = "System"
      · subst hs1; simp only [true_and] at hsys; unfold primP.match_5 at h
        dsimp only [PVal.beqList._sparseCasesOn_1, PVal.beqList._sparseCasesOn_2] at h
        simp only [String.reduceEq, dite_false, dite_true] at h; by_cases hs2 : p1 = "Platform"
        · subst hs2; simp only [true_and] at hsys
          rw [dite_eq_left rfl] at h; dsimp only at h; rw [dite_eq_right hsys] at h; cases h
        · rw [dite_eq_right hs2] at h; cases h
      · kill_pm5 [p0, p1, p2] h
  · by_cases h0 : p0 = "String"; · subst h0; exact primStringP_boxPVal h
    by_cases hs1 : p0 = "System"
    · subst hs1; unfold primP.match_5 at h
      dsimp only [PVal.beqList._sparseCasesOn_1, PVal.beqList._sparseCasesOn_2] at h
      simp only [String.reduceEq, dite_false, dite_true] at h; by_cases hs2 : p1 = "Platform"
      · subst hs2; rw [dite_eq_left rfl] at h; dsimp only at h
        by_cases hs3 : p2 = "getNumBits"; · subst hs3; rw [dite_eq_left rfl] at h; cases h
        rw [dite_eq_right hs3] at h; cases h
      · rw [dite_eq_right hs2] at h; cases h
    · kill_pm5 (p0 :: p1 :: p2 :: p3 :: ps) h
/-! ## 7. Arity, Environment Lookup, & `PApply` Simulation Lemmas -/
private theorem find_none_of_forall_false {α : Type} {p : α → Bool} : ∀ (xs : List α), (∀ x ∈ xs, p
    x = false) → xs.find? p = none
  | [], _ => rfl
  | x :: xs, h => by
    dsimp only [List.find?]; rw [h x (List.mem_cons_self ..)]
    exact find_none_of_forall_false xs (fun y hy => h y (List.mem_cons_of_mem x hy))
theorem find_boxDecl_map (m : LcMonoModule) (g : String) : ((m.decls.map (boxDecl m)).find? (·.name
    == g)).map (·.params.length) = (m.decls.find? (·.name == g)).map (·.params.length) := by
  induction m.decls with
  | nil => rfl
  | cons d _ ih =>
    dsimp only [List.map, List.find?]; rw [show (boxDecl m d).name = d.name from rfl]
    cases d.name == g; exact ih; rfl
theorem mem_synthBoxedWrappers_exists {m : LcMonoModule} {d : LcMonoDecl} (hd : d ∈
    synthBoxedWrappers m) : ∃ f ∈ collectPapTargets m, ∃ pts rty, m.sigOf f = some (pts, rty) ∧ d =
    mkBoxedWrapper f pts rty := by
  rcases List.mem_filterMap.mp hd with ⟨f, hf, hmap⟩; cases hsig : m.sigOf f <;> simp [hsig] at hmap
  rename_i p; exact ⟨f, hf, p.1, p.2, hsig, hmap.symm⟩
theorem sigOf_mem_boxModuleNames {m : LcMonoModule} {f : String} {pts : List LcTy} {rty : LcTy}
    (hsig : m.sigOf f = some (pts, rty)) : f ∈ boxModuleNames m := by
  unfold LcMonoModule.sigOf at hsig; cases hd : m.decls.find? (·.name == f) with
  | some d =>
    have hn : d.name = f :=
      beq_iff_eq.mp (find_eq_some_pred (p := fun (x : LcMonoDecl) => x.name == f) hd)
    exact hn ▸ List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem (find_eq_some_mem hd)))
  | none =>
    rw [hd] at hsig; cases he : m.externs.find? (·.name == f) <;> simp [he] at hsig; rename_i e
    have hn : e.name = f :=
      beq_iff_eq.mp (find_eq_some_pred (p := fun (x : LcExtern) => x.name == f) he)
    exact hn ▸ List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (find_eq_some_mem he)))
theorem boxedNamesFresh_parts {m : LcMonoModule} (h : m.boxedNamesFresh = true) : (∀ f ∈
    collectPapTargets m, mkBoxedSym f ∉ boxModuleNames m) ∧ (∀ d ∈ m.decls, m.sigOf d.name = some
    (d.params.map (·.ty), d.retTy)) := by
  unfold LcMonoModule.boxedNamesFresh at h
  have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h; refine ⟨fun f hf hmem => ?_, fun d hd => ?_⟩
  · have hnot := List.all_eq_true.mp h1 f hf
    rw [List.contains_iff_mem.mpr hmem] at hnot; cases hnot
  · have hc := List.all_eq_true.mp h2 d hd; unfold LcMonoModule.sigOf
    cases hf : m.decls.find? (·.name == d.name) with
    | none => simp [hf] at hc
    | some _ =>
      simp only [hf] at hc ⊢; have ⟨hp, hr⟩ := Bool.and_eq_true .. |>.mp hc
      rw [lcTyList_eq_of_beq hp, lcTy_eq_of_beq hr]
theorem explicitBoxing_arityOf_orig (m : LcMonoModule) (hfresh : m.boxedNamesFresh = true) {g :
    String} (hg : g ∈ boxModuleNames m) : (explicitBoxing m).arityOf g = m.arityOf g := by
  dsimp only [explicitBoxing, LcMonoModule.arityOf]; have ⟨hdisj, _⟩ := boxedNamesFresh_parts hfresh
  have hnoneW : (synthBoxedWrappers m).find? (·.name == g) = none :=
    find_none_of_forall_false _ fun d hd => beq_eq_false_iff_ne.mpr fun heq => by
      rcases mem_synthBoxedWrappers_exists hd with ⟨f, hf, _, _, _, rfl⟩
      exact hdisj f hf (by rw [← heq] at hg; exact hg)
  rw [List.find?_append]; have hmap := find_boxDecl_map m g
  cases hf1 : (m.decls.map (boxDecl m)).find? (·.name == g) <;>
    cases hf2 : m.decls.find? (·.name == g) <;> simp [hf1, hf2, hnoneW] at hmap ⊢
  exact hmap
theorem find_synthBoxedWrappers (m : LcMonoModule) {f : String} {pts : List LcTy} {rty : LcTy} (hf :
    f ∈ collectPapTargets m) (hsig : m.sigOf f = some (pts, rty)) : (synthBoxedWrappers m).find?
    (·.name == mkBoxedSym f) = some (mkBoxedWrapper f pts rty) := by
  suffices ∀ (xs : List String), f ∈ xs → (xs.filterMap fun g => (m.sigOf g).map fun (ps, rt) =>
    mkBoxedWrapper g ps rt).find? (·.name == mkBoxedSym f) = some (mkBoxedWrapper f pts rty) from
    this (collectPapTargets m) hf
  intro xs hmem; induction xs with
  | nil => nomatch hmem
  | cons x xs ih =>
    dsimp only [List.filterMap]; rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [hsig, Option.map_some, List.find?, mkBoxedWrapper, beq_self_eq_true]
    · cases hxs : m.sigOf x with
      | none => exact ih hrest
      | some _ =>
        dsimp only [Option.map_some, List.find?, mkBoxedWrapper]; by_cases hxf : x = f
        · subst hxf; rw [hsig] at hxs; injection hxs with hp; subst hp; simp
        · rw [beq_eq_false_iff_ne.mpr (fun heq => hxf (mkBoxedSym_inj heq))]; exact ih hrest
theorem explicitBoxing_find_wrapper (m : LcMonoModule) (hfresh : m.boxedNamesFresh = true) {f :
    String} {pts : List LcTy} {rty : LcTy} (hf : f ∈ collectPapTargets m) (hsig : m.sigOf f = some
    (pts, rty)) : (explicitBoxing m).decls.find? (·.name == mkBoxedSym f) = some (mkBoxedWrapper f
    pts rty) := by
  dsimp only [explicitBoxing]; have ⟨hdisj, _⟩ := boxedNamesFresh_parts hfresh
  have hnoneD : (m.decls.map (boxDecl m)).find? (·.name == mkBoxedSym f) = none :=
    find_none_of_forall_false _ fun d hd => beq_eq_false_iff_ne.mpr fun heq => by
      rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩; have hn : d₀.name = mkBoxedSym f := heq
      exact hdisj f hf
        (hn ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hd₀)))
  rw [List.find?_append, hnoneD, Option.none_or, find_synthBoxedWrappers m hf hsig]
theorem explicitBoxing_arityOf_wrapper (m : LcMonoModule) (hfresh : m.boxedNamesFresh = true) {f :
    String} {pts : List LcTy} {rty : LcTy} (hf : f ∈ collectPapTargets m) (hsig : m.sigOf f = some
    (pts, rty)) : (explicitBoxing m).arityOf (mkBoxedSym f) = some pts.length := by
  dsimp only [LcMonoModule.arityOf]
  rw [explicitBoxing_find_wrapper m hfresh hf hsig]; simp [mkBoxedWrapper_params_length]
private theorem find_pap_none_of_orig (m : LcMonoModule) (hfresh : m.boxedNamesFresh = true) {g :
    String} (hg : g ∈ boxModuleNames m) : (collectPapTargets m).find? (fun f => mkBoxedSym f == g) =
    none :=
  find_none_of_forall_false _ fun f hf =>
    beq_eq_false_iff_ne.mpr fun heq => (boxedNamesFresh_parts hfresh).1 f hf (heq ▸ hg)
private theorem find_pap_some_of_mem (m : LcMonoModule) {f : String} (hf : f ∈ collectPapTargets m)
    : (collectPapTargets m).find? (fun g => mkBoxedSym g == mkBoxedSym f) = some f := by
  suffices ∀ (xs : List String), f ∈ xs →
      xs.find? (fun g => mkBoxedSym g == mkBoxedSym f) = some f from this (collectPapTargets m) hf
  intro xs hmem; induction xs with
  | nil => nomatch hmem
  | cons x xs ih =>
    dsimp only [List.find?]; rcases List.mem_cons.mp hmem with rfl | hrest; simp
    by_cases hxf : x = f; subst hxf; simp
    rw [beq_eq_false_iff_ne.mpr (fun heq => hxf (mkBoxedSym_inj heq))]; exact ih hrest
theorem boxEnv_orig (m : LcMonoModule) (Δ : PEnv) (hfresh : m.boxedNamesFresh = true) {g : String}
    (hg : g ∈ boxModuleNames m) : boxEnv m Δ g = boxSpec (wrapOf m) (Δ g) := by
  dsimp only [boxEnv]; rw [find_pap_none_of_orig m hfresh hg]
theorem boxEnv_wrapper (m : LcMonoModule) (Δ : PEnv) {f : String} (hf : f ∈ collectPapTargets m) :
    boxEnv m Δ (mkBoxedSym f) = boxSpec (wrapOf m) (Δ f) := by
  dsimp only [boxEnv]; rw [find_pap_some_of_mem m hf]
private theorem boxSpec_le {w : String → String} {S₁ S₂ : PSpec} (h : PSpec.le S₁ S₂) : PSpec.le
    (boxSpec w S₁) (boxSpec w S₂) := by
  rintro as' Q' X' ⟨as, Q, rfl, hS, hQ⟩; exact ⟨as, Q, rfl, h as Q X' hS, hQ⟩
theorem boxEnv_le {m : LcMonoModule} {Δ₁ Δ₂ : PEnv} (h : PEnv.le Δ₁ Δ₂) : PEnv.le (boxEnv m Δ₁)
    (boxEnv m Δ₂) := fun g => by
  unfold boxEnv; cases (collectPapTargets m).find? (mkBoxedSym · == g) <;> exact boxSpec_le (h _)
private theorem boxEnv_bot_le (m : LcMonoModule) (Δ' : PEnv) : PEnv.le (boxEnv m PEnv.bot) Δ' := by
  intro g as' Q' X' h; dsimp only [boxEnv] at h
  cases hf : (collectPapTargets m).find? (mkBoxedSym · == g) <;> simp [hf, boxSpec, PEnv.bot] at h
private theorem boxEnv_wrapOf (m : LcMonoModule) {Δ : PEnv} (hΔfresh : BoxFreshEnv m Δ) (f : String)
    (as : List PVal) (Q : PPost) (X : PXPost) (h : Δ f as Q X) : boxEnv m Δ (wrapOf m f)
    (boxPValList (wrapOf m) as) (fun r' => ∃ r, r' = boxPVal (wrapOf m) r ∧ Q r) X := by
  unfold wrapOf; cases hc : (collectPapTargets m).contains f with
  | true =>
    simp only [↓reduceIte]; rw [boxEnv_wrapper m Δ (List.contains_iff_mem.mp hc)]
    exact ⟨as, Q, rfl, h, fun r hr => ⟨r, rfl, hr⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [boxEnv]
    cases hfind : (collectPapTargets m).find? (fun g => mkBoxedSym g == f) with
    | none => exact ⟨as, Q, rfl, h, fun r hr => ⟨r, rfl, hr⟩⟩
    | some g =>
      have hgEq := beq_iff_eq.mp (find_eq_some_pred (p := fun g => mkBoxedSym g == f) hfind)
      exact False.elim (hΔfresh g (find_eq_some_mem hfind) as Q X (hgEq ▸ h))
theorem PApply_box_sim (m : LcMonoModule) {Δ : PEnv} (hΔfresh : BoxFreshEnv m Δ) {Δ' : PEnv} (hΔ' :
    PEnv.le (boxEnv m Δ) Δ') {K K' : PPost} {X : PXPost} (hK : ∀ r, K r → K' (boxPVal (wrapOf m) r))
    (fn : PVal) (args : List PVal) (h : PApply Δ fn args K X) : PApply Δ' (boxPVal (wrapOf m) fn)
    (boxPValList (wrapOf m) args) K' X := by
  let w := wrapOf m; cases fn with
  | clo f arity fixed =>
    dsimp only [boxPVal]; unfold PApply at h ⊢; dsimp only at h ⊢
    rw [boxPValList_length, boxPValList_length,
      show (boxPValList w args).isEmpty = args.isEmpty by cases args <;> rfl]
    by_cases hemp : args.isEmpty = true; · rw [ite_eq_left hemp] at h ⊢; exact hK _ h
    rw [ite_eq_right hemp] at h ⊢
    by_cases hrem : arity - fixed.length = 0; · rw [dite_eq_left hrem] at h ⊢; exact h
    rw [dite_eq_right hrem] at h ⊢; by_cases hlt : args.length < arity - fixed.length
    · rw [dite_eq_left hlt] at h ⊢; rw [← boxPValList_append]; exact hK _ h
    · rw [dite_eq_right hlt] at h ⊢; by_cases heq : args.length = arity - fixed.length
      · rw [dite_eq_left heq] at h ⊢; rcases h with ⟨P, E, hcall, hP, hE⟩
        refine ⟨fun r' => ∃ r, r' = boxPVal w r ∧ P r, E, ?_,
          fun _ ⟨r, hr, hpr⟩ => hr ▸ hK r (hP r hpr), hE⟩
        rw [← boxPValList_append]
        exact hΔ' _ _ _ _ (boxEnv_wrapOf m hΔfresh f (fixed ++ args) P E hcall)
      · rw [dite_eq_right heq] at h ⊢; rcases h with ⟨P, E, hcall, hP, hE⟩
        refine ⟨fun r' => ∃ r, r' = boxPVal w r ∧ P r, E, ?_, ?_, hE⟩
        · rw [← boxPValList_take, ← boxPValList_append]; exact hΔ' _ _ _ _
            (boxEnv_wrapOf m hΔfresh f (fixed ++ args.take (arity - fixed.length)) P E hcall)
        · rintro _ ⟨r, rfl, hr⟩; rw [← boxPValList_drop]
          exact PApply_box_sim m hΔfresh hΔ' hK r (args.drop (arity - fixed.length)) (hP r hr)
  | erased | bits _ _ | nat _ | int _ | ctor _ _ _ | str _ | arr _ | barr _ =>
    unfold PApply at h ⊢; exact h
termination_by args.length
decreasing_by simp only [List.length_drop]; omega
/-! ## 8. Core Direct-`MWp` Simulation Proofs (`boxCode_sim` & `mkBoxedWrapper_ok`) -/
theorem mem_dedupStr_iff {x : String} {xs : List String} : x ∈ dedupStr xs ↔ x ∈ xs := by
  dsimp only [dedupStr]; suffices ∀ acc,
      x ∈ xs.foldl (fun a y => if a.contains y then a else a ++ [y]) acc ↔ x ∈ acc ∨ x ∈ xs by
    simpa using this []
  induction xs with
  | nil => intro _; simp
  | cons y _ ih =>
    intro acc; dsimp only [List.foldl]; rw [ih]; split
    · rename_i hc; have hy := List.contains_iff_mem.mp hc
      exact ⟨fun h => h.elim .inl (fun h => .inr (List.mem_cons_of_mem y h)), fun h =>
        h.elim .inl fun h => (List.mem_cons.mp h).elim (fun e => e ▸ .inl hy) .inr⟩
    · exact ⟨fun h => h.elim (fun h => (List.mem_append.mp h).elim .inl fun h =>
          (List.mem_singleton.mp h) ▸ .inr (List.mem_cons_self ..))
          (fun h => .inr (List.mem_cons_of_mem y h)),
        fun h => h.elim (fun h => .inl (List.mem_append_left _ h)) fun h =>
          (List.mem_cons.mp h).elim
            (fun e => e ▸ .inl (List.mem_append_right _ (List.mem_singleton.mpr rfl))) .inr⟩
private theorem evalArgs_length : ∀ {ρ : PValEnv} {as : List LcArg} {vs : List PVal}, ρ.evalArgs as
    = some vs → vs.length = as.length
  | _, [], _, h => by cases h; rfl
  | ρ, a :: as, _, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; simp [evalArgs_length has]
private theorem evalArgs_take (ρ : PValEnv) : ∀ (as : List LcArg) (vs : List PVal) (n : Nat),
    ρ.evalArgs as = some vs → ρ.evalArgs (as.take n) = some (vs.take n)
  | _, _, 0, _ => rfl | [], _, _ + 1, h => by cases h; rfl
  | a :: as, _, n + 1, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; dsimp only [List.take_succ_cons, PValEnv.evalArgs]; rw [ha, evalArgs_take ρ as _ n has]
private theorem evalArgs_drop (ρ : PValEnv) : ∀ (as : List LcArg) (vs : List PVal) (n : Nat),
    ρ.evalArgs as = some vs → ρ.evalArgs (as.drop n) = some (vs.drop n)
  | _, _, 0, h => h | [], _, _ + 1, h => by cases h; rfl
  | a :: as, _, n + 1, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; exact evalArgs_drop ρ as _ n has
private theorem evalArgs_append (ρ : PValEnv) : ∀ (as₁ as₂ : List LcArg) (vs₁ vs₂ : List PVal),
    ρ.evalArgs as₁ = some vs₁ → ρ.evalArgs as₂ = some vs₂ → ρ.evalArgs (as₁ ++ as₂) = some (vs₁ ++
    vs₂)
  | [], _, _, _, h1, h2 => by cases h1; exact h2
  | a :: as₁, as₂, _, vs₂, h1, h2 => by
    dsimp only [PValEnv.evalArgs] at h1
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as₁ <;> simp [ha, has] at h1
    subst h1; dsimp only [List.cons_append, PValEnv.evalArgs]
    rw [ha, evalArgs_append ρ as₁ as₂ _ vs₂ has h2]
private theorem evalArgs_agree_lt {ρ₁ ρ₂ : PValEnv} {bound : Nat} (hag : ∀ u < bound, ρ₁ u = ρ₂ u) :
    ∀ {as : List LcArg}, argsMaxId as < bound → ρ₁.evalArgs as = ρ₂.evalArgs as
  | [], _ => rfl
  | a :: as, hm => by
    dsimp only [argsMaxId] at hm; dsimp only [PValEnv.evalArgs]
    have h1 : ρ₁.evalArg a = ρ₂.evalArg a := by
      cases a with
      | erased => rfl | var x => exact hag x (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hm)
    rw [h1, evalArgs_agree_lt hag (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hm)]
private theorem argsMaxId_take_le : ∀ as n, argsMaxId (as.take n) ≤ argsMaxId as
  | _, 0 | [], _ + 1 => Nat.zero_le _
  | _ :: as, n + 1 =>
    Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans (argsMaxId_take_le as n) (Nat.le_max_right ..)⟩
private theorem argsMaxId_drop_le : ∀ as n, argsMaxId (as.drop n) ≤ argsMaxId as
  | _, 0 => Nat.le_refl _ | [], _ + 1 => Nat.zero_le _
  | _ :: as, n + 1 => Nat.le_trans (argsMaxId_drop_le as n) (Nat.le_max_right ..)
private theorem MFEnv.erase_empty (x : Nat) : MFEnv.empty.erase x = MFEnv.empty := by
  funext i; dsimp only [MFEnv.erase, MFEnv.empty]; split <;> rfl
private theorem MFEnv.eraseList_empty : ∀ xs, MFEnv.empty.eraseList xs = MFEnv.empty
  | [] => rfl | _ :: xs => by
    dsimp only [MFEnv.eraseList]; rw [MFEnv.erase_empty, MFEnv.eraseList_empty xs]
private theorem set_agree_lt {ρ₁ ρ₂ : PValEnv} {bound x : Nat} {v : PVal} (hag : ∀ u < bound, ρ₁ u =
    ρ₂ u) (u : Nat) (hu : u < bound) : (ρ₁.set x v) u = (ρ₂.set x v) u := by
  by_cases hux : u = x; subst hux; simp [PValEnv.set]; simp [PValEnv.set, hux, hag u hu]
private theorem sigOf_of_arityOf {m : LcMonoModule} {f : String} {a : Nat} (har : m.arityOf f = some
    a) : ∃ pts rty, m.sigOf f = some (pts, rty) ∧ pts.length = a := by
  have hsm := sigOf_arityOf m f; rw [har] at hsm; cases hsf : m.sigOf f <;> simp [hsf] at hsm
  rename_i p; exact ⟨p.1, p.2, rfl, hsm⟩
private def BoxEnvRel (w : String → String) (vTys : List (Nat × LcTy)) (bound : Nat)
    (ρ ρ' : PValEnv) : Prop :=
  ∀ u < bound, (∀ v, ρ u = some v → BoxTyped (lookupTy vTys u) v) ∧ ρ' u = (ρ u).map (boxPVal w)
private def BoxJpRel (w : String → String) (jpTys : List (Nat × List LcTy)) (J J' : PJEnv) : Prop :=
  ∀ j vs, J j vs →
    (∀ pts, jpTys.lookup j = some pts → ParamsBoxTyped (pts.take vs.length) (vs.take pts.length)) →
    J' j (boxPValList w vs)
private theorem boxEnvRel_evalArgs {w : String → String} {vTys : List (Nat × LcTy)} {bound : Nat} {ρ
    ρ' : PValEnv} (hrel : BoxEnvRel w vTys bound ρ ρ') : ∀ {as : List LcArg}, argsMaxId as < bound →
    ρ'.evalArgs as = (ρ.evalArgs as).map (boxPValList w)
  | [], _ => rfl
  | a :: as, hmax => by
    dsimp only [argsMaxId] at hmax; dsimp only [PValEnv.evalArgs]
    have h1 : ρ'.evalArg a = (ρ.evalArg a).map (boxPVal w) := by
      cases a with
      | erased => rfl | var x => exact (hrel x (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hmax)).2
    rw [h1, boxEnvRel_evalArgs hrel (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax)]
    cases ρ.evalArg a <;> cases ρ.evalArgs as <;> rfl
private theorem boxEnvRel_agree {w : String → String} {vTys : List (Nat × LcTy)} {bound : Nat} {ρ ρ₁
    ρ₂ : PValEnv} (hrel : BoxEnvRel w vTys bound ρ ρ₁) (hag : ∀ u < bound, ρ₂ u = ρ₁ u) : BoxEnvRel
    w vTys bound ρ ρ₂ := fun u hu => by rw [hag u hu]; exact hrel u hu
private theorem lookup_cons_ne {α : Type} {x u : Nat} {a : α} {xs : List (Nat × α)} (hne : u ≠ x) :
    ((x, a) :: xs).lookup u = xs.lookup u := by simp [List.lookup, beq_eq_false_iff_ne.mpr hne]
private theorem boxEnvRel_set_var {w : String → String} {vTys : List (Nat × LcTy)} {bound : Nat} {ρ
    ρ' : PValEnv} (hrel : BoxEnvRel w vTys bound ρ ρ') {x : Nat} {ty : LcTy} {r : PVal} (hr :
    BoxTyped ty r) : BoxEnvRel w ((x, ty) :: vTys) bound (ρ.set x r) (ρ'.set x (boxPVal w r)) := by
  intro u hu; by_cases hux : u = x
  · subst hux; refine ⟨fun v hv => ?_, by simp [PValEnv.set]⟩
    have := Option.some.inj (by simpa [PValEnv.set] using hv); subst this; simpa [lookupTy] using hr
  · rw [show lookupTy ((x, ty) :: vTys) u = lookupTy vTys u by
      dsimp only [lookupTy]; rw [lookup_cons_ne hux]]
    simpa [PValEnv.set, hux] using hrel u hu
private theorem boxEnvRel_bindAll {w : String → String} {bound : Nat} : ∀ {ps : List LcParam} {vs :
    List PVal} {vTys : List (Nat × LcTy)} {ρ ρ' : PValEnv}, ParamsBoxTyped (ps.map (·.ty)) vs →
    BoxEnvRel w vTys bound ρ ρ' → BoxEnvRel w (bindTys vTys ps) bound (ρ.bindAll ps vs) (ρ'.bindAll
    ps (boxPValList w vs))
  | [], [], _, _, _, _, hrel => hrel
  | _ :: _, _ :: _, _, _, _, ⟨ht, hrest⟩, hrel => by
    dsimp only [bindTys, PValEnv.bindAll]; exact boxEnvRel_bindAll hrest (boxEnvRel_set_var hrel ht)
private theorem boxEnvRel_init {w : String → String} {ps : List LcParam} {vs : List PVal} {bound :
    Nat} (ht : ParamsBoxTyped (ps.map (·.ty)) vs) : BoxEnvRel w (bindTys [] ps) bound
    (PValEnv.empty.bindAll ps vs) (PValEnv.empty.bindAll ps (boxPValList w vs)) :=
  boxEnvRel_bindAll ht (fun _ _ => ⟨(fun _ h => nomatch h), rfl⟩)
private theorem paramsBoxTyped_replicate_tobject : ∀ vs, ParamsBoxTyped (List.replicate vs.length
    .tobject) vs
  | [] => trivial | _ :: vs => ⟨boxTyped_nonScalar rfl _, paramsBoxTyped_replicate_tobject vs⟩
private theorem argsBoxWf_sound {w : String → String} {vTys : List (Nat × LcTy)} {bound : Nat} {ρ ρ'
    : PValEnv} (hrel : BoxEnvRel w vTys bound ρ ρ') : ∀ {as : List LcArg} {pts : List LcTy} {vs :
    List PVal}, argsMaxId as < bound → ρ.evalArgs as = some vs → argsBoxWf vTys as pts = true →
    ParamsBoxTyped (pts.take vs.length) (vs.take pts.length)
  | [], _, _, _, hev, _ => by cases hev; simp [ParamsBoxTyped]
  | _ :: _, [], _, _, _, _ => by simp [ParamsBoxTyped]
  | a :: as, pt :: pts, _, hmax, hev, hwf => by
    dsimp only [PValEnv.evalArgs] at hev
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at hev; subst hev
    dsimp only [argsMaxId] at hmax; dsimp only [argsBoxWf] at hwf
    have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hwf
    refine ⟨?_, argsBoxWf_sound hrel (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax) has h2⟩
    cases hsc : pt.isScalar with
    | false => exact boxTyped_nonScalar hsc _
    | true =>
      simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1; cases a with
      | erased => cases h1
      | var y =>
        have ⟨ha1, ha2⟩ := Bool.and_eq_true .. |>.mp h1; intro _
        rcases (hrel y (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hmax)).1 _ ha ha1 with ⟨bv, rfl⟩
        rw [← LawfulBEq.eq_of_beq ha2]; exact ⟨bv, rfl⟩
private theorem altParamsBoxWf_sound {ci : LcCtor} {xv : PVal} : ∀ {fs : List LcFieldInfo} {ps :
    List LcParam} {fvs : List PVal}, evalAltFields ci xv fs = some fvs → fvs.length = ps.length →
    altParamsBoxWf fs ps = true → ParamsBoxTyped (ps.map (·.ty)) fvs
  | [], [], [], _, _, _ => trivial | [], _ :: _, [], _, hlen, _ => nomatch hlen
  | _ :: _, [], fvs, hev, hlen, _ => by
    have h1 := evalAltFields_length ci xv _ fvs hev
    simp only [List.length_cons, List.length_nil] at h1 hlen; omega
  | fi :: fs, p :: ps, _ :: _, hev, hlen, hwf => by
    dsimp only [evalAltFields] at hev
    cases hpr : evalMonoProj ci fi xv <;> cases hrest : evalAltFields ci xv fs <;>
      simp [hpr, hrest] at hev; rcases hev with ⟨rfl, rfl⟩
    have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hwf
    refine ⟨?_, altParamsBoxWf_sound hrest (Nat.succ.inj hlen) h2⟩
    cases hsc : p.ty.isScalar with
    | false => exact boxTyped_nonScalar hsc _
    | true =>
      simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1; cases fi with
      | erased | void | object _ _ => cases h1
      | usize _ =>
        intro _; rcases evalMonoProj_boxTyped hpr rfl rfl with ⟨bv, rfl⟩
        rw [LawfulBEq.eq_of_beq h1]; exact ⟨bv, rfl⟩
      | scalar _ _ _ =>
        have ⟨hf1, hf2⟩ := Bool.and_eq_true .. |>.mp h1
        intro _; rcases evalMonoProj_boxTyped hpr hf1 hf1 with ⟨bv, rfl⟩
        rw [← LawfulBEq.eq_of_beq hf2]; exact ⟨bv, rfl⟩
private theorem paramsBoxTyped_var_lookup {x : Nat} {ty : LcTy} {ρ : PValEnv} {r : PVal} (hx : ρ x =
    some r) : ∀ {as : List LcArg} {pts : List LcTy} {vs : List PVal}, ρ.evalArgs as = some vs →
    ParamsBoxTyped pts vs → ((as.zip pts).any fun (a, pt) => a == .var x && pt.isScalar && pt.width
    == ty.width) = true → BoxTyped ty r
  | [], _, _, _, _, hany | _, [], _, _, _, hany => by simp at hany
  | _ :: _, _ :: _, [], _, hpt, _ => False.elim hpt
  | a :: as, _ :: _, _ :: _, hev, ⟨h1, h2⟩, hany => by
    dsimp only [PValEnv.evalArgs] at hev
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at hev
    rcases hev with ⟨rfl, rfl⟩; dsimp only [List.zip, List.zipWith, List.any] at hany
    rcases Bool.or_eq_true .. |>.mp hany with hhead | htail
    · have ⟨h12, hw⟩ := Bool.and_eq_true .. |>.mp hhead
      have ⟨haEq, hsc⟩ := Bool.and_eq_true .. |>.mp h12
      have haVar : a = .var x := lcArg_eq_of_beq haEq; subst haVar
      dsimp only [PValEnv.evalArg] at ha; rw [hx] at ha; injection ha with hv; subst hv
      intro _; rcases h1 hsc with ⟨bv, rfl⟩; rw [← LawfulBEq.eq_of_beq hw]; exact ⟨bv, rfl⟩
    · exact paramsBoxTyped_var_lookup hx has h2 htail
private theorem varDemandedScalar_sound (m : LcMonoModule) {Δ : PEnv} (hprimSig : PrimSigOk m) (hΔty
    : EnvBoxTyped m Δ) {x : Nat} {ty retTy : LcTy} {k : LcMonoCode} {J : PJEnv} {ρ : PValEnv} {r :
    PVal} {Q : PPost} {X : PXPost} (hQ : ∀ v, Q v → BoxTyped retTy v) (hdem : varDemandedScalar m x
    ty retTy k = true) (hk : MWp m.arityOf Δ MFEnv.empty J (ρ.set x r) Q X k) : BoxTyped ty r := by
  have hrx : (ρ.set x r) x = some r := by simp [PValEnv.set]
  cases k with
  | ret a =>
    cases a with
    | erased => cases hdem
    | var y =>
      dsimp only [varDemandedScalar] at hdem; have ⟨h12, hw⟩ := Bool.and_eq_true .. |>.mp hdem
      have ⟨hxy, hsc⟩ := Bool.and_eq_true .. |>.mp h12
      have hxyEq : x = y := LawfulBEq.eq_of_beq hxy; subst hxyEq
      dsimp only [MWp, PValEnv.evalArg] at hk; rw [hrx] at hk
      intro _; rcases hQ r hk hsc with ⟨bv, rfl⟩; rw [← LawfulBEq.eq_of_beq hw]; exact ⟨bv, rfl⟩
  | let_ _ _ v _ =>
    cases v with
    | const f as =>
      dsimp only [varDemandedScalar] at hdem; dsimp only [MWp, MVal.wp] at hk
      cases has : (ρ.set x r).evalArgs as <;> simp [has] at hk
      rename_i vs; have hvsLen := evalArgs_length has; by_cases hoob : f = "outOfBounds._redArg"
      · rw [ite_eq_left (beq_iff_eq.mpr hoob)] at hdem; cases hdem
      rw [ite_eq_right (by simp [beq_eq_false_iff_ne.mpr hoob])] at hdem
      rw [ite_eq_right hoob] at hk; cases hsf : m.sigOf f with
      | none => simp [hsf] at hdem
      | some sig =>
        rcases sig with ⟨pts, rty⟩; simp only [hsf] at hdem
        have ⟨hlenEq, hany⟩ := Bool.and_eq_true .. |>.mp hdem
        have heqA := LawfulBEq.eq_of_beq hlenEq
        have har : m.arityOf f = some pts.length := by rw [← sigOf_arityOf m f, hsf]; rfl
        by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp] at hk; cases hpr : primP f vs with
          | some res =>
            exact paramsBoxTyped_var_lookup hrx has
              (hprimSig f pts rty hp hsf vs res (by omega) hpr).1 hany
          | none => simp only [hpr, har] at hk; exact absurd hk.1 (by omega)
        · rw [ite_eq_right hp, har] at hk; dsimp only at hk
          rw [ite_eq_right (by omega : ¬ vs.length < pts.length),
              ite_eq_left (by omega : vs.length = pts.length)] at hk
          rcases hk with ⟨P, E, hcall, _, _⟩
          exact paramsBoxTyped_var_lookup hrx has (hΔty f pts rty hsf vs P E hcall).1 hany
    | _ => cases hdem
  | _ => cases hdem
private theorem mval_conseq {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy} {v : LcMonoVal} {K₁
    K₂ : PPost} {X : PXPost} (hK : ∀ r, K₁ r → K₂ r) (h : MVal.wp ar Δ MFEnv.empty ρ ty v K₁ X) :
    MVal.wp ar Δ MFEnv.empty ρ ty v K₂ X :=
  MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl _) (fun _ _ => MFOptLe.refl _)
    (fun _ _ => rfl) hK (fun _ hc => hc) h
private theorem valBoxWf_res_sound (m : LcMonoModule) {Δ : PEnv} (hprimSig : PrimSigOk m) (hΔty :
    EnvBoxTyped m Δ) {w : String → String} {vTys : List (Nat × LcTy)} {bound : Nat} {ρ ρ' : PValEnv}
    {ty : LcTy} {v : LcMonoVal} {K : PPost} {X : PXPost} (hrel : BoxEnvRel w vTys bound ρ ρ') (hvB :
    v.maxId < bound) (hwf : valBoxWf m vTys ty v = true) (h : MVal.wp m.arityOf Δ MFEnv.empty ρ ty v
    K X) : MVal.wp m.arityOf Δ MFEnv.empty ρ ty v (fun r => BoxTyped ty r ∧ K r) X := by
  have hres := (Bool.and_eq_true .. |>.mp hwf).2; cases hsc : ty.isScalar with
  | false => exact mval_conseq (fun r hr => ⟨boxTyped_nonScalar hsc r, hr⟩) h
  | true =>
    simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
    have hwidth : ∀ (t₁ : LcTy) (r : PVal),
        t₁.isScalar = true → t₁.width = ty.width → BoxTyped t₁ r → BoxTyped ty r :=
      fun t₁ r ht1 hw hbt _ => by rcases hbt ht1 with ⟨bv, rfl⟩; rw [← hw]; exact ⟨bv, rfl⟩
    cases v with
    | lit l =>
      cases l with
      | scalar _ => exact ⟨fun _ => ⟨BitVec.ofNat _ _, rfl⟩, h⟩ | _ => nomatch hres
    | erased | box _ _ => cases hres
    | unbox y =>
      dsimp only [MVal.wp] at h ⊢; cases hy : ρ y <;> simp [hy] at h ⊢; rename_i yv
      cases hu : PVal.unbox ty yv <;> simp [hu] at h ⊢; refine ⟨fun _ => ?_, h⟩
      unfold PVal.unbox at hu; cases yv with
      | ctor _ fs sc =>
          cases fs <;> cases sc <;>
          first | (cases hu; done) | (injection hu with h'; subst h'; exact ⟨_, rfl⟩)
      | _ => first | (cases hu; done) | (injection hu with h'; subst h'; exact ⟨_, rfl⟩)
    | copy y =>
      have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hres; dsimp only [MVal.wp] at h ⊢
      cases hy : ρ y <;> simp [hy] at h ⊢
      exact ⟨hwidth _ _ h1 (LawfulBEq.eq_of_beq h2) ((hrel y hvB).1 _ hy), h⟩
    | ctor layout as =>
      dsimp only [MVal.wp] at h ⊢; cases has : ρ.evalArgs as <;> simp [has] at h ⊢; rename_i vs
      cases hmk : mkMonoCtor ty layout vs <;> simp [hmk] at h ⊢; refine ⟨fun _ => ?_, h⟩
      unfold mkMonoCtor at hmk; split at hmk; cases hmk; dsimp only at hres
      simp only [hres, PVal.mkCtor, hsc, ↓reduceIte, Option.some.injEq] at hmk
      subst hmk; exact ⟨_, rfl⟩
    | proj ci fi y =>
      dsimp only [MVal.wp] at h ⊢; cases hy : ρ y <;> simp [hy] at h ⊢; rename_i xv
      cases hpr : evalMonoProj ci fi xv <;> simp [hpr] at h ⊢; cases fi with
      | erased | void | object _ _ => cases hres
      | usize _ =>
        exact ⟨hwidth .usize _ rfl (LawfulBEq.eq_of_beq hres).symm
          (evalMonoProj_boxTyped hpr rfl), h⟩
      | scalar _ _ fty =>
        have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hres
        exact ⟨hwidth fty _ h1 (LawfulBEq.eq_of_beq h2) (evalMonoProj_boxTyped hpr h1), h⟩
    | const f as =>
      dsimp only at hres; dsimp only [MVal.wp] at h ⊢
      cases has : ρ.evalArgs as <;> simp [has] at h ⊢; rename_i vs; have hvsL := evalArgs_length has
      by_cases hoob : f = "outOfBounds._redArg"
      · rw [ite_eq_left hoob] at h ⊢; rw [ite_eq_left (beq_iff_eq.mpr hoob)] at hres
        rcases as with _ | ⟨_ | y, _ | _⟩ <;> try cases hres
        have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hres
        dsimp only [PValEnv.evalArgs, PValEnv.evalArg] at has
        cases hy : ρ y <;> simp [hy] at has; subst has; have hyB := (Nat.max_lt.mp hvB).1
        exact ⟨hwidth _ _ h1 (LawfulBEq.eq_of_beq h2) ((hrel y hyB).1 _ hy), h⟩
      rw [ite_eq_right hoob] at h ⊢
      rw [ite_eq_right (by simp [beq_eq_false_iff_ne.mpr hoob])] at hres
      cases hsf : m.sigOf f <;> simp [hsf] at hres; rename_i sig; rcases sig with ⟨pts, rty⟩
      dsimp only at hres; have ⟨⟨heqA, h2⟩, h3⟩ := hres
      have har : m.arityOf f = some pts.length := by rw [← sigOf_arityOf m f, hsf]; rfl
      by_cases hp : pIsPrimName f = true
      · rw [ite_eq_left hp] at h ⊢; cases hpr : primP f vs with
        | some r =>
          simp only [hpr] at h ⊢
          exact ⟨hwidth rty r h2 h3 (hprimSig f pts rty hp hsf vs r (by omega) hpr).2, h⟩
        | none => simp only [hpr, har] at h; exact absurd h.1 (by omega)
      · rw [ite_eq_right hp, har] at h ⊢; dsimp only at h ⊢
        rw [ite_eq_right (by omega : ¬ vs.length < pts.length),
            ite_eq_left (by omega : vs.length = pts.length)] at h ⊢
        rcases h with ⟨P, E, hcall, hP, hE⟩; have ⟨_, hcallTy⟩ := hΔty f pts rty hsf vs P E hcall
        exact ⟨fun r => BoxTyped rty r ∧ P r, E, hcallTy,
          fun r ⟨hrt, hrp⟩ => ⟨hwidth rty r h2 h3 hrt, hP r hrp⟩, hE⟩
    | fvar f as =>
      dsimp only at hres; by_cases hemp : as.isEmpty = true
      · rw [ite_eq_left hemp] at hres; have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hres
        dsimp only [MVal.wp] at h ⊢; cases has : ρ.evalArgs as <;> simp [has] at h ⊢; rename_i vs
        have hvsNil : vs = [] := by cases as with | nil => cases has; rfl | cons _ _ => cases hemp
        simp only [MFEnv.empty, hvsNil, ↓reduceIte] at h ⊢; cases hf : ρ f <;> simp [hf] at h ⊢
        exact ⟨hwidth _ _ h1 (LawfulBEq.eq_of_beq h2)
          ((hrel f (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hvB)).1 _ hf), h⟩
      · rw [ite_eq_right hemp] at hres; cases hres
private theorem castArgTo_sim {ar' : PArity} {Δ' : PEnv} {w : String → String} {vTys : List (Nat ×
    LcTy)} {bound nextId : Nat} {J' : PJEnv} {ρ ρ' : PValEnv} {Q' : PPost} {X' : PXPost} {a : LcArg}
    {v : PVal} {expTy : LcTy} {k : LcArg → Nat → LcMonoCode} (hbn : bound ≤ nextId) (hrel :
    BoxEnvRel w vTys bound ρ ρ') (haMax : argMaxId a < bound) (haVal : ρ.evalArg a = some v) (hExp :
    expTy.isScalar = true → BoxTyped expTy v) (hk : ∀ a' nxt ρ₂, nextId ≤ nxt → argMaxId a' < nxt →
    (∀ u < nextId, ρ₂ u = ρ' u) → ρ₂.evalArg a' = some (boxPVal w v) → MWp ar' Δ' MFEnv.empty J' ρ₂
    Q' X' (k a' nxt)) : MWp ar' Δ' MFEnv.empty J' ρ' Q' X' (castArgTo vTys nextId a expTy k) := by
  unfold castArgTo; cases a with
  | erased =>
    cases haVal; exact hk .erased nextId ρ' (Nat.le_refl _)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le haMax hbn)) (fun _ _ => rfl) rfl
  | var y =>
    have ⟨hyTy, hyEq⟩ := hrel y haMax; dsimp only [PValEnv.evalArg] at haVal
    have hρ'y : ρ' y = some (boxPVal w v) := by rw [hyEq, haVal]; rfl
    have hstep := hk (.var nextId) (nextId + 1) (ρ'.set nextId (boxPVal w v)) (Nat.le_succ _)
      (Nat.lt_succ_self _) (fun u hu => by simp [PValEnv.set, show u ≠ nextId by omega]) (by simp
      [PValEnv.evalArg, PValEnv.set])
    dsimp only; by_cases h1 : ((lookupTy vTys y).isScalar && !expTy.isScalar) = true
    · rw [ite_eq_left h1]; dsimp only [MWp, MVal.wp]
      rw [hρ'y, Option.bind_some, PVal.box_of_boxTyped (boxTyped_boxPVal (hyTy v haVal)),
        MFEnv.erase_empty]; exact hstep
    · rw [ite_eq_right h1]; by_cases h2 : (!(lookupTy vTys y).isScalar && expTy.isScalar) = true
      · rw [ite_eq_left h2]; have hexpSc := (Bool.and_eq_true .. |>.mp h2).2
        dsimp only [MWp, MVal.wp]
        rw [hρ'y, Option.bind_some, PVal.unbox_of_boxTyped hexpSc (boxTyped_boxPVal (hExp hexpSc)),
          MFEnv.erase_empty]; exact hstep
      · rw [ite_eq_right h2]; exact hk (.var y) nextId ρ' (Nat.le_refl _)
          (Nat.lt_of_lt_of_le haMax hbn) (fun _ _ => rfl) hρ'y
private theorem castArgsTo_sim {ar' : PArity} {Δ' : PEnv} {w : String → String} {vTys : List (Nat ×
    LcTy)} {bound : Nat} {J' : PJEnv} {ρ : PValEnv} {Q' : PPost} {X' : PXPost} : ∀ {as : List LcArg}
    {ts : List LcTy} {vs : List PVal} {nextId : Nat} {ρ' : PValEnv} {k : List LcArg → Nat →
    LcMonoCode}, bound ≤ nextId → 0 < nextId → BoxEnvRel w vTys bound ρ ρ' → argsMaxId as < bound →
    ρ.evalArgs as = some vs → ParamsBoxTyped (ts.take vs.length) (vs.take ts.length) → (∀ as' nxt
    ρ₂, nextId ≤ nxt → argsMaxId as' < nxt → (∀ u < nextId, ρ₂ u = ρ' u) → ρ₂.evalArgs as' = some
    (boxPValList w vs) → MWp ar' Δ' MFEnv.empty J' ρ₂ Q' X' (k as' nxt)) → MWp ar' Δ' MFEnv.empty J'
    ρ' Q' X' (castArgsTo vTys nextId as ts k)
  | [], _, _, nextId, ρ', k, _, hpos, _, _, hev, _, hk => by
    cases hev; exact hk [] nextId ρ' (Nat.le_refl _) hpos (fun _ _ => rfl) rfl
  | a :: as, [], _, nextId, ρ', k, hbn, _, hrel, hmax, hev, _, hk =>
    hk (a :: as) nextId ρ' (Nat.le_refl _) (Nat.lt_of_lt_of_le hmax hbn) (fun _ _ => rfl)
      (by rw [boxEnvRel_evalArgs hrel hmax, hev]; rfl)
  | a :: as, _ :: _, _, nextId, ρ', k, hbn, _, hrel, hmax, hev, hpt, hk => by
    dsimp only [PValEnv.evalArgs] at hev
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at hev; subst hev
    rcases hpt with ⟨htv, hptRest⟩; have ⟨haM, hasM⟩ := Nat.max_lt.mp hmax
    refine castArgTo_sim hbn hrel haM ha (fun _ => htv) fun a' nxt1 ρ₁ hle1 ha'M hag1 hev1 => ?_
    refine castArgsTo_sim (Nat.le_trans hbn hle1) (Nat.lt_of_le_of_lt (Nat.zero_le _) ha'M)
      (boxEnvRel_agree hrel fun u hu => hag1 u (Nat.lt_of_lt_of_le hu hbn)) hasM has hptRest
      fun as' nxt2 ρ₂ hle2 has'M hag2 hev2 => ?_
    refine hk (a' :: as') nxt2 ρ₂ (Nat.le_trans hle1 hle2)
      (Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le ha'M hle2, has'M⟩)
      (fun u hu => by rw [hag2 u (Nat.lt_of_lt_of_le hu hle1), hag1 u hu]) ?_
    dsimp only [PValEnv.evalArgs]
    have h1 : ρ₂.evalArg a' = ρ₁.evalArg a' := by
      cases a' with | erased => rfl | var y => exact hag2 y ha'M
    rw [h1, hev1, hev2]; rfl
private theorem castArgsBoxed_sim {ar' : PArity} {Δ' : PEnv} {w : String → String} {vTys : List (Nat
    × LcTy)} {bound nextId : Nat} {J' : PJEnv} {ρ ρ' : PValEnv} {Q' : PPost} {X' : PXPost} {as :
    List LcArg} {vs : List PVal} {k : List LcArg → Nat → LcMonoCode} (hbn : bound ≤ nextId) (hpos :
    0 < nextId) (hrel : BoxEnvRel w vTys bound ρ ρ') (hm : argsMaxId as < bound) (hev : ρ.evalArgs
    as = some vs) (hk : ∀ as' nxt ρ₂, nextId ≤ nxt → argsMaxId as' < nxt → (∀ u < nextId, ρ₂ u = ρ'
    u) → ρ₂.evalArgs as' = some (boxPValList w vs) → MWp ar' Δ' MFEnv.empty J' ρ₂ Q' X' (k as' nxt))
    : MWp ar' Δ' MFEnv.empty J' ρ' Q' X' (castArgsTo vTys nextId as (List.replicate as.length
    .tobject) k) := by
  have hlen := evalArgs_length hev
  have hpt : ParamsBoxTyped ((List.replicate as.length LcTy.tobject).take vs.length)
      (vs.take (List.replicate as.length LcTy.tobject).length) := by
    rw [List.take_of_length_le (by simp [hlen]), List.take_of_length_le (by simp [hlen]), ← hlen]
    exact paramsBoxTyped_replicate_tobject vs
  exact castArgsTo_sim hbn hpos hrel hm hev hpt hk
private theorem castResult_sim {ar' : PArity} {Δ' : PEnv} {bound nextId x : Nat}
    {rawTy expTy : LcTy} {rhs : LcMonoVal} {J' : PJEnv} {ρ' : PValEnv} {Q' : PPost} {X' : PXPost}
    {k : Nat → LcMonoCode} (hbn : bound ≤ nextId) (hval : MVal.wp ar' Δ' MFEnv.empty ρ'
      (if rawTy.isScalar && !expTy.isScalar then rawTy
       else if !rawTy.isScalar && expTy.isScalar then boxedTy rawTy else expTy) rhs
      (fun r' => (rawTy.isScalar = true → BoxTyped rawTy r') ∧
        (expTy.isScalar = true → BoxTyped expTy r') ∧
        ∀ nxt ρ₂, nextId ≤ nxt → (∀ u < bound, ρ₂ u = (ρ'.set x r') u) →
          MWp ar' Δ' MFEnv.empty J' ρ₂ Q' X' (k nxt)) X') :
    MWp ar' Δ' MFEnv.empty J' ρ' Q' X' (castResult x rawTy expTy rhs nextId k) := by
  unfold castResult
  have hset : ∀ (r' : PVal) u, u < bound → ((ρ'.set nextId r').set x r') u = (ρ'.set x r') u :=
    fun r' => set_agree_lt fun u hu => by simp [PValEnv.set, show u ≠ nextId by omega]
  by_cases h1 : (rawTy.isScalar && !expTy.isScalar) = true
  · rw [ite_eq_left h1] at hval ⊢; dsimp only [MWp]
    refine mval_conseq (fun r' ⟨hbr, _, hk⟩ => ?_) hval; rw [MFEnv.erase_empty]
    dsimp only [MWp, MVal.wp]
    rw [show (ρ'.set nextId r') nextId = some r' by simp [PValEnv.set], Option.bind_some,
      PVal.box_of_boxTyped (hbr (Bool.and_eq_true .. |>.mp h1).1), MFEnv.erase_empty]
    exact hk (nextId + 1) _ (Nat.le_succ _) (hset r')
  · rw [ite_eq_right h1] at hval ⊢; by_cases h2 : (!rawTy.isScalar && expTy.isScalar) = true
    · rw [ite_eq_left h2] at hval ⊢; dsimp only [MWp]; have hexp := (Bool.and_eq_true .. |>.mp h2).2
      refine mval_conseq (fun r' ⟨_, hbe, hk⟩ => ?_) hval; rw [MFEnv.erase_empty]
      dsimp only [MWp, MVal.wp]
      rw [show (ρ'.set nextId r') nextId = some r' by simp [PValEnv.set], Option.bind_some,
        PVal.unbox_of_boxTyped hexp (hbe hexp), MFEnv.erase_empty]
      exact hk (nextId + 1) _ (Nat.le_succ _) (hset r')
    · rw [ite_eq_right h2] at hval ⊢; dsimp only [MWp]
      exact mval_conseq (fun r' ⟨_, _, hk⟩ => by
        rw [MFEnv.erase_empty]; exact hk nextId (ρ'.set x r') (Nat.le_refl _) (fun _ _ => rfl)) hval
private theorem boxCopyVal_sim {ar' : PArity} {Δ' : PEnv} {w : String → String} {vTys : List (Nat ×
    LcTy)} {y : Nat} {ty : LcTy} {orig : LcMonoVal} {r : PVal} {ρ' : PValEnv} {K : PPost} {X :
    PXPost} (hy : ρ' y = some (boxPVal w r)) (hyTy : BoxTyped (lookupTy vTys y) r) (hrTy : BoxTyped
    ty r) (horig : MVal.wp ar' Δ' MFEnv.empty ρ' ty orig K X) (hK : K (boxPVal w r)) : MVal.wp ar'
    Δ' MFEnv.empty ρ' ty (boxCopyVal vTys y ty orig) K X := by
  unfold boxCopyVal; dsimp only; by_cases h1 : ((lookupTy vTys y).isScalar && !ty.isScalar) = true
  · rw [ite_eq_left h1]; dsimp only [MVal.wp]
    rw [hy, Option.bind_some, PVal.box_of_boxTyped (boxTyped_boxPVal hyTy)]; exact hK
  · rw [ite_eq_right h1]; by_cases h2 : (!(lookupTy vTys y).isScalar && ty.isScalar) = true
    · rw [ite_eq_left h2]; dsimp only [MVal.wp]
      rw [hy, Option.bind_some,
        PVal.unbox_of_boxTyped (Bool.and_eq_true .. |>.mp h2).2 (boxTyped_boxPVal hrTy)]; exact hK
    · rw [ite_eq_right h2]; exact horig
private theorem boxAltBindersAll_props : ∀ fs ps n, (boxAltBindersAll fs ps n).1.length = ps.length
    ∧ n ≤ (boxAltBindersAll fs ps n).2.2
  | [], _, _ | _ :: _, [], _ => ⟨rfl, Nat.le_refl _⟩
  | _ :: fs, _ :: ps, n =>
    let ⟨hl, hle⟩ := boxAltBindersAll_props fs ps (n + 1)
    ⟨congrArg Nat.succ hl, Nat.le_trans (Nat.le_succ _) hle⟩
private theorem boxAltBindersAll_bindAll_raw {bound : Nat} : ∀ (fs : List LcFieldInfo) (ps : List
    LcParam) (fvs : List PVal) (nextId : Nat) (ρ' : PValEnv), fvs.length = ps.length → fs.length =
    ps.length → bound ≤ nextId → (∀ u < bound, (ρ'.bindAll (boxAltBindersAll fs ps nextId).1 fvs) u
    = ρ' u) ∧ ∀ k (hk : k < fvs.length), (ρ'.bindAll (boxAltBindersAll fs ps nextId).1 fvs) (nextId
    + k) = some fvs[k]
  | [], [], [], _, _, _, _, _ => ⟨fun _ _ => rfl, fun _ hk => nomatch hk⟩
  | _ :: fs, _ :: ps, fv :: fvs, nextId, ρ', hlen, hflen, hbn => by
    have ⟨hag, hget⟩ := boxAltBindersAll_bindAll_raw (bound := bound) fs ps fvs (nextId + 1)
      (ρ'.set nextId fv) (Nat.succ.inj hlen) (Nat.succ.inj hflen) (Nat.le_trans hbn (Nat.le_succ _))
    refine ⟨fun u hu => by
      dsimp only [boxAltBindersAll, PValEnv.bindAll]; rw [hag u hu]
      simp [PValEnv.set, show u ≠ nextId by omega], fun k hk => ?_⟩
    dsimp only [boxAltBindersAll, PValEnv.bindAll]; cases k with
    | zero =>
      have h0 := (boxAltBindersAll_bindAll_raw (bound := nextId + 1) fs ps fvs (nextId + 1)
        (ρ'.set nextId fv) (Nat.succ.inj hlen) (Nat.succ.inj hflen) (Nat.le_refl _)).1
        nextId (Nat.lt_succ_self _)
      rw [Nat.add_zero]; exact h0.trans (by simp [PValEnv.set])
    | succ k' =>
      rw [show nextId + (k' + 1) = (nextId + 1) + k' by omega]
      exact hget k' (Nat.lt_of_succ_lt_succ hk)
private theorem boxAltBindersAll_sim {ar' : PArity} {Δ' : PEnv} {w : String → String} {ci : LcCtor}
    {xv : PVal} {bound : Nat} {J' : PJEnv} {Q' : PPost} {X' : PXPost} {b' : LcMonoCode} : ∀ (fs :
    List LcFieldInfo) (ps : List LcParam) (fvs : List PVal) (nextId : Nat) (ρ_cur ρ_base : PValEnv),
    evalAltFields ci xv fs = some fvs → fvs.length = ps.length → ParamsBoxTyped (ps.map (·.ty)) fvs
    → maxParamId ps < bound → bound ≤ nextId → (∀ u < bound, ρ_cur u = ρ_base u) → (∀ k (hk : k <
    fvs.length), ρ_cur (nextId + k) = some (boxPVal w fvs[k])) → (∀ ρ_end, (∀ u < bound, ρ_end u =
    (ρ_base.bindAll ps (boxPValList w fvs)) u) → MWp ar' Δ' MFEnv.empty J' ρ_end Q' X' b') → MWp ar'
    Δ' MFEnv.empty J' ρ_cur Q' X' ((boxAltBindersAll fs ps nextId).2.1 b')
  | [], [], [], _, ρ_cur, _, _, _, _, _, _, hag, _, hk => hk ρ_cur hag
  | [], _ :: _, [], _, _, _, _, hlen, _, _, _, _, _, _ => nomatch hlen
  | _ :: _, [], fvs, _, _, _, hev, hlen, _, _, _, _, _, _ => by
    have h1 := evalAltFields_length ci xv _ fvs hev
    simp only [List.length_cons, List.length_nil] at h1 hlen; omega
  | fi :: fs, p :: ps, _ :: _, nextId, ρ_cur, ρ_base, hev, hlen, ⟨hpt0, hptRest⟩,
    hmaxP, hbn, hag, hraw, hk => by
    dsimp only [evalAltFields] at hev
    cases hpr : evalMonoProj ci fi xv <;> cases hrest : evalAltFields ci xv fs <;>
      simp [hpr, hrest] at hev; rename_i fv' fvs'; rcases hev with ⟨rfl, rfl⟩
    dsimp only [maxParamId, paramIds, List.map, maxNatList] at hmaxP
    have ⟨_, hpsB⟩ := Nat.max_lt.mp hmaxP
    have hcur0 : ρ_cur nextId = some (boxPVal w fv') := by simpa using hraw 0 (Nat.zero_lt_succ _)
    dsimp only [boxAltBindersAll, MWp]
    have hstep : MVal.wp ar' Δ' MFEnv.empty ρ_cur p.ty (if (fieldRawTy fi).isScalar &&
      !p.ty.isScalar then .box (fieldRawTy fi) nextId else if !(fieldRawTy fi).isScalar &&
      p.ty.isScalar then .unbox nextId else .copy nextId) (fun r => r = boxPVal w fv') X' := by
      by_cases h1 : ((fieldRawTy fi).isScalar && !p.ty.isScalar) = true
      · rw [ite_eq_left h1]; dsimp only [MVal.wp]
        rw [hcur0, Option.bind_some, PVal.box_of_boxTyped (boxTyped_boxPVal
          (evalMonoProj_boxTyped hpr (Bool.and_eq_true .. |>.mp h1).1))]
      · rw [ite_eq_right h1]; by_cases h2 : (!(fieldRawTy fi).isScalar && p.ty.isScalar) = true
        · rw [ite_eq_left h2]; dsimp only [MVal.wp]
          rw [hcur0, Option.bind_some,
            PVal.unbox_of_boxTyped (Bool.and_eq_true .. |>.mp h2).2 (boxTyped_boxPVal hpt0)]
        · rw [ite_eq_right h2]; dsimp only [MVal.wp]; rw [hcur0]
    refine mval_conseq (fun r hr => ?_) hstep; subst hr; rw [MFEnv.erase_empty]
    refine boxAltBindersAll_sim fs ps fvs' (nextId + 1) (ρ_cur.set p.id (boxPVal w fv'))
      (ρ_base.set p.id (boxPVal w fv')) hrest (Nat.succ.inj hlen) hptRest hpsB
      (Nat.le_trans hbn (Nat.le_succ _)) (set_agree_lt hag) (fun k hk => by
        simp only [PValEnv.set, show nextId + 1 + k ≠ p.id by omega, ↓reduceIte]
        rw [show nextId + 1 + k = nextId + (k + 1) by omega]
        exact hraw (k + 1) (Nat.succ_lt_succ hk)) hk
private structure BoxSimCtx (m : LcMonoModule) (Δ Δ' : PEnv) : Prop where
  fresh : m.boxedNamesFresh = true
  primSig : PrimSigOk m
  primUnder : ∀ f ∈ collectPapTargets m, pIsPrimName f = true →
    ∀ a vs, m.arityOf f = some a → vs.length < a → primP f vs = none
  freshEnv : BoxFreshEnv m Δ
  envTy : EnvBoxTyped m Δ
  envLe : PEnv.le (boxEnv m Δ) Δ'
private theorem boxConstLet_sim {m : LcMonoModule} {Δ Δ' : PEnv} (ctx : BoxSimCtx m Δ Δ') {vTys :
    List (Nat × LcTy)} {bound nextId x : Nat} {ty : LcTy} {f : String} {as : List LcArg} {J' :
    PJEnv} {ρ ρ' : PValEnv} {Q' : PPost} {X : PXPost} {kCont : Nat → LcMonoCode} (hbn : bound ≤
    nextId) (hpos : 0 < nextId) (hasMax : argsMaxId as < bound) (hfMem : f ∈ boxModuleNames m)
    (hpapMem : isConstPap m.arityOf f as.length = true → f ∈ collectPapTargets m) (hrel : BoxEnvRel
    (wrapOf m) vTys bound ρ ρ') (hval : MVal.wp m.arityOf Δ MFEnv.empty ρ ty (.const f as) (fun r =>
    BoxTyped ty r ∧ ∀ nxt ρ₂, nextId ≤ nxt → (∀ u < bound, ρ₂ u = (ρ'.set x (boxPVal (wrapOf m) r))
    u) → MWp (explicitBoxing m).arityOf Δ' MFEnv.empty J' ρ₂ Q' X (kCont nxt)) X) : MWp
    (explicitBoxing m).arityOf Δ' MFEnv.empty J' ρ' Q' X (boxConstLet m vTys nextId x ty f as kCont)
    := by
  let w := wrapOf m; unfold boxConstLet; dsimp only [MVal.wp] at hval
  cases has : ρ.evalArgs as <;> simp [has] at hval; rename_i vs
  have hvsLen := evalArgs_length has; have harOrig := explicitBoxing_arityOf_orig m ctx.fresh hfMem
  have hchain : ∀ {nxt : Nat} {ρ₂ ρ₃ : PValEnv} {r' : PVal} (_ : nextId ≤ nxt)
      (hag : ∀ u < nextId, ρ₂ u = ρ' u) (hag2 : ∀ u < bound, ρ₃ u = (ρ₂.set x r') u) u,
      u < bound → ρ₃ u = (ρ'.set x r') u := fun _ hag hag2 u hu => by
    rw [hag2 u hu]; exact set_agree_lt (fun v hv => hag v (Nat.lt_of_lt_of_le hv hbn)) u hu
  by_cases hoob : f = "outOfBounds._redArg"
  · have hoobB : (f == "outOfBounds._redArg") = true := beq_iff_eq.mpr hoob
    rw [ite_eq_left hoob] at hval; rw [ite_eq_left hoobB]; dsimp only [MWp, MVal.wp]
    rw [boxEnvRel_evalArgs hrel hasMax, has, Option.map_some]; dsimp only; rw [ite_eq_left hoobB]
    rcases vs with _ | ⟨dv, _ | _⟩ <;> try exact False.elim hval
    rw [MFEnv.erase_empty]; exact hval.2 nextId _ (Nat.le_refl _) (fun _ _ => rfl)
  · have hoobB : (f == "outOfBounds._redArg") = false := beq_eq_false_iff_ne.mpr hoob
    rw [ite_eq_right hoob] at hval; rw [ite_eq_right (by simp [hoobB])]
    by_cases hpap : isConstPap m.arityOf f as.length = true
    · rw [ite_eq_left hpap]; have hfPap := hpapMem hpap; have hpapDef := hpap
      unfold isConstPap at hpapDef; rw [ite_eq_right (by simp [hoobB])] at hpapDef
      cases har : m.arityOf f <;> simp [har] at hpapDef; rename_i a
      have hltV : vs.length < a := by omega
      rcases sigOf_of_arityOf har with ⟨pts, rty, hsf, hptsLen⟩
      have harW : (explicitBoxing m).arityOf (mkBoxedSym f) = some a :=
        hptsLen ▸ explicitBoxing_arityOf_wrapper m ctx.fresh hfPap hsf
      have hwfEq : w f = mkBoxedSym f := by
        dsimp only [w, wrapOf]; rw [ite_eq_left (List.contains_iff_mem.mpr hfPap)]
      have hKclo : BoxTyped ty (.clo f a vs) ∧ ∀ nxt ρ₂, nextId ≤ nxt →
          (∀ u < bound, ρ₂ u = (ρ'.set x (boxPVal w (.clo f a vs))) u) →
          MWp (explicitBoxing m).arityOf Δ' MFEnv.empty J' ρ₂ Q' X (kCont nxt) := by
        by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp, ctx.primUnder f hfPap hp a vs har hltV] at hval
          simp only [har, hltV] at hval; exact hval.2
        · rw [ite_eq_right hp, har] at hval; dsimp only at hval
          rw [ite_eq_left hltV] at hval; exact hval
      refine castArgsBoxed_sim hbn hpos hrel hasMax has fun as' nxt ρ₂ hle _ hag hev2 => ?_
      dsimp only [MWp, MVal.wp]; rw [hev2]
      simp only [mkBoxedSym_ne_oob, mkBoxedSym_not_prim, Bool.false_eq_true, ↓reduceIte,
        harW, boxPValList_length, hltV, MFEnv.erase_empty]
      have hclo : PVal.clo (mkBoxedSym f) a (boxPValList w vs) = boxPVal w (.clo f a vs) := by
        dsimp only [boxPVal]; rw [hwfEq]
      exact hKclo.2 nxt _ hle (hclo ▸ set_agree_lt fun u hu => hag u (Nat.lt_of_lt_of_le hu hbn))
    · rw [ite_eq_right hpap]
      have hnotLt : ∀ a, m.arityOf f = some a → ¬ vs.length < a := fun a har hlt => hpap (by
        unfold isConstPap; rw [ite_eq_right (by simp [hoobB]), har]; simpa [hvsLen] using hlt)
      by_cases hp : pIsPrimName f = true
      · rw [ite_eq_left hp] at hval ⊢; cases hpr : primP f vs with
        | none =>
          simp only [hpr] at hval; cases har : m.arityOf f <;> simp [har] at hval
          rename_i a; exact absurd hval.1 (hnotLt a har)
        | some r =>
          simp only [hpr] at hval
          have hplain : MWp (explicitBoxing m).arityOf Δ' MFEnv.empty J' ρ' Q' X
              (.let_ x ty (.const f as) (kCont nextId)) := by
            dsimp only [MWp, MVal.wp]; rw [boxEnvRel_evalArgs hrel hasMax, has, Option.map_some]
            dsimp only; rw [ite_eq_right (by simp [hoobB]), ite_eq_left hp,
              primP_boxPVal_some hpr, MFEnv.erase_empty]
            exact hval.2 nextId _ (Nat.le_refl _) (fun _ _ => rfl)
          cases hsf : m.sigOf f with
          | none => exact hplain
          | some sig =>
            rcases sig with ⟨pts, rty⟩; dsimp only; by_cases heq : as.length = pts.length
            · rw [ite_eq_left (beq_iff_eq.mpr heq)]
              have ⟨hptArgs, hrtRes⟩ := ctx.primSig f pts rty hp hsf vs r (by omega) hpr
              have hptTake : ParamsBoxTyped (pts.take vs.length) (vs.take pts.length) := by
                have hl := paramsBoxTyped_length hptArgs
                rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
                exact hptArgs
              refine castArgsTo_sim hbn hpos hrel hasMax has hptTake
                fun as' nxt ρ₂ hle _ hag hev2 => castResult_sim (Nat.le_trans hbn hle) ?_
              dsimp only [MVal.wp]; rw [hev2]; dsimp only
              rw [ite_eq_right (by simp [hoobB]), ite_eq_left hp, primP_boxPVal_some hpr]
              exact ⟨fun _ => boxTyped_boxPVal hrtRes, fun _ => boxTyped_boxPVal hval.1, fun nxt2 ρ₃
                hle2 hag2 => hval.2 nxt2 ρ₃ (Nat.le_trans hle hle2) (hchain hle hag hag2)⟩
            · rw [ite_eq_right (by simp [heq])]; exact hplain
      · rw [ite_eq_right hp] at hval ⊢; cases har : m.arityOf f with
        | none =>
          have hsf : m.sigOf f = none := by
            have hsm := sigOf_arityOf m f; rw [har] at hsm
            cases h0 : m.sigOf f with | none => rfl | some _ => simp [h0] at hsm
          rw [hsf]; simp only [har] at hval; rcases hval with ⟨P, E, hcall, hP, hE⟩
          dsimp only [MWp, MVal.wp]; rw [boxEnvRel_evalArgs hrel hasMax, has, Option.map_some]
          dsimp only; rw [ite_eq_right (by simp [hoobB]), ite_eq_right hp, harOrig, har]
          refine ⟨fun r' => ∃ r, r' = boxPVal w r ∧ P r, E, ?_, ?_, hE⟩
          · refine ctx.envLe f _ _ _ ?_; rw [boxEnv_orig m Δ ctx.fresh hfMem]
            exact ⟨vs, P, rfl, hcall, fun r hr => ⟨r, rfl, hr⟩⟩
          · rintro _ ⟨r, rfl, hrP⟩; rw [MFEnv.erase_empty]
            exact (hP r hrP).2 nextId _ (Nat.le_refl _) (fun _ _ => rfl)
        | some a =>
          simp only [har] at hval; have hgeV := hnotLt a har; rw [ite_eq_right hgeV] at hval
          rcases sigOf_of_arityOf har with ⟨pts, rty, hsf, hptsLen⟩; rw [hsf]; dsimp only
          by_cases heq : as.length = a
          · rw [ite_eq_left (beq_iff_eq.mpr (by omega))]; have heqV : vs.length = a := by omega
            rw [ite_eq_left heqV] at hval; rcases hval with ⟨P, E, hcall, hP, hE⟩
            have ⟨hptA, hcallTy⟩ := ctx.envTy f pts rty hsf vs P E hcall
            have hptTake : ParamsBoxTyped (pts.take vs.length) (vs.take pts.length) := by
              rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; exact hptA
            refine castArgsTo_sim hbn hpos hrel hasMax has hptTake
              fun as' nxt ρ₂ hle _ hag hev2 => castResult_sim (Nat.le_trans hbn hle) ?_
            dsimp only [MVal.wp]; rw [hev2]; dsimp only
            rw [ite_eq_right (by simp [hoobB]), ite_eq_right hp, harOrig, har]; dsimp only
            rw [boxPValList_length, ite_eq_right hgeV, ite_eq_left heqV]
            refine ⟨fun r' => ∃ r, r' = boxPVal w r ∧ BoxTyped rty r ∧ P r, E, ?_, ?_, hE⟩
            · refine ctx.envLe f _ _ _ ?_; rw [boxEnv_orig m Δ ctx.fresh hfMem]
              exact ⟨vs, fun r => BoxTyped rty r ∧ P r, rfl, hcallTy, fun r hr => ⟨r, rfl, hr⟩⟩
            · rintro _ ⟨r, rfl, hrTy, hrP⟩; have ⟨hbt, hk⟩ := hP r hrP
              exact ⟨fun _ => boxTyped_boxPVal hrTy, fun _ => boxTyped_boxPVal hbt,
                fun nxt2 ρ₃ hle2 hag2 => hk nxt2 ρ₃ (Nat.le_trans hle hle2) (hchain hle hag hag2)⟩
          · rw [ite_eq_right (by simp [show as.length ≠ pts.length by omega])]
            have heqV : ¬ (vs.length = a) := by omega
            rw [ite_eq_right heqV] at hval; rcases hval with ⟨ha0, P, E, hcall, hP, hE⟩
            rw [ite_eq_left (by omega : pts.length > 0)]
            have ⟨hptArgs, _⟩ := ctx.envTy f pts rty hsf (vs.take a) P E hcall
            have hptTake : ParamsBoxTyped (pts.take (vs.take a).length)
                ((vs.take a).take pts.length) := by
              rw [List.take_of_length_le (by rw [List.length_take]; omega),
                  List.take_of_length_le (by rw [List.length_take]; omega)]; exact hptArgs
            refine castArgsTo_sim hbn hpos hrel (Nat.lt_of_le_of_lt (argsMaxId_take_le ..) hasMax)
              (hptsLen ▸ evalArgs_take ρ as vs a has) hptTake fun as1 nxt1 ρ₁ hle1 has1M hag1 hev1
              => castArgsBoxed_sim (Nat.le_trans hbn hle1) (Nat.lt_of_lt_of_le hpos hle1)
              (boxEnvRel_agree hrel fun u hu => hag1 u (Nat.lt_of_lt_of_le hu hbn))
              (Nat.lt_of_le_of_lt (argsMaxId_drop_le ..) hasMax) (hptsLen ▸ evalArgs_drop ρ as vs a
              has) fun as2 nxt2 ρ₂ hle2 _ hag2 hev2 => castResult_sim (Nat.le_trans hbn
              (Nat.le_trans hle1 hle2)) ?_
            have hevApp : ρ₂.evalArgs (as1 ++ as2) = some (boxPValList w vs) := by
              rw [evalArgs_append ρ₂ as1 as2 _ _ (by rw [evalArgs_agree_lt hag2 has1M, hev1]) hev2,
                ← boxPValList_append, ← hptsLen, List.take_append_drop]
            dsimp only [MVal.wp]; rw [hevApp]; dsimp only
            rw [ite_eq_right (by simp [hoobB]), ite_eq_right hp, harOrig, har]; dsimp only
            rw [boxPValList_length, ite_eq_right hgeV, ite_eq_right heqV, ite_eq_right ha0]
            refine ⟨fun r' => ∃ r, r' = boxPVal w r ∧ P r, E, ?_, ?_, hE⟩
            · rw [← boxPValList_take]; refine ctx.envLe f _ _ _ ?_
              rw [boxEnv_orig m Δ ctx.fresh hfMem]
              exact ⟨vs.take a, P, rfl, hcall, fun r hr => ⟨r, rfl, hr⟩⟩
            · rintro _ ⟨r, rfl, hrP⟩; rw [← boxPValList_drop]
              refine PApply_box_sim m ctx.freshEnv ctx.envLe
                (fun res ⟨hbt, hk⟩ => ?_) r (vs.drop a) (hP r hrP)
              exact ⟨(fun h => by cases h), fun _ => boxTyped_boxPVal hbt,
                fun nxt3 ρ₃ hle3 hag3 => hk nxt3 ρ₃ (Nat.le_trans hle1 (Nat.le_trans hle2 hle3))
                  (hchain (Nat.le_trans hle1 hle2) (fun v hv => by
                    rw [hag2 v (Nat.lt_of_lt_of_le hv hle1), hag1 v hv]) hag3)⟩
mutual
private theorem boxCode_sim {m : LcMonoModule} {Δ Δ' : PEnv} (ctx : BoxSimCtx m Δ Δ') (bound : Nat)
    : ∀ c vTys jpTys retTy nextId, c.maxId < bound → bound ≤ nextId → codeBoxTypedWf m vTys jpTys
    retTy c = true → (∀ g ∈ codeConsts c, g ∈ boxModuleNames m) → (∀ g ∈ codePapTargets m.arityOf c,
    g ∈ collectPapTargets m) → ∀ {J J' : PJEnv} {ρ ρ' : PValEnv} {Q Q' : PPost} {X : PXPost},
    BoxEnvRel (wrapOf m) vTys bound ρ ρ' → BoxJpRel (wrapOf m) jpTys J J' → (∀ r, Q r → BoxTyped
    retTy r ∧ Q' (boxPVal (wrapOf m) r)) → MWp m.arityOf Δ MFEnv.empty J ρ Q X c → MWp
    (explicitBoxing m).arityOf Δ' MFEnv.empty J' ρ' Q' X (boxCode m vTys jpTys retTy nextId c)
  | .let_ x ty v k, vTys, jpTys, retTy, nextId, hmax, hbn, hwf, hconsts, hpaps,
    J, J', ρ, ρ', Q, Q', X, hrel, hjp, hQ, h => by
    let w := wrapOf m
    dsimp only [LcMonoCode.maxId, codeBoxTypedWf, codeConsts, codePapTargets, MWp, boxCode]
      at hmax hwf hconsts hpaps h ⊢
    have ⟨hxB, hvkB⟩ := Nat.max_lt.mp hmax; have ⟨hvB, hkB⟩ := Nat.max_lt.mp hvkB
    have hpos : 0 < nextId := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le hxB hbn)
    have ⟨hvOr, hkWf⟩ := Bool.and_eq_true .. |>.mp hwf
    have hTyped : MVal.wp m.arityOf Δ MFEnv.empty ρ ty v
        (fun r => BoxTyped ty r ∧ MWp m.arityOf Δ MFEnv.empty J (ρ.set x r) Q X k) X := by
      rcases Bool.or_eq_true .. |>.mp hvOr with hvWf | hdem
      · exact mval_conseq (fun r ⟨hrt, hk⟩ => ⟨hrt, by rwa [MFEnv.erase_empty] at hk⟩)
          (valBoxWf_res_sound m ctx.primSig ctx.envTy hrel hvB hvWf h)
      · have hdem' : varDemandedScalar m x ty retTy k = true := by
          cases v <;> simp at hdem ⊢; all_goals exact hdem
        refine mval_conseq (fun r hk => ?_) h; rw [MFEnv.erase_empty] at hk
        exact ⟨varDemandedScalar_sound m ctx.primSig ctx.envTy
          (fun v hqv => (hQ v hqv).1) hdem' hk, hk⟩
    have hkLift : ∀ r nxt ρ₂, BoxTyped ty r → MWp m.arityOf Δ MFEnv.empty J (ρ.set x r) Q X k →
      nextId ≤ nxt → (∀ u < bound, ρ₂ u = (ρ'.set x (boxPVal w r)) u) → MWp (explicitBoxing
      m).arityOf Δ' MFEnv.empty J' ρ₂ Q' X (boxCode m ((x, ty) :: vTys) jpTys retTy nxt k) := fun r
      nxt ρ₂ hrt hwk hle hag => boxCode_sim ctx bound k ((x, ty) :: vTys) jpTys retTy nxt hkB
      (Nat.le_trans hbn hle) hkWf (fun g hg => hconsts g (List.mem_append_right _ hg)) (fun g hg =>
      hpaps g (List.mem_append_right _ hg)) (boxEnvRel_agree (boxEnvRel_set_var hrel hrt) hag) hjp
      hQ hwk
    have hk0 := fun r hrt hwk => hkLift r nextId _ hrt hwk (Nat.le_refl _) (fun _ _ => rfl)
    cases v with
    | lit l =>
        cases l <;> exact (by
        rcases hTyped with ⟨hrt, hwk⟩; dsimp only [MWp, MVal.wp]
        rw [MFEnv.erase_empty]; exact hk0 _ hrt hwk)
    | erased =>
      rcases hTyped with ⟨hrt, hwk⟩; dsimp only [MWp, MVal.wp]; rw [MFEnv.erase_empty]
      exact hk0 .erased hrt hwk
    | box t y =>
      dsimp only [MVal.wp] at hTyped; have ⟨_, hyEq⟩ := hrel y hvB
      cases hy : ρ y <;> simp [hy] at hTyped; rename_i yv
      cases hb : PVal.box t yv <;> simp [hb] at hTyped; rcases hTyped with ⟨hrt, hwk⟩
      dsimp only [MWp, MVal.wp]
      rw [hyEq, hy, Option.map_some, Option.bind_some, boxPVal_box, hb, Option.map_some,
        MFEnv.erase_empty]; exact hk0 _ hrt hwk
    | unbox y =>
      dsimp only [MVal.wp] at hTyped; have ⟨_, hyEq⟩ := hrel y hvB
      cases hy : ρ y <;> simp [hy] at hTyped; rename_i yv
      cases hu : PVal.unbox ty yv <;> simp [hu] at hTyped; rcases hTyped with ⟨hrt, hwk⟩
      dsimp only [MWp, MVal.wp]
      rw [hyEq, hy, Option.map_some, Option.bind_some, boxPVal_unbox, hu, Option.map_some,
        MFEnv.erase_empty]; exact hk0 _ hrt hwk
    | copy y =>
      dsimp only [MVal.wp] at hTyped; have ⟨hyTy, hyEq⟩ := hrel y hvB
      cases hy : ρ y <;> simp [hy] at hTyped; rename_i r; rcases hTyped with ⟨hrt, hwk⟩
      have hρ'y : ρ' y = some (boxPVal w r) := by rw [hyEq, hy]; rfl
      dsimp only [MWp]; exact boxCopyVal_sim hρ'y (hyTy r hy) hrt
        (by dsimp only [MVal.wp]; rw [hρ'y, MFEnv.erase_empty]; exact hk0 r hrt hwk)
        (by rw [MFEnv.erase_empty]; exact hk0 r hrt hwk)
    | ctor layout as =>
      dsimp only [MVal.wp] at hTyped; cases has : ρ.evalArgs as <;> simp [has] at hTyped
      rename_i vs; cases hmk : mkMonoCtor ty layout vs <;> simp [hmk] at hTyped
      rename_i r; rcases hTyped with ⟨hrt, hwk⟩; dsimp only
      by_cases hsc : layout.ctor.isScalar = true
      · rw [ite_eq_left hsc]; dsimp only [MWp, MVal.wp]
        rw [boxEnvRel_evalArgs hrel hvB, has, Option.map_some]; dsimp only
        rw [boxPVal_mkMonoCtor, hmk, Option.map_some, MFEnv.erase_empty]; exact hk0 r hrt hwk
      · rw [ite_eq_right hsc]
        have hlenEq : vs.length = layout.fields.length :=
          if hle : vs.length = layout.fields.length then hle
          else by unfold mkMonoCtor at hmk; simp [bne_iff_ne.mpr hle] at hmk
        have hvsLen := evalArgs_length has; rw [ite_eq_left (beq_iff_eq.mpr (by omega))]
        have hvWf : valBoxWf m vTys ty (.ctor layout as) = true := by
          rcases Bool.or_eq_true .. |>.mp hvOr with h1 | h2; exact h1; cases h2
        have hctorOk : argsBoxWf vTys as (ctorFieldExpTys layout.fields) = true := by
          have hc := (Bool.and_eq_true .. |>.mp hvWf).1; dsimp only at hc
          rw [ite_eq_right hsc] at hc; exact hc
        refine castArgsTo_sim hbn hpos hrel hvB has (argsBoxWf_sound hrel hvB has hctorOk)
          fun as' nxt ρ₂ hle _ hag hev2 => ?_
        dsimp only [MWp, MVal.wp]; rw [hev2]; dsimp only
        rw [boxPVal_mkMonoCtor, hmk, Option.map_some, MFEnv.erase_empty]
        exact hkLift r nxt _ hrt hwk hle
          (set_agree_lt fun u hu => hag u (Nat.lt_of_lt_of_le hu hbn))
    | proj ci fi y =>
      dsimp only [MVal.wp] at hTyped; have ⟨_, hyEq⟩ := hrel y hvB
      cases hy : ρ y <;> simp [hy] at hTyped; rename_i xv
      cases hpr : evalMonoProj ci fi xv <;> simp [hpr] at hTyped
      rename_i r; rcases hTyped with ⟨hrt, hwk⟩; refine castResult_sim hbn ?_; dsimp only [MVal.wp]
      rw [hyEq, hy, Option.map_some, Option.bind_some, boxPVal_evalMonoProj, hpr, Option.map_some]
      exact ⟨fun hsc => boxTyped_boxPVal (evalMonoProj_boxTyped hpr hsc),
        fun _ => boxTyped_boxPVal hrt, fun nxt ρ₂ hle hag => hkLift r nxt ρ₂ hrt hwk hle hag⟩
    | const f as =>
      refine boxConstLet_sim ctx hbn hpos hvB
        (hconsts f (List.mem_append_left _ (List.mem_singleton.mpr rfl)))
        (fun hcc => hpaps f (List.mem_append_left _ (by
          dsimp only [valPapTargets]; rw [ite_eq_left hcc]; exact List.mem_singleton.mpr rfl)))
        hrel (mval_conseq (fun r ⟨hrt, hwk⟩ =>
          ⟨hrt, fun nxt ρ₂ hle hag => hkLift r nxt ρ₂ hrt hwk hle hag⟩) hTyped)
    | fvar f as =>
      have ⟨hfB, hasB⟩ := Nat.max_lt.mp hvB; dsimp only [MVal.wp] at hTyped
      cases has : ρ.evalArgs as <;> simp [has, MFEnv.empty] at hTyped; rename_i vs
      cases hf : ρ f <;> simp [hf] at hTyped; rename_i fn; have ⟨hfTy, hfEq⟩ := hrel f hfB
      have hρ'f : ρ' f = some (boxPVal w fn) := by rw [hfEq, hf]; rfl
      dsimp only; by_cases hemp : as.isEmpty = true
      · rw [ite_eq_left hemp]
        have hvsNil : vs = [] := by cases as with | nil => cases has; rfl | cons _ _ => cases hemp
        rw [ite_eq_left hvsNil] at hTyped; rcases hTyped with ⟨hrt, hwk⟩; dsimp only [MWp]
        refine boxCopyVal_sim hρ'f (hfTy fn hf) hrt ?_
          (by rw [MFEnv.erase_empty]; exact hk0 fn hrt hwk)
        dsimp only [MVal.wp]; rw [show ρ'.evalArgs [] = some [] from rfl, hρ'f]
        simp only [MFEnv.empty]; rw [MFEnv.erase_empty]; exact hk0 fn hrt hwk
      · rw [ite_eq_right hemp]
        have hvsNe : vs ≠ [] := by cases as with
          | nil => exact absurd rfl hemp
          | cons _ _ =>
            have := evalArgs_length has
            cases vs with | nil => simp at this | cons _ _ => exact List.cons_ne_nil _ _
        rw [ite_eq_right hvsNe] at hTyped
        refine castArgsBoxed_sim hbn hpos hrel hasB has fun as' nxt ρ₂ hle _ hag hev2 =>
          castResult_sim (Nat.le_trans hbn hle) ?_
        dsimp only [MVal.wp]; rw [hev2]
        have hρ₂f : ρ₂ f = some (boxPVal w fn) := by rw [hag f (Nat.lt_of_lt_of_le hfB hbn), hρ'f]
        have hne' : (boxPValList (wrapOf m) vs).isEmpty = false := by
          cases vs with | nil => exact absurd rfl hvsNe | cons _ _ => rfl
        simp only [MFEnv.empty, hρ₂f, hne', Bool.false_eq_true, ↓reduceIte]
        refine PApply_box_sim m ctx.freshEnv ctx.envLe (fun res ⟨hrt, hwk⟩ => ?_) fn vs hTyped
        exact ⟨(fun h0 => by cases h0), fun _ => boxTyped_boxPVal hrt,
          fun nxt2 ρ₃ hle2 hag2 => hkLift res nxt2 ρ₃ hrt hwk (Nat.le_trans hle hle2) fun u hu => by
            rw [hag2 u hu]; exact set_agree_lt (fun v hv => hag v (Nat.lt_of_lt_of_le hv hbn)) u hu⟩
  | .fun_ _ _ _ _ _, _, _, _, _, _, _, hwf, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hwf
  | .jp j ps _ body k, vTys, jpTys, retTy, nextId, hmax, hbn, hwf, hconsts, hpaps,
    J, J', ρ, ρ', Q, Q', X, hrel, hjp, hQ, h => by
    let w := wrapOf m
    dsimp only [LcMonoCode.maxId, codeBoxTypedWf, codeConsts, codePapTargets, MWp, boxCode]
      at hmax hwf hconsts hpaps h ⊢
    have ⟨_, hbkB⟩ := Nat.max_lt.mp (Nat.max_lt.mp hmax).2
    have ⟨hbodyB, hkB⟩ := Nat.max_lt.mp hbkB; have ⟨hbWf, hkWf⟩ := Bool.and_eq_true .. |>.mp hwf
    intro Jj' hcl'
    let Jj : List PVal → Prop :=
      fun as => as.length = ps.length ∧ (ParamsBoxTyped (ps.map (·.ty)) as → Jj' (boxPValList w as))
    have hjpExt : BoxJpRel w ((j, ps.map (·.ty)) :: jpTys) (J.set j Jj) (J'.set j Jj') := by
      intro i vs hi hpt; dsimp only [PJEnv.set] at hi ⊢; by_cases hij : i = j
      · subst hij; simp only [↓reduceIte] at hi ⊢; rcases hi with ⟨hlen, hjFn⟩
        have hpt0 := hpt (ps.map (·.ty)) (by simp)
        rw [List.take_of_length_le (by simp [hlen]),
            List.take_of_length_le (by simp [hlen])] at hpt0; exact hjFn hpt0
      · simp only [hij, ↓reduceIte] at hi ⊢
        exact hjp i vs hi fun pts hlu => hpt pts (by rwa [lookup_cons_ne hij])
    have hcl : ∀ as, as.length = ps.length →
        MWp m.arityOf Δ (MFEnv.empty.eraseList (paramIds ps)) (J.set j Jj) (ρ.bindAll ps as)
          Q X body → Jj as := fun as hlen hbody => ⟨hlen, fun hpt =>
      hcl' (boxPValList w as) (by rw [boxPValList_length]; exact hlen) (by
        rw [MFEnv.eraseList_empty] at hbody ⊢
        exact boxCode_sim ctx bound body (bindTys vTys ps) ((j, ps.map (·.ty)) :: jpTys) retTy
          nextId hbodyB hbn hbWf (fun g hg => hconsts g (List.mem_append_left _ hg)) (fun g hg =>
          hpaps g (List.mem_append_left _ hg)) (boxEnvRel_bindAll hpt hrel) hjpExt hQ hbody)⟩
    exact boxCode_sim ctx bound k vTys ((j, ps.map (·.ty)) :: jpTys) retTy nextId hkB hbn hkWf
      (fun g hg => hconsts g (List.mem_append_right _ hg))
      (fun g hg => hpaps g (List.mem_append_right _ hg)) hrel hjpExt hQ (h Jj hcl)
  | .jmp j as, vTys, jpTys, _, nextId, hmax, hbn, hwf, _, _,
    _, _, ρ, ρ', _, _, _, hrel, hjp, _, h => by
    dsimp only [LcMonoCode.maxId, codeBoxTypedWf, MWp, boxCode] at hmax hwf h ⊢
    have hasB := (Nat.max_lt.mp hmax).2
    have hpos : 0 < nextId := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le hasB hbn)
    cases has : ρ.evalArgs as <;> simp [has] at h; rename_i vs; cases hlu : jpTys.lookup j with
    | none =>
      dsimp only [MWp]; rw [boxEnvRel_evalArgs hrel hasB, has, Option.map_some]
      exact hjp j vs h fun _ h' => by rw [hlu] at h'; cases h'
    | some pts =>
      rw [hlu] at hwf; have hpt := argsBoxWf_sound hrel hasB has hwf
      refine castArgsTo_sim hbn hpos hrel hasB has hpt fun _ _ _ _ _ _ hev2 => ?_
      dsimp only [MWp]; rw [hev2]
      exact hjp j vs h fun pts' hlu' => by
        rw [hlu] at hlu'; injection hlu' with hp; subst hp; exact hpt
  | .cases x _ alts, vTys, jpTys, retTy, nextId, hmax, hbn, hwf, hconsts, hpaps,
    _, _, ρ, ρ', _, _, _, hrel, hjp, hQ, h => by
    dsimp only [LcMonoCode.maxId, codeBoxTypedWf, codeConsts, codePapTargets, MWp, boxCode]
      at hmax hwf hconsts hpaps h ⊢
    have ⟨hxB, haltsB⟩ := Nat.max_lt.mp hmax; have ⟨_, hxEq⟩ := hrel x hxB
    cases hx : ρ x <;> simp [hx] at h; rename_i xv
    rw [hxEq, hx, Option.map_some]; dsimp only; rw [boxPVal_tag?]
    cases htag : xv.tag? <;> simp [htag] at h ⊢
    exact boxCtorAlts_sim ctx bound alts vTys jpTys retTy nextId haltsB hbn hwf hconsts hpaps
      hrel hjp hQ (boxDfltAlts_sim ctx bound alts vTys jpTys retTy nextId haltsB hbn hwf
        hconsts hpaps hrel hjp hQ) h
  | .ret a, vTys, _, retTy, nextId, hmax, hbn, _, _, _, _, _, ρ, _, _, _, _, hrel, _, hQ, h => by
    dsimp only [LcMonoCode.maxId, MWp, boxCode] at hmax h ⊢
    cases ha : ρ.evalArg a <;> simp [ha] at h; rename_i v; have ⟨hbt, hqv⟩ := hQ v h
    exact castArgTo_sim hbn hrel hmax ha (fun _ => hbt) fun _ _ _ _ _ _ hev2 => by
      dsimp only [MWp]; rw [hev2]; exact hqv
  | .unreach _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h
private theorem boxCtorAlts_sim {m : LcMonoModule} {Δ Δ' : PEnv} (ctx : BoxSimCtx m Δ Δ') (bound :
    Nat) : ∀ alts vTys jpTys retTy nextId, LcMonoAlt.maxIdList alts < bound → bound ≤ nextId →
    altsBoxTypedWf m vTys jpTys retTy alts = true → (∀ g ∈ altsConsts alts, g ∈ boxModuleNames m) →
    (∀ g ∈ altsPapTargets m.arityOf alts, g ∈ collectPapTargets m) → ∀ {J J' : PJEnv} {ρ ρ' :
    PValEnv} {Q Q' : PPost} {X : PXPost} {xv : PVal} {tag : Nat} {kD kD' : Prop}, BoxEnvRel (wrapOf
    m) vTys bound ρ ρ' → BoxJpRel (wrapOf m) jpTys J J' → (∀ r, Q r → BoxTyped retTy r ∧ Q' (boxPVal
    (wrapOf m) r)) → (kD → kD') → MWpCtorAlts m.arityOf Δ MFEnv.empty J ρ Q X xv tag alts kD →
    MWpCtorAlts (explicitBoxing m).arityOf Δ' MFEnv.empty J' ρ' Q' X (boxPVal (wrapOf m) xv) tag
    (boxAlts m vTys jpTys retTy nextId alts) kD'
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, vTys, jpTys, retTy, nextId, hmax, hbn, hwf, hconsts, hpaps,
    _, _, _, ρ', _, _, _, xv, tag, _, _, hrel, hjp, hQ, hkD, h => by
    let w := wrapOf m
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, altsBoxTypedWf, altsConsts, altConsts,
      altsPapTargets, altPapTargets, boxAlts, MWpCtorAlts] at hmax hwf hconsts hpaps h ⊢
    have ⟨hpbB, hrB⟩ := Nat.max_lt.mp hmax; have ⟨hpsB, hbB⟩ := Nat.max_lt.mp hpbB
    have ⟨h12, hrWf⟩ := Bool.and_eq_true .. |>.mp hwf
    have ⟨hpWf, hbWf⟩ := Bool.and_eq_true .. |>.mp h12
    have hcl := fun g hg => hconsts g (List.mem_append_left _ hg)
    have hpl := fun g hg => hpaps g (List.mem_append_left _ hg)
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢; dsimp only [bindAltParams] at h ⊢
      cases hev : evalAltFields layout.ctor xv layout.fields <;> simp [hev] at h; rename_i fvs
      by_cases hlen : fvs.length = ps.length
      · simp only [hlen, ↓reduceIte, MFEnv.eraseList_empty] at h
        have hpt := altParamsBoxWf_sound hev hlen hpWf
        have hfl : layout.fields.length = ps.length := by
          have := evalAltFields_length layout.ctor xv layout.fields fvs hev; omega
        rw [boxPVal_evalAltFields, hev, Option.map_some, MFEnv.eraseList_empty]
        by_cases hnb : (layout.fields.length == ps.length && altNeedsBox layout.fields ps) = true
        · rw [ite_eq_left hnb]; dsimp only
          have ⟨hpl', hnxtLe⟩ := boxAltBindersAll_props layout.fields ps nextId
          rw [ite_eq_left (beq_iff_eq.mpr (by rw [boxPValList_length, hpl', hlen]))]; dsimp only
          have ⟨hagRaw, hgetRaw⟩ := boxAltBindersAll_bindAll_raw (bound := bound)
            layout.fields ps (boxPValList w fvs) nextId ρ'
            (by rw [boxPValList_length]; exact hlen) hfl hbn
          refine boxAltBindersAll_sim layout.fields ps fvs nextId _ ρ' hev hlen hpt hpsB hbn hagRaw
            (fun k hk => by
              simpa [boxPValList_eq_map] using hgetRaw k (by rw [boxPValList_length]; exact hk))
            fun _ hagEnd => boxCode_sim ctx bound b (bindTys vTys ps) jpTys retTy
              (boxAltBindersAll layout.fields ps nextId).2.2 hbB (Nat.le_trans hbn hnxtLe) hbWf
              hcl hpl (boxEnvRel_agree (boxEnvRel_bindAll hpt hrel) hagEnd) hjp hQ h
        · rw [ite_eq_right hnb]; dsimp only
          rw [ite_eq_left (beq_iff_eq.mpr (by rw [boxPValList_length]; exact hlen))]; dsimp only
          exact boxCode_sim ctx bound b (bindTys vTys ps) jpTys retTy nextId hbB hbn hbWf
            hcl hpl (boxEnvRel_bindAll hpt hrel) hjp hQ h
      · rw [ite_eq_right (by simp [hlen])] at h; exact False.elim h
    · rw [ite_eq_right hci] at h ⊢
      exact boxCtorAlts_sim ctx bound rest vTys jpTys retTy nextId hrB hbn hrWf
        (fun g hg => hconsts g (List.mem_append_right _ hg))
        (fun g hg => hpaps g (List.mem_append_right _ hg)) hrel hjp hQ hkD h
  | .dflt _ :: rest, vTys, jpTys, retTy, nextId, hmax, hbn, hwf, hconsts, hpaps,
    _, _, _, _, _, _, _, _, _, _, _, hrel, hjp, hQ, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, altsBoxTypedWf, altsConsts, altsPapTargets, boxAlts,
      MWpCtorAlts] at hmax hwf hconsts hpaps h ⊢
    exact boxCtorAlts_sim ctx bound rest vTys jpTys retTy nextId (Nat.max_lt.mp hmax).2 hbn
      (Bool.and_eq_true .. |>.mp hwf).2 (fun g hg => hconsts g (List.mem_append_right _ hg))
      (fun g hg => hpaps g (List.mem_append_right _ hg)) hrel hjp hQ hkD h
private theorem boxDfltAlts_sim {m : LcMonoModule} {Δ Δ' : PEnv} (ctx : BoxSimCtx m Δ Δ') (bound :
    Nat) : ∀ alts vTys jpTys retTy nextId, LcMonoAlt.maxIdList alts < bound → bound ≤ nextId →
    altsBoxTypedWf m vTys jpTys retTy alts = true → (∀ g ∈ altsConsts alts, g ∈ boxModuleNames m) →
    (∀ g ∈ altsPapTargets m.arityOf alts, g ∈ collectPapTargets m) → ∀ {J J' : PJEnv} {ρ ρ' :
    PValEnv} {Q Q' : PPost} {X : PXPost}, BoxEnvRel (wrapOf m) vTys bound ρ ρ' → BoxJpRel (wrapOf m)
    jpTys J J' → (∀ r, Q r → BoxTyped retTy r ∧ Q' (boxPVal (wrapOf m) r)) → MWpDfltAlts m.arityOf Δ
    MFEnv.empty J ρ Q X alts → MWpDfltAlts (explicitBoxing m).arityOf Δ' MFEnv.empty J' ρ' Q' X
    (boxAlts m vTys jpTys retTy nextId alts)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: _, vTys, jpTys, retTy, nextId, hmax, hbn, hwf, hconsts, hpaps,
    _, _, _, _, _, _, _, hrel, hjp, hQ, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, altsBoxTypedWf, altsConsts, altConsts,
      altsPapTargets, altPapTargets, boxAlts, MWpDfltAlts] at hmax hwf hconsts hpaps h ⊢
    exact boxCode_sim ctx bound b vTys jpTys retTy nextId (Nat.max_lt.mp hmax).1 hbn
      (Bool.and_eq_true .. |>.mp hwf).1 (fun g hg => hconsts g (List.mem_append_left _ hg))
      (fun g hg => hpaps g (List.mem_append_left _ hg)) hrel hjp hQ h
  | .alt _ _ _ :: rest, vTys, jpTys, retTy, nextId, hmax, hbn, hwf, hconsts, hpaps,
    _, _, _, _, _, _, _, hrel, hjp, hQ, h => by
    dsimp only [LcMonoAlt.maxIdList, altsBoxTypedWf, altsConsts, altsPapTargets, boxAlts,
      MWpDfltAlts] at hmax hwf hconsts hpaps h ⊢
    exact boxDfltAlts_sim ctx bound rest vTys jpTys retTy nextId (Nat.max_lt.mp hmax).2 hbn
      (Bool.and_eq_true .. |>.mp hwf).2 (fun g hg => hconsts g (List.mem_append_right _ hg))
      (fun g hg => hpaps g (List.mem_append_right _ hg)) hrel hjp hQ h
end
/-! ### Synthesized `_boxed` Wrapper Correctness (`mkBoxedWrapper_ok`) -/
mutual
private theorem mem_codePapTargets_ne_oob {ar : PArity} {f : String} : ∀ c, f ∈ codePapTargets ar c
    → (f == "outOfBounds._redArg") = false
  | .let_ _ _ v k, hm => (List.mem_append.mp hm).elim (fun hv => by
      cases v with
      | const g _ =>
        dsimp only [valPapTargets, isConstPap] at hv; cases ho : (g == "outOfBounds._redArg") with
        | true => simp [ho] at hv
        | false =>
          simp only [ho, Bool.false_eq_true, ↓reduceIte] at hv
          cases har : ar g <;> simp [har] at hv; rcases hv with ⟨_, rfl⟩; exact ho
      | _ => nomatch hv) (mem_codePapTargets_ne_oob k)
  | .fun_ _ _ _ b k, hm | .jp _ _ _ b k, hm =>
    (List.mem_append.mp hm).elim (mem_codePapTargets_ne_oob b) (mem_codePapTargets_ne_oob k)
  | .cases _ _ alts, hm => mem_altsPapTargets_ne_oob alts hm
  | .jmp _ _, hm | .ret _, hm | .unreach _, hm => nomatch hm
private theorem mem_altsPapTargets_ne_oob {ar : PArity} {f : String} : ∀ alts, f ∈ altsPapTargets ar
    alts → (f == "outOfBounds._redArg") = false
  | [], hm => nomatch hm
  | .alt _ _ b :: rest, hm | .dflt b :: rest, hm =>
    (List.mem_append.mp hm).elim (mem_codePapTargets_ne_oob b) (mem_altsPapTargets_ne_oob rest)
end
private theorem bindAll_mkBoxedParams : ∀ (pts : List LcTy) (as : List PVal) (base : Nat) (ρ :
    PValEnv), as.length = pts.length → (∀ u < base, (ρ.bindAll (mkBoxedParams base pts) as) u = ρ u)
    ∧ ∀ k (hk : k < as.length), (ρ.bindAll (mkBoxedParams base pts) as) (base + k) = some as[k]
  | [], [], _, _, _ => ⟨fun _ _ => rfl, fun _ hk => nomatch hk⟩
  | _ :: pts, a :: as, base, ρ, hlen => by
    have ⟨hag, hget⟩ := bindAll_mkBoxedParams pts as (base + 1) (ρ.set base a) (Nat.succ.inj hlen)
    refine ⟨fun u hu => by
      dsimp only [mkBoxedParams, PValEnv.bindAll]; rw [hag u (by omega)]
      simp [PValEnv.set, show u ≠ base by omega], fun k hk => ?_⟩
    dsimp only [mkBoxedParams, PValEnv.bindAll]; cases k with
    | zero => rw [Nat.add_zero]; exact (hag base (Nat.lt_succ_self _)).trans (by simp [PValEnv.set])
    | succ k' =>
      rw [show base + (k' + 1) = (base + 1) + k' by omega]
      exact hget k' (Nat.lt_of_succ_lt_succ hk)
private theorem mkBoxedUnboxes_sim {ar' : PArity} {Δ' : PEnv} {J' : PJEnv} {Q' : PPost} {X' :
    PXPost} {tail : LcMonoCode} {n : Nat} : ∀ pts as i ρ, i + pts.length = n → ParamsBoxTyped pts as
    → (∀ k (hk : k < as.length), ρ (i + 1 + k) = some as[k]) → (∀ ρ_end, (∀ u ≤ n, ρ_end u = ρ u) →
    (∀ u, n < u → u ≤ n + i → ρ_end u = ρ u) → ρ_end.evalArgs (mkBoxedCallArgs n i pts) = some as →
    MWp ar' Δ' MFEnv.empty J' ρ_end Q' X' tail) → MWp ar' Δ' MFEnv.empty J' ρ Q' X' (mkBoxedUnboxes
    n i pts tail)
  | [], [], _, ρ, _, _, _, hk => hk ρ (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
  | t :: pts, a :: as, i, ρ, hni, ⟨hta, hrest⟩, hget, hk => by
    have ha0 : ρ (i + 1) = some a := by simpa using hget 0 (Nat.zero_lt_succ _)
    have _ := paramsBoxTyped_length hrest; dsimp only [mkBoxedUnboxes]
    by_cases hsc : t.isScalar = true
    · rw [ite_eq_left hsc]; dsimp only [MWp, MVal.wp]
      rw [ha0, Option.bind_some, PVal.unbox_of_boxTyped hsc hta, MFEnv.erase_empty]
      refine mkBoxedUnboxes_sim pts as (i + 1) (ρ.set (n + 1 + i) a) (by simp at hni; omega) hrest
        (fun k hk' => by
          simp only [PValEnv.set, show i + 1 + 1 + k ≠ n + 1 + i by simp at hni; omega, ↓reduceIte]
          rw [show i + 1 + 1 + k = i + 1 + (k + 1) by omega]
          exact hget (k + 1) (Nat.succ_lt_succ hk'))
        fun ρ_end hag1 hag2 hev => hk ρ_end
          (fun u hu => by rw [hag1 u hu]; simp [PValEnv.set, show u ≠ n + 1 + i by omega])
          (fun u h1 h2 => by
            rw [hag2 u h1 (by omega)]; simp [PValEnv.set, show u ≠ n + 1 + i by omega])
          (by dsimp only [mkBoxedCallArgs, PValEnv.evalArgs]; rw [ite_eq_left hsc]
              dsimp only [PValEnv.evalArg]; rw [hag2 (n + 1 + i) (by omega) (by omega)]
              simp [PValEnv.set, hev])
    · rw [ite_eq_right hsc]
      refine mkBoxedUnboxes_sim pts as (i + 1) ρ (by simp at hni; omega) hrest
        (fun k hk' => by
          rw [show i + 1 + 1 + k = i + 1 + (k + 1) by omega]
          exact hget (k + 1) (Nat.succ_lt_succ hk'))
        fun ρ_end hag1 hag2 hev => hk ρ_end hag1 (fun u h1 h2 => hag2 u h1 (by omega))
          (by dsimp only [mkBoxedCallArgs, PValEnv.evalArgs]; rw [ite_eq_right hsc]
              dsimp only [PValEnv.evalArg]; rw [hag1 (i + 1) (by simp at hni; omega), ha0, hev])
private theorem mkBoxedWrapper_ok (m : LcMonoModule) (hfresh : m.boxedNamesFresh = true) {Δ Δ' :
    PEnv} (hΔty : EnvBoxTyped m Δ) (hprim : PrimPapOk m Δ) {f : String} {pts : List LcTy} {rty :
    LcTy} (hΔ'Orig : pIsPrimName f = false → PSpec.le (boxSpec (wrapOf m) (Δ f)) (Δ' f)) (hf : f ∈
    collectPapTargets m) (hsig : m.sigOf f = some (pts, rty)) {as' : List PVal} {Q' : PPost} {X' :
    PXPost} (hspec : boxSpec (wrapOf m) (Δ f) as' Q' X') : MWp (explicitBoxing m).arityOf Δ'
    MFEnv.empty PJEnv.empty (PValEnv.empty.bindAll (mkBoxedWrapper f pts rty).params as') Q' X'
    (mkBoxedWrapper f pts rty).body := by
  let w := wrapOf m; rcases hspec with ⟨as, Q, rfl, hΔf, hQ⟩
  have ⟨hpt, hΔfTy⟩ := hΔty f pts rty hsig as Q X' hΔf
  have hlen' : (boxPValList w as).length = pts.length := by
    rw [boxPValList_length]; exact paramsBoxTyped_length hpt
  have hfNeOob : (f == "outOfBounds._redArg") = false := by
    rcases List.mem_flatMap.mp (mem_dedupStr_iff.mp hf) with ⟨d, _, hcp⟩
    exact mem_codePapTargets_ne_oob d.body hcp
  have harOrig : (explicitBoxing m).arityOf f = some pts.length := by
    rw [explicitBoxing_arityOf_orig m hfresh (sigOf_mem_boxModuleNames hsig),
      ← sigOf_arityOf m f, hsig]; rfl
  have ⟨_, hget⟩ := bindAll_mkBoxedParams pts (boxPValList w as) 1 PValEnv.empty hlen'
  dsimp only [mkBoxedWrapper]
  refine mkBoxedUnboxes_sim pts (boxPValList w as) 0 _ (Nat.zero_add _) (paramsBoxTyped_boxPVal hpt)
    (fun k hk => by simpa [Nat.zero_add] using hget k hk) fun ρ_end _ _ hev => ?_
  dsimp only [MWp, MVal.wp]; rw [hev]; simp only [hfNeOob, Bool.false_eq_true, ↓reduceIte]
  have htail : ∀ r, BoxTyped rty r → Q r → MWp (explicitBoxing m).arityOf Δ' MFEnv.empty PJEnv.empty
    (ρ_end.set (2 * pts.length + 1) (boxPVal w r)) Q' X' (if rty.isScalar = true then .let_ (2 *
    pts.length + 1 + 1) (boxedTy rty) (.box rty (2 * pts.length + 1)) (.ret (.var (2 * pts.length +
    1 + 1))) else .ret (.var (2 * pts.length + 1))) := by
    intro r hrt hqr; by_cases hsc : rty.isScalar = true
    · rw [ite_eq_left hsc]; dsimp only [MWp, MVal.wp]
      rw [show (ρ_end.set (2 * pts.length + 1) (boxPVal w r)) (2 * pts.length + 1) =
            some (boxPVal w r) by simp [PValEnv.set],
        Option.bind_some, PVal.box_of_boxTyped (boxTyped_boxPVal hrt)]
      dsimp only [MWp, PValEnv.evalArg, w]; simp [PValEnv.set, hQ r hqr]
    · rw [ite_eq_right hsc]; dsimp only [MWp, PValEnv.evalArg, w]; simp [PValEnv.set, hQ r hqr]
  by_cases hp : pIsPrimName f = true
  · rw [ite_eq_left hp]
    rcases (hprim f hf hp).2 as (fun r => BoxTyped rty r ∧ Q r) X' hΔfTy with ⟨r, hpr, hrt, hqr⟩
    rw [primP_boxPVal_some hpr, MFEnv.erase_empty]; exact htail r hrt hqr
  · rw [ite_eq_right hp, harOrig]; dsimp only
    rw [hlen', ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    refine ⟨fun r' => ∃ r, r' = boxPVal w r ∧ BoxTyped rty r ∧ Q r, X',
      hΔ'Orig (Bool.eq_false_iff.mpr hp) _ _ _
        ⟨as, fun r => BoxTyped rty r ∧ Q r, rfl, hΔfTy, fun r hr => ⟨r, rfl, hr⟩⟩,
      fun _ ⟨r, hr, hrt, hqr⟩ => by subst hr; rw [MFEnv.erase_empty]; exact htail r hrt hqr,
      fun _ hc => hc⟩
/-! ## 9. Top-Level Soundness Theorems (`explicitBoxing_sim`, `_allBoxed`, `_idx`, `<= std3`) -/
private theorem paramsBoxTyped_of_all_nonScalar : ∀ {ts : List LcTy} {vs : List PVal}, ts.all (fun t
    => !t.isScalar) = true → vs.length = ts.length → ParamsBoxTyped ts vs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hall, hlen => by
    dsimp only [List.all] at hall; have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hall
    exact ⟨boxTyped_nonScalar (Bool.not_eq_true' _ |>.mp h1) _,
      paramsBoxTyped_of_all_nonScalar h2 (Nat.succ.inj hlen)⟩
private theorem argsBoxWf_of_all_nonScalar {vTys : List (Nat × LcTy)} : ∀ as pts, pts.all (fun t =>
    !t.isScalar) = true → argsBoxWf vTys as pts = true
  | [], _, _ | _ :: _, [], _ => rfl
  | _ :: as, _ :: pts, hall => by
    dsimp only [List.all, argsBoxWf] at hall ⊢; have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hall
    simp only [h1, ↓reduceIte, Bool.true_and]; exact argsBoxWf_of_all_nonScalar as pts h2
private theorem ctorFieldExpTys_all_nonScalar : ∀ {fs : List LcFieldInfo}, fs.all (fun fi =>
    !(fieldRawTy fi).isScalar) = true → (ctorFieldExpTys fs).all (fun t => !t.isScalar) = true
  | [], _ => rfl
  | _ :: _, hm => by
    dsimp only [List.all, ctorFieldExpTys] at hm ⊢; have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hm
    rw [h1, Bool.true_and]; exact ctorFieldExpTys_all_nonScalar h2
private theorem altParamsBoxWf_of_all_nonScalar : ∀ fs ps, ps.all (fun p => !p.ty.isScalar) = true →
    altParamsBoxWf fs ps = true
  | [], _, _ | _ :: _, [], _ => rfl
  | _ :: fs, _ :: ps, hall => by
    dsimp only [List.all, altParamsBoxWf] at hall ⊢; have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hall
    simp only [h1, ↓reduceIte, Bool.true_and]; exact altParamsBoxWf_of_all_nonScalar fs ps h2
mutual
private theorem codeIsAllBoxed_boxTypedWf (m : LcMonoModule) : ∀ c vTys jpTys retTy, codeIsAllBoxed
    c = true → (∀ j pts, jpTys.lookup j = some pts → pts.all (fun t => !t.isScalar) = true) →
    codeBoxTypedWf m vTys jpTys retTy c = true
  | .let_ x ty v k, vTys, jpTys, retTy, hall, hjp => by
    dsimp only [codeIsAllBoxed, codeBoxTypedWf] at hall ⊢
    have ⟨h12, hkAll⟩ := Bool.and_eq_true .. |>.mp hall
    have ⟨hty, hctor⟩ := Bool.and_eq_true .. |>.mp h12
    have hval : valBoxWf m vTys ty v = true := by
      unfold valBoxWf; dsimp only; simp only [hty, ↓reduceIte, Bool.and_true]; cases v with
      | ctor layout as =>
        dsimp only at hctor ⊢; cases hsc : layout.ctor.isScalar with
        | true => rfl
        | false =>
          simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hctor ⊢
          exact argsBoxWf_of_all_nonScalar as _ (ctorFieldExpTys_all_nonScalar hctor)
      | _ => rfl
    rw [hval, Bool.true_or, Bool.true_and]
    exact codeIsAllBoxed_boxTypedWf m k ((x, ty) :: vTys) jpTys retTy hkAll hjp
  | .fun_ _ _ _ _ _, _, _, _, hall, _ => by cases hall
  | .jp j ps _ body k, vTys, jpTys, retTy, hall, hjp => by
    dsimp only [codeIsAllBoxed, codeBoxTypedWf] at hall ⊢
    have ⟨h12, hkAll⟩ := Bool.and_eq_true .. |>.mp hall
    have ⟨hpAll, hbAll⟩ := Bool.and_eq_true .. |>.mp h12
    have hjp' : ∀ i pts, (((j, ps.map (·.ty)) :: jpTys).lookup i) = some pts →
        pts.all (fun t => !t.isScalar) = true := fun i pts hlu => by
      by_cases hij : i = j
      · subst hij; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlu
        subst hlu; simpa [List.all_map] using hpAll
      · rw [lookup_cons_ne hij] at hlu; exact hjp i pts hlu
    rw [codeIsAllBoxed_boxTypedWf m body _ _ retTy hbAll hjp',
        codeIsAllBoxed_boxTypedWf m k _ _ retTy hkAll hjp']; rfl
  | .jmp j as, vTys, jpTys, _, _, hjp => by
    dsimp only [codeBoxTypedWf]; cases hlu : jpTys.lookup j with
    | none => rfl | some pts => exact argsBoxWf_of_all_nonScalar as pts (hjp j pts hlu)
  | .cases _ _ alts, vTys, jpTys, retTy, hall, hjp =>
    altsIsAllBoxed_boxTypedWf m alts vTys jpTys retTy hall hjp
  | .ret _, _, _, _, _, _ | .unreach _, _, _, _, _, _ => rfl
private theorem altsIsAllBoxed_boxTypedWf (m : LcMonoModule) : ∀ alts vTys jpTys retTy,
    altsIsAllBoxed alts = true → (∀ j pts, jpTys.lookup j = some pts → pts.all (fun t =>
    !t.isScalar) = true) → altsBoxTypedWf m vTys jpTys retTy alts = true
  | [], _, _, _, _, _ => rfl
  | .alt layout ps b :: rest, vTys, jpTys, retTy, hall, hjp => by
    dsimp only [altsIsAllBoxed, altsBoxTypedWf] at hall ⊢
    have ⟨h12, hrAll⟩ := Bool.and_eq_true .. |>.mp hall
    have ⟨hpAll, hbAll⟩ := Bool.and_eq_true .. |>.mp h12
    rw [altParamsBoxWf_of_all_nonScalar layout.fields ps hpAll,
        codeIsAllBoxed_boxTypedWf m b _ jpTys retTy hbAll hjp,
        altsIsAllBoxed_boxTypedWf m rest vTys jpTys retTy hrAll hjp]; rfl
  | .dflt b :: rest, vTys, jpTys, retTy, hall, hjp => by
    dsimp only [altsIsAllBoxed, altsBoxTypedWf] at hall ⊢
    have ⟨hbAll, hrAll⟩ := Bool.and_eq_true .. |>.mp hall
    rw [codeIsAllBoxed_boxTypedWf m b vTys jpTys retTy hbAll hjp,
        altsIsAllBoxed_boxTypedWf m rest vTys jpTys retTy hrAll hjp]; rfl
end
private theorem sigOf_isAllBoxed {m : LcMonoModule} (hall : m.isAllBoxed = true) {f : String} {pts :
    List LcTy} {rty : LcTy} (hsig : m.sigOf f = some (pts, rty)) : pts.all (fun t => !t.isScalar) =
    true ∧ (!rty.isScalar) = true := by
  have ⟨hdAll, heAll⟩ := Bool.and_eq_true .. |>.mp hall; unfold LcMonoModule.sigOf at hsig
  cases hd : m.decls.find? (·.name == f) with
  | some d =>
    simp only [hd, Option.some.injEq, Prod.mk.injEq] at hsig; rcases hsig with ⟨rfl, rfl⟩
    have ⟨h12, _⟩ := Bool.and_eq_true .. |>.mp (List.all_eq_true.mp hdAll d (find_eq_some_mem hd))
    have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h12; exact ⟨by simpa [List.all_map] using h1, h2⟩
  | none =>
    rw [hd] at hsig; cases he : m.externs.find? (·.name == f) <;> simp [he] at hsig
    rename_i e; rcases hsig with ⟨rfl, rfl⟩
    exact Bool.and_eq_true .. |>.mp (List.all_eq_true.mp heAll e (find_eq_some_mem he))
theorem isAllBoxed_boxTypedWf {m : LcMonoModule} (hall : m.isAllBoxed = true) : m.boxTypedWf = true
    := by
  have hdAll := (Bool.and_eq_true .. |>.mp hall).1
  rw [LcMonoModule.boxTypedWf, List.all_eq_true]; intro d hd
  exact codeIsAllBoxed_boxTypedWf m d.body _ [] d.retTy
    (Bool.and_eq_true .. |>.mp (List.all_eq_true.mp hdAll d hd)).2 fun _ _ h => by cases h
theorem isAllBoxed_primSigOk {m : LcMonoModule} (hall : m.isAllBoxed = true) : PrimSigOk m := by
  intro f pts rty _ hsig vs r hlen _; have ⟨hp, hr⟩ := sigOf_isAllBoxed hall hsig
  exact ⟨paramsBoxTyped_of_all_nonScalar hp hlen,
    boxTyped_nonScalar (Bool.not_eq_true' _ |>.mp hr) r⟩
theorem isAllBoxed_envBoxTyped {m : LcMonoModule} {Δ : PEnv} (hall : m.isAllBoxed = true) (har : ∀ f
    pts rty, m.sigOf f = some (pts, rty) → ∀ as Q X, Δ f as Q X → as.length = pts.length) :
    EnvBoxTyped m Δ := by
  intro f pts rty hsig as Q X hcall; have hns := sigOf_isAllBoxed hall hsig
  have hQeq : (fun r => BoxTyped rty r ∧ Q r) = Q := by
    funext r; exact propext ⟨fun h => h.2,
      fun h => ⟨boxTyped_nonScalar (Bool.not_eq_true' _ |>.mp hns.2) r, h⟩⟩
  exact ⟨paramsBoxTyped_of_all_nonScalar hns.1 (har f pts rty hsig as Q X hcall), by rwa [hQeq]⟩
private theorem boxDecl_sim {m : LcMonoModule} {Δ Δ' : PEnv} (ctx : BoxSimCtx m Δ Δ') (hwf :
    m.boxTypedWf = true) {d₀ : LcMonoDecl} (hd₀ : d₀ ∈ m.decls) {as : List PVal} {Q Q' : PPost} {X'
    : PXPost} (hpt : ParamsBoxTyped (d₀.params.map (·.ty)) as) (hQ : ∀ r, Q r → Q' (boxPVal (wrapOf
    m) r)) (hbody : MWp m.arityOf Δ MFEnv.empty PJEnv.empty (PValEnv.empty.bindAll d₀.params as)
    (fun r => BoxTyped d₀.retTy r ∧ Q r) X' d₀.body) : MWp (explicitBoxing m).arityOf Δ' MFEnv.empty
    PJEnv.empty (PValEnv.empty.bindAll d₀.params (boxPValList (wrapOf m) as)) Q' X' (boxDecl m
    d₀).body :=
  boxCode_sim ctx (d₀.maxId + 1) d₀.body (bindTys [] d₀.params) [] d₀.retTy (d₀.maxId + 1)
    (Nat.lt_succ_of_le (Nat.le_max_right ..)) (Nat.le_refl _) (List.all_eq_true.mp hwf d₀ hd₀)
    (fun _ hg => List.mem_append_right _ (List.mem_flatMap.mpr ⟨d₀, hd₀, hg⟩))
    (fun _ hg => mem_dedupStr_iff.mpr (List.mem_flatMap.mpr ⟨d₀, hd₀, hg⟩))
    (boxEnvRel_init hpt) (fun _ _ h _ => False.elim h) (fun r ⟨hrt, hqr⟩ => ⟨hrt, hQ r hqr⟩) hbody
/-- Primary simulation theorem for `ExplicitBoxing` (`<= std3`). -/
theorem explicitBoxing_sim {m : LcMonoModule} {Δ : PEnv} (hfresh : m.boxedNamesFresh = true) (hwf :
    m.boxTypedWf = true) (hprimSig : PrimSigOk m) (hΔfresh : BoxFreshEnv m Δ) (hΔty : EnvBoxTyped m
    Δ) (hprim : PrimPapOk m Δ) (hm : MModuleOk Δ m) : MModuleOk (boxEnv m Δ) (explicitBoxing m) :=
    by
  have ⟨_, hsigCons⟩ := boxedNamesFresh_parts hfresh; intro d hd as' Q' X' hlen hcall
  rcases List.mem_append.mp hd with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨d₀, hd₀, rfl⟩
    have hdMem : d₀.name ∈ boxModuleNames m :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hd₀))
    dsimp only [boxDecl] at hlen hcall ⊢; rw [boxEnv_orig m Δ hfresh hdMem] at hcall
    rcases hcall with ⟨as, Q, rfl, hΔd, hQ⟩
    have hlen₀ : as.length = d₀.params.length := by rw [boxPValList_length] at hlen; exact hlen
    have ⟨hpt, hΔdTy⟩ := hΔty d₀.name (d₀.params.map (·.ty)) d₀.retTy (hsigCons d₀ hd₀) as Q X' hΔd
    exact boxDecl_sim ⟨hfresh, hprimSig, fun f hf hp => (hprim f hf hp).1,
      hΔfresh, hΔty, PEnv.le_refl _⟩ hwf hd₀ hpt hQ
      (hm d₀ hd₀ as (fun r => BoxTyped d₀.retTy r ∧ Q r) X' hlen₀ hΔdTy)
  · rcases mem_synthBoxedWrappers_exists h2 with ⟨f, hf, pts, rty, hsig, rfl⟩
    rw [show (mkBoxedWrapper f pts rty).name = mkBoxedSym f from rfl,
      boxEnv_wrapper m Δ hf] at hcall
    exact mkBoxedWrapper_ok m hfresh hΔty hprim (fun _ => by
      rw [boxEnv_orig m Δ hfresh (sigOf_mem_boxModuleNames hsig)]; exact fun _ _ _ h => h)
      hf hsig hcall
/-- Direct `ExplicitBoxing` soundness for all-boxed modules (`m.isAllBoxed = true`, `<= std3`). -/
theorem explicitBoxing_sim_allBoxed {m : LcMonoModule} {Δ : PEnv} (hfresh : m.boxedNamesFresh =
    true) (hall : m.isAllBoxed = true) (hΔfresh : BoxFreshEnv m Δ) (hprim : PrimPapOk m Δ) (har : ∀
    f pts rty, m.sigOf f = some (pts, rty) → ∀ as Q X, Δ f as Q X → as.length = pts.length) (hm :
    MModuleOk Δ m) : MModuleOk (boxEnv m Δ) (explicitBoxing m) :=
  explicitBoxing_sim hfresh (isAllBoxed_boxTypedWf hall) (isAllBoxed_primSigOk hall)
    hΔfresh (isAllBoxed_envBoxTyped hall har) hprim hm
private theorem pEnv_le_of_mono {Δ : Nat → PEnv} (hmono : ∀ k, PEnv.le (Δ k) (Δ (k + 1))) : ∀ {i j :
    Nat}, i ≤ j → PEnv.le (Δ i) (Δ j)
  | _, _, h => by
    induction h with | refl => exact PEnv.le_refl _ | step _ ih => exact PEnv.le_trans ih (hmono _)
private theorem boxEnv_le_boxEnvIdx {m : LcMonoModule} {Δ : Nat → PEnv} (hmono : ∀ k, PEnv.le (Δ k)
    (Δ (k + 1))) {j k' : Nat} (h1 : j ≤ (k' - 1) / 2) (h2 : j ≤ k' / 2) (hk' : 1 ≤ k') : PEnv.le
    (boxEnv m (Δ j)) (boxEnvIdx m Δ k') := by
  intro g; dsimp only [boxEnv, boxEnvIdx]
  cases (collectPapTargets m).find? (fun f => mkBoxedSym f == g) with
  | none => exact boxSpec_le (pEnv_le_of_mono hmono h2 g)
  | some f =>
    cases k' with
    | zero => omega | succ _ => exact boxSpec_le (pEnv_le_of_mono hmono (by simpa using h1) f)
/-- Measure-indexed soundness for recursive / mutually-recursive modules (`<= std3`). -/
theorem explicitBoxing_sim_idx {m : LcMonoModule} {Δ : Nat → PEnv} (hfresh : m.boxedNamesFresh =
    true) (hwf : m.boxTypedWf = true) (hprimSig : PrimSigOk m) (hΔfresh : ∀ k, BoxFreshEnv m (Δ k))
    (hΔty : ∀ k, EnvBoxTyped m (Δ k)) (hprim : ∀ k, PrimPapOk m (Δ k)) (hm : MModuleOkIdx Δ m) :
    MModuleOkIdx (boxEnvIdx m Δ) (explicitBoxing m) := by
  rcases hm with ⟨hmono, hdecls⟩; have ⟨_, hsigCons⟩ := boxedNamesFresh_parts hfresh
  have hprimUnder := fun f hf hp => (hprim 0 f hf hp).1
  refine ⟨fun k g => ?_, fun k d hd as' Q' X' hlen hcall => ?_⟩
  · dsimp only [boxEnvIdx]; cases (collectPapTargets m).find? (fun f => mkBoxedSym f == g) with
    | none => exact boxSpec_le (pEnv_le_of_mono hmono (by omega) g)
    | some f =>
      cases k with
      | zero =>
        dsimp only; by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp]; exact boxSpec_le (PEnv.le_refl _ f)
        · rw [ite_eq_right hp]; exact fun _ _ _ h => False.elim h
      | succ _ => exact boxSpec_le (pEnv_le_of_mono hmono (by omega) f)
  · rcases List.mem_append.mp hd with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨d₀, hd₀, rfl⟩
      have hdMem : d₀.name ∈ boxModuleNames m :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hd₀))
      dsimp only [boxDecl] at hlen hcall ⊢; dsimp only [boxEnvIdx] at hcall
      rw [find_pap_none_of_orig m hfresh hdMem] at hcall; rcases hcall with ⟨as, Q, rfl, hΔd, hQ⟩
      have hlen₀ : as.length = d₀.params.length := by rw [boxPValList_length] at hlen; exact hlen
      have ⟨hpt, hΔdTy⟩ :=
        hΔty (k / 2) d₀.name (d₀.params.map (·.ty)) d₀.retTy (hsigCons d₀ hd₀) as Q X' hΔd
      have hbody := hdecls (k / 2) d₀ hd₀ as (fun r => BoxTyped d₀.retTy r ∧ Q r) X' hlen₀ hΔdTy
      cases hk2 : k / 2 with
      | zero =>
        rw [hk2] at hbody
        exact boxDecl_sim ⟨hfresh, hprimSig, hprimUnder, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h
          => False.elim h, boxEnv_bot_le m _⟩ hwf hd₀ hpt hQ hbody
      | succ j =>
        rw [hk2] at hbody; cases k with
        | zero => simp at hk2
        | succ _ =>
          exact boxDecl_sim ⟨hfresh, hprimSig, hprimUnder, hΔfresh j, hΔty j,
            boxEnv_le_boxEnvIdx hmono (by omega) (by omega) (by omega)⟩ hwf hd₀ hpt hQ hbody
    · rcases mem_synthBoxedWrappers_exists h2 with ⟨f, hf, pts, rty, hsig, rfl⟩
      dsimp only [boxEnvIdx] at hcall
      rw [show (mkBoxedWrapper f pts rty).name = mkBoxedSym f from rfl,
        find_pap_some_of_mem m hf] at hcall
      cases k with
      | zero =>
        dsimp only at hcall; by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp] at hcall
          exact mkBoxedWrapper_ok m hfresh (hΔty 0) (hprim 0)
            (fun h => by rw [hp] at h; cases h) hf hsig hcall
        · rw [ite_eq_right hp] at hcall; exact False.elim hcall
      | succ k' => exact mkBoxedWrapper_ok m hfresh (hΔty (k' / 2)) (hprim (k' / 2)) (fun _ => by
          dsimp only [boxEnvIdx]
          rw [find_pap_none_of_orig m hfresh (sigOf_mem_boxModuleNames hsig)]
          exact fun _ _ _ h => h) hf hsig hcall
end LeanQbe.T.LeanLCNF.Mono
end
