module

public import LeanQbe.T.LeanLCNF.Mono.Basic
public meta import Lean
public meta import Lean.Compiler.LCNF.ToImpureType
public meta import LeanQbe.T.LeanLCNF.Mono.Basic

/-!
# Elaboration-Time `Phase.mono` & `Phase.base` LCNF Extraction (`LeanLCNF.Mono.ExtractElab`)

Meta-only compiler extractor reading real `Lean.Compiler.LCNF.Decl .pure` directly from Lean 4's
`monoExt` (`getDeclAt? nm .mono` / `getMonoDecl?`) and `baseExt` (`getDeclAt? nm .base` /
`getBaseDecl?`):
* Preserves `Alt.alt` constructor-parameter binders (`LcMonoAlt.alt layout params body`),
  local `Code.fun` closures (`LcMonoCode.fun_`), and `Code.jp` join points (`LcMonoCode.jp`).
* Pre-resolves `CtorLayout` (`getCtorLayout`) and `hasTrivialImpureStructure?` at elaboration time
  so all downstream verified passes and `MWp`/`BWp` semantics run in pure `Type 0`.
* Provides `lcnf_mono_of_lean! modId [roots,*]` and `lcnf_base_of_lean! modId [roots,*]`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.LeanLCNF.Mono

meta section
open Lean Compiler LCNF
open LeanQbe.T.LeanLCNF

/-! ## 1. Numbering Ref, Shared Helpers & Type / Layout Conversion -/

/-- Per-declaration `FVarId ↦ Nat` numbering state held in an `IO.Ref` inside `CoreM`. -/
private abbrev VarRef := IO.Ref (List (FVarId × Nat) × Nat)

@[noinline] private def failCore {α : Type} (msg : String) : CoreM α :=
  throwError (MessageData.ofFormat msg)

@[noinline] private def coreMapM {α β : Type} (f : α → CoreM β) : List α → CoreM (List β)
  | [] => pure []
  | x :: xs => do pure ((← f x) :: (← coreMapM f xs))

private def lookupFVar (f : FVarId) : List (FVarId × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k == f then some v else lookupFVar f rest

/-- Assign or look up the dense `1`-based `Nat` ID for an `FVarId`. -/
@[noinline] private def mxVar (st : VarRef) (f : FVarId) : CoreM Nat := do
  let (ids, next) ← st.get
  match lookupFVar f ids with
  | some n => pure n
  | none =>
    st.set ((f, next) :: ids, next + 1)
    pure next

/-- Map a Lean `ImpureType` expression to `LcTy`. -/
@[noinline] private def mxImpureTy (e : Lean.Expr) : CoreM LcTy := do
  let tbl : List (Lean.Expr × LcTy) := [
    (ImpureType.object, .object), (ImpureType.tobject, .tobject), (ImpureType.tagged, .tagged),
    (ImpureType.erased, .erased), (ImpureType.void, .void), (ImpureType.uint8, .uint8),
    (ImpureType.uint16, .uint16), (ImpureType.uint32, .uint32), (ImpureType.uint64, .uint64),
    (ImpureType.usize, .usize), (ImpureType.float, .float)
  ]
  let rec go : List (Lean.Expr × LcTy) → Option LcTy
    | [] => none
    | (k, v) :: rest => if e == k then some v else go rest
  match go tbl with
  | some t => pure t
  | none => failCore s!"LeanLCNF.Mono: unsupported impure type {e}"

@[noinline] private def mxIsIrrelevant (ty : Lean.Expr) : CoreM Bool :=
  return ty.isErased || Lean.Compiler.LCNF.isTypeFormerType ty

@[noinline] private def mxMonoTy (ty : Lean.Expr) : CoreM LcTy := do
  if ty.isErased then return .erased
  let mty ← toMonoType ty
  if mty.isErased then return .erased
  mxImpureTy (← toImpureType mty)

@[noinline] private def mxResultTy (ty : Lean.Expr) (arity : Nat) : CoreM LcTy := do
  let mty ← toMonoType ty
  let rec peel (e : Lean.Expr) : Nat → Lean.Expr
    | 0 => e
    | k + 1 =>
      match e.headBeta with
      | .forallE _ _ b _ => peel (b.instantiate1 anyExpr) k
      | .const ``lcErased _ => erasedExpr
      | other => other
  mxMonoTy (peel mty arity)

@[noinline] private def mxLit : LitValue → LcLit
  | .nat n => .nat n
  | .str s => .str s
  | .uint8 v => .scalar v.toNat
  | .uint16 v => .scalar v.toNat
  | .uint32 v => .scalar v.toNat
  | .uint64 v => .scalar v.toNat
  | .usize v => .scalar v.toNat

@[noinline] private def mxFieldInfo (fi : CtorFieldInfo) : CoreM LcFieldInfo := do
  match fi with
  | .erased => pure .erased
  | .void => pure .void
  | .object i ty => pure (.object i (← mxImpureTy ty))
  | .usize i => pure (.usize i)
  | .scalar sz off ty => pure (.scalar sz off (← mxImpureTy ty))
  | .spilled .. => failCore "LeanLCNF.Mono: spilled (>255 field) constructor unsupported"

@[noinline] private def mxCtorLayout (ctorName : Name) : CoreM LcCtorLayout := do
  let layout ← getCtorLayout ctorName
  let ci := layout.ctorInfo
  let c : LcCtor := {
    name := ci.name.toString, cidx := ci.cidx, size := ci.size,
    usize := ci.usize, ssize := ci.ssize
  }
  pure { ctor := c, fields := ← coreMapM mxFieldInfo layout.fieldInfo.toList }

@[noinline] private def mxStructProj (typeName : Name) (idx : Nat) (pfx : String) :
    CoreM (LcCtor × LcFieldInfo) := do
  match (← getEnv).find? typeName with
  | some (.inductInfo { ctors := [ctorName], .. }) =>
    let layout ← mxCtorLayout ctorName
    match layout.fields[idx]? with
    | some fi => pure (layout.ctor, fi)
    | none => failCore s!"LeanLCNF.Mono: {pfx}proj index {idx} OOB for {typeName}"
  | _ => failCore s!"LeanLCNF.Mono: {pfx}proj on non-structure {typeName}"

@[noinline] private def mxTrivialFieldArg (st : VarRef)
    (args : Array (Lean.Compiler.LCNF.Arg .pure)) (idx : Nat) : CoreM (Option Nat) := do
  match args[idx]? with
  | some (.fvar fv) => pure (some (← mxVar st fv))
  | _ => pure none

@[noinline] private def mxFunLike {P C : Type} (st : VarRef)
    (mkP : VarRef → Param .pure → CoreM P) (go : Code .pure → CoreM C)
    (mk : Nat → List P → LcTy → C → C → C) (d : FunDecl .pure) (k : Code .pure) : CoreM C := do
  pure (mk (← mxVar st d.fvarId) (← coreMapM (mkP st) d.params.toList)
    (← mxResultTy d.type d.params.size) (← go d.value) (← go k))

@[noinline] private def mxAltsGeneric {P C A : Type} (st : VarRef) (tag : String)
    (mkP : VarRef → Param .pure → CoreM P) (go : Code .pure → CoreM C)
    (mkAlt : LcCtorLayout → List P → C → A) (mkDflt : C → A)
    (alts : Array (Alt .pure)) : CoreM (List A) :=
  coreMapM (fun a => do
    match a with
    | .alt ctorName ps k _ =>
      pure (mkAlt (← mxCtorLayout ctorName) (← coreMapM (mkP st) ps.toList) (← go k))
    | .default k => pure (mkDflt (← go k))
    | _ => failCore s!"LeanLCNF.Mono: unexpected impure ctorAlt in {tag} decl") alts.toList

@[noinline] private def mxDeclGeneric {P C D : Type}
    (mkP : VarRef → Param .pure → CoreM P) (go : VarRef → Code .pure → CoreM C)
    (mkD : String → List P → LcTy → C → Bool → D) (d : Decl .pure) : CoreM (Option D) := do
  match d.value with
  | .extern _ => return none
  | .code body =>
    let st ← IO.mkRef ([], 1)
    let ps ← coreMapM (mkP st) d.params.toList
    let rTy ← mxResultTy d.type d.params.size
    return some (mkD d.name.toString ps rTy (← go st body) d.inlineable)

/-! ## 2. `Phase.mono` Extraction (`Decl .pure` at `.mono`) -/

@[noinline] private def mxMonoArg (st : VarRef) (a : Lean.Compiler.LCNF.Arg .pure) :
    CoreM LcArg := do
  match a with
  | .fvar f => pure (.var (← mxVar st f))
  | .erased | .type .. => pure .erased

@[noinline] private def mxMonoParam (st : VarRef) (p : Param .pure) : CoreM LcParam := do
  pure { id := ← mxVar st p.fvarId, ty := ← mxMonoTy p.type, borrow := p.borrow }

@[noinline] private def mxMonoVal (st : VarRef) (v : LetValue .pure) : CoreM LcMonoVal := do
  match v with
  | .lit l => pure (.lit (mxLit l))
  | .erased => pure .erased
  | .fvar f as =>
    if as.isEmpty then pure (.copy (← mxVar st f))
    else pure (.fvar (← mxVar st f) (← coreMapM (mxMonoArg st) as.toList))
  | .proj typeName idx fvarId _ =>
    let x ← mxVar st fvarId
    if let some info ← hasTrivialImpureStructure? typeName then
      if info.fieldIdx == idx then pure (.copy x) else pure .erased
    else
      let (c, fi) ← mxStructProj typeName idx ""
      pure (.proj c fi x)
  | .const declName _ args _ =>
    match (← getEnv).find? declName with
    | some (.ctorInfo ctorVal) =>
      if let some info ← hasTrivialImpureStructure? ctorVal.induct then
        match ← mxTrivialFieldArg st args (ctorVal.numParams + info.fieldIdx) with
        | some v => pure (.copy v)
        | none => pure .erased
      else
        let layout ← mxCtorLayout declName
        let fieldArgs := (args.extract ctorVal.numParams args.size).toList
        pure (.ctor layout (← coreMapM (mxMonoArg st) fieldArgs))
    | _ => pure (.const declName.toString (← coreMapM (mxMonoArg st) args.toList))
  | _ => failCore "LeanLCNF.Mono: unexpected impure LetValue in .mono decl"

private def mxMonoTrivBinds (x fieldIdx idx : Nat) (body : LcMonoCode) :
    List LcParam → LcMonoCode
  | [] => body
  | p :: ps =>
    let acc := mxMonoTrivBinds x fieldIdx (idx + 1) body ps
    if idx == fieldIdx then .let_ p.id p.ty (.copy x) acc
    else .let_ p.id .erased .erased acc

@[noinline] private def mxMonoCases (st : VarRef) (go : Code .pure → CoreM LcMonoCode)
    (cs : Cases .pure) : CoreM LcMonoCode := do
  let x ← mxVar st cs.discr
  if let some info ← hasTrivialImpureStructure? cs.typeName then
    match cs.alts.toList with
    | [.alt _ ps k _] =>
      let mps ← coreMapM (mxMonoParam st) ps.toList
      pure (mxMonoTrivBinds x info.fieldIdx 0 (← go k) mps)
    | _ => failCore s!"LeanLCNF.Mono: malformed trivial-struct cases on {cs.typeName}"
  else
    let rTy ← mxMonoTy cs.resultType
    let alts ← mxAltsGeneric st ".mono" mxMonoParam go LcMonoAlt.alt LcMonoAlt.dflt cs.alts
    pure (.cases x rTy alts)

/-- Convert `Code .pure` at `Phase.mono` to `LcMonoCode`. -/
private partial def mxMonoCode (st : VarRef) (c : Code .pure) : CoreM LcMonoCode := do
  match c with
  | .let d k =>
    pure (.let_ (← mxVar st d.fvarId) (← mxMonoTy d.type)
      (← mxMonoVal st d.value) (← mxMonoCode st k))
  | .fun d k _ => mxFunLike st mxMonoParam (mxMonoCode st) LcMonoCode.fun_ d k
  | .jp d k => mxFunLike st mxMonoParam (mxMonoCode st) LcMonoCode.jp d k
  | .jmp j as => pure (.jmp (← mxVar st j) (← coreMapM (mxMonoArg st) as.toList))
  | .cases cs => mxMonoCases st (mxMonoCode st) cs
  | .return f => pure (.ret (.var (← mxVar st f)))
  | .unreach ty => pure (.unreach (← mxMonoTy ty))
  | _ => failCore "LeanLCNF.Mono: unexpected impure Code in .mono decl"

private partial def mxMonoRefsGo (acc : List String) : LcMonoCode → List String
  | .let_ _ _ (.const g _) k => mxMonoRefsGo (g :: acc) k
  | .let_ _ _ _ k => mxMonoRefsGo acc k
  | .fun_ _ _ _ b k | .jp _ _ _ b k => mxMonoRefsGo (mxMonoRefsGo acc b) k
  | .cases _ _ alts =>
    let rec goAlts (a : List String) : List LcMonoAlt → List String
      | [] => a
      | .alt _ _ b :: rest | .dflt b :: rest => goAlts (mxMonoRefsGo a b) rest
    goAlts acc alts
  | .jmp _ _ | .ret _ | .unreach _ => acc

/-- Synthesize an `LcExtern` signature for an imported / extern callee `nm`. -/
@[noinline] private partial def mxExternSig (nm : Name) : CoreM LcExtern := do
  if let some sig ← getImpureSignature? nm then
    let ps ← coreMapM (fun p => mxImpureTy p.type) sig.params.toList
    return { name := nm.toString, params := ps, retTy := ← mxImpureTy sig.type }
  if let some md ← getDeclAt? nm .mono then
    let ps ← coreMapM (fun p => mxMonoTy p.type) md.params.toList
    return { name := nm.toString, params := ps, retTy := ← mxResultTy md.type md.params.size }
  let mty ← getOtherDeclMonoType nm
  let rec splitArrows (e : Lean.Expr) (acc : List LcTy) : CoreM (List LcTy × LcTy) := do
    match e.headBeta with
    | .forallE _ d b _ => splitArrows (b.instantiate1 anyExpr) ((← mxMonoTy d) :: acc)
    | other => return (acc.reverse, ← mxMonoTy other)
  let (ps, rTy) ← splitArrows mty []
  return { name := nm.toString, params := ps, retTy := rTy }

private def nameMem (nm : Name) : List Name → Bool
  | [] => false
  | x :: xs => if x == nm then true else nameMem nm xs

private def addUnseen (seen : List Name) (acc : List Name) : List String → List Name
  | [] => acc
  | c :: cs =>
    let cn := c.toName
    addUnseen seen (if nameMem cn seen then acc else acc ++ [cn]) cs

/-- Shared transitive BFS reader over Lean 4's `.mono` or `.base` LCNF phase. -/
private partial def readLcLoop {α : Type} (phase : Phase)
    (extract : Decl phase.toPurity → CoreM (Option α)) (refsOf : α → List String)
    (seen : List Name) (decls : List α) (exts : List LcExtern) (snaps : List LcMonoSnap) :
    List Name → CoreM (List α × List LcExtern × List LcMonoSnap)
  | [] => pure (decls.reverse, exts.reverse, snaps.reverse)
  | nm :: rest => do
    if nameMem nm seen then return ← readLcLoop phase extract refsOf seen decls exts snaps rest
    let seen := nm :: seen
    let (found, snaps) ←
      if let some d ← getDeclAt? nm phase then
        if let some ld ← extract d then
          let pp ← ppDecl' d phase
          pure (some ld, { name := nm.toString, pp := toString pp } :: snaps)
        else pure (none, snaps)
      else pure (none, snaps)
    match found with
    | some ld =>
      readLcLoop phase extract refsOf seen (ld :: decls) exts snaps
        (addUnseen seen rest (refsOf ld))
    | none =>
      readLcLoop phase extract refsOf seen decls ((← mxExternSig nm) :: exts) snaps rest

/-! ## 3. `Phase.base` Extraction (`Decl .pure` at `.base`) -/

@[noinline] private def mxBaseArg (st : VarRef) (a : Lean.Compiler.LCNF.Arg .pure) :
    CoreM LcBaseArg := do
  match a with
  | .erased => pure .erased
  | .type .. => pure .type
  | .fvar f => pure (.var (← mxVar st f))

@[noinline] private def mxBaseParam (st : VarRef) (p : Param .pure) : CoreM LcBaseParam := do
  let irrel ← mxIsIrrelevant p.type
  let ty ← if irrel then pure .erased else mxMonoTy p.type
  pure { id := ← mxVar st p.fvarId, ty := ty, isIrrelevant := irrel, borrow := p.borrow }

@[noinline] private def mxErasedMask (declName : Name) (numArgs : Nat) : CoreM (List Bool) := do
  let some md ← getDeclAt? declName .mono | return List.replicate numArgs false
  let rec go (ty : Option Lean.Expr) : Nat → List Bool
    | 0 => []
    | k + 1 =>
      match ty with
      | some (.forallE _ d b _) => d.isErased :: go (some b) k
      | _ => false :: go none k
  return go (some md.type) numArgs

@[noinline] private def mxTrivialBaseInfo? (typeName : Name) : CoreM (Option Nat) := do
  if let some info ← hasTrivialStructure? typeName then return some info.fieldIdx
  if let some info ← hasTrivialImpureStructure? typeName then return some info.fieldIdx
  return none

@[noinline] private def mxBaseConstVal (st : VarRef) (declName : Name)
    (args : Array (Lean.Compiler.LCNF.Arg .pure)) : CoreM LcBaseVal := do
  if declName == ``Nat.zero then pure .natZero
  else if declName == ``Nat.succ then
    match args.toList with
    | [a] => pure (.natSucc (← mxBaseArg st a))
    | _ => failCore "LeanLCNF.Mono: malformed Nat.succ arity in .base"
  else if declName == ``Decidable.isFalse || declName == ``Decidable.isTrue then
    match args.toList with
    | [p, h] =>
      pure (.decidableCtor (declName == ``Decidable.isTrue)
        (← mxBaseArg st p) (← mxBaseArg st h))
    | _ => failCore s!"LeanLCNF.Mono: malformed {declName} arity in .base"
  else if declName == ``Quot.mk then
    match args.toList with
    | [a1, a2, a3] =>
      pure (.quotMk (← mxBaseArg st a1) (← mxBaseArg st a2) (← mxBaseArg st a3))
    | _ => failCore "LeanLCNF.Mono: malformed Quot.mk arity in .base"
  else
    match (← getEnv).find? declName with
    | some (.ctorInfo ctorVal) =>
      if let some fIdx ← mxTrivialBaseInfo? ctorVal.induct then
        match ← mxTrivialFieldArg st args (ctorVal.numParams + fIdx) with
        | some v => pure (.copy v)
        | none => pure .erased
      else
        let layout ← mxCtorLayout declName
        pure (.ctor layout ctorVal.numParams (← coreMapM (mxBaseArg st) args.toList))
    | _ =>
      let mask ← mxErasedMask declName args.size
      pure (.const declName.toString mask (← coreMapM (mxBaseArg st) args.toList))

@[noinline] private def mxBaseVal (st : VarRef) (v : LetValue .pure) : CoreM LcBaseVal := do
  match v with
  | .lit l => pure (.lit (mxLit l))
  | .erased => pure .erased
  | .fvar f as =>
    if as.isEmpty then pure (.copy (← mxVar st f))
    else pure (.fvar (← mxVar st f) (← coreMapM (mxBaseArg st) as.toList))
  | .proj typeName idx fvarId _ =>
    let x ← mxVar st fvarId
    if let some fIdx ← mxTrivialBaseInfo? typeName then
      if fIdx == idx then pure (.copy x) else pure .erased
    else
      let (c, fi) ← mxStructProj typeName idx "base "
      pure (.proj c fi x)
  | .const declName _ args _ => mxBaseConstVal st declName args
  | _ => failCore "LeanLCNF.Mono: unexpected impure LetValue in .base decl"

private def mxBaseTrivBinds (x fieldIdx idx : Nat) (body : LcBaseCode) :
    List LcBaseParam → LcBaseCode
  | [] => body
  | p :: ps =>
    let acc := mxBaseTrivBinds x fieldIdx (idx + 1) body ps
    if idx == fieldIdx then .let_ p.id p.ty p.isIrrelevant (.copy x) acc
    else .let_ p.id .erased true .erased acc

@[noinline] private def mxBaseNatCases (st : VarRef) (go : Code .pure → CoreM LcBaseCode)
    (x : Nat) (rTy : LcTy) (alts : List (Alt .pure)) : CoreM LcBaseCode := do
  let (zCode, spRaw, sCode, swap) ← match alts with
    | [.alt c1 _ k1 _, .alt _ ps2 k2 _] =>
      if c1 == ``Nat.zero && ps2.size == 1 then pure (k1, ps2[0]!, k2, false)
      else failCore "LeanLCNF.Mono: unsupported Nat cases alt order in .base"
    | [.alt c1 ps1 k1 _, .default k2] =>
      if c1 == ``Nat.succ && ps1.size == 1 then pure (k2, ps1[0]!, k1, true)
      else failCore "LeanLCNF.Mono: unsupported Nat default cases in .base"
    | _ => failCore "LeanLCNF.Mono: unsupported Nat cases shape in .base"
  if swap then
    let sp ← mxBaseParam st spRaw
    let sb ← go sCode
    pure (.cases (.natCases x rTy (← go zCode) sp sb))
  else
    pure (.cases (.natCases x rTy (← go zCode) (← mxBaseParam st spRaw) (← go sCode)))

@[noinline] private def mxBaseDecCases (st : VarRef) (go : Code .pure → CoreM LcBaseCode)
    (x : Nat) (rTy : LcTy) (alts : List (Alt .pure)) : CoreM LcBaseCode := do
  let (p1, k1, p2, k2, flip) ← match alts with
    | [.alt c1 ps1 k1 _, .alt _ ps2 k2 _] =>
      if ps1.size == 1 && ps2.size == 1 &&
          (c1 == ``Decidable.isFalse || c1 == ``Decidable.isTrue) then
        pure (ps1[0]!, k1, ps2[0]!, k2, c1 == ``Decidable.isTrue)
      else failCore "LeanLCNF.Mono: unsupported Decidable cases shape in .base"
    | _ => failCore "LeanLCNF.Mono: unsupported Decidable cases count in .base"
  let bp1 ← mxBaseParam st p1
  let bk1 ← go k1
  let bp2 ← mxBaseParam st p2
  let bk2 ← go k2
  pure (.cases (if flip then .decidableCases x rTy bp2 bk2 bp1 bk1
                else .decidableCases x rTy bp1 bk1 bp2 bk2))

@[noinline] private def mxBaseCases (st : VarRef) (go : Code .pure → CoreM LcBaseCode)
    (cs : Cases .pure) : CoreM LcBaseCode := do
  let x ← mxVar st cs.discr
  let rTy ← mxMonoTy cs.resultType
  if cs.typeName == ``Nat then mxBaseNatCases st go x rTy cs.alts.toList
  else if cs.typeName == ``Decidable then mxBaseDecCases st go x rTy cs.alts.toList
  else if let some info ← hasTrivialStructure? cs.typeName then
    match cs.alts.toList with
    | [.alt _ ps k _] =>
      let bps ← coreMapM (mxBaseParam st) ps.toList
      pure (mxBaseTrivBinds x info.fieldIdx 0 (← go k) bps)
    | _ => failCore s!"LeanLCNF.Mono: malformed base trivial cases on {cs.typeName}"
  else
    let alts ← mxAltsGeneric st ".base" mxBaseParam go LcBaseAlt.alt LcBaseAlt.dflt cs.alts
    pure (.cases (.data x rTy alts))

/-- Convert `Code .pure` at `Phase.base` to `LcBaseCode`. -/
private partial def mxBaseCode (st : VarRef) (c : Code .pure) : CoreM LcBaseCode := do
  match c with
  | .let d k =>
    let x ← mxVar st d.fvarId
    let irrel ← mxIsIrrelevant d.type
    let ty ← if irrel then pure .erased else mxMonoTy d.type
    pure (.let_ x ty irrel (← mxBaseVal st d.value) (← mxBaseCode st k))
  | .fun d k _ => mxFunLike st mxBaseParam (mxBaseCode st) LcBaseCode.fun_ d k
  | .jp d k => mxFunLike st mxBaseParam (mxBaseCode st) LcBaseCode.jp d k
  | .jmp j as => pure (.jmp (← mxVar st j) (← coreMapM (mxBaseArg st) as.toList))
  | .cases cs => mxBaseCases st (mxBaseCode st) cs
  | .return f => pure (.ret (.var (← mxVar st f)))
  | .unreach ty => pure (.unreach (← mxMonoTy ty))
  | _ => failCore "LeanLCNF.Mono: unexpected impure Code in .base decl"

private partial def mxBaseRefsGo (acc : List String) : LcBaseCode → List String
  | .let_ _ _ _ (.const g _ _) k => mxBaseRefsGo (g :: acc) k
  | .let_ _ _ _ _ k => mxBaseRefsGo acc k
  | .fun_ _ _ _ b k | .jp _ _ _ b k => mxBaseRefsGo (mxBaseRefsGo acc b) k
  | .cases (.data _ _ alts) =>
    let rec goAlts (a : List String) : List LcBaseAlt → List String
      | [] => a
      | .alt _ _ b :: rest | .dflt b :: rest => goAlts (mxBaseRefsGo a b) rest
    goAlts acc alts
  | .cases (.natCases _ _ zb _ sb) => mxBaseRefsGo (mxBaseRefsGo acc zb) sb
  | .cases (.decidableCases _ _ _ fb _ tb) => mxBaseRefsGo (mxBaseRefsGo acc fb) tb
  | .jmp _ _ | .ret _ | .unreach _ => acc

/-! ## 4. Kernel `Lean.Expr` Encoders & Splicing Commands -/

@[noinline] private def mkLcnfC (s : String) : Lean.Expr :=
  mkConst ((s.splitOn ".").foldl Name.str (`LeanQbe ++ `T ++ `LeanLCNF))

@[noinline] private def mkMonoC (s : String) : Lean.Expr :=
  mkConst ((s.splitOn ".").foldl Name.str (`LeanQbe ++ `T ++ `LeanLCNF ++ `Mono))

@[noinline] private def mkApp5E (f a b c d e : Lean.Expr) : Lean.Expr :=
  mkApp (mkApp4 f a b c d) e

@[noinline] private def mkApp6E (f a b c d e g : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkApp4 f a b c d) e g

@[noinline] private def meMapList {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) (xs : List α) :
    Lean.Expr :=
  let nilE := mkApp (mkConst ``List.nil [.zero]) ty
  let consC := mkConst ``List.cons [.zero]
  let rec go : List α → Lean.Expr
    | [] => nilE
    | x :: rest => mkApp3 consC ty (f x) (go rest)
  go xs

@[noinline] private def meBool (b : Bool) : Lean.Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

@[noinline] private def meTy (t : LcTy) : Lean.Expr :=
  mkLcnfC ("LcTy." ++ match t with
    | .object => "object" | .tobject => "tobject" | .tagged => "tagged"
    | .erased => "erased" | .void => "void" | .uint8 => "uint8"
    | .uint16 => "uint16" | .uint32 => "uint32" | .uint64 => "uint64"
    | .usize => "usize" | .float => "float")

@[noinline] private def meArg : LcArg → Lean.Expr
  | .erased => mkLcnfC "LcArg.erased"
  | .var i => mkApp (mkLcnfC "LcArg.var") (mkNatLit i)

@[noinline] private def meArgs (as : List LcArg) : Lean.Expr :=
  meMapList (mkLcnfC "LcArg") meArg as

@[noinline] private def meLit : LcLit → Lean.Expr
  | .nat n => mkApp (mkLcnfC "LcLit.nat") (mkNatLit n)
  | .str s => mkApp (mkLcnfC "LcLit.str") (mkStrLit s)
  | .scalar n => mkApp (mkLcnfC "LcLit.scalar") (mkNatLit n)

@[noinline] private def meCtor (c : LcCtor) : Lean.Expr :=
  mkApp5E (mkLcnfC "LcCtor.mk") (mkStrLit c.name) (mkNatLit c.cidx) (mkNatLit c.size)
    (mkNatLit c.usize) (mkNatLit c.ssize)

@[noinline] private def meFieldInfo : LcFieldInfo → Lean.Expr
  | .erased => mkMonoC "LcFieldInfo.erased"
  | .void => mkMonoC "LcFieldInfo.void"
  | .object i t => mkApp2 (mkMonoC "LcFieldInfo.object") (mkNatLit i) (meTy t)
  | .usize i => mkApp (mkMonoC "LcFieldInfo.usize") (mkNatLit i)
  | .scalar sz off t =>
    mkApp3 (mkMonoC "LcFieldInfo.scalar") (mkNatLit sz) (mkNatLit off) (meTy t)

@[noinline] private def meCtorLayout (l : LcCtorLayout) : Lean.Expr :=
  mkApp2 (mkMonoC "LcCtorLayout.mk") (meCtor l.ctor)
    (meMapList (mkMonoC "LcFieldInfo") meFieldInfo l.fields)

@[noinline] private def meParam (p : LcParam) : Lean.Expr :=
  mkApp3 (mkLcnfC "LcParam.mk") (mkNatLit p.id) (meTy p.ty) (meBool p.borrow)

@[noinline] private def meParams (ps : List LcParam) : Lean.Expr :=
  meMapList (mkLcnfC "LcParam") meParam ps

@[noinline] private def meMonoVal : LcMonoVal → Lean.Expr
  | .lit l => mkApp (mkMonoC "LcMonoVal.lit") (meLit l)
  | .erased => mkMonoC "LcMonoVal.erased"
  | .copy x => mkApp (mkMonoC "LcMonoVal.copy") (mkNatLit x)
  | .ctor l as => mkApp2 (mkMonoC "LcMonoVal.ctor") (meCtorLayout l) (meArgs as)
  | .proj c f x => mkApp3 (mkMonoC "LcMonoVal.proj") (meCtor c) (meFieldInfo f) (mkNatLit x)
  | .const f as => mkApp2 (mkMonoC "LcMonoVal.const") (mkStrLit f) (meArgs as)
  | .fvar f as => mkApp2 (mkMonoC "LcMonoVal.fvar") (mkNatLit f) (meArgs as)
  | .box t x => mkApp2 (mkMonoC "LcMonoVal.box") (meTy t) (mkNatLit x)
  | .unbox x => mkApp (mkMonoC "LcMonoVal.unbox") (mkNatLit x)

private partial def meMonoCode : LcMonoCode → Lean.Expr
  | .let_ x t v k =>
    mkApp4 (mkMonoC "LcMonoCode.let_") (mkNatLit x) (meTy t) (meMonoVal v) (meMonoCode k)
  | .fun_ f ps r b k =>
    mkApp5E (mkMonoC "LcMonoCode.fun_") (mkNatLit f) (meParams ps) (meTy r)
      (meMonoCode b) (meMonoCode k)
  | .jp j ps r b k =>
    mkApp5E (mkMonoC "LcMonoCode.jp") (mkNatLit j) (meParams ps) (meTy r)
      (meMonoCode b) (meMonoCode k)
  | .jmp j as => mkApp2 (mkMonoC "LcMonoCode.jmp") (mkNatLit j) (meArgs as)
  | .cases x r alts =>
    mkApp3 (mkMonoC "LcMonoCode.cases") (mkNatLit x) (meTy r)
      (meMapList (mkMonoC "LcMonoAlt") (fun
        | .alt l ps b => mkApp3 (mkMonoC "LcMonoAlt.alt") (meCtorLayout l) (meParams ps)
            (meMonoCode b)
        | .dflt b => mkApp (mkMonoC "LcMonoAlt.dflt") (meMonoCode b)) alts)
  | .ret a => mkApp (mkMonoC "LcMonoCode.ret") (meArg a)
  | .unreach t => mkApp (mkMonoC "LcMonoCode.unreach") (meTy t)

@[noinline] private def meMonoDecl (d : LcMonoDecl) : Lean.Expr :=
  mkApp5E (mkMonoC "LcMonoDecl.mk") (mkStrLit d.name) (meParams d.params) (meTy d.retTy)
    (meMonoCode d.body) (meBool d.inline)

@[noinline] private def meExtern (e : LcExtern) : Lean.Expr :=
  mkApp3 (mkLcnfC "LcExtern.mk") (mkStrLit e.name)
    (meMapList (mkLcnfC "LcTy") meTy e.params) (meTy e.retTy)

@[noinline] private def meMonoSnap (s : LcMonoSnap) : Lean.Expr :=
  mkApp2 (mkMonoC "LcMonoSnap.mk") (mkStrLit s.name) (mkStrLit s.pp)

@[noinline] private def meBaseArg : LcBaseArg → Lean.Expr
  | .erased => mkMonoC "LcBaseArg.erased"
  | .type => mkMonoC "LcBaseArg.type"
  | .var i => mkApp (mkMonoC "LcBaseArg.var") (mkNatLit i)

@[noinline] private def meBaseArgs (as : List LcBaseArg) : Lean.Expr :=
  meMapList (mkMonoC "LcBaseArg") meBaseArg as

@[noinline] private def meBaseParam (p : LcBaseParam) : Lean.Expr :=
  mkApp4 (mkMonoC "LcBaseParam.mk") (mkNatLit p.id) (meTy p.ty)
    (meBool p.isIrrelevant) (meBool p.borrow)

@[noinline] private def meBaseParams (ps : List LcBaseParam) : Lean.Expr :=
  meMapList (mkMonoC "LcBaseParam") meBaseParam ps

@[noinline] private def meBaseVal : LcBaseVal → Lean.Expr
  | .lit l => mkApp (mkMonoC "LcBaseVal.lit") (meLit l)
  | .erased => mkMonoC "LcBaseVal.erased"
  | .copy x => mkApp (mkMonoC "LcBaseVal.copy") (mkNatLit x)
  | .natZero => mkMonoC "LcBaseVal.natZero"
  | .natSucc a => mkApp (mkMonoC "LcBaseVal.natSucc") (meBaseArg a)
  | .decidableCtor b a1 a2 =>
    mkApp3 (mkMonoC "LcBaseVal.decidableCtor") (meBool b) (meBaseArg a1) (meBaseArg a2)
  | .quotMk a1 a2 a3 =>
    mkApp3 (mkMonoC "LcBaseVal.quotMk") (meBaseArg a1) (meBaseArg a2) (meBaseArg a3)
  | .ctor l n as =>
    mkApp3 (mkMonoC "LcBaseVal.ctor") (meCtorLayout l) (mkNatLit n) (meBaseArgs as)
  | .proj c f x => mkApp3 (mkMonoC "LcBaseVal.proj") (meCtor c) (meFieldInfo f) (mkNatLit x)
  | .const f mask as =>
    mkApp3 (mkMonoC "LcBaseVal.const") (mkStrLit f)
      (meMapList (mkConst ``Bool) meBool mask) (meBaseArgs as)
  | .fvar f as => mkApp2 (mkMonoC "LcBaseVal.fvar") (mkNatLit f) (meBaseArgs as)

private partial def meBaseCode : LcBaseCode → Lean.Expr
  | .let_ x t ir v k =>
    mkApp5E (mkMonoC "LcBaseCode.let_") (mkNatLit x) (meTy t) (meBool ir)
      (meBaseVal v) (meBaseCode k)
  | .fun_ f ps r b k =>
    mkApp5E (mkMonoC "LcBaseCode.fun_") (mkNatLit f) (meBaseParams ps) (meTy r)
      (meBaseCode b) (meBaseCode k)
  | .jp j ps r b k =>
    mkApp5E (mkMonoC "LcBaseCode.jp") (mkNatLit j) (meBaseParams ps) (meTy r)
      (meBaseCode b) (meBaseCode k)
  | .jmp j as => mkApp2 (mkMonoC "LcBaseCode.jmp") (mkNatLit j) (meBaseArgs as)
  | .cases cs =>
    let eCs := match cs with
      | .data x r alts =>
        mkApp3 (mkMonoC "LcBaseCases.data") (mkNatLit x) (meTy r)
          (meMapList (mkMonoC "LcBaseAlt") (fun
            | .alt l ps b =>
              mkApp3 (mkMonoC "LcBaseAlt.alt") (meCtorLayout l) (meBaseParams ps) (meBaseCode b)
            | .dflt b => mkApp (mkMonoC "LcBaseAlt.dflt") (meBaseCode b)) alts)
      | .natCases x r zb sp sb =>
        mkApp5E (mkMonoC "LcBaseCases.natCases") (mkNatLit x) (meTy r) (meBaseCode zb)
          (meBaseParam sp) (meBaseCode sb)
      | .decidableCases x r fp fb tp tb =>
        mkApp6E (mkMonoC "LcBaseCases.decidableCases") (mkNatLit x) (meTy r) (meBaseParam fp)
          (meBaseCode fb) (meBaseParam tp) (meBaseCode tb)
    mkApp (mkMonoC "LcBaseCode.cases") eCs
  | .ret a => mkApp (mkMonoC "LcBaseCode.ret") (meBaseArg a)
  | .unreach t => mkApp (mkMonoC "LcBaseCode.unreach") (meTy t)

@[noinline] private def meBaseDecl (d : LcBaseDecl) : Lean.Expr :=
  mkApp5E (mkMonoC "LcBaseDecl.mk") (mkStrLit d.name) (meBaseParams d.params) (meTy d.retTy)
    (meBaseCode d.body) (meBool d.inline)

/-- Add a closed, exposed, compiled definition `nm : ty := val` into the kernel environment. -/
@[noinline] private def addMonoConst (nm : Name) (ty val : Lean.Expr) : CoreM Unit := do
  let decl := .defnDecl {
    name := nm, levelParams := [], type := ty, value := val
    hints := .regular 0, safety := .safe }
  addDecl decl (forceExpose := true)
  compileDecl decl

@[noinline] private def addMonoList {α : Type} (fullNm : Name) (pfx : String) (ty : Lean.Expr)
    (enc : α → Lean.Expr) (i : Nat) : List α → CoreM (List Lean.Expr)
  | [] => pure []
  | x :: xs => do
    let nm := fullNm.str s!"{pfx}{i}"
    addMonoConst nm ty (enc x)
    pure (mkConst nm :: (← addMonoList fullNm pfx ty enc (i + 1) xs))

open Elab Command in
/-- Shared command-elaborator body splicing an extracted `LcMonoModule` or `LcBaseModule`. -/
@[noinline] private def elabExtractedMod {α : Type} (modId : TSyntax `ident)
    (roots : Syntax.TSepArray `ident ",") (phase : Phase)
    (extract : Decl phase.toPurity → CoreM (Option α)) (refsOf : α → List String)
    (modTyS modMkS declTyS : String) (encDecl : α → Lean.Expr) : CommandElabM Unit := do
  let fullNm := (← getCurrNamespace) ++ modId.getId
  let rootSyns := roots.getElems.toList
  liftCoreM do
    let rs ← coreMapM (fun r => Lean.realizeGlobalConstNoOverload r.raw) rootSyns
    let (mDecls, mExts, mSnaps) ← readLcLoop phase extract refsOf [] [] [] [] rs
    let declTy := mkMonoC declTyS
    let snapTy := mkMonoC "LcMonoSnap"
    let dNames ← addMonoList fullNm "d" declTy encDecl 0 mDecls
    let sNames ← addMonoList fullNm "s" snapTy meMonoSnap 0 mSnaps
    let val := mkApp5E (mkMonoC modMkS) (mkStrLit modId.getId.toString)
      (meMapList (mkConst ``String) (fun n => mkStrLit n.toString) rs)
      (meMapList declTy id dNames)
      (meMapList (mkLcnfC "LcExtern") meExtern mExts)
      (meMapList snapTy id sNames)
    addMonoConst fullNm (mkMonoC modTyS) val
    enableRealizationsForConst fullNm

end

public meta section
open Lean Elab Command in
/-- `lcnf_mono_of_lean! m [f, g, ...]` defines `m : LcMonoModule` from Lean 4's real `Phase.mono`
(`getDeclAt? nm .mono`) LCNF of `roots` and their transitive callees. -/
elab "lcnf_mono_of_lean! " modId:ident "[" roots:ident,* "]" : command =>
  elabExtractedMod modId roots .mono
    (mxDeclGeneric mxMonoParam mxMonoCode LcMonoDecl.mk)
    (fun d => (mxMonoRefsGo [] d.body).reverse)
    "LcMonoModule" "LcMonoModule.mk" "LcMonoDecl" meMonoDecl

open Lean Elab Command in
/-- `lcnf_base_of_lean! m [f, g, ...]` defines `m : LcBaseModule` from Lean 4's real `Phase.base`
(`getDeclAt? nm .base`) LCNF of `roots` and their transitive callees. -/
elab "lcnf_base_of_lean! " modId:ident "[" roots:ident,* "]" : command =>
  elabExtractedMod modId roots .base
    (mxDeclGeneric mxBaseParam mxBaseCode LcBaseDecl.mk)
    (fun d => (mxBaseRefsGo [] d.body).reverse)
    "LcBaseModule" "LcBaseModule.mk" "LcBaseDecl" meBaseDecl
end

end LeanQbe.T.LeanLCNF.Mono
