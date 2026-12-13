/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Sem.Perceus

/-!
# Verified Perceus Borrow Inference & Reference-Counting Insertion (`Perceus.InsertRC`)

Implements a total, kernel-reducible Perceus reference-counting synthesis pass over impure
`LeanLCNF` (`LcModule`):
1. `stripCodeRC` / `stripModuleRC`: strips pre-existing `.inc`/`.dec` instructions so the pass
   operates uniformly on raw Pre-RC `LcCode` and idempotently re-synthesizes RC after passes
   such as `expandResetReuse`.
2. `inferBorrowModule`: untrusted borrow-inference pre-pass upgrading unannotated parameter
   `LcParam.borrow` flags to `true` when parameters are only inspected in read-only positions,
   while normalizing local join-point parameters for Tier-H `argsBorrowFromExt` compliance.
3. `insertCodeRC` / `synthesizeModuleRC`: forward-`RcCtx` + backward-liveness Perceus RC
   synthesizer handling first-order calls, extern primitives (`primRcSig`), projections with
   parent-borrow backing, `cases` scalar-branch & `isShared` exclusivity refinement, FBIP
   in-place mutations (`oset`, `uset`, `sset`, `setTag`, `del`), and join-point (`jp`/`jmp`)
   ownership alignment.
4. `insertRC`: runs `synthesizeModuleRC` and validates the synthesized module against `RcCheck`
   and `perceusModWf`, with unconditional `PWp` / `PModuleOk` / `PModuleOkIdx` preservation
   proved by structural induction.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Perceus

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

@[expose] public section

/-! ## 1. Stripping Pre-Existing `inc` / `dec` Annotations -/

mutual
/-- Remove all `.inc` and `.dec` instructions from `LcCode`, preserving `.del` and all
computational / mutation constructs. -/
def stripCodeRC : LcCode → LcCode
  | .let_ x ty v k => .let_ x ty v (stripCodeRC k)
  | .jp j ps body k => .jp j ps (stripCodeRC body) (stripCodeRC k)
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (stripAltsRC alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (stripCodeRC k)
  | .uset x i y k => .uset x i y (stripCodeRC k)
  | .sset x n off y ty k => .sset x n off y ty (stripCodeRC k)
  | .setTag x cidx k => .setTag x cidx (stripCodeRC k)
  | .inc _ _ _ k => stripCodeRC k
  | .dec _ _ _ k => stripCodeRC k
  | .del x k => .del x (stripCodeRC k)

/-- Strip `.inc` and `.dec` across `cases` alternatives. -/
def stripAltsRC : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, stripCodeRC b) :: stripAltsRC rest
end

/-- Strip `.inc`/`.dec` from a single declaration. -/
def stripDeclRC (d : LcDecl) : LcDecl :=
  { d with body := stripCodeRC d.body }

/-- Strip `.inc`/`.dec` across all declarations in `m`. -/
def stripModuleRC (m : LcModule) : LcModule :=
  { m with decls := m.decls.map stripDeclRC }

/-! ## 2. Borrow Inference & Join-Point Borrow Normalization -/

/-- Normalize join-point parameters so RC-managed parameters are passed owned (`borrow = false`),
matching `Perceus1.argsBorrowFromExt` at every `.jmp` site while preserving `p.id` and `p.ty`. -/
def normJpParam (p : LcParam) : LcParam :=
  { p with borrow := false }

mutual
/-- Normalize join-point parameter borrow flags throughout `LcCode`. -/
def normJpBorrowsCode : LcCode → LcCode
  | .let_ x ty v k => .let_ x ty v (normJpBorrowsCode k)
  | .jp j ps body k =>
    .jp j (ps.map normJpParam) (normJpBorrowsCode body) (normJpBorrowsCode k)
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (normJpBorrowsAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (normJpBorrowsCode k)
  | .uset x i y k => .uset x i y (normJpBorrowsCode k)
  | .sset x n off y ty k => .sset x n off y ty (normJpBorrowsCode k)
  | .setTag x cidx k => .setTag x cidx (normJpBorrowsCode k)
  | .inc x n chk k => .inc x n chk (normJpBorrowsCode k)
  | .dec x n chk k => .dec x n chk (normJpBorrowsCode k)
  | .del x k => .del x (normJpBorrowsCode k)

/-- Normalize join-point parameter borrow flags across `cases` alternatives. -/
def normJpBorrowsAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, normJpBorrowsCode b) :: normJpBorrowsAlts rest
end

/-- Check whether `as` passes `.var x` in any owned (`borrow = false`) argument slot. -/
def argsConsumeVar (as : List LcArg) (borrows : List Bool) (x : Nat) : Bool :=
  match as, borrows with
  | [], _ => false
  | a :: restA, [] => (a == .var x) || argsConsumeVar restA [] x
  | a :: restA, b :: restB =>
    (!b && (a == .var x)) || argsConsumeVar restA restB x

/-- Look up parameter borrow conventions (`true` = borrowed) for a direct call `fap f as`. -/
def calleeBorrows (sigs : List (String × List Bool)) (f : String) (arity : Nat) : List Bool :=
  match sigs.find? (·.1 == f) with
  | some (_, bs) =>
    if bs.length == arity then bs else List.replicate arity false
  | none =>
    match primRcSig f arity with
    | some (bs, _) => bs
    | none => List.replicate arity false

/-- True if `LcVal` consumes `x` as an owned value or inspects `x`'s uniqueness (`isShared`). -/
def valNeedsOwnedVar (sigs : List (String × List Bool)) (x : Nat) : LcVal → Bool
  | .lit _ | .erased | .oproj _ _ | .uproj _ _ | .sproj _ _ _ | .box _ _ | .unbox _ => false
  | .isShared y => y == x
  | .reset _ y => y == x
  | .ctor ci as => !ci.isScalar && as.contains (.var x)
  | .reuse tok ci _ as => tok == x || (!ci.isScalar && as.contains (.var x))
  | .pap _ as => as.contains (.var x)
  | .ap f as => f == x || as.contains (.var x)
  | .fap f as =>
    let bs := calleeBorrows sigs f as.length
    argsConsumeVar as bs x ||
      ((f == "Array.get!InternalBorrowed" || f == "Array.getInternalBorrowed" ||
        f == "Array.ugetBorrowed") && as.contains (.var x))

mutual
/-- True if `code` requires variable `x` (or any projection derived from `x` that escapes via
return) to be owned rather than caller-borrowed. -/
def codeNeedsOwnedVar (sigs : List (String × List Bool)) (retNeedsRc : Bool)
    (projVars : List Nat) (x : Nat) : LcCode → Bool
  | .let_ z _ v k =>
    let isProjFromX := match v with
      | .oproj _ src => src == x || projVars.contains src
      | _ => false
    let projVars' :=
      if isProjFromX then z :: projVars else projVars.filter (· != z)
    valNeedsOwnedVar sigs x v ||
      (if z == x then false else codeNeedsOwnedVar sigs retNeedsRc projVars' x k)
  | .jp _ ps body k =>
    let shadowed := (ps.map (·.id)).contains x
    codeNeedsOwnedVar sigs retNeedsRc projVars x k ||
      (!shadowed && codeNeedsOwnedVar sigs retNeedsRc projVars x body)
  | .jmp _ as => as.contains (.var x)
  | .cases _ alts => altsNeedOwnedVar sigs retNeedsRc projVars x alts
  | .ret a =>
    retNeedsRc && (a == .var x)
  | .unreach => false
  | .oset tgt _ y k =>
    tgt == x || y == .var x || codeNeedsOwnedVar sigs retNeedsRc projVars x k
  | .uset tgt _ _ k | .sset tgt _ _ _ _ k | .setTag tgt _ k | .del tgt k =>
    tgt == x || codeNeedsOwnedVar sigs retNeedsRc projVars x k
  | .inc y _ _ k | .dec y _ _ k =>
    y == x || codeNeedsOwnedVar sigs retNeedsRc projVars x k

/-- `codeNeedsOwnedVar` across `cases` alternatives. -/
def altsNeedOwnedVar (sigs : List (String × List Bool)) (retNeedsRc : Bool)
    (projVars : List Nat) (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest =>
    codeNeedsOwnedVar sigs retNeedsRc projVars x b ||
      altsNeedOwnedVar sigs retNeedsRc projVars x rest
end

/-- One round of module-wide borrow inference: upgrades non-scalar `borrow = false` parameters
that are never consumed or mutated in `d.body` to `borrow = true`. -/
def inferBorrowRound (m : LcModule) : LcModule :=
  let sigs := m.decls.map fun d => (d.name, d.params.map (·.borrow))
  let decls' := m.decls.map fun d =>
    let isClosedConst := d.params.isEmpty && !d.retTy.isScalar
    if isClosedConst then d
    else
      let ps' := d.params.map fun p =>
        if p.borrow then p
        else if !p.ty.needsRc then p
        else if !codeNeedsOwnedVar sigs d.retTy.needsRc [] p.id d.body then
          { p with borrow := true }
        else p
      { d with params := ps' }
  { m with decls := decls' }

/-- Normalize join-point borrows and run two rounds of bottom-up borrow inference. -/
def inferBorrowModule (m : LcModule) (enableInfer : Bool := true) : LcModule :=
  let mNorm : LcModule :=
    { m with decls := m.decls.map fun d => { d with body := normJpBorrowsCode d.body } }
  if enableInfer then inferBorrowRound (inferBorrowRound mNorm) else mNorm

/-! ## 3. Liveness Analysis & Perceus Reference-Counting Synthesis -/

/-- Enclosing join-point liveness descriptor `(jpId, params, liveOuterScopeIds)`. -/
structure JpLiveInfo where
  id : Nat
  params : List LcParam
  scopeIds : List Nat
  keepIds : List Nat
  deriving Repr, Inhabited

/-- Extract variable IDs referenced by a list of `LcArg`s. -/
def argsVars : List LcArg → List Nat
  | [] => []
  | .erased :: rest => argsVars rest
  | .var x :: rest => x :: argsVars rest

/-- Extract all variable IDs referenced by an `LcVal`. -/
def valVars : LcVal → List Nat
  | .lit _ | .erased => []
  | .ap f as => f :: argsVars as
  | .ctor _ as | .fap _ as | .pap _ as => argsVars as
  | .oproj _ x | .uproj _ x | .sproj _ _ x | .reset _ x
  | .box _ x | .unbox x | .isShared x => [x]
  | .reuse tok _ _ as => tok :: argsVars as

mutual
/-- Collect all free variable IDs referenced in `code`, accounting for outer variables kept live
across jumps to enclosing join points in `jps`. -/
def freeVarsCode (jps : List JpLiveInfo) : LcCode → List Nat
  | .let_ x _ v k =>
    valVars v ++ (freeVarsCode jps k).filter (· != x)
  | .jp j ps body k =>
    let pIds := ps.map (·.id)
    let bodyFree := (freeVarsCode jps body).filter fun u => !pIds.contains u
    let jInfo : JpLiveInfo := { id := j, params := ps, scopeIds := [], keepIds := bodyFree }
    freeVarsCode (jInfo :: jps) k
  | .jmp j as =>
    let jpKeep := match jps.find? (·.id == j) with
      | some info => info.keepIds
      | none => []
    argsVars as ++ jpKeep
  | .cases x alts => x :: freeVarsAlts jps alts
  | .ret a => argsVars [a]
  | .unreach => []
  | .oset x _ y k => x :: argsVars [y] ++ freeVarsCode jps k
  | .uset x _ y k | .sset x _ _ y _ k => x :: y :: freeVarsCode jps k
  | .setTag x _ k | .inc x _ _ k | .dec x _ _ k | .del x k => x :: freeVarsCode jps k

/-- `freeVarsCode` across `cases` alternatives. -/
def freeVarsAlts (jps : List JpLiveInfo) : List (LcPat × LcCode) → List Nat
  | [] => []
  | (_, b) :: rest => freeVarsCode jps b ++ freeVarsAlts jps rest
end

/-- True if `w` is directly in `rawLive` or backs an un-promoted borrowed projection `c`
(`c.parent? == some w && c.owned == 0`) that is in `rawLive`. -/
def needsVarFor (ctx : RcCtx) (rawLive : List Nat) (w : Nat) : Bool :=
  rawLive.contains w ||
    ctx.vars.any fun c => c.parent? == some w && c.owned == 0 && rawLive.contains c.id

/-- Partition argument list `as` according to `borrows` (`true` = borrowed read, `false` = owned
consumption), returning `(ownedVarIds, borrowedVarIds)`. -/
def splitArgUses : List LcArg → List Bool → List Nat × List Nat
  | [], _ => ([], [])
  | .erased :: as, [] => splitArgUses as []
  | .erased :: as, _ :: bs => splitArgUses as bs
  | .var x :: as, [] =>
    let (ow, br) := splitArgUses as []
    (x :: ow, br)
  | .var x :: as, b :: bs =>
    let (ow, br) := splitArgUses as bs
    if b then (ow, x :: br) else (x :: ow, br)

/-- Compute `(ownedVarIds, readOnlyVarIds)` for an `LcVal` under module signatures `env`. -/
def valStepUses (env : RcModEnv) : LcVal → List Nat × List Nat
  | .lit _ | .erased => ([], [])
  | .ctor ci as =>
    if ci.isScalar then ([], []) else (argsVars as, [])
  | .oproj _ y | .uproj _ y | .sproj _ _ y | .box _ y | .unbox y | .isShared y =>
    ([], [y])
  | .reset _ y => ([y], [])
  | .reuse tok ci _ as =>
    if ci.isScalar then ([tok], []) else (tok :: argsVars as, [])
  | .pap _ as => (argsVars as, [])
  | .ap f as => (f :: argsVars as, [])
  | .fap f as =>
    match env.decls.find? (·.1 == f) with
    | some (_, borrows, _, _, isConst) =>
      if isConst && as.isEmpty then ([], [])
      else splitArgUses as borrows
    | none =>
      match primRcSig f as.length with
      | some (borrows, _) => splitArgUses as borrows
      | none => (argsVars as, [])

/-- Whether `.inc`/`.dec` on a variable of type `ty` requires a runtime tag check. -/
def rcNeedsCheck (ty : LcTy) : Bool :=
  ty != .object

/-- Prepend `.inc x n chk` (when `n > 0` and variable needs RC) and update `ctx`. -/
def applyIncVar (ctx : RcCtx) (x n : Nat) : RcCtx × (LcCode → LcCode) :=
  if n == 0 then (ctx, id)
  else match ctx.get? x with
    | none => (ctx, id)
    | some v =>
      if v.noRc || v.persistent || !v.isLive then (ctx, id)
      else
        let v' : RcVar := { v with owned := v.owned + n, excl := false }
        (ctx.put v', fun k => .inc x n (rcNeedsCheck v.ty) k)

/-- Prepend `.dec x n chk` (when `n > 0` and variable holds owned tokens) and update `ctx`. -/
def applyDecVar (ctx : RcCtx) (x n : Nat) : RcCtx × (LcCode → LcCode) :=
  if n == 0 then (ctx, id)
  else match ctx.get? x with
    | none => (ctx, id)
    | some v =>
      if v.noRc || v.persistent || v.owned < n then (ctx, id)
      else match ctx.consumeVar x n with
        | .ok ctx' => (ctx', fun k => .dec x n (rcNeedsCheck v.ty) k)
        | .error _ => (ctx, id)

/-- Drop all owned variables in `ctx` that are no longer needed for `rawLive` (and not protected
by `keepIds`). -/
def dropDeadOwned (ctx : RcCtx) (rawLive : List Nat) (keepIds : List Nat := []) :
    RcCtx × (LcCode → LcCode) :=
  ctx.vars.foldl
    (fun (curCtx, wrap) v =>
      if v.noRc || v.persistent || v.owned == 0 then (curCtx, wrap)
      else if keepIds.contains v.id || needsVarFor curCtx rawLive v.id then (curCtx, wrap)
      else
        let (nextCtx, decF) := applyDecVar curCtx v.id v.owned
        (nextCtx, fun k => wrap (decF k)))
    (ctx, id)

/-- Prepare `ctx` right before executing a step with `(ownedUses, readUses)` followed by `rawAfter`:
1. If any variable `p` is an active non-exclusive `isShared` target (`!p.excl`) that is no longer
   directly used in this step or `rawAfter`, promote any live borrowed children of `p` so `p` can
   be dropped immediately (clearing `sharedPreds` before slow-path calls).
2. Emit `.inc` for every variable whose required owned count (`needOwned + keepAfter`) exceeds
   its current `v.owned`.
3. Eagerly `.dec` any owned variable that has zero remaining direct or borrow-backing duties in
   both the current step and `rawAfter`. -/
def prepareStepRC (ctx : RcCtx) (ownedUses readUses rawAfter : List Nat)
    (extraKeep : List Nat := []) : RcCtx × (LcCode → LcCode) :=
  let stepAll := ownedUses ++ readUses
  -- 1. Promote children of dead non-exclusive `sharedPreds` targets so the parent can drop early.
  let deadSharedParents : List Nat :=
    (ctx.sharedPreds.map Prod.snd).filter fun p =>
      !stepAll.contains p && !rawAfter.contains p &&
      match ctx.get? p with
      | some vp => !vp.noRc && !vp.persistent && vp.owned > 0 && !vp.excl
      | none => false
  let (ctx1, wrap1) :=
    ctx.vars.foldl
      (fun (cAcc, wAcc) v =>
        match v.parent? with
        | some p =>
          if deadSharedParents.contains p && v.owned == 0 && !v.noRc && !v.persistent &&
              (readUses.contains v.id || rawAfter.contains v.id) then
            let (c', f') := applyIncVar cAcc v.id 1
            (c', fun k => wAcc (f' k))
          else (cAcc, wAcc)
        | none => (cAcc, wAcc))
      (ctx, id)
  -- 2. Emit required `.inc`s for `ownedUses` + surviving ownership.
  let needBorrowSurvive (w : Nat) : Bool :=
    readUses.contains w ||
      ctx1.vars.any fun c => c.parent? == some w && c.owned == 0 && readUses.contains c.id
  let (ctx2, wrap2) :=
    ctx1.vars.foldl
      (fun (cAcc, wAcc) v =>
        if v.noRc || v.persistent || !v.isLive then (cAcc, wAcc)
        else
          let need := ownedUses.count v.id
          let keep :=
            if v.owned > 0 &&
                (extraKeep.contains v.id || needsVarFor ctx1 rawAfter v.id ||
                  (need > 0 && needBorrowSurvive v.id)) then 1
            else 0
          let total := need + keep
          if total > v.owned then
            let (c', f') := applyIncVar cAcc v.id (total - v.owned)
            (c', fun k => wAcc (f' k))
          else (cAcc, wAcc))
      (ctx1, wrap1)
  -- 3. Eagerly `.dec` variables neither used in this step nor needed in `rawAfter`.
  let (ctx3, wrap3) :=
    ctx2.vars.foldl
      (fun (cAcc, wAcc) v =>
        if v.noRc || v.persistent || v.owned == 0 then (cAcc, wAcc)
        else if extraKeep.contains v.id || stepAll.contains v.id ||
            needBorrowSurvive v.id || needsVarFor cAcc rawAfter v.id then
          (cAcc, wAcc)
        else
          let (c', f') := applyDecVar cAcc v.id v.owned
          (c', fun k => wAcc (f' k)))
      (ctx2, wrap2)
  (ctx3, wrap3)

mutual
/-- Synthesize Perceus `.inc`/`.dec` instructions over a stripped `LcCode` tree, maintaining the
forward ownership context `ctx` in lockstep with `RcCheck`. -/
def insertCodeRC (env : RcModEnv) (retTy : LcTy) (jps : List JpLiveInfo)
    (ctx : RcCtx) : LcCode → LcCode
  | .let_ x ty v k =>
    let rawK := (freeVarsCode jps k).filter (· != x)
    let (ownedU, readU) := valStepUses env v
    let (ctxPre, wrapPre) := prepareStepRC ctx ownedU readU rawK
    let ctxPost := match checkVal env ctxPre x ty v with
      | .ok c => c
      | .error _ => ctxPre.bindOwned x ty
    let rawFullK := freeVarsCode jps k
    let (ctxK, wrapPost) := dropDeadOwned ctxPost rawFullK
    wrapPre (.let_ x ty v (wrapPost (insertCodeRC env retTy jps ctxK k)))
  | .jp j ps body k =>
    let scopeIds := ctx.vars.map (·.id)
    let pIds := ps.map (·.id)
    let rawBody := (freeVarsCode jps body).filter fun u => !pIds.contains u
    let keepIds := scopeIds.filter fun w =>
      match ctx.get? w with
      | some vw =>
        if vw.noRc || vw.persistent then false
        else if vw.owned > 0 then needsVarFor ctx rawBody w
        else rawBody.contains w
      | none => false
    let ownedKeepIds := keepIds.filter fun w =>
      match ctx.get? w with
      | some vw => !vw.noRc && !vw.persistent && vw.owned > 0
      | none => false
    let jInfo : JpLiveInfo := { id := j, params := ps, scopeIds, keepIds }
    let k' := insertCodeRC env retTy (jInfo :: jps) ctx k
    let baseVars := ctx.vars.map fun v =>
      if v.noRc || v.persistent then v
      else if ownedKeepIds.contains v.id then
        { v with owned := 1, excl := false, resetTok := false }
      else
        let bOk := v.borrowed && keepIds.contains v.id &&
          match v.parent? with
          | none => true
          | some p => ownedKeepIds.contains p
        { v with owned := 0, borrowed := bOk,
                 parent? := if bOk then v.parent? else none,
                 excl := false, resetTok := false }
    let baseCtx : RcCtx := { vars := baseVars, sharedPreds := [] }
    let bodyEntryCtx := baseCtx.bindParams ps
    let (bodyCtx0, wrapBodyEntry) := dropDeadOwned bodyEntryCtx (freeVarsCode jps body)
    let body' := wrapBodyEntry (insertCodeRC env retTy jps bodyCtx0 body)
    .jp j ps body' k'
  | .jmp j as =>
    match jps.find? (·.id == j) with
    | none => .jmp j as
    | some info =>
      let borrows := info.params.map (·.borrow)
      let (ownedU, readU) := splitArgUses as borrows
      let ownedKeepIds := info.keepIds.filter fun w =>
        match ctx.get? w with
        | some vw => !vw.noRc && !vw.persistent && vw.owned > 0
        | none => false
      let (ctxPre, wrapPre) := prepareStepRC ctx ownedU readU info.keepIds ownedKeepIds
      let ctxAfterArgs := match ctxPre.applyArgs as borrows with
        | .ok c => c
        | .error _ => ctxPre
      let (_, wrapClean) := dropDeadOwned ctxAfterArgs info.keepIds ownedKeepIds
      wrapPre (wrapClean (.jmp j as))
  | .cases x alts =>
    let rawAlts := freeVarsAlts jps alts
    let (ctxPre, wrapPre) := prepareStepRC ctx [] [x] rawAlts
    let target? := (ctxPre.sharedPreds.find? (·.1 == x)).map Prod.snd
    wrapPre (.cases x (insertAltsRC env retTy jps ctxPre x target? alts))
  | .ret a =>
    let (ownedU, readU) :=
      if retTy.needsRc then (argsVars [a], []) else ([], argsVars [a])
    let (ctxPre, wrapPre) := prepareStepRC ctx ownedU readU []
    let ctxAfter :=
      if retTy.needsRc then
        match ctxPre.consumeArg a with
        | .ok c => c
        | .error _ => ctxPre
      else ctxPre
    let (_, wrapPost) := dropDeadOwned ctxAfter []
    wrapPre (wrapPost (.ret a))
  | .unreach => .unreach
  | .oset x i y k =>
    let rawK := freeVarsCode jps k
    let (ctxPre, wrapPre) := prepareStepRC ctx (argsVars [y]) [x] rawK
    let ctxPost := match ctxPre.consumeArg y with
      | .ok c => c
      | .error _ => ctxPre
    let (ctxK, wrapPost) := dropDeadOwned ctxPost rawK
    wrapPre (.oset x i y (wrapPost (insertCodeRC env retTy jps ctxK k)))
  | .uset x i y k =>
    let rawK := freeVarsCode jps k
    let (ctxPre, wrapPre) := prepareStepRC ctx [] [x, y] rawK
    let (ctxK, wrapPost) := dropDeadOwned ctxPre rawK
    wrapPre (.uset x i y (wrapPost (insertCodeRC env retTy jps ctxK k)))
  | .sset x n off y ty k =>
    let rawK := freeVarsCode jps k
    let (ctxPre, wrapPre) := prepareStepRC ctx [] [x, y] rawK
    let (ctxK, wrapPost) := dropDeadOwned ctxPre rawK
    wrapPre (.sset x n off y ty (wrapPost (insertCodeRC env retTy jps ctxK k)))
  | .setTag x cidx k =>
    let rawK := freeVarsCode jps k
    let (ctxPre, wrapPre) := prepareStepRC ctx [] [x] rawK
    let (ctxK, wrapPost) := dropDeadOwned ctxPre rawK
    wrapPre (.setTag x cidx (wrapPost (insertCodeRC env retTy jps ctxK k)))
  | .del x k =>
    let rawK := freeVarsCode jps k
    let (ctxPre, wrapPre) := prepareStepRC ctx [x] [] rawK
    let ctxPost := match ctxPre.consumeVar x 1 with
      | .ok c => c
      | .error _ => ctxPre
    let (ctxK, wrapPost) := dropDeadOwned ctxPost rawK
    wrapPre (.del x (wrapPost (insertCodeRC env retTy jps ctxK k)))
  | .inc _ _ _ k => insertCodeRC env retTy jps ctx k
  | .dec _ _ _ k => insertCodeRC env retTy jps ctx k

/-- Synthesize Perceus RC across `cases` alternatives, mirroring `RcCheck.checkAlts` branch
refinements (`markScalarBranch` on nullary constructors and `markExcl` on `isShared == false`). -/
def insertAltsRC (env : RcModEnv) (retTy : LcTy) (jps : List JpLiveInfo)
    (ctx : RcCtx) (scru : Nat) (sharedTarget? : Option Nat) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (pat, body) :: rest =>
    let ctx1 := match pat with
      | .ctor _ cname =>
        if env.scalarCtors.contains cname then ctx.markScalarBranch scru else ctx
      | .dflt => ctx
    let ctxBranch := match sharedTarget?, pat with
      | some tgt, .ctor 0 _ => ctx1.markExcl tgt
      | _, _ => ctx1
    let (ctxArm, wrapArm) := dropDeadOwned ctxBranch (freeVarsCode jps body)
    let body' := wrapArm (insertCodeRC env retTy jps ctxArm body)
    (pat, body') :: insertAltsRC env retTy jps ctx scru sharedTarget? rest
end

/-- Synthesize Perceus RC for one declaration under module environment `env`. -/
def synthesizeDeclRC (env : RcModEnv) (d : LcDecl) : LcDecl :=
  let stripped := stripCodeRC d.body
  let ctx0 := (RcCtx.mk [] []).bindParams d.params
  let (ctxEntry, wrapEntry) := dropDeadOwned ctx0 (freeVarsCode [] stripped)
  { d with body := wrapEntry (insertCodeRC env d.retTy [] ctxEntry stripped) }

/-- Synthesize Perceus RC across all declarations of `m` (with optional borrow inference). -/
def synthesizeModuleRC (m : LcModule) (inferBorrows : Bool := true) : LcModule :=
  let m1 := inferBorrowModule (stripModuleRC m) inferBorrows
  let env := mkRcModEnv m1
  { m1 with decls := m1.decls.map (synthesizeDeclRC env) }

/-- Certified Perceus RC insertion pass: synthesizes `.inc`/`.dec` annotations (plus optional
borrow inference) and checks `RcCheck` and `perceusModWf` fail-closed. -/
def insertRC (m : LcModule) (inferBorrows : Bool := true) : Except String LcModule := do
  let m' := synthesizeModuleRC m inferBorrows
  match checkModuleRc m' with
  | .error (fn, msg) => throw s!"Perceus.insertRC: RcCheck failed in {fn}: {msg}"
  | .ok () =>
    if perceusModWf m' then pure m'
    else throw "Perceus.insertRC: perceusModWf check failed"

end

/-! ## 4. Tier-P Semantic Preservation Theorems (`PWp`, `PModuleOk`, `PModuleOkIdx`) -/

private theorem applyIncVar_pwp_iff (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (ctx : RcCtx) (x n : Nat) (k : LcCode) :
    PWp ar Δ J ρ Q X ((applyIncVar ctx x n).2 k) ↔ PWp ar Δ J ρ Q X k := by
  unfold applyIncVar
  by_cases hn : (n == 0) = true
  · simp [hn]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    cases hg : ctx.get? x with
    | none => rfl
    | some v =>
      dsimp only
      by_cases hv : (v.noRc || v.persistent || !v.isLive) = true
      · simp [hv]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        dsimp only [PWp]; exact Iff.rfl

private theorem applyDecVar_pwp_iff (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (ctx : RcCtx) (x n : Nat) (k : LcCode) :
    PWp ar Δ J ρ Q X ((applyDecVar ctx x n).2 k) ↔ PWp ar Δ J ρ Q X k := by
  unfold applyDecVar
  by_cases hn : (n == 0) = true
  · simp [hn]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    cases hg : ctx.get? x with
    | none => rfl
    | some v =>
      dsimp only
      by_cases hv : (v.noRc || v.persistent || decide (v.owned < n)) = true
      · simp [hv]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        cases hc : ctx.consumeVar x n with
        | error _ => rfl
        | ok _ =>
          dsimp only [PWp]; exact Iff.rfl

private theorem foldl_wrap_pwp_iff (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost)
    (step : (RcCtx × (LcCode → LcCode)) → RcVar → (RcCtx × (LcCode → LcCode)))
    (hstep : ∀ acc v,
      (∀ k, PWp ar Δ J ρ Q X (acc.2 k) ↔ PWp ar Δ J ρ Q X k) →
      ∀ k, PWp ar Δ J ρ Q X ((step acc v).2 k) ↔ PWp ar Δ J ρ Q X k) :
    ∀ (vars : List RcVar) (acc : RcCtx × (LcCode → LcCode)),
      (∀ k, PWp ar Δ J ρ Q X (acc.2 k) ↔ PWp ar Δ J ρ Q X k) →
      ∀ k, PWp ar Δ J ρ Q X ((vars.foldl step acc).2 k) ↔ PWp ar Δ J ρ Q X k
  | [], _, hacc, k => hacc k
  | v :: vs, acc, hacc, k =>
    foldl_wrap_pwp_iff ar Δ J ρ Q X step hstep vs (step acc v) (hstep acc v hacc) k

theorem dropDeadOwned_pwp_iff (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (ctx : RcCtx) (rawLive keepIds : List Nat) (c : LcCode) :
    PWp ar Δ J ρ Q X ((dropDeadOwned ctx rawLive keepIds).2 c) ↔ PWp ar Δ J ρ Q X c := by
  unfold dropDeadOwned
  refine foldl_wrap_pwp_iff ar Δ J ρ Q X _ ?_ ctx.vars (ctx, id) (fun _ => Iff.rfl) c
  intro ⟨curCtx, wrap⟩ v hw k
  dsimp only
  split
  · exact hw k
  · split
    · exact hw k
    · exact (hw _).trans (applyDecVar_pwp_iff ar Δ J ρ Q X curCtx v.id v.owned k)

theorem prepareStepRC_pwp_iff (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (ctx : RcCtx) (ownedUses readUses rawAfter extraKeep : List Nat)
    (c : LcCode) :
    PWp ar Δ J ρ Q X ((prepareStepRC ctx ownedUses readUses rawAfter extraKeep).2 c) ↔
      PWp ar Δ J ρ Q X c := by
  unfold prepareStepRC
  dsimp only
  refine foldl_wrap_pwp_iff ar Δ J ρ Q X _ ?_ _ _ ?_ c
  · intro ⟨cAcc, wAcc⟩ v hw k
    dsimp only
    split
    · exact hw k
    · split
      · exact hw k
      · exact (hw _).trans (applyDecVar_pwp_iff ar Δ J ρ Q X cAcc v.id v.owned k)
  · refine foldl_wrap_pwp_iff ar Δ J ρ Q X _ ?_ _ _ ?_
    · intro ⟨cAcc, wAcc⟩ v hw k
      dsimp only
      split
      · exact hw k
      · split
        · split
          · exact (hw _).trans (applyIncVar_pwp_iff ar Δ J ρ Q X cAcc v.id _ k)
          · exact hw k
        · split
          · exact (hw _).trans (applyIncVar_pwp_iff ar Δ J ρ Q X cAcc v.id _ k)
          · exact hw k
    · refine foldl_wrap_pwp_iff ar Δ J ρ Q X _ ?_ _ (ctx, id) (fun _ => Iff.rfl)
      intro ⟨cAcc, wAcc⟩ v hw k
      dsimp only
      cases v.parent? with
      | none => exact hw k
      | some p =>
        dsimp only
        split
        · exact (hw _).trans (applyIncVar_pwp_iff ar Δ J ρ Q X cAcc v.id 1 k)
        · exact hw k

private theorem pVal_wp_iff_congr {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {v : LcVal} {K₁ K₂ : PPost} {X : PXPost} (hK : ∀ r, K₁ r ↔ K₂ r) :
    PVal.wp ar Δ ρ ty v K₁ X ↔ PVal.wp ar Δ ρ ty v K₂ X :=
  ⟨PVal.wp_conseq (PEnv.le_refl Δ) (fun r hr => (hK r).mp hr) (fun _ h => h),
   PVal.wp_conseq (PEnv.le_refl Δ) (fun r hr => (hK r).mpr hr) (fun _ h => h)⟩

mutual
/-- Stripping `.inc` and `.dec` preserves Tier-P weakest preconditions (`PWp`) identically. -/
theorem stripCodeRC_pwp_iff (ar : PArity) (Δ : PEnv) :
    ∀ (c : LcCode) (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      PWp ar Δ J ρ Q X (stripCodeRC c) ↔ PWp ar Δ J ρ Q X c
  | .let_ x ty v k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    exact pVal_wp_iff_congr fun r => stripCodeRC_pwp_iff ar Δ k J (ρ.set x r) Q X
  | .jp j ps body k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    constructor
    · intro h Jj hJj
      refine (stripCodeRC_pwp_iff ar Δ k (J.set j Jj) ρ Q X).mp (h Jj fun as hlen hb => ?_)
      exact hJj as hlen ((stripCodeRC_pwp_iff ar Δ body (J.set j Jj) (ρ.bindAll ps as) Q X).mp hb)
    · intro h Jj hJj
      refine (stripCodeRC_pwp_iff ar Δ k (J.set j Jj) ρ Q X).mpr (h Jj fun as hlen hb => ?_)
      exact hJj as hlen ((stripCodeRC_pwp_iff ar Δ body (J.set j Jj) (ρ.bindAll ps as) Q X).mpr hb)
  | .jmp _ _, _, _, _, _ => Iff.rfl
  | .cases x alts, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    cases (ρ x).bind PVal.tag? with
    | none => exact Iff.rfl
    | some tag =>
      obtain ⟨hd, hc⟩ := stripAltsRC_pwp_iff ar Δ alts J ρ Q X
      exact hc tag _ _ hd
  | .ret _, _, _, _, _ => Iff.rfl
  | .unreach, _, _, _, _ => Iff.rfl
  | .oset x i y k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    cases ρ x <;> cases ρ.evalArg y <;> simp
    rename_i xv yv
    cases xv.setObj i yv <;> simp [stripCodeRC_pwp_iff ar Δ k]
  | .uset x i y k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    cases ρ x <;> cases ρ y <;> simp
    rename_i xv yv
    cases xv.setUsize i yv <;> simp [stripCodeRC_pwp_iff ar Δ k]
  | .sset x n off y ty k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    cases ρ x <;> cases ρ y <;> simp
    rename_i xv yv
    cases xv.setScalar n off ty yv <;> simp [stripCodeRC_pwp_iff ar Δ k]
  | .setTag x cidx k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    cases (ρ x).bind (·.setTag cidx) <;> simp [stripCodeRC_pwp_iff ar Δ k]
  | .inc _ _ _ k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    exact stripCodeRC_pwp_iff ar Δ k J ρ Q X
  | .dec _ _ _ k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    exact stripCodeRC_pwp_iff ar Δ k J ρ Q X
  | .del _ k, J, ρ, Q, X => by
    dsimp only [stripCodeRC, PWp]
    exact stripCodeRC_pwp_iff ar Δ k J ρ Q X

theorem stripAltsRC_pwp_iff (ar : PArity) (Δ : PEnv) :
    ∀ (alts : List (LcPat × LcCode)) (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      (PWpDfltAlts ar Δ J ρ Q X (stripAltsRC alts) ↔ PWpDfltAlts ar Δ J ρ Q X alts) ∧
      ∀ (tag : Nat) (k₁ k₂ : Prop), (k₁ ↔ k₂) →
        (PWpCtorAlts ar Δ J ρ Q X tag (stripAltsRC alts) k₁ ↔
          PWpCtorAlts ar Δ J ρ Q X tag alts k₂)
  | [], _, _, _, _ => ⟨Iff.rfl, fun _ _ _ hk => hk⟩
  | (p, b) :: rest, J, ρ, Q, X => by
    have hb := stripCodeRC_pwp_iff ar Δ b J ρ Q X
    obtain ⟨hd, hc⟩ := stripAltsRC_pwp_iff ar Δ rest J ρ Q X
    constructor
    · cases p with
      | dflt => dsimp only [stripAltsRC, PWpDfltAlts]; exact hb
      | ctor _ _ => dsimp only [stripAltsRC, PWpDfltAlts]; exact hd
    · intro tag k₁ k₂ hk
      cases p with
      | dflt => dsimp only [stripAltsRC, PWpCtorAlts]; exact hc tag k₁ k₂ hk
      | ctor ci _ =>
        dsimp only [stripAltsRC, PWpCtorAlts]
        by_cases hci : ci = tag
        · simp only [hci, ↓reduceIte]; exact hb
        · simp only [hci, ↓reduceIte]; exact hc tag k₁ k₂ hk
end

private theorem bindAll_eq_of_same_ids :
    ∀ (ps₁ ps₂ : List LcParam) (vs : List PVal) (ρ : PValEnv),
      ps₁.map (·.id) = ps₂.map (·.id) →
      ρ.bindAll ps₁ vs = ρ.bindAll ps₂ vs
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _ => rfl
  | p1 :: ps1, p2 :: ps2, v :: vs, ρ, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [PValEnv.bindAll, h.1]
    exact bindAll_eq_of_same_ids ps1 ps2 vs _ h.2

mutual
/-- Normalizing join-point parameter borrow flags preserves `PWp` identically. -/
theorem normJpBorrowsCode_pwp_iff (ar : PArity) (Δ : PEnv) :
    ∀ (c : LcCode) (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      PWp ar Δ J ρ Q X (normJpBorrowsCode c) ↔ PWp ar Δ J ρ Q X c
  | .let_ x ty v k, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    exact pVal_wp_iff_congr fun r => normJpBorrowsCode_pwp_iff ar Δ k J (ρ.set x r) Q X
  | .jp j ps body k, J, ρ, Q, X => by
    have hids : (ps.map normJpParam).map (·.id) = ps.map (·.id) := by
      induction ps with
      | nil => rfl
      | cons p rest ih => simp [normJpParam, ih]
    dsimp only [normJpBorrowsCode, PWp]; simp only [List.length_map]
    constructor
    · intro h Jj hJj
      refine (normJpBorrowsCode_pwp_iff ar Δ k (J.set j Jj) ρ Q X).mp (h Jj fun as hlen hb => ?_)
      rw [bindAll_eq_of_same_ids (ps.map normJpParam) ps as ρ hids] at hb
      exact hJj as hlen ((normJpBorrowsCode_pwp_iff ar Δ body (J.set j Jj) _ Q X).mp hb)
    · intro h Jj hJj
      refine (normJpBorrowsCode_pwp_iff ar Δ k (J.set j Jj) ρ Q X).mpr (h Jj fun as hlen hb => ?_)
      apply hJj as hlen
      rw [bindAll_eq_of_same_ids (ps.map normJpParam) ps as ρ hids]
      exact (normJpBorrowsCode_pwp_iff ar Δ body (J.set j Jj) _ Q X).mpr hb
  | .jmp _ _, _, _, _, _ => Iff.rfl
  | .cases x alts, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    cases (ρ x).bind PVal.tag? with
    | none => exact Iff.rfl
    | some tag =>
      obtain ⟨hd, hc⟩ := normJpBorrowsAlts_pwp_iff ar Δ alts J ρ Q X
      exact hc tag _ _ hd
  | .ret _, _, _, _, _ => Iff.rfl
  | .unreach, _, _, _, _ => Iff.rfl
  | .oset x i y k, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    cases ρ x <;> cases ρ.evalArg y <;> simp
    rename_i xv yv
    cases xv.setObj i yv <;> simp [normJpBorrowsCode_pwp_iff ar Δ k]
  | .uset x i y k, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    cases ρ x <;> cases ρ y <;> simp
    rename_i xv yv
    cases xv.setUsize i yv <;> simp [normJpBorrowsCode_pwp_iff ar Δ k]
  | .sset x n off y ty k, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    cases ρ x <;> cases ρ y <;> simp
    rename_i xv yv
    cases xv.setScalar n off ty yv <;> simp [normJpBorrowsCode_pwp_iff ar Δ k]
  | .setTag x cidx k, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    cases (ρ x).bind (·.setTag cidx) <;> simp [normJpBorrowsCode_pwp_iff ar Δ k]
  | .inc _ _ _ k, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    exact normJpBorrowsCode_pwp_iff ar Δ k J ρ Q X
  | .dec _ _ _ k, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    exact normJpBorrowsCode_pwp_iff ar Δ k J ρ Q X
  | .del _ k, J, ρ, Q, X => by
    dsimp only [normJpBorrowsCode, PWp]
    exact normJpBorrowsCode_pwp_iff ar Δ k J ρ Q X

theorem normJpBorrowsAlts_pwp_iff (ar : PArity) (Δ : PEnv) :
    ∀ (alts : List (LcPat × LcCode)) (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      (PWpDfltAlts ar Δ J ρ Q X (normJpBorrowsAlts alts) ↔ PWpDfltAlts ar Δ J ρ Q X alts) ∧
      ∀ (tag : Nat) (k₁ k₂ : Prop), (k₁ ↔ k₂) →
        (PWpCtorAlts ar Δ J ρ Q X tag (normJpBorrowsAlts alts) k₁ ↔
          PWpCtorAlts ar Δ J ρ Q X tag alts k₂)
  | [], _, _, _, _ => ⟨Iff.rfl, fun _ _ _ hk => hk⟩
  | (p, b) :: rest, J, ρ, Q, X => by
    have hb := normJpBorrowsCode_pwp_iff ar Δ b J ρ Q X
    obtain ⟨hd, hc⟩ := normJpBorrowsAlts_pwp_iff ar Δ rest J ρ Q X
    constructor
    · cases p with
      | dflt => dsimp only [normJpBorrowsAlts, PWpDfltAlts]; exact hb
      | ctor _ _ => dsimp only [normJpBorrowsAlts, PWpDfltAlts]; exact hd
    · intro tag k₁ k₂ hk
      cases p with
      | dflt => dsimp only [normJpBorrowsAlts, PWpCtorAlts]; exact hc tag k₁ k₂ hk
      | ctor ci _ =>
        dsimp only [normJpBorrowsAlts, PWpCtorAlts]
        by_cases hci : ci = tag
        · simp only [hci, ↓reduceIte]; exact hb
        · simp only [hci, ↓reduceIte]; exact hc tag k₁ k₂ hk
end

mutual
/-- Synthesizing Perceus `.inc`/`.dec` via `insertCodeRC` preserves `PWp` identically. -/
theorem insertCodeRC_pwp_iff (ar : PArity) (Δ : PEnv) (env : RcModEnv) (retTy : LcTy) :
    ∀ (c : LcCode) (jps : List JpLiveInfo) (ctx : RcCtx)
      (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      PWp ar Δ J ρ Q X (insertCodeRC env retTy jps ctx c) ↔ PWp ar Δ J ρ Q X c
  | .let_ x ty v k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]; rw [prepareStepRC_pwp_iff]
    dsimp only [PWp]
    refine pVal_wp_iff_congr fun r => ?_
    exact (dropDeadOwned_pwp_iff ar Δ J (ρ.set x r) Q X _ _ _ _).trans
      (insertCodeRC_pwp_iff ar Δ env retTy k jps _ J (ρ.set x r) Q X)
  | .jp j ps body k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC, PWp]
    constructor
    · intro h Jj hJj
      refine (insertCodeRC_pwp_iff ar Δ env retTy k _ ctx (J.set j Jj) ρ Q X).mp
        (h Jj fun as hlen hb => hJj as hlen ?_)
      exact ((dropDeadOwned_pwp_iff ar Δ (J.set j Jj) (ρ.bindAll ps as) Q X _ _ _ _).trans
        (insertCodeRC_pwp_iff ar Δ env retTy body jps _ (J.set j Jj) (ρ.bindAll ps as) Q X)).mp hb
    · intro h Jj hJj
      refine (insertCodeRC_pwp_iff ar Δ env retTy k _ ctx (J.set j Jj) ρ Q X).mpr
        (h Jj fun as hlen hb => hJj as hlen ?_)
      exact ((dropDeadOwned_pwp_iff ar Δ (J.set j Jj) (ρ.bindAll ps as) Q X _ _ _ _).trans
        (insertCodeRC_pwp_iff ar Δ env retTy body jps _ (J.set j Jj) (ρ.bindAll ps as) Q X)).mpr hb
  | .jmp j as, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]
    cases jps.find? (·.id == j) with
    | none => exact Iff.rfl
    | some info =>
      dsimp only
      exact (prepareStepRC_pwp_iff ar Δ J ρ Q X _ _ _ _ _ _).trans
        (dropDeadOwned_pwp_iff ar Δ J ρ Q X _ _ _ _)
  | .cases x alts, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]; rw [prepareStepRC_pwp_iff]
    let ctxPre := (prepareStepRC ctx [] [x] (freeVarsAlts jps alts) []).1
    let target? := (ctxPre.sharedPreds.find? (·.1 == x)).map Prod.snd
    dsimp only [PWp]
    cases (ρ x).bind PVal.tag? with
    | none => exact Iff.rfl
    | some tag =>
      obtain ⟨hd, hc⟩ := insertAltsRC_pwp_iff ar Δ env retTy alts jps ctxPre x target? J ρ Q X
      exact hc tag _ _ hd
  | .ret a, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]
    exact (prepareStepRC_pwp_iff ar Δ J ρ Q X _ _ _ _ _ _).trans
      (dropDeadOwned_pwp_iff ar Δ J ρ Q X _ _ _ _)
  | .unreach, _, _, _, _, _, _ => Iff.rfl
  | .oset x i y k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]; rw [prepareStepRC_pwp_iff]
    dsimp only [PWp]
    cases ρ x <;> cases ρ.evalArg y <;> simp
    rename_i xv yv
    cases xv.setObj i yv with
    | none => exact Iff.rfl
    | some xv' =>
      exact (dropDeadOwned_pwp_iff ar Δ J (ρ.set x xv') Q X _ _ _ _).trans
        (insertCodeRC_pwp_iff ar Δ env retTy k jps _ J (ρ.set x xv') Q X)
  | .uset x i y k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]; rw [prepareStepRC_pwp_iff]
    dsimp only [PWp]
    cases ρ x <;> cases ρ y <;> simp
    rename_i xv yv
    cases xv.setUsize i yv with
    | none => exact Iff.rfl
    | some xv' =>
      exact (dropDeadOwned_pwp_iff ar Δ J (ρ.set x xv') Q X _ _ _ _).trans
        (insertCodeRC_pwp_iff ar Δ env retTy k jps _ J (ρ.set x xv') Q X)
  | .sset x n off y ty k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]; rw [prepareStepRC_pwp_iff]
    dsimp only [PWp]
    cases ρ x <;> cases ρ y <;> simp
    rename_i xv yv
    cases xv.setScalar n off ty yv with
    | none => exact Iff.rfl
    | some xv' =>
      exact (dropDeadOwned_pwp_iff ar Δ J (ρ.set x xv') Q X _ _ _ _).trans
        (insertCodeRC_pwp_iff ar Δ env retTy k jps _ J (ρ.set x xv') Q X)
  | .setTag x cidx k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]; rw [prepareStepRC_pwp_iff]
    dsimp only [PWp]
    cases (ρ x).bind (·.setTag cidx) with
    | none => exact Iff.rfl
    | some xv' =>
      exact (dropDeadOwned_pwp_iff ar Δ J (ρ.set x xv') Q X _ _ _ _).trans
        (insertCodeRC_pwp_iff ar Δ env retTy k jps _ J (ρ.set x xv') Q X)
  | .del x k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC]; rw [prepareStepRC_pwp_iff]
    dsimp only [PWp]
    exact (dropDeadOwned_pwp_iff ar Δ J ρ Q X _ _ _ _).trans
      (insertCodeRC_pwp_iff ar Δ env retTy k jps _ J ρ Q X)
  | .inc _ _ _ k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC, PWp]
    exact insertCodeRC_pwp_iff ar Δ env retTy k jps ctx J ρ Q X
  | .dec _ _ _ k, jps, ctx, J, ρ, Q, X => by
    dsimp only [insertCodeRC, PWp]
    exact insertCodeRC_pwp_iff ar Δ env retTy k jps ctx J ρ Q X

theorem insertAltsRC_pwp_iff (ar : PArity) (Δ : PEnv) (env : RcModEnv) (retTy : LcTy) :
    ∀ (alts : List (LcPat × LcCode)) (jps : List JpLiveInfo) (ctx : RcCtx)
      (scru : Nat) (target? : Option Nat)
      (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      (PWpDfltAlts ar Δ J ρ Q X (insertAltsRC env retTy jps ctx scru target? alts) ↔
        PWpDfltAlts ar Δ J ρ Q X alts) ∧
      ∀ (tag : Nat) (k₁ k₂ : Prop), (k₁ ↔ k₂) →
        (PWpCtorAlts ar Δ J ρ Q X tag (insertAltsRC env retTy jps ctx scru target? alts) k₁ ↔
          PWpCtorAlts ar Δ J ρ Q X tag alts k₂)
  | [], _, _, _, _, _, _, _, _ => ⟨Iff.rfl, fun _ _ _ hk => hk⟩
  | (pat, body) :: rest, jps, ctx, scru, target?, J, ρ, Q, X => by
    obtain ⟨hd, hc⟩ := insertAltsRC_pwp_iff ar Δ env retTy rest jps ctx scru target? J ρ Q X
    constructor
    · cases pat with
      | dflt =>
        dsimp only [insertAltsRC, PWpDfltAlts]
        exact (dropDeadOwned_pwp_iff ar Δ J ρ Q X _ _ [] _).trans
          (insertCodeRC_pwp_iff ar Δ env retTy body jps _ J ρ Q X)
      | ctor _ _ => dsimp only [insertAltsRC, PWpDfltAlts]; exact hd
    · intro tag k₁ k₂ hk
      cases pat with
      | dflt => dsimp only [insertAltsRC, PWpCtorAlts]; exact hc tag k₁ k₂ hk
      | ctor ci _ =>
        dsimp only [insertAltsRC, PWpCtorAlts]
        by_cases hci : ci = tag
        · simp only [hci, ↓reduceIte]
          exact (dropDeadOwned_pwp_iff ar Δ J ρ Q X _ _ [] _).trans
            (insertCodeRC_pwp_iff ar Δ env retTy body jps _ J ρ Q X)
        · simp only [hci, ↓reduceIte]; exact hc tag k₁ k₂ hk
end

private theorem modArityOf_eq_of_decls_shape {m₁ m₂ : LcModule}
    (h : m₁.decls.map (fun d => (d.name, d.params.length)) =
         m₂.decls.map (fun d => (d.name, d.params.length))) :
    modArityOf m₁ = modArityOf m₂ := by
  funext f
  unfold modArityOf
  have hgo : ∀ (ds₁ ds₂ : List LcDecl),
      ds₁.map (fun d => (d.name, d.params.length)) =
        ds₂.map (fun d => (d.name, d.params.length)) →
      (ds₁.find? (·.name == f)).map (fun d => d.params.length) =
        (ds₂.find? (·.name == f)).map (fun d => d.params.length) := by
    intro ds₁
    induction ds₁ with
    | nil =>
      intro ds₂ hmap
      cases ds₂ with
      | nil => rfl
      | cons _ _ => simp at hmap
    | cons d1 r1 ih =>
      intro ds₂ hmap
      cases ds₂ with
      | nil => simp at hmap
      | cons d2 r2 =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨⟨hnm, hlen⟩, hrest⟩
        simp only [List.find?, hnm]
        cases d2.name == f
        · exact ih r2 hrest
        · simp [hlen]
  exact hgo m₁.decls m₂.decls h

private def inferBorrowDeclStep (sigs : List (String × List Bool)) (d : LcDecl) : LcDecl :=
  let isClosedConst := d.params.isEmpty && !d.retTy.isScalar
  if isClosedConst then d
  else
    let ps' := d.params.map fun p =>
      if p.borrow then p
      else if !p.ty.needsRc then p
      else if !codeNeedsOwnedVar sigs d.retTy.needsRc [] p.id d.body then
        { p with borrow := true }
      else p
    { d with params := ps' }

private theorem inferBorrowDeclStep_props (sigs : List (String × List Bool)) (d : LcDecl) :
    (inferBorrowDeclStep sigs d).name = d.name ∧
    (inferBorrowDeclStep sigs d).params.length = d.params.length ∧
    (inferBorrowDeclStep sigs d).params.map (·.id) = d.params.map (·.id) ∧
    (inferBorrowDeclStep sigs d).body = d.body := by
  unfold inferBorrowDeclStep
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, List.length_map .., ?_, rfl⟩
    induction d.params with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      split
      · rfl
      · split
        · rfl
        · split <;> rfl

private theorem inferBorrowRound_shape (m : LcModule) :
    (inferBorrowRound m).decls.length = m.decls.length ∧
    (inferBorrowRound m).decls.map (fun d => (d.name, d.params.length)) =
      m.decls.map (fun d => (d.name, d.params.length)) ∧
    ∀ i (h1 : i < (inferBorrowRound m).decls.length) (h2 : i < m.decls.length),
      let d' := (inferBorrowRound m).decls[i]'h1
      let d := m.decls[i]'h2
      d'.name = d.name ∧ d'.params.map (·.id) = d.params.map (·.id) ∧ d'.body = d.body := by
  let sigs := m.decls.map fun d => (d.name, d.params.map (·.borrow))
  have heq : inferBorrowRound m = { m with decls := m.decls.map (inferBorrowDeclStep sigs) } := rfl
  rw [heq]
  refine ⟨List.length_map .., ?_, fun i h1 h2 => ?_⟩
  · induction m.decls with
    | nil => rfl
    | cons d ds ih =>
      have hp := inferBorrowDeclStep_props sigs d
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
      exact ⟨⟨hp.1, hp.2.1⟩, ih⟩
  · have hp := inferBorrowDeclStep_props sigs (m.decls[i]'h2)
    simp only [List.getElem_map]
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩

private theorem pmoduleOk_iff_of_decl_pwp_iff {Δp : PEnv} {m₁ m₂ : LcModule}
    (hlen : m₁.decls.length = m₂.decls.length)
    (_hshape : m₁.decls.map (fun d => (d.name, d.params.length)) =
      m₂.decls.map (fun d => (d.name, d.params.length)))
    (hdecl : ∀ i (h1 : i < m₁.decls.length) (h2 : i < m₂.decls.length),
      (m₁.decls[i]'h1).name = (m₂.decls[i]'h2).name ∧
      (m₁.decls[i]'h1).params.map (·.id) = (m₂.decls[i]'h2).params.map (·.id) ∧
      ∀ J ρ Q X,
        PWp (modArityOf m₁) Δp J ρ Q X (m₁.decls[i]'h1).body ↔
          PWp (modArityOf m₂) Δp J ρ Q X (m₂.decls[i]'h2).body) :
    PModuleOk Δp m₁ ↔ PModuleOk Δp m₂ := by
  unfold PModuleOk
  constructor
  · intro h1 d2 hd2 as Q X has hΔ
    obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp hd2
    have hi1 : i < m₁.decls.length := hlen ▸ hi2
    obtain ⟨hnm, hids, hwpIff⟩ := hdecl i hi1 hi2
    have hplen : (m₁.decls[i]'hi1).params.length = (m₂.decls[i]'hi2).params.length := by
      simpa using congrArg List.length hids
    have hp1 := h1 (m₁.decls[i]'hi1) (List.getElem_mem hi1) as Q X (hplen ▸ has) (hnm ▸ hΔ)
    rw [bindAll_eq_of_same_ids _ _ as PValEnv.empty hids] at hp1
    exact (hwpIff _ _ _ _).mp hp1
  · intro h2 d1 hd1 as Q X has hΔ
    obtain ⟨i, hi1, rfl⟩ := List.mem_iff_getElem.mp hd1
    have hi2 : i < m₂.decls.length := hlen ▸ hi1
    obtain ⟨hnm, hids, hwpIff⟩ := hdecl i hi1 hi2
    have hplen : (m₁.decls[i]'hi1).params.length = (m₂.decls[i]'hi2).params.length := by
      simpa using congrArg List.length hids
    have hp2 := h2 (m₂.decls[i]'hi2) (List.getElem_mem hi2) as Q X (hplen.symm ▸ has) (hnm ▸ hΔ)
    rw [← bindAll_eq_of_same_ids _ _ as PValEnv.empty hids] at hp2
    exact (hwpIff _ _ _ _).mpr hp2

private theorem inferBorrowRound_pmoduleOk_iff (Δp : PEnv) (m : LcModule) :
    PModuleOk Δp (inferBorrowRound m) ↔ PModuleOk Δp m := by
  obtain ⟨hlen, hshape, hdecl⟩ := inferBorrowRound_shape m
  have har := modArityOf_eq_of_decls_shape hshape
  refine pmoduleOk_iff_of_decl_pwp_iff hlen hshape fun i h1 h2 => ?_
  obtain ⟨hnm, hids, hbody⟩ := hdecl i h1 h2
  refine ⟨hnm, hids, fun J ρ Q X => ?_⟩
  rw [har, hbody]

private theorem stripModuleRC_pmoduleOk_iff (Δp : PEnv) (m : LcModule) :
    PModuleOk Δp (stripModuleRC m) ↔ PModuleOk Δp m := by
  have hshape : (stripModuleRC m).decls.map (fun d => (d.name, d.params.length)) =
      m.decls.map (fun d => (d.name, d.params.length)) := by
    simp only [stripModuleRC, List.map_map]; rfl
  have har := modArityOf_eq_of_decls_shape hshape
  refine pmoduleOk_iff_of_decl_pwp_iff (by simp [stripModuleRC]) hshape fun i h1 h2 => ?_
  have hget : ((stripModuleRC m).decls[i]'h1) = stripDeclRC (m.decls[i]'h2) := by
    simp [stripModuleRC]
  rw [har, hget]
  exact ⟨rfl, rfl, fun J ρ Q X =>
    stripCodeRC_pwp_iff (modArityOf m) Δp (m.decls[i]'h2).body J ρ Q X⟩

/-- `inferBorrowModule` preserves Tier-P `PModuleOk` identically. -/
public theorem inferBorrowModule_pmoduleOk_iff (Δp : PEnv) (m : LcModule)
    (enableInfer : Bool := true) :
    PModuleOk Δp (inferBorrowModule m enableInfer) ↔ PModuleOk Δp m := by
  let normDecl (d : LcDecl) : LcDecl := { d with body := normJpBorrowsCode d.body }
  let mNorm : LcModule := { m with decls := m.decls.map normDecl }
  have hmNorm : PModuleOk Δp mNorm ↔ PModuleOk Δp m := by
    have hshapeN : mNorm.decls.map (fun d => (d.name, d.params.length)) =
        m.decls.map (fun d => (d.name, d.params.length)) := by
      simp only [mNorm, List.map_map]; rfl
    have harN := modArityOf_eq_of_decls_shape hshapeN
    refine pmoduleOk_iff_of_decl_pwp_iff (by simp [mNorm]) hshapeN fun i h1 h2 => ?_
    have hget : (mNorm.decls[i]'h1) = normDecl (m.decls[i]'h2) := by simp [mNorm]
    rw [harN, hget]
    exact ⟨rfl, rfl, fun J ρ Q X =>
      normJpBorrowsCode_pwp_iff (modArityOf m) Δp (m.decls[i]'h2).body J ρ Q X⟩
  unfold inferBorrowModule
  cases enableInfer
  · exact hmNorm
  · exact (inferBorrowRound_pmoduleOk_iff Δp _).trans
      ((inferBorrowRound_pmoduleOk_iff Δp _).trans hmNorm)

/-- `synthesizeModuleRC` preserves Tier-P `PModuleOk` identically. -/
public theorem synthesizeModuleRC_pmoduleOk_iff (Δp : PEnv) (m : LcModule)
    (inferBorrows : Bool := true) :
    PModuleOk Δp (synthesizeModuleRC m inferBorrows) ↔ PModuleOk Δp m := by
  unfold synthesizeModuleRC
  let m1 := inferBorrowModule (stripModuleRC m) inferBorrows
  let env := mkRcModEnv m1
  let m2 : LcModule := { m1 with decls := m1.decls.map (synthesizeDeclRC env) }
  have hm2 : PModuleOk Δp m2 ↔ PModuleOk Δp m1 := by
    have hshape2 : m2.decls.map (fun d => (d.name, d.params.length)) =
        m1.decls.map (fun d => (d.name, d.params.length)) := by
      simp only [m2, List.map_map]; rfl
    have har2 := modArityOf_eq_of_decls_shape hshape2
    refine pmoduleOk_iff_of_decl_pwp_iff (by simp [m2]) hshape2 fun i h1 h2 => ?_
    have hget : (m2.decls[i]'h1) = synthesizeDeclRC env (m1.decls[i]'h2) := by simp [m2]
    rw [har2, hget]
    refine ⟨rfl, rfl, fun J ρ Q X => ?_⟩
    dsimp only [synthesizeDeclRC]
    exact (dropDeadOwned_pwp_iff (modArityOf m1) Δp J ρ Q X _ _ _ _).trans
      ((insertCodeRC_pwp_iff (modArityOf m1) Δp env _ _ [] _ J ρ Q X).trans
        (stripCodeRC_pwp_iff (modArityOf m1) Δp _ J ρ Q X))
  exact hm2.trans
    ((inferBorrowModule_pmoduleOk_iff Δp (stripModuleRC m) inferBorrows).trans
      (stripModuleRC_pmoduleOk_iff Δp m))

private theorem pmoduleOkIdx_iff_of_pmoduleOk_all {Δp : Nat → PEnv} {m₁ m₂ : LcModule}
    (hlen : m₁.decls.length = m₂.decls.length)
    (hdecl : ∀ (Δc : PEnv) i (h1 : i < m₁.decls.length) (h2 : i < m₂.decls.length),
      (m₁.decls[i]'h1).name = (m₂.decls[i]'h2).name ∧
      (m₁.decls[i]'h1).params.map (·.id) = (m₂.decls[i]'h2).params.map (·.id) ∧
      ∀ J ρ Q X,
        PWp (modArityOf m₁) Δc J ρ Q X (m₁.decls[i]'h1).body ↔
          PWp (modArityOf m₂) Δc J ρ Q X (m₂.decls[i]'h2).body) :
    PModuleOkIdx Δp m₁ ↔ PModuleOkIdx Δp m₂ := by
  unfold PModuleOkIdx
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h1 k d2 hd2 as Q X has hΔ
    obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp hd2
    have hi1 : i < m₁.decls.length := hlen ▸ hi2
    let Δstep := match k with | 0 => PEnv.bot | k' + 1 => Δp k'
    obtain ⟨hnm, hids, hwpIff⟩ := hdecl Δstep i hi1 hi2
    have hplen : (m₁.decls[i]'hi1).params.length = (m₂.decls[i]'hi2).params.length := by
      simpa using congrArg List.length hids
    have hp1 := h1 k (m₁.decls[i]'hi1) (List.getElem_mem hi1) as Q X (hplen ▸ has) (hnm ▸ hΔ)
    rw [bindAll_eq_of_same_ids _ _ as PValEnv.empty hids] at hp1
    exact (hwpIff _ _ _ _).mp hp1
  · intro h2 k d1 hd1 as Q X has hΔ
    obtain ⟨i, hi1, rfl⟩ := List.mem_iff_getElem.mp hd1
    have hi2 : i < m₂.decls.length := hlen ▸ hi1
    let Δstep := match k with | 0 => PEnv.bot | k' + 1 => Δp k'
    obtain ⟨hnm, hids, hwpIff⟩ := hdecl Δstep i hi1 hi2
    have hplen : (m₁.decls[i]'hi1).params.length = (m₂.decls[i]'hi2).params.length := by
      simpa using congrArg List.length hids
    have hp2 := h2 k (m₂.decls[i]'hi2) (List.getElem_mem hi2) as Q X (hplen.symm ▸ has) (hnm ▸ hΔ)
    rw [← bindAll_eq_of_same_ids _ _ as PValEnv.empty hids] at hp2
    exact (hwpIff _ _ _ _).mpr hp2

/-- `synthesizeModuleRC` preserves measure-indexed Tier-P `PModuleOkIdx` identically. -/
public theorem synthesizeModuleRC_pmoduleOkIdx_iff (Δp : Nat → PEnv) (m : LcModule)
    (inferBorrows : Bool := true) :
    PModuleOkIdx Δp (synthesizeModuleRC m inferBorrows) ↔ PModuleOkIdx Δp m := by
  have hm0 : PModuleOkIdx Δp (stripModuleRC m) ↔ PModuleOkIdx Δp m := by
    have hshape : (stripModuleRC m).decls.map (fun d => (d.name, d.params.length)) =
        m.decls.map (fun d => (d.name, d.params.length)) := by
      simp only [stripModuleRC, List.map_map]; rfl
    have har := modArityOf_eq_of_decls_shape hshape
    refine pmoduleOkIdx_iff_of_pmoduleOk_all (by simp [stripModuleRC]) fun Δc i h1 h2 => ?_
    have hget : ((stripModuleRC m).decls[i]'h1) = stripDeclRC (m.decls[i]'h2) := by
      simp [stripModuleRC]
    rw [har, hget]
    exact ⟨rfl, rfl, fun J ρ Q X =>
      stripCodeRC_pwp_iff (modArityOf m) Δc (m.decls[i]'h2).body J ρ Q X⟩
  have hround : ∀ mX : LcModule, PModuleOkIdx Δp (inferBorrowRound mX) ↔ PModuleOkIdx Δp mX := by
    intro mX
    obtain ⟨hlen, hshape, hdecl⟩ := inferBorrowRound_shape mX
    have har := modArityOf_eq_of_decls_shape hshape
    refine pmoduleOkIdx_iff_of_pmoduleOk_all hlen fun Δc i h1 h2 => ?_
    obtain ⟨hnm, hids, hbody⟩ := hdecl i h1 h2
    refine ⟨hnm, hids, fun J ρ Q X => ?_⟩
    rw [har, hbody]
  let m0 := stripModuleRC m
  let normDecl (d : LcDecl) : LcDecl := { d with body := normJpBorrowsCode d.body }
  let mNorm : LcModule := { m0 with decls := m0.decls.map normDecl }
  have hmNorm : PModuleOkIdx Δp mNorm ↔ PModuleOkIdx Δp m0 := by
    have hshapeN : mNorm.decls.map (fun d => (d.name, d.params.length)) =
        m0.decls.map (fun d => (d.name, d.params.length)) := by
      simp only [mNorm, List.map_map]; rfl
    have harN := modArityOf_eq_of_decls_shape hshapeN
    refine pmoduleOkIdx_iff_of_pmoduleOk_all (by simp [mNorm]) fun Δc i h1 h2 => ?_
    have hget : (mNorm.decls[i]'h1) = normDecl (m0.decls[i]'h2) := by simp [mNorm]
    rw [harN, hget]
    exact ⟨rfl, rfl, fun J ρ Q X =>
      normJpBorrowsCode_pwp_iff (modArityOf m0) Δc (m0.decls[i]'h2).body J ρ Q X⟩
  let m1 := inferBorrowModule m0 inferBorrows
  have hm1 : PModuleOkIdx Δp m1 ↔ PModuleOkIdx Δp m0 := by
    dsimp only [m1, inferBorrowModule]
    cases inferBorrows
    · exact hmNorm
    · exact (hround _).trans ((hround _).trans hmNorm)
  let env := mkRcModEnv m1
  let m2 : LcModule := { m1 with decls := m1.decls.map (synthesizeDeclRC env) }
  have hm2 : PModuleOkIdx Δp m2 ↔ PModuleOkIdx Δp m1 := by
    have hshape2 : m2.decls.map (fun d => (d.name, d.params.length)) =
        m1.decls.map (fun d => (d.name, d.params.length)) := by
      simp only [m2, List.map_map]; rfl
    have har2 := modArityOf_eq_of_decls_shape hshape2
    refine pmoduleOkIdx_iff_of_pmoduleOk_all (by simp [m2]) fun Δc i h1 h2 => ?_
    have hget : (m2.decls[i]'h1) = synthesizeDeclRC env (m1.decls[i]'h2) := by simp [m2]
    rw [har2, hget]
    refine ⟨rfl, rfl, fun J ρ Q X => ?_⟩
    dsimp only [synthesizeDeclRC]
    exact (dropDeadOwned_pwp_iff (modArityOf m1) Δc J ρ Q X _ _ _ _).trans
      ((insertCodeRC_pwp_iff (modArityOf m1) Δc env _ _ [] _ J ρ Q X).trans
        (stripCodeRC_pwp_iff (modArityOf m1) Δc _ J ρ Q X))
  exact hm2.trans (hm1.trans hm0)

end LeanQbe.T.LeanLCNF.Perceus
