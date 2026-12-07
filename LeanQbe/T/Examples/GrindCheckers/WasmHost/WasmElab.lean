/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Pipeline
public meta import LeanQbe.T.Wasm.Pipeline
public meta import Lean.Elab.Command

/-!
# `GrindCheckers.WasmHost.WasmElab`: Compile-Time `WModule` Materializer (`<= std3`)

Provides `materialize_wasm_mod! <name> <cfgTerm> <bytesTerm>`:
1. Evaluates `decodeNormalizeWasm cfg bytes` once at elaboration time, checking
   `validateModule wm = true` and `wasmAcyclic wm = true`.
2. Materializes each `WFunc` as an exposed safe definition `<name>_fn_<i>` and assembles
   `@[expose] public def <name> : WModule` (zero `unsafe`, zero axioms).
3. Emits kernel-checked per-function `rfl` theorems and assembles:
   - `<name>_valid : validateModule <name> = true`
   - `<name>_acyclic : wasmAcyclic <name> = true`
   using pure propositional reduction (`<= std3`, zero `native_decide` / `Lean.ofReduceBool`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.WasmHost

open LeanQbe.T.Wasm

public section

/-! ## 1. Pure Kernel-Checked Assembly Lemmas (`0` Axioms) -/

/-- Assemble `validateModule m = true` from independently reduced sub-checks. -/
public theorem validateModule_of_parts (m : WModule) (fnTypes : List WFuncTy)
    (hRes : resolveModuleFnTypes m = some fnTypes)
    (hG : m.globals.all (fun g => !g.mut_) = true)
    (hM : validateMemory m.memory = true)
    (hD : validateDataSegs m.memory m.dataSegs = true)
    (hA : (decide (m.auxBytes ≤ 2 ^ 32) && validateAuxInits m.auxBytes m.auxInits) = true)
    (hN : distinctNames (m.funcs.map (·.name)) = true)
    (hF : m.funcs.all (validateFunc m fnTypes) = true) :
    validateModule m = true := by
  simp only [validateModule, hRes, hG, hM, hD, hA, hN, hF, Bool.and_self]

/-- Cons step for assembling `List.all p fs = true` from per-function `rfl` lemmas. -/
public theorem list_all_cons_true {α : Type} (p : α → Bool) (x : α) (xs : List α)
    (hx : p x = true) (hxs : xs.all p = true) : (x :: xs).all p = true := by
  simp [hx, hxs]

/-- Nil base for assembling `List.all p [] = true`. -/
public theorem list_all_nil_true {α : Type} (p : α → Bool) : ([] : List α).all p = true := rfl

/-- Cons step for assembling `wasmAcyclicAux idx (f :: fs) = true` per function. -/
public theorem wasmAcyclicAux_cons_true (idx : Nat) (f : WFunc) (fs : List WFunc)
    (hf : wasmSeqCallsBelow idx f.body = true)
    (hfs : wasmAcyclicAux (idx + 1) fs = true) :
    wasmAcyclicAux idx (f :: fs) = true := by
  simp [wasmAcyclicAux, hf, hfs]

/-- Nil base for `wasmAcyclicAux idx [] = true`. -/
public theorem wasmAcyclicAux_nil_true (idx : Nat) : wasmAcyclicAux idx [] = true := rfl

/-! ## 2. Meta `Expr` Encoders for `WModule` & `materialize_wasm_mod!` Command -/

meta section

open Lean Elab Command Meta

private def mkListExpr (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc)
    (mkApp (mkConst ``List.nil [0]) ty)

private def mkOptExpr (ty : Lean.Expr) : Option Lean.Expr → Lean.Expr
  | none => mkApp (mkConst ``Option.none [0]) ty
  | some e => mkApp2 (mkConst ``Option.some [0]) ty e

private def mkBoolExpr (b : Bool) : Lean.Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

private def mkUInt8Expr (b : UInt8) : Lean.Expr :=
  mkApp (mkConst ``UInt8.ofNat) (mkNatLit b.toNat)

private def mkUInt32Expr (u : UInt32) : Lean.Expr :=
  mkApp (mkConst ``UInt32.ofNat) (mkNatLit u.toNat)

private def mkBvExpr (n : Nat) (v : BitVec n) : Lean.Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit v.toNat)

private def mkByteArrayExpr (ba : ByteArray) : Lean.Expr :=
  if ba.isEmpty then
    mkConst ``ByteArray.empty
  else
    let elems := ba.data.toList.map mkUInt8Expr
    mkApp (mkConst ``ByteArray.mk)
      (mkApp2 (mkConst ``Array.mk [0]) (mkConst ``UInt8) (mkListExpr (mkConst ``UInt8) elems))

private def mkWValTyExpr : WValTy → Lean.Expr
  | .i32 => mkConst ``WValTy.i32
  | .i64 => mkConst ``WValTy.i64

private def mkWFuncTyExpr (ft : WFuncTy) : Lean.Expr :=
  let tyV := mkConst ``WValTy
  mkApp2 (mkConst ``WFuncTy.mk)
    (mkListExpr tyV (ft.params.map mkWValTyExpr))
    (mkListExpr tyV (ft.results.map mkWValTyExpr))

private def mkWBlockTyExpr : WBlockTy → Lean.Expr
  | .empty => mkConst ``WBlockTy.empty
  | .val t => mkApp (mkConst ``WBlockTy.val) (mkWValTyExpr t)
  | .func idx => mkApp (mkConst ``WBlockTy.func) (mkNatLit idx)
  | .inline ft => mkApp (mkConst ``WBlockTy.inline) (mkWFuncTyExpr ft)

private def mkWMemWidthExpr : WMemWidth → Lean.Expr
  | .w8 => mkConst ``WMemWidth.w8
  | .w16 => mkConst ``WMemWidth.w16
  | .w32 => mkConst ``WMemWidth.w32
  | .w64 => mkConst ``WMemWidth.w64

private def mkWMemArgExpr (a : WMemArg) : Lean.Expr :=
  mkApp2 (mkConst ``WMemArg.mk) (mkUInt32Expr a.offset) (mkNatLit a.align)

private def mkWUnOpExpr : WUnOp → Lean.Expr
  | .clz => mkConst ``WUnOp.clz
  | .ctz => mkConst ``WUnOp.ctz
  | .popcnt => mkConst ``WUnOp.popcnt
  | .extend8_s => mkConst ``WUnOp.extend8_s
  | .extend16_s => mkConst ``WUnOp.extend16_s
  | .extend32_s => mkConst ``WUnOp.extend32_s

private def mkWBinOpExpr : WBinOp → Lean.Expr
  | .add => mkConst ``WBinOp.add
  | .sub => mkConst ``WBinOp.sub
  | .mul => mkConst ``WBinOp.mul
  | .div_u => mkConst ``WBinOp.div_u
  | .div_s => mkConst ``WBinOp.div_s
  | .rem_u => mkConst ``WBinOp.rem_u
  | .rem_s => mkConst ``WBinOp.rem_s
  | .and => mkConst ``WBinOp.and
  | .or => mkConst ``WBinOp.or
  | .xor => mkConst ``WBinOp.xor
  | .shl => mkConst ``WBinOp.shl
  | .shr_u => mkConst ``WBinOp.shr_u
  | .shr_s => mkConst ``WBinOp.shr_s
  | .rotl => mkConst ``WBinOp.rotl
  | .rotr => mkConst ``WBinOp.rotr

private def mkWRelOpExpr : WRelOp → Lean.Expr
  | .eq => mkConst ``WRelOp.eq
  | .ne => mkConst ``WRelOp.ne
  | .lt_s => mkConst ``WRelOp.lt_s
  | .lt_u => mkConst ``WRelOp.lt_u
  | .gt_s => mkConst ``WRelOp.gt_s
  | .gt_u => mkConst ``WRelOp.gt_u
  | .le_s => mkConst ``WRelOp.le_s
  | .le_u => mkConst ``WRelOp.le_u
  | .ge_s => mkConst ``WRelOp.ge_s
  | .ge_u => mkConst ``WRelOp.ge_u

private partial def mkWInstrExpr : WInstr → Lean.Expr
  | .unreachable => mkConst ``WInstr.unreachable
  | .nop => mkConst ``WInstr.nop
  | .block bt body =>
    mkApp2 (mkConst ``WInstr.block) (mkWBlockTyExpr bt)
      (mkListExpr (mkConst ``WInstr) (body.map mkWInstrExpr))
  | .loop bt body =>
    mkApp2 (mkConst ``WInstr.loop) (mkWBlockTyExpr bt)
      (mkListExpr (mkConst ``WInstr) (body.map mkWInstrExpr))
  | .if_ bt tb eb =>
    mkApp3 (mkConst ``WInstr.if_) (mkWBlockTyExpr bt)
      (mkListExpr (mkConst ``WInstr) (tb.map mkWInstrExpr))
      (mkListExpr (mkConst ``WInstr) (eb.map mkWInstrExpr))
  | .br d => mkApp (mkConst ``WInstr.br) (mkNatLit d)
  | .br_if d => mkApp (mkConst ``WInstr.br_if) (mkNatLit d)
  | .br_table ts d =>
    mkApp2 (mkConst ``WInstr.br_table)
      (mkListExpr (mkConst ``Nat) (ts.map mkNatLit)) (mkNatLit d)
  | .return_ => mkConst ``WInstr.return_
  | .call i => mkApp (mkConst ``WInstr.call) (mkNatLit i)
  | .drop => mkConst ``WInstr.drop
  | .select => mkConst ``WInstr.select
  | .local_get i => mkApp (mkConst ``WInstr.local_get) (mkNatLit i)
  | .local_set i => mkApp (mkConst ``WInstr.local_set) (mkNatLit i)
  | .local_tee i => mkApp (mkConst ``WInstr.local_tee) (mkNatLit i)
  | .global_get i => mkApp (mkConst ``WInstr.global_get) (mkNatLit i)
  | .load rt w sg a =>
    mkApp4 (mkConst ``WInstr.load) (mkWValTyExpr rt) (mkWMemWidthExpr w)
      (mkBoolExpr sg) (mkWMemArgExpr a)
  | .store st w a =>
    mkApp3 (mkConst ``WInstr.store) (mkWValTyExpr st) (mkWMemWidthExpr w) (mkWMemArgExpr a)
  | .aux_load rt a => mkApp2 (mkConst ``WInstr.aux_load) (mkWValTyExpr rt) (mkWMemArgExpr a)
  | .aux_store st a => mkApp2 (mkConst ``WInstr.aux_store) (mkWValTyExpr st) (mkWMemArgExpr a)
  | .memory_size => mkConst ``WInstr.memory_size
  | .memory_grow => mkConst ``WInstr.memory_grow
  | .memory_copy => mkConst ``WInstr.memory_copy
  | .memory_fill => mkConst ``WInstr.memory_fill
  | .i32_const v => mkApp (mkConst ``WInstr.i32_const) (mkBvExpr 32 v)
  | .i64_const v => mkApp (mkConst ``WInstr.i64_const) (mkBvExpr 64 v)
  | .eqz w => mkApp (mkConst ``WInstr.eqz) (mkWValTyExpr w)
  | .unop w op => mkApp2 (mkConst ``WInstr.unop) (mkWValTyExpr w) (mkWUnOpExpr op)
  | .binop w op => mkApp2 (mkConst ``WInstr.binop) (mkWValTyExpr w) (mkWBinOpExpr op)
  | .relop w op => mkApp2 (mkConst ``WInstr.relop) (mkWValTyExpr w) (mkWRelOpExpr op)
  | .wrap_i64 => mkConst ``WInstr.wrap_i64
  | .extend_i32_s => mkConst ``WInstr.extend_i32_s
  | .extend_i32_u => mkConst ``WInstr.extend_i32_u

private def mkWGlobalDeclExpr (g : WGlobalDecl) : Lean.Expr :=
  mkApp3 (mkConst ``WGlobalDecl.mk) (mkWValTyExpr g.ty) (mkBoolExpr g.mut_) (mkBvExpr 64 g.init)

private def mkWMemSpecExpr (m : WMemSpec) : Lean.Expr :=
  mkApp2 (mkConst ``WMemSpec.mk) (mkNatLit m.initPages)
    (mkOptExpr (mkConst ``Nat) (m.maxPages.map mkNatLit))

private def mkWDataSegExpr (d : WDataSeg) : Lean.Expr :=
  mkApp2 (mkConst ``WDataSeg.mk) (mkBvExpr 32 d.offset) (mkByteArrayExpr d.data)

private def mkAuxInitExpr (x : UInt32 × WValTy × BitVec 64) : Lean.Expr :=
  let tyBv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let tyInner := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``WValTy) tyBv64
  let inner := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``WValTy) tyBv64
    (mkWValTyExpr x.2.1) (mkBvExpr 64 x.2.2)
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt32) tyInner (mkUInt32Expr x.1) inner

private def mkWFuncExpr (f : WFunc) : Lean.Expr :=
  mkApp4 (mkConst ``WFunc.mk)
    (mkStrLit f.name) (mkNatLit f.typeIdx)
    (mkListExpr (mkConst ``WValTy) (f.locals.map mkWValTyExpr))
    (mkListExpr (mkConst ``WInstr) (f.body.map mkWInstrExpr))

private def mkWModuleExpr (wm : WModule) (fnRefs : List Lean.Expr) : Lean.Expr :=
  let tyBv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let tyAuxInit := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt32)
    (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``WValTy) tyBv64)
  mkAppN (mkConst ``WModule.mk) #[
    mkListExpr (mkConst ``WFuncTy) (wm.types.map mkWFuncTyExpr),
    mkListExpr (mkConst ``WFunc) fnRefs,
    mkOptExpr (mkConst ``WMemSpec) (wm.memory.map mkWMemSpecExpr),
    mkListExpr (mkConst ``WGlobalDecl) (wm.globals.map mkWGlobalDeclExpr),
    mkListExpr (mkConst ``WDataSeg) (wm.dataSegs.map mkWDataSegExpr),
    mkNatLit wm.auxBytes,
    mkListExpr tyAuxInit (wm.auxInits.map mkAuxInitExpr)
  ]

private def addSafeExposedDef (name : Lean.Name) (ty val : Lean.Expr) : CoreM Unit := do
  let decl : Declaration := .defnDecl {
    name := name
    levelParams := []
    type := ty
    value := val
    hints := .regular 0
    safety := .safe
  }
  addDecl decl (forceExpose := true)
  compileDecl decl
  enableRealizationsForConst name

private def addBoolEqTrueRflThm (name : Lean.Name) (lhs : Lean.Expr) : CoreM Unit := do
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  addDecl (.thmDecl {
    name := name
    levelParams := []
    type := ty
    value := pf
  })

private partial def unfoldConstE (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let e := e0.consumeMData
  if let .const nm [] := e then
    if let some ci := (← getEnv).find? nm then
      if let some v := ci.value? then
        return ← unfoldConstE v
  return e

private partial def decodeNatPure (e0 : Lean.Expr) : Option Nat :=
  let e := e0.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero [] => some 0
  | .app (.const ``Nat.succ []) x => (· + 1) <$> decodeNatPure x
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then decodeNatPure (e.getArg! 1) else none

private partial def decodeNatE (e0 : Lean.Expr) : OptionT MetaM Nat := do
  let e ← unfoldConstE e0
  match decodeNatPure e with
  | some n => return n
  | none =>
    match decodeNatPure (← whnf e) with
    | some n => return n
    | none => failure

private def decodeBoolE (e0 : Lean.Expr) : OptionT MetaM Bool := do
  let e ← unfoldConstE e0
  match e with
  | .const ``Bool.true [] => return true
  | .const ``Bool.false [] => return false
  | _ =>
    match (← whnf e).consumeMData with
    | .const ``Bool.true [] => return true
    | .const ``Bool.false [] => return false
    | _ => failure

private def decodeStringE (e0 : Lean.Expr) : OptionT MetaM String := do
  let e ← unfoldConstE e0
  match e with
  | .lit (.strVal s) => return s
  | _ =>
    match (← whnf e).consumeMData with
    | .lit (.strVal s) => return s
    | _ => failure

private def decodeUInt32E (e0 : Lean.Expr) : OptionT MetaM UInt32 := do
  let e ← unfoldConstE e0
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return UInt32.ofNat (← decodeNatE (e.getArg! 1))
  else if e.isAppOfArity ``UInt32.ofNat 1 then
    return UInt32.ofNat (← decodeNatE (e.getArg! 0))
  else if e.isAppOfArity ``UInt32.ofBitVec 1 then
    let bv ← unfoldConstE (e.getArg! 0)
    if bv.isAppOfArity ``BitVec.ofNat 2 then
      return UInt32.ofNat (← decodeNatE (bv.getArg! 1))
    else if bv.isAppOfArity ``OfNat.ofNat 3 then
      return UInt32.ofNat (← decodeNatE (bv.getArg! 1))
    else failure
  else failure

private def decodeUInt8Pure (e0 : Lean.Expr) : Option UInt8 :=
  let e := e0.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then
    UInt8.ofNat <$> decodeNatPure (e.getArg! 1)
  else if e.isAppOfArity ``UInt8.ofNat 1 then
    UInt8.ofNat <$> decodeNatPure (e.getArg! 0)
  else if e.isAppOfArity ``UInt8.ofBitVec 1 then
    let bv := (e.getArg! 0).consumeMData
    if bv.isAppOfArity ``BitVec.ofNat 2 then
      UInt8.ofNat <$> decodeNatPure (bv.getArg! 1)
    else if bv.isAppOfArity ``OfNat.ofNat 3 then
      UInt8.ofNat <$> decodeNatPure (bv.getArg! 1)
    else none
  else none

private def decodeWNormConfigE (e0 : Lean.Expr) : OptionT MetaM WNormConfig := do
  let e ← unfoldConstE e0
  let e ← if e.isAppOfArity ``WNormConfig.mk 11 then pure e else pure (← whnf e).consumeMData
  if !e.isAppOfArity ``WNormConfig.mk 11 then failure
  let args := e.getAppArgs
  return {
    maxParams := ← decodeNatE args[0]!
    spSlot := ← decodeUInt32E args[1]!
    initFlagSlot := ← decodeUInt32E args[2]!
    initFnName := ← decodeStringE args[3]!
    resetSpOnExportedEntry := ← decodeBoolE args[4]!
    isolatedState := ← decodeBoolE args[5]!
    auxStackBytes := ← decodeNatE args[6]!
    inlineMaxInstrs := ← decodeNatE args[7]!
    inlineRounds := ← decodeNatE args[8]!
    inlineCallerMaxInstrs := ← decodeNatE args[9]!
    inlineMaxAddedInstrs := ← decodeNatE args[10]!
  }

private partial def decodeUInt8ListInto (env : Array Lean.Expr) (e0 : Lean.Expr)
    (acc : ByteArray) : OptionT MetaM ByteArray := do
  let e ← unfoldConstE e0
  match e with
  | .letE _ _ v b _ =>
    decodeUInt8ListInto (env.push v) b acc
  | .bvar idx =>
    if idx < env.size then
      let subIdx := env.size - 1 - idx
      decodeUInt8ListInto (env.extract 0 subIdx) env[subIdx]! acc
    else failure
  | _ =>
    if e.isAppOfArity ``List.cons 3 then
      let some b := decodeUInt8Pure (e.getArg! 1) | failure
      decodeUInt8ListInto env (e.getArg! 2) (acc.push b)
    else if e.isAppOfArity ``List.nil 1 then
      return acc
    else failure

private partial def decodeByteArrayInto (e0 : Lean.Expr) (acc : ByteArray) :
    OptionT MetaM ByteArray := do
  let e ← unfoldConstE e0
  if e.isConstOf ``ByteArray.empty then
    return acc
  else if e.isAppOfArity ``ByteArray.emptyWithCapacity 1 then
    return acc
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    let acc1 ← decodeByteArrayInto (e.getArg! 4) acc
    decodeByteArrayInto (e.getArg! 5) acc1
  else if e.isAppOfArity ``Append.append 4 then
    let acc1 ← decodeByteArrayInto (e.getArg! 2) acc
    decodeByteArrayInto (e.getArg! 3) acc1
  else if e.isAppOfArity ``ByteArray.append 2 then
    let acc1 ← decodeByteArrayInto (e.getArg! 0) acc
    decodeByteArrayInto (e.getArg! 1) acc1
  else if e.isAppOfArity ``ByteArray.mk 1 then
    let arrE ← unfoldConstE (e.getArg! 0)
    if arrE.isAppOfArity ``List.toArray 2 || arrE.isAppOfArity ``Array.mk 2 then
      decodeUInt8ListInto #[] (arrE.getArg! 1) acc
    else failure
  else failure

/-- `materialize_wasm_mod! <name> <cfg> <bytes>`: decodes and normalizes `<bytes>` via
`decodeNormalizeWasm <cfg> <bytes>` at elaboration time, emits exposed safe definitions
`<name>_fn_<i> : WFunc`, `<name> : WModule`, and kernel-checked `<= std3` theorems
`<name>_valid : validateModule <name> = true` and `<name>_acyclic : wasmAcyclic <name> = true`. -/
syntax (name := materializeWasmModCmd)
  "materialize_wasm_mod! " ident term:max term:max : command

@[command_elab materializeWasmModCmd]
meta def elabMaterializeWasmMod : CommandElab := fun stx => do
  let `(materializeWasmModCmd| materialize_wasm_mod! $modId:ident $cfgTerm:term $bytesTerm:term) :=
    stx | throwUnsupportedSyntax
  let (cfg, bs) ← liftTermElabM do
    let eCfg ← Term.elabTermEnsuringType cfgTerm (mkConst ``WNormConfig)
    let eBs ← Term.elabTermEnsuringType bytesTerm (mkConst ``ByteArray)
    Term.synthesizeSyntheticMVarsNoPostponing
    let eCfg ← instantiateMVars eCfg
    let eBs ← instantiateMVars eBs
    let some cfg ← (decodeWNormConfigE eCfg).run
      | throwError "materialize_wasm_mod!: could not decode WNormConfig literal"
    let some bs ← (decodeByteArrayInto eBs ByteArray.empty).run
      | throwError "materialize_wasm_mod!: could not decode ByteArray literal"
    pure (cfg, bs)
  let wm ← match decodeNormalizeWasm cfg bs with
    | .ok wm => pure wm
    | .error err => throwError "materialize_wasm_mod!: decodeNormalizeWasm failed: {err}"
  if !validateModule wm then
    throwError "materialize_wasm_mod!: validateModule failed"
  if !wasmAcyclic wm then
    throwError "materialize_wasm_mod!: wasmAcyclic failed (guest must be callee-first acyclic)"
  let fnTypes ← match resolveModuleFnTypes wm with
    | some fts => pure fts
    | none => throwError "materialize_wasm_mod!: resolveModuleFnTypes failed"
  let ns ← getCurrNamespace
  let baseName := ns ++ modId.getId
  let mut fnNames : Array Name := #[]
  for h : i in [0:wm.funcs.length] do
    let fnName := baseName.appendAfter s!"_fn_{i}"
    let fnVal := mkWFuncExpr wm.funcs[i]
    liftCoreM <| addSafeExposedDef fnName (mkConst ``WFunc) fnVal
    fnNames := fnNames.push fnName
  let fnRefs := fnNames.toList.map mkConst
  liftCoreM <| addSafeExposedDef baseName (mkConst ``WModule) (mkWModuleExpr wm fnRefs)
  -- Emit fnTypes def so per-fn `validateFunc` proofs don't re-reduce `resolveModuleFnTypes`.
  let ftName := baseName.appendAfter "_fnTypes"
  let tyFnTypes := mkApp (mkConst ``List [0]) (mkConst ``WFuncTy)
  liftCoreM <| addSafeExposedDef ftName tyFnTypes
    (mkListExpr (mkConst ``WFuncTy) (fnTypes.map mkWFuncTyExpr))
  let modRef := mkConst baseName
  let ftRef := mkConst ftName
  -- Per-function `validateFunc` and `wasmSeqCallsBelow` kernel `rfl` theorems.
  let mut valFnNames : Array Name := #[]
  let mut acycFnNames : Array Name := #[]
  for i in [0:wm.funcs.length] do
    let fRef := mkConst fnNames[i]!
    let vNm := baseName.appendAfter s!"_valid_fn_{i}"
    let vLhs := mkApp3 (mkConst ``validateFunc) modRef ftRef fRef
    liftCoreM <| addBoolEqTrueRflThm vNm vLhs
    valFnNames := valFnNames.push vNm
    let aNm := baseName.appendAfter s!"_acyc_fn_{i}"
    let aLhs := mkApp2 (mkConst ``wasmSeqCallsBelow) (mkNatLit i)
      (mkApp (mkConst ``WFunc.body) fRef)
    liftCoreM <| addBoolEqTrueRflThm aNm aLhs
    acycFnNames := acycFnNames.push aNm
  -- Assemble `m.funcs.all (validateFunc m fnTypes) = true`
  let predVal := mkApp2 (mkConst ``validateFunc) modRef ftRef
  let mut pfAllVal := mkApp2 (mkConst ``list_all_nil_true) (mkConst ``WFunc) predVal
  let mut tailRefs : List Lean.Expr := []
  for j in [0:wm.funcs.length] do
    let idx := wm.funcs.length - 1 - j
    let fRef := mkConst fnNames[idx]!
    let tailExpr := mkListExpr (mkConst ``WFunc) tailRefs
    pfAllVal := mkAppN (mkConst ``list_all_cons_true)
      #[mkConst ``WFunc, predVal, fRef, tailExpr, mkConst valFnNames[idx]!, pfAllVal]
    tailRefs := fRef :: tailRefs
  -- Assemble `validateModule <name> = true`
  let tyOptFt := mkApp (mkConst ``Option [0]) tyFnTypes
  let someFt := mkApp2 (mkConst ``Option.some [0]) tyFnTypes ftRef
  let pfRes := mkApp2 (mkConst ``Eq.refl [1]) tyOptFt someFt
  let pfBoolTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pfValMod := mkAppN (mkConst ``validateModule_of_parts)
    #[modRef, ftRef, pfRes, pfBoolTrue, pfBoolTrue, pfBoolTrue, pfBoolTrue, pfBoolTrue, pfAllVal]
  liftCoreM <| addDecl (.thmDecl {
    name := baseName.appendAfter "_valid"
    levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
      (mkApp (mkConst ``validateModule) modRef) (mkConst ``Bool.true)
    value := pfValMod
  })
  -- Assemble `wasmAcyclic <name> = true`
  let mut pfAcyc := mkApp (mkConst ``wasmAcyclicAux_nil_true) (mkNatLit wm.funcs.length)
  let mut aTailRefs : List Lean.Expr := []
  for j in [0:wm.funcs.length] do
    let idx := wm.funcs.length - 1 - j
    let fRef := mkConst fnNames[idx]!
    let tailExpr := mkListExpr (mkConst ``WFunc) aTailRefs
    pfAcyc := mkAppN (mkConst ``wasmAcyclicAux_cons_true)
      #[mkNatLit idx, fRef, tailExpr, mkConst acycFnNames[idx]!, pfAcyc]
    aTailRefs := fRef :: aTailRefs
  liftCoreM <| addDecl (.thmDecl {
    name := baseName.appendAfter "_acyclic"
    levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
      (mkApp (mkConst ``wasmAcyclic) modRef) (mkConst ``Bool.true)
    value := pfAcyc
  })

end

end

end LeanQbe.T.Examples.GrindCheckers.WasmHost
