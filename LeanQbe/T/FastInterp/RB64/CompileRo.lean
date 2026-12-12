/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Emit

/-!
# Unified Direct QBE IR → RB64 Compiler with SLRO, `fnAddr`, `callInd`, & `stackalloc`

A7-clean, M1-clean (`0` proof imports, `0` `FastInterp.Instr`/`CallBank` imports) single-pass
compiler extending `QbeToRB64` uniformly across the full core IR without requiring
`ModuleNoStackAlloc`:
* `.roAddr sym k` → position-independent `RB64.Instr.roAddr d off` (`P.roBase + off`);
* `.fnAddr sym k` → existing `RB64.Instr.movi d (fnHandle idx)` (high-bit sentinel code handle,
  zero new ISA opcode);
* `.callInd fn bs args k` → `emitArgsTo ++ materializeArg ++ [RB64.Instr.bcalli ..]`;
* `.stackalloc size align ts body k` → `RB64.Instr.stackAddr d relOff` + lexical `done` join
  label pointing to `k`, backed by per-function 16-byte-aligned static slabs `Prog.fnStackBytes`
  and `Prog.spInit`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.QbeToRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64

mutual
/-- Exact emitted RB64 instruction count for `TFlat rs` under `dctx` (unified Ro+FnPtr+Stack). -/
def sizeRo (dctx : DepthCtx) {rs : List Ty} : TFlat rs → Nat
  | .let_ (ts := ts) op k => sizeOp op + sizeRo (dctx.pushDepth ts.length) k
  | .roAddr _ k => 1 + sizeRo (dctx.pushDepth 1) k
  | .fnAddr _ k => 1 + sizeRo (dctx.pushDepth 1) k
  | .load t a k => sizeLoad t a + sizeRo (dctx.pushDepth 1) k
  | .store v a k => sizeStore v a + sizeRo dctx k
  | .call _ (as := as) bs _ k _ => as.length + 1 + sizeRo (dctx.pushDepth bs.length) k
  | .callTable _ (as := as) bs idx _ k =>
    as.length + argImmCost idx + 1 + sizeRo (dctx.pushDepth bs.length) k
  | .callInd fn (as := as) bs _ k =>
    as.length + argImmCost fn + 1 + sizeRo (dctx.pushDepth bs.length) k
  | .stackalloc _ _ ts body k =>
    let bodyDctx : DepthCtx := { depth := dctx.depth + 1, lbls := [dctx.depth] }
    1 + sizeRo bodyDctx body + sizeRo (dctx.pushDepth ts.length) k
  | .jnz (.imm true) t _ => sizeRo dctx t
  | .jnz (.imm false) _ e => sizeRo dctx e
  | .jnz (.var _) t e => 1 + sizeRo dctx e + sizeRo dctx t
  | .jump j args =>
    match listNatGet? dctx.lbls j with
    | none => 1
    | some savedDepth => sizeJumpMoves dctx.depth savedDepth args
  | .ret vs => sizeRet vs
  | .exit _ _ => 1
  | .hlt => 1
  | .group (sig := sig) bodies k =>
    let dctx' : DepthCtx :=
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls }
    sizeRo dctx' k + sizeBlocksRo dctx' bodies

/-- Exact emitted RB64 instruction count for `TBlocks rs sig` (unified Ro+FnPtr+Stack). -/
def sizeBlocksRo (dctx : DepthCtx) {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons (ts := ts) b bs => sizeRo (dctx.pushDepth ts.length) b + sizeBlocksRo dctx bs
end

mutual
/-- Pure `Nat` upper bound on all slots touched while compiling `TFlat rs` (Ro+FnPtr+Stack). -/
def reqSlotsTFlatRo (dctx : DepthCtx) {rs : List Ty} : TFlat rs → Nat
  | .let_ (ts := ts) op k =>
    max (opReqSlots dctx.depth op) (reqSlotsTFlatRo (dctx.pushDepth ts.length) k)
  | .roAddr _ k =>
    max (dctx.depth + 1) (reqSlotsTFlatRo (dctx.pushDepth 1) k)
  | .fnAddr _ k =>
    max (dctx.depth + 1) (reqSlotsTFlatRo (dctx.pushDepth 1) k)
  | .load _ _ k =>
    max (dctx.depth + 1) (reqSlotsTFlatRo (dctx.pushDepth 1) k)
  | .store _ _ k =>
    max (dctx.depth + 2) (reqSlotsTFlatRo dctx k)
  | .call _ (as := as) bs _ k _ =>
    max (dctx.depth + max as.length bs.length) (reqSlotsTFlatRo (dctx.pushDepth bs.length) k)
  | .callTable _ (as := as) bs idx _ k =>
    max (dctx.depth + max (as.length + argImmCost idx) bs.length)
      (reqSlotsTFlatRo (dctx.pushDepth bs.length) k)
  | .callInd fn (as := as) bs _ k =>
    max (dctx.depth + max (as.length + argImmCost fn) bs.length)
      (reqSlotsTFlatRo (dctx.pushDepth bs.length) k)
  | .stackalloc _ _ ts body k =>
    let bodyDctx : DepthCtx := { depth := dctx.depth + 1, lbls := [dctx.depth] }
    max (dctx.depth + 1)
      (max (reqSlotsTFlatRo bodyDctx body) (reqSlotsTFlatRo (dctx.pushDepth ts.length) k))
  | .jnz (.imm true) t _ => reqSlotsTFlatRo dctx t
  | .jnz (.imm false) _ e => reqSlotsTFlatRo dctx e
  | .jnz (.var _) t e => max dctx.depth (max (reqSlotsTFlatRo dctx e) (reqSlotsTFlatRo dctx t))
  | .jump j (ts := ts) _ =>
    match listNatGet? dctx.lbls j with
    | none => dctx.depth
    | some savedDepth => max dctx.depth (savedDepth + ts.length) + ts.length
  | .ret _ => dctx.depth + rs.length
  | .exit _ _ => dctx.depth
  | .hlt => dctx.depth
  | .group (sig := sig) bodies k =>
    let dctx' : DepthCtx :=
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls }
    max (reqSlotsTFlatRo dctx' k) (reqSlotsTBlocksRo dctx' bodies)

/-- Pure `Nat` upper bound on slots touched by `TBlocks rs sig` (Ro+FnPtr+Stack). -/
def reqSlotsTBlocksRo (dctx : DepthCtx) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => dctx.depth
  | _, .cons (ts := ts) b bs =>
    max (reqSlotsTFlatRo (dctx.pushDepth ts.length) b) (reqSlotsTBlocksRo dctx bs)
end

/-- Pure `Nat` slot requirement for `fn`, checked `< 65536` prior to `UInt16.ofNat`. -/
def fnReqSlotsRo (fn : TFlatFn) : Nat :=
  max fn.as.length
    (max fn.rs.length (reqSlotsTFlatRo { depth := fn.as.length, lbls := [] } fn.body))

/-- Collect label PCs for a `group` block list starting at `pc` using `sizeRo`. -/
def collectGroupLblsRo {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → List LblInfo → List LblInfo
  | _, .nil, _, acc => acc
  | _, .cons (ts := ts) b bs, pc, acc =>
    let sz := sizeRo (dctx'.pushDepth ts.length) b
    let info : LblInfo := ⟨pc, savedDepth, ts.length⟩
    collectGroupLblsRo dctx' savedDepth bs (pc + sz) (info :: acc)

mutual
/-- Emit unified RB64 bytecode for `TFlat rs` starting at PC `base` under `ctx : RoCtx`. -/
def emitRo (base : Nat) (ctx : RoCtx) {rs : List Ty} : TFlat rs → List RB64.Instr
  | .let_ (ts := ts) op k =>
    let codeOp := emitOp ctx.depth op
    codeOp ++ emitRo (base + codeOp.length) (ctx.pushDepth ts.length) k
  | .roAddr sym k =>
    let ins : RB64.Instr := match lookupRoOff ctx.roTable sym with
      | some off => .roAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat off)
      | none => .trap
    [ins] ++ emitRo (base + 1) (ctx.pushDepth 1) k
  | .fnAddr sym k =>
    let ins : RB64.Instr := match lookupFnNameIdx ctx.fnTable sym with
      | some idx => .movi (UInt16.ofNat ctx.depth) (fnHandle (UInt32.ofNat idx))
      | none => .trap
    [ins] ++ emitRo (base + 1) (ctx.pushDepth 1) k
  | .load t a k =>
    let codeLd := emitLoad ctx.depth t a
    codeLd ++ emitRo (base + codeLd.length) (ctx.pushDepth 1) k
  | .store v a k =>
    let codeSt := emitStore ctx.depth v a
    codeSt ++ emitRo (base + codeSt.length) ctx k
  | .call f (as := as) bs args k _ =>
    let pre := emitArgsTo ctx.depth ctx.depth args
    let callIns : RB64.Instr := match lookupFnIdx ctx.fnTable f as bs with
      | some idx => .bcall (UInt32.ofNat idx) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
      | none => .trap
    pre ++ [callIns] ++ emitRo (base + pre.length + 1) (ctx.pushDepth bs.length) k
  | .callTable tbl (as := as) bs idx args k =>
    let preArgs := emitArgsTo ctx.depth ctx.depth args
    let (preIdx, idxSlot, _) := materializeArg ctx.depth (ctx.depth + as.length) idx
    let callIns : RB64.Instr := match lookupCallTableIdx ctx.ctTable tbl as bs with
      | some tblIdx =>
        .bcallt (UInt32.ofNat tblIdx) idxSlot
          (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
      | none => .trap
    preArgs ++ preIdx ++ [callIns] ++
      emitRo (base + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) k
  | .callInd fn (as := as) bs args k =>
    let preArgs := emitArgsTo ctx.depth ctx.depth args
    let (prePtr, ptrSlot, _) := materializeArg ctx.depth (ctx.depth + as.length) fn
    let callIns : RB64.Instr :=
      .bcalli ptrSlot (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
        (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
    preArgs ++ prePtr ++ [callIns] ++
      emitRo (base + preArgs.length + prePtr.length + 1) (ctx.pushDepth bs.length) k
  | .stackalloc size align ts body k =>
    let relOff := stackAlignUp ctx.stackOff align
    let spNext := relOff + size
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := base + 1 + sizeRo bodyDctx body
    let bodyCtx : RoCtx :=
      { ctx with
        depth := ctx.depth + 1
        lbls := [⟨donePc, ctx.depth, ts.length⟩]
        stackOff := spNext }
    [.stackAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat relOff)] ++
      emitRo (base + 1) bodyCtx body ++
      emitRo donePc (ctx.pushDepth ts.length) k
  | .jnz (.imm true) t _ => emitRo base ctx t
  | .jnz (.imm false) _ e => emitRo base ctx e
  | .jnz (.var i) t e =>
    let szE := sizeRo ctx.toDepth e
    let brIns := RB64.Instr.bnez (slotOf ctx.depth i) (UInt32.ofNat (base + 1 + szE))
    [brIns] ++ emitRo (base + 1) ctx e ++ emitRo (base + 1 + szE) ctx t
  | .jump j args =>
    match listLblGet? ctx.lbls j with
    | none => [.trap]
    | some info => emitJumpMoves ctx.depth info.savedDepth info.pc args
  | .ret vs => emitRet ctx.depth vs
  | .exit _ _ => [.trap]
  | .hlt => [.trap]
  | .group (sig := sig) bodies k =>
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let kSize := sizeRo dctx' k
    let lbls' := collectGroupLblsRo dctx' ctx.depth bodies (base + kSize) ctx.lbls
    let ctx' := { ctx with lbls := lbls' }
    emitRo base ctx' k ++ emitBlocksRo (base + kSize) ctx' bodies

/-- Emit unified RB64 bytecode for `TBlocks rs sig` starting at PC `base`. -/
def emitBlocksRo (base : Nat) (ctx : RoCtx) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List RB64.Instr
  | _, .nil => []
  | _, .cons (ts := ts) b bs =>
    let bodyCtx := ctx.pushDepth ts.length
    let codeB := emitRo base bodyCtx b
    codeB ++ emitBlocksRo (base + codeB.length) ctx bs
end

/-- Emit unified RB64 bytecode, `FnInfo`, and 16-byte-aligned stack slab size for one `TFlatFn`. -/
def compileTFlatRoStep (fnTable : List FnEntry) (roTable : List RoEntry) (entry : Nat)
    (fn : TFlatFn) (ctTable : List CallTableKey := []) :
    Except CompileError (Array RB64.Instr × RB64.FnInfo × String × UInt32) :=
  let numSlots := fnReqSlotsRo fn
  let slab := fnStackSlabBytes fn.body
  if !(numSlots < 65536) then
    .error (.slotOverflow fn.name)
  else
    let ctx : RoCtx :=
      { depth := fn.as.length, lbls := [], fnTable := fnTable,
        ctTable := ctTable, roTable := roTable, stackOff := 0 }
    let fnCode := emitRo entry ctx fn.body
    if !(entry + fnCode.length < 2 ^ 32 && slab < 2 ^ 32) then
      .error .codeOverflow
    else
      let info : RB64.FnInfo := {
        entry := UInt32.ofNat entry
        codeLen := UInt32.ofNat fnCode.length
        arity := UInt16.ofNat fn.as.length
        retCount := UInt16.ofNat fn.rs.length
        numSlots := UInt16.ofNat numSlots
      }
      .ok (fnCode.toArray, info, fn.name, UInt32.ofNat slab)

/-- Sequential unified `TFlatFn` compilation loop accumulating `fnStackBytes`, `spInit`, `roBase`.
-/
def compileTFlatRoFnsLoop (fnTable : List FnEntry) (roTable : List RoEntry)
    (ctTable : List CallTableKey) (callTables : Array (Array UInt32))
    (roBase spInit : UInt64) :
    List TFlatFn → Array RB64.Instr → Array RB64.FnInfo → Array String → Array UInt32 →
      Except CompileError RB64.Prog
  | [], codeAcc, infoAcc, nameAcc, slabAcc =>
    if !(codeAcc.size < 2 ^ 32 && infoAcc.size < 2 ^ 32 && callTables.size < 2 ^ 32) then
      .error .codeOverflow
    else
      let stackBytes := if infoAcc.isEmpty then #[] else slabAcc
      .ok { code := codeAcc, fns := infoAcc, fnNames := nameAcc, callTables := callTables,
            fnStackBytes := stackBytes, spInit := spInit, roBase := roBase }
  | fn :: rest, codeAcc, infoAcc, nameAcc, slabAcc =>
    match compileTFlatRoStep fnTable roTable codeAcc.size fn ctTable with
    | .error e => .error e
    | .ok (codeArr, info, nm, slab) =>
      compileTFlatRoFnsLoop fnTable roTable ctTable callTables roBase spInit rest
        (codeAcc ++ codeArr) (infoAcc.push info) (nameAcc.push nm) (slabAcc.push slab)

/-- Compile pre-reified `TFlatFn` functions with SLRO, `fnAddr`, `callInd`, and `stackalloc`. -/
def compileFlatRo (externs : List Extern) (rodata : List RodataDef) (fns : List TFlatFn)
    (roBase : UInt64 := 0) (spInit : UInt64 := defaultFastStackSp) :
    Except CompileError RB64.Prog :=
  if !externs.isEmpty then
    .error (.hasExterns (externs.map (·.name)))
  else if !checkTFlatNamesNodup externs fns then
    .error .duplicateFnNames
  else if spInit.toNat % 16 != 0 then
    .error (.unsupportedConstruct "" "unaligned spInit")
  else
    match buildRoTable rodata with
    | .error e => .error (.unsupportedConstruct "" e)
    | .ok (roTable, _) =>
      let sigs := fns.map tflatFnSig
      let fnNames := fns.map (·.name)
      let roNames := rodata.map RodataDef.name
      match checkTFlatRoFns sigs fnNames roNames fns with
      | .error e => .error e
      | .ok () =>
        let fnTable := fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
        let ctKeys := collectFnsCallTables fns
        let callTables := resolveCallTables fnTable ctKeys
        compileTFlatRoFnsLoop fnTable roTable ctKeys callTables roBase spInit fns #[] #[] #[] #[]

/-- Compile a `LeanQbe.T.Module` uniformly to `RB64.Prog` supporting `.roAddr`, `.fnAddr`,
`.callInd`, `.callTable`, `.call`, and `.stackalloc` (no `ModuleNoStackAlloc` gate). -/
def compileModuleRo (M : Module) (roBase : UInt64 := 0)
    (spInit : UInt64 := defaultFastStackSp) : Except CompileError RB64.Prog :=
  if !M.externs.isEmpty then
    .error (.hasExterns (M.externs.map (·.name)))
  else if !M.checkNamesNodup then
    .error .duplicateFnNames
  else if spInit.toNat % 16 != 0 then
    .error (.unsupportedConstruct "" "unaligned spInit")
  else
    match buildRoTable M.rodata with
    | .error e => .error (.unsupportedConstruct "" e)
    | .ok (roTable, _) =>
      let sigs := M.fns.map Fn.sig
      let fnNames := M.fns.map Fn.name
      let roNames := M.rodata.map RodataDef.name
      match reifyCheckFnsRo sigs fnNames roNames M.fns with
      | .error e => .error e
      | .ok flatFns =>
        let fnTable := flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
        let ctKeys := collectFnsCallTables flatFns
        let callTables := resolveCallTables fnTable ctKeys
        compileTFlatRoFnsLoop fnTable roTable ctKeys callTables roBase spInit flatFns
          #[] #[] #[] #[]

end LeanQbe.T.FastInterp.QbeToRB64
