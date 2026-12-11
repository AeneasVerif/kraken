/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Compile

/-!
# FastInterp Stack-Allocating Bytecode Compiler (`LeanQbe.T.FastInterp.CompileStack`)

Extends `LeanQbe.T.FastInterp.Compile` to compile `Expr.stackalloc` (`TFlat.stackalloc`) into
flat `FastInterp.Prog` bytecode using `Instr.stackAddr` (packed opcode `132`) and per-function
16-byte-aligned stack slabs (`Prog.fnStackBytes`, `Prog.spInit`):
* `stackAlignUp`, `tflatMaxStackBytes`, `fnStackSlabBytes`: lexical high-water-mark stack layout
  reusing stack offsets across sequential `stackalloc`s and isolating nested `stackalloc`s.
* `sizeStack` / `emitStack`: single-pass emission without back-patching, binding `p : i64` via
  `Instr.stackAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat relOff)` and wiring `done` (`lbl 0`)
  to `donePc = base + 1 + sizeStack bodyDctx body` under isolated label context `[doneInfo]`.
* `compileFlatStack` / `compileStack`: whole-module compilation populating `fnStackBytes` and
  16-byte-aligned `spInit` while keeping `FastInterp.compile` rejecting `.stackalloc`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-- Default 16-byte-aligned guest stack top (`64 KiB`) for `compileStack`. -/
def defaultFastStackSp : UInt64 := 0x10000

/-- Round `off` up to the next multiple of `align` (`0 < align`). -/
def stackAlignUp (off align : Nat) : Nat :=
  ((off + align - 1) / align) * align

mutual
/-- Lexical high-water-mark stack byte offset required by `tf` starting from `spCur`. -/
def tflatMaxStackBytes (spCur : Nat) {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ | .callTable _ _ _ _ k =>
    tflatMaxStackBytes spCur k
  | .stackalloc size align _ body k =>
    let relOff := stackAlignUp spCur align
    let spNext := relOff + size
    max (tflatMaxStackBytes spNext body) (tflatMaxStackBytes spCur k)
  | .jnz _ t e => max (tflatMaxStackBytes spCur t) (tflatMaxStackBytes spCur e)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => spCur
  | .group bodies k => max (tblocksMaxStackBytes spCur bodies) (tflatMaxStackBytes spCur k)

/-- Lexical high-water-mark stack byte offset across `TBlocks`. -/
def tblocksMaxStackBytes (spCur : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => spCur
  | _, .cons b bs => max (tflatMaxStackBytes spCur b) (tblocksMaxStackBytes spCur bs)
end

/-- 16-byte-aligned per-function stack frame slab size for `tf`. -/
def fnStackSlabBytes {rs : List Ty} (tf : TFlat rs) : Nat :=
  stackAlignUp (tflatMaxStackBytes 0 tf) 16

/-- Prefix sum of per-function stack frame slabs `slabs[0 .. k)`. -/
def prefixStackBytes (slabs : Array UInt32) : Nat → Nat
  | 0 => 0
  | k + 1 => prefixStackBytes slabs k + (slabs.getD k 0).toNat

/-- Total sum of all per-function stack frame slabs in `P` (static acyclic upper bound). -/
def Prog.totalStackBytes (P : Prog) : Nat :=
  prefixStackBytes P.fnStackBytes P.fnStackBytes.size

/-! ## Supported Fragment & Call-Table Collection with `.stackalloc` -/

mutual
/-- Supported `TFlat` predicate with `.stackalloc` (`checkStackAllocOk` + scalar `ts`). -/
def tflatFiStackSupported (sigs : List SigEntry) {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => opCodeFiSupported op.code && tflatFiStackSupported sigs k
  | .roAddr _ _ => false
  | .load t _ k => tyFiMemSupported t && tflatFiStackSupported sigs k
  | .store (t := t) _ _ k => tyFiMemSupported t && tflatFiStackSupported sigs k
  | .call f (as := as) bs _ k _ =>
    sigs.any (SigEntry.beq (f, as, bs)) && tflatFiStackSupported sigs k
  | .callTable tbl (as := as) bs _ _ k =>
    as.length < 65536 && bs.length < 65536 &&
    tbl.targets.all (fun f => sigs.any (SigEntry.beq (f, as, bs))) &&
    tflatFiStackSupported sigs k
  | .stackalloc size align ts body k =>
    checkStackAllocOk size align &&
    ts.all tyFiSupported &&
    ts.length < 65536 &&
    tflatFiStackSupported sigs body &&
    tflatFiStackSupported sigs k
  | .jnz _ t e => tflatFiStackSupported sigs t && tflatFiStackSupported sigs e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k => tblocksFiStackSupported sigs bodies && tflatFiStackSupported sigs k

/-- Supported `TBlocks` predicate with `.stackalloc`. -/
def tblocksFiStackSupported (sigs : List SigEntry) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatFiStackSupported sigs b && tblocksFiStackSupported sigs bs
end

/-- Supported `Fn` predicate with `.stackalloc`. -/
def fnFiStackSupported (sigs : List SigEntry) (fn : Fn) : Bool :=
  let tf := reifyFunc fn.body
  fn.as.all tyFiSupported &&
  fn.rs.all tyFiSupported &&
  tf.wfCheck (pushTypes fn.as []) [] &&
  tflatFiStackSupported sigs tf

/-- Supported `Module` predicate with `.stackalloc`. -/
def moduleFiStackSupported (M : Module) : Bool :=
  let sigs := M.fns.map Fn.sig
  M.externs.isEmpty &&
  M.checkNamesNodup &&
  M.fns.all (fnFiStackSupported sigs)

mutual
/-- Collect all `(tbl, as, bs)` call-table sites in `tf` (traversing `.stackalloc` `body` and `k`).
-/
def collectTFlatCallTablesStack {rs : List Ty} (acc : List CallTableKey) :
    TFlat rs → List CallTableKey
  | .let_ _ k | .roAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ =>
    collectTFlatCallTablesStack acc k
  | .callTable tbl (as := as) bs _ _ k =>
    let key : CallTableKey := (tbl, as, bs)
    let acc' := if acc.any (CallTableKey.beq key) then acc else acc ++ [key]
    collectTFlatCallTablesStack acc' k
  | .stackalloc _ _ _ body k =>
    collectTFlatCallTablesStack (collectTFlatCallTablesStack acc body) k
  | .jnz _ t e => collectTFlatCallTablesStack (collectTFlatCallTablesStack acc t) e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => acc
  | .group bodies k => collectTFlatCallTablesStack (collectTBlocksCallTablesStack acc bodies) k

/-- Collect all `(tbl, as, bs)` call-table sites across `TBlocks` (with `.stackalloc`). -/
def collectTBlocksCallTablesStack {rs : List Ty} (acc : List CallTableKey) :
    {sig : List (List Ty)} → TBlocks rs sig → List CallTableKey
  | _, .nil => acc
  | _, .cons b bs => collectTBlocksCallTablesStack (collectTFlatCallTablesStack acc b) bs
end

/-- Collect all `(tbl, as, bs)` call-table sites across `fns` (with `.stackalloc`). -/
def collectFnsCallTablesStack (fns : List TFlatFn) : List CallTableKey :=
  fns.foldl (fun acc fn => collectTFlatCallTablesStack acc fn.body) []

/-! ## Instruction Size (`sizeStack`) and Pure Emission (`emitStack`) -/

mutual
/-- Exact emitted bytecode length for `TFlat rs` under `dctx` (with `.stackalloc`). -/
def sizeStack (dctx : DepthCtx) {rs : List Ty} : TFlat rs → Nat
  | .let_ (ts := ts) op k => sizeOp op + sizeStack (dctx.pushDepth ts.length) k
  | .roAddr _ _ => 1
  | .load _ a k => argImmCost a + 1 + sizeStack (dctx.pushDepth 1) k
  | .store v a k => argImmCost v + argImmCost a + 1 + sizeStack dctx k
  | .call _ (as := as) bs _ k _ => as.length + 1 + sizeStack (dctx.pushDepth bs.length) k
  | .callTable _ (as := as) bs idx _ k =>
    as.length + argImmCost idx + 1 + sizeStack (dctx.pushDepth bs.length) k
  | .stackalloc _ _ ts body k =>
    let bodyDctx : DepthCtx := { depth := dctx.depth + 1, lbls := [dctx.depth] }
    1 + sizeStack bodyDctx body + sizeStack (dctx.pushDepth ts.length) k
  | .jnz (.imm true) t _ => sizeStack dctx t
  | .jnz (.imm false) _ e => sizeStack dctx e
  | .jnz (.var _) t e => 1 + sizeStack dctx e + sizeStack dctx t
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
    sizeStack dctx' k + sizeBlocksStack dctx' bodies

/-- Exact emitted bytecode length for `TBlocks rs sig` laid out sequentially (with `.stackalloc`).
-/
def sizeBlocksStack (dctx : DepthCtx) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons (ts := ts) b bs => sizeStack (dctx.pushDepth ts.length) b + sizeBlocksStack dctx bs
end

/-- Build `LblInfo` entries for each block of a `group` starting at `pc` using `sizeStack`. -/
def collectGroupLblsStack {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → List LblInfo → List LblInfo
  | _, .nil, _, acc => acc
  | _, .cons (ts := ts) b bs, pc, acc =>
    let sz := sizeStack (dctx'.pushDepth ts.length) b
    let info : LblInfo := ⟨pc, savedDepth, ts.length⟩
    collectGroupLblsStack dctx' savedDepth bs (pc + sz) (info :: acc)

mutual
/-- Emit flat bytecode for `TFlat rs` starting at `base` under `(ctx, spCur)`. -/
def emitStack (base : Nat) (ctx : Ctx) (spCur : Nat) {rs : List Ty} : TFlat rs → List Instr
  | .let_ (ts := ts) op k =>
    let codeOp := emitOp ctx.depth op
    codeOp ++ emitStack (base + codeOp.length) (ctx.pushDepth ts.length) spCur k
  | .roAddr _ _ => [.trap]
  | .load t a k =>
    let codeLd := emitLoad ctx.depth t a
    codeLd ++ emitStack (base + codeLd.length) (ctx.pushDepth 1) spCur k
  | .store v a k =>
    let codeSt := emitStore ctx.depth v a
    codeSt ++ emitStack (base + codeSt.length) ctx spCur k
  | .call f (as := as) bs args k _ =>
    let pre := emitArgsTo ctx.depth ctx.depth args
    let callIns := match lookupFnIdx ctx.fnTable f as bs with
      | some idx => .call (UInt32.ofNat idx) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
      | none => .trap
    pre ++ [callIns] ++ emitStack (base + pre.length + 1) (ctx.pushDepth bs.length) spCur k
  | .callTable tbl (as := as) bs idx args k =>
    let preArgs := emitArgsTo ctx.depth ctx.depth args
    let (preIdx, idxSlot, _) := materializeArg ctx.depth (ctx.depth + as.length) idx
    let callIns := match lookupCallTableIdx ctx.ctTable tbl as bs with
      | some tblIdx =>
        .callTable (UInt32.ofNat tblIdx) idxSlot
          (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
      | none => .trap
    preArgs ++ preIdx ++ [callIns] ++
      emitStack (base + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) spCur k
  | .stackalloc size align ts body k =>
    let relOff := stackAlignUp spCur align
    let spNext := relOff + size
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := base + 1 + sizeStack bodyDctx body
    let bodyCtx : Ctx :=
      { ctx with depth := ctx.depth + 1, lbls := [⟨donePc, ctx.depth, ts.length⟩] }
    [.stackAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat relOff)] ++
      emitStack (base + 1) bodyCtx spNext body ++
      emitStack donePc (ctx.pushDepth ts.length) spCur k
  | .jnz (.imm true) t _ => emitStack base ctx spCur t
  | .jnz (.imm false) _ e => emitStack base ctx spCur e
  | .jnz (.var i) t e =>
    let szE := sizeStack ctx.toDepth e
    let brIns := Instr.jnz (slotOf ctx.depth i) (UInt32.ofNat (base + 1 + szE))
    [brIns] ++ emitStack (base + 1) ctx spCur e ++ emitStack (base + 1 + szE) ctx spCur t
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
    let kSize := sizeStack dctx' k
    let lbls' := collectGroupLblsStack dctx' ctx.depth bodies (base + kSize) ctx.lbls
    let ctx' := { ctx with lbls := lbls' }
    emitStack base ctx' spCur k ++ emitBlocksStack (base + kSize) ctx' spCur bodies

/-- Emit flat bytecode for `TBlocks rs sig` starting at `base` under `(ctx, spCur)`. -/
def emitBlocksStack (base : Nat) (ctx : Ctx) (spCur : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List Instr
  | _, .nil => []
  | _, .cons (ts := ts) b bs =>
    let bodyCtx := ctx.pushDepth ts.length
    let codeB := emitStack base bodyCtx spCur b
    codeB ++ emitBlocksStack (base + codeB.length) ctx spCur bs
end

/-! ## Diagnostics & Whole-Module Stack-Enabled Compilation (`compileStack`) -/

mutual
/-- Validate `TFlat` constructs including `.stackalloc`, returning a `CompileError` on failure. -/
def checkTFlatStackErr (sigs : List SigEntry) (fnName : String) {rs : List Ty} :
    TFlat rs → Except CompileError Unit
  | .let_ op k =>
    if opCodeFiSupported op.code then checkTFlatStackErr sigs fnName k
    else .error (.unsupportedConstruct fnName "unsupported OpCode")
  | .roAddr _ _ => .error (.unsupportedConstruct fnName "roAddr not supported")
  | .load t _ k =>
    if tyFiMemSupported t then checkTFlatStackErr sigs fnName k
    else .error (.unsupportedConstruct fnName "unsupported load type")
  | .store (t := t) _ _ k =>
    if tyFiMemSupported t then checkTFlatStackErr sigs fnName k
    else .error (.unsupportedConstruct fnName "unsupported store type")
  | .call f (as := as) bs _ k _ =>
    if sigs.any (SigEntry.beq (f, as, bs)) then checkTFlatStackErr sigs fnName k
    else .error (.unknownCall fnName f)
  | .callTable tbl (as := as) bs _ _ k =>
    if !(as.length < 65536 && bs.length < 65536) then
      .error (.slotOverflow fnName)
    else
      match tbl.targets.find? (fun f => !sigs.any (SigEntry.beq (f, as, bs))) with
      | some f => .error (.unknownCall fnName f)
      | none => checkTFlatStackErr sigs fnName k
  | .stackalloc size align ts body k =>
    if !checkStackAllocOk size align then
      .error (.unsupportedConstruct fnName "invalid stackalloc size/align")
    else if !ts.all tyFiSupported then
      .error (.unsupportedConstruct fnName "unsupported stackalloc result type")
    else if !(ts.length < 65536) then
      .error (.slotOverflow fnName)
    else do
      checkTFlatStackErr sigs fnName body
      checkTFlatStackErr sigs fnName k
  | .jnz _ t e => do
    checkTFlatStackErr sigs fnName t
    checkTFlatStackErr sigs fnName e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => .ok ()
  | .group bodies k => do
    checkTBlocksStackErr sigs fnName bodies
    checkTFlatStackErr sigs fnName k

/-- Validate `TBlocks` constructs including `.stackalloc`. -/
def checkTBlocksStackErr (sigs : List SigEntry) (fnName : String) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Except CompileError Unit
  | _, .nil => .ok ()
  | _, .cons b bs => do
    checkTFlatStackErr sigs fnName b
    checkTBlocksStackErr sigs fnName bs
end

/-- Validate a pre-reified `TFlatFn` including `.stackalloc`. -/
def checkTFlatFnStackErr (sigs : List SigEntry) (fn : TFlatFn) : Except CompileError Unit :=
  match checkFnSigAndSlots fn.name fn.as fn.rs with
  | .error e => .error e
  | .ok () =>
    if !fn.wfCheck then .error (.illScoped fn.name)
    else checkTFlatStackErr sigs fn.name fn.body

/-- Validate all `TFlatFn` definitions in `fns` including `.stackalloc`. -/
def checkTFlatFnsStack (sigs : List SigEntry) : List TFlatFn → Except CompileError Unit
  | [] => .ok ()
  | fn :: rest =>
    match checkTFlatFnStackErr sigs fn with
    | .error e => .error e
    | .ok () => checkTFlatFnsStack sigs rest

/-- Reify and validate a single `Fn` in one pass (`1x reifyFunc`, with `.stackalloc`). -/
def reifyCheckFnStackErr (sigs : List SigEntry) (fn : Fn) : Except CompileError TFlatFn :=
  match checkFnSigAndSlots fn.name fn.as fn.rs with
  | .error e => .error e
  | .ok () =>
    let tf := reifyFunc fn.body
    if !(tf.wfCheck (pushTypes fn.as []) []) then
      .error (.illScoped fn.name)
    else
      match checkTFlatStackErr sigs fn.name tf with
      | .error e => .error e
      | .ok () => .ok ⟨fn.name, fn.as, fn.rs, tf⟩

/-- Reify and validate all `fns` sequentially (`1x reifyFunc` per fn, with `.stackalloc`). -/
def reifyCheckFnsStack (sigs : List SigEntry) : List Fn → Except CompileError (List TFlatFn)
  | [] => .ok []
  | fn :: rest =>
    match reifyCheckFnStackErr sigs fn with
    | .error e => .error e
    | .ok ff =>
      match reifyCheckFnsStack sigs rest with
      | .error e => .error e
      | .ok rest' => .ok (ff :: rest')

/-- Emit instructions, `FnInfo`, and 16-byte-aligned stack slab size for one `TFlatFn`. -/
def compileTFlatStackStep (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (entry : Nat) (fn : TFlatFn) (ctTable : List CallTableKey := []) :
    Except CompileError (Array Instr × FnInfo × String × UInt32) :=
  let ctx : Ctx := { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable }
  let fnCode := emitStack entry ctx 0 fn.body
  let numSlots := computeNumSlots fnMeta fn.as.length fn.rs.length fnCode
  let slab := fnStackSlabBytes fn.body
  if !(numSlots < 65536) then
    .error (.slotOverflow fn.name)
  else if !(entry + fnCode.length < 2 ^ 32 && slab < 2 ^ 32) then
    .error .codeOverflow
  else
    let info : FnInfo := {
      entry := UInt32.ofNat entry
      codeLen := UInt32.ofNat fnCode.length
      arity := UInt16.ofNat fn.as.length
      retCount := UInt16.ofNat fn.rs.length
      numSlots := UInt16.ofNat numSlots
    }
    .ok (fnCode.toArray, info, fn.name, UInt32.ofNat slab)

/-- Sequential `TFlatFn` compilation loop accumulating `fnStackBytes` and setting `spInit`. -/
def compileTFlatStackFnsLoop (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (ctTable : List CallTableKey) (callTables : Array (Array UInt32)) (spInit : UInt64) :
    List TFlatFn → Array Instr → Array FnInfo → Array String → Array UInt32 →
      Except CompileError Prog
  | [], codeAcc, infoAcc, nameAcc, slabAcc =>
    if !(codeAcc.size < 2 ^ 32 && infoAcc.size < 2 ^ 32 && callTables.size < 2 ^ 32) then
      .error .codeOverflow
    else
      let stackBytes := if infoAcc.isEmpty then #[] else slabAcc
      .ok { code := codeAcc, fns := infoAcc, fnNames := nameAcc,
            callTables := callTables, fnStackBytes := stackBytes, spInit := spInit }
  | fn :: rest, codeAcc, infoAcc, nameAcc, slabAcc =>
    match compileTFlatStackStep fnTable fnMeta codeAcc.size fn ctTable with
    | .error e => .error e
    | .ok (codeArr, info, nm, slab) =>
      compileTFlatStackFnsLoop fnTable fnMeta ctTable callTables spInit rest
        (codeAcc ++ codeArr) (infoAcc.push info) (nameAcc.push nm) (slabAcc.push slab)

/-- Compile pre-reified `TFlatFn` functions (supporting `.stackalloc`) with guest stack `spInit`. -/
def compileFlatStack (externs : List Extern) (fns : List TFlatFn)
    (spInit : UInt64 := defaultFastStackSp) : Except CompileError Prog :=
  if !externs.isEmpty then
    .error (.hasExterns (externs.map (·.name)))
  else if !checkTFlatNamesNodup externs fns then
    .error .duplicateFnNames
  else if spInit.toNat % 16 != 0 then
    .error (.unsupportedConstruct "" "unaligned spInit")
  else
    let sigs := fns.map tflatFnSig
    match checkTFlatFnsStack sigs fns with
    | .error e => .error e
    | .ok () =>
      let fnTable := fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
      let fnMeta := (fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
      let ctKeys := collectFnsCallTablesStack fns
      let callTables := resolveCallTables fnTable ctKeys
      compileTFlatStackFnsLoop fnTable fnMeta ctKeys callTables spInit fns #[] #[] #[] #[]

/-- Compile a `LeanQbe.T.Module` (supporting `Expr.stackalloc`) to `FastInterp.Prog` with
16-byte-aligned linear-memory guest stack top `spInit`. -/
def compileStack (M : Module) (spInit : UInt64 := defaultFastStackSp) :
    Except CompileError Prog :=
  if !M.externs.isEmpty then
    .error (.hasExterns (M.externs.map (·.name)))
  else if !M.checkNamesNodup then
    .error .duplicateFnNames
  else if spInit.toNat % 16 != 0 then
    .error (.unsupportedConstruct "" "unaligned spInit")
  else
    let sigs := M.fns.map Fn.sig
    match reifyCheckFnsStack sigs M.fns with
    | .error e => .error e
    | .ok flatFns =>
      let fnTable := flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
      let fnMeta := (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray
      let ctKeys := collectFnsCallTablesStack flatFns
      let callTables := resolveCallTables fnTable ctKeys
      compileTFlatStackFnsLoop fnTable fnMeta ctKeys callTables spInit flatFns #[] #[] #[] #[]

end LeanQbe.T.FastInterp
