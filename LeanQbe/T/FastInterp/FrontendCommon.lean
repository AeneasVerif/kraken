/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.Flat
public import LeanQbe.T.Module

/-!
# Shared FastInterp Frontend Helpers (`LeanQbe.T.FastInterp.FrontendCommon`)

Backend-independent frontend types, supported-fragment predicates, parallel-move collectors,
lookup helpers, and `TFlat` validation/reification shared by both `QbeToRB64` (`RB64/Emit`,
`RB64/Compile`) and legacy `FastInterp.Compile` (`M1`-clean, `0` proof imports).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Supported Fragment Predicate -/

/-- Supported scalar types in v1: `.bool` and `.bits n` with `n ≤ 64`. -/
def tyFiSupported : Ty → Bool
  | .bool => true
  | .bits n => n ≤ 64
  | .float _ => false
  | .pair _ _ => false

/-- Supported memory access types in v1: `.bool` or `.bits n` with `t.bytes ∈ {1, 2, 4, 8}`. -/
def tyFiMemSupported : Ty → Bool
  | .bool => true
  | .bits n =>
    0 < n && n ≤ 64 &&
      let b := (n + 7) / 8
      b == 1 || b == 2 || b == 4 || b == 8
  | .float _ => false
  | .pair _ _ => false

/-- Supported `OpCode` predicate for v1 scalar `≤ 64`-bit fragment. -/
def opCodeFiSupported : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .copy t | _, _, .declassify t => tyFiSupported t
  | _, _, .add t => tyFiSupported t
  | _, _, .sub t => tyFiSupported t
  | _, _, .mul t => tyFiSupported t
  | _, _, .neg t => tyFiSupported t
  | _, _, .and t => tyFiSupported t
  | _, _, .or t => tyFiSupported t
  | _, _, .xor t => tyFiSupported t
  | _, _, .not t => tyFiSupported t
  | _, _, .shl t => tyFiSupported t
  | _, _, .lshr t => tyFiSupported t
  | _, _, .ashr t => tyFiSupported t
  | _, _, .rotl t => tyFiSupported t
  | _, _, .rotr t => tyFiSupported t
  | _, _, .bswap t => tyFiSupported t
  | _, _, .clz n => n ≤ 64
  | _, _, .ctz n => n ≤ 64
  | _, _, .popcnt n => n ≤ 64
  | _, _, .cmp _ t _ _ => tyFiSupported t
  | _, _, .select t => tyFiSupported t
  | _, _, .zext m n => m ≤ 64 && n ≤ 64
  | _, _, .sext m n => m ≤ 64 && n ≤ 64
  | _, _, .trunc m n => m ≤ 64 && n ≤ 64
  | _, _, .ofBool n => n ≤ 64
  | _, _, .addc n => n ≤ 64
  | _, _, .subb n => n ≤ 64
  | _, _, .umulw n => n ≤ 64
  | _, _, .smulw n => n ≤ 64
  | _, _, .udiv n => n ≤ 64
  | _, _, .sdiv n => n ≤ 64
  | _, _, .urem n => n ≤ 64
  | _, _, .srem n => n ≤ 64
  | _, _, .udiv0 n => n ≤ 64
  | _, _, .sdiv0 n => n ≤ 64
  | _, _, .bitcast t u _ => tyFiSupported t && tyFiSupported u
  | _, _, .prefetch _ => true
  | _, _, _ => false

mutual
/-- Supported `TFlat` term predicate against module signature table `sigs`. -/
def tflatFiSupported (sigs : List SigEntry) {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => opCodeFiSupported op.code && tflatFiSupported sigs k
  | .roAddr _ _ => false
  | .fnAddr _ _ => false
  | .stackalloc _ _ _ _ _ => false
  | .load t _ k => tyFiMemSupported t && tflatFiSupported sigs k
  | .store (t := t) _ _ k => tyFiMemSupported t && tflatFiSupported sigs k
  | .call f (as := as) bs _ k _ =>
    sigs.any (SigEntry.beq (f, as, bs)) && tflatFiSupported sigs k
  | .callTable tbl (as := as) bs _ _ k =>
    as.length < 65536 && bs.length < 65536 &&
    tbl.targets.all (fun f => sigs.any (SigEntry.beq (f, as, bs))) &&
    tflatFiSupported sigs k
  | .callInd _ _ _ _ => false
  | .jnz _ t e => tflatFiSupported sigs t && tflatFiSupported sigs e
  | .jump _ _ => true
  | .ret _ => true
  | .exit _ _ => true
  | .hlt => true
  | .group bodies k => tblocksFiSupported sigs bodies && tflatFiSupported sigs k

/-- Supported `TBlocks` predicate against module signature table `sigs`. -/
def tblocksFiSupported (sigs : List SigEntry) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatFiSupported sigs b && tblocksFiSupported sigs bs
end

/-- Supported `Fn` predicate (`as`/`rs` scalar, well-scoped `TFlat`, supported ops/calls). -/
def fnFiSupported (sigs : List SigEntry) (fn : Fn) : Bool :=
  let tf := reifyFunc fn.body
  fn.as.all tyFiSupported &&
  fn.rs.all tyFiSupported &&
  tf.wfCheck (pushTypes fn.as []) [] &&
  tflatFiSupported sigs tf

/-- Supported `Module` predicate: no externs, unique fn names, all fns supported. -/
def moduleFiSupported (M : Module) : Bool :=
  let sigs := M.fns.map Fn.sig
  M.externs.isEmpty &&
  M.checkNamesNodup &&
  M.fns.all (fnFiSupported sigs)

/-- Method alias `M.fiSupported` for checking whether `M : Module` lies in FastInterp v1. -/
def _root_.LeanQbe.T.Module.fiSupported (M : Module) : Bool :=
  moduleFiSupported M

/-- Method alias `c.fiSupported` for checking whether `c : OpCode` lies in FastInterp v1. -/
def _root_.LeanQbe.T.OpCode.fiSupported {as rs : List Ty} (c : OpCode as rs) : Bool :=
  opCodeFiSupported c

/-! ## Compile Contexts and Parallel-Move Helpers -/

/-- Depth-only context needed to compute instruction sizes without knowing PCs. -/
structure DepthCtx where
  depth : Nat
  lbls : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Compiled label metadata. -/
structure LblInfo where
  pc : Nat
  savedDepth : Nat
  arity : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Function table entry: `(name, index, argTypes, retTypes)`. -/
abbrev FnEntry := Sym × Nat × List Ty × List Ty

/-- Call-table entry key: `(tbl, argTypes, retTypes)`. -/
abbrev CallTableKey := CallTable × List Ty × List Ty

/-- Kernel-fast structural equality on `CallTableKey`. -/
def CallTableKey.beq (a b : CallTableKey) : Bool :=
  CallTable.beq a.1 b.1 && Ty.listBeq a.2.1 b.2.1 && Ty.listBeq a.2.2 b.2.2

/-- Full compiler context carrying value depth, visible label PCs, function table, and call-table
index table. -/
structure Ctx where
  depth : Nat
  lbls : List LblInfo
  fnTable : List FnEntry
  ctTable : List CallTableKey := []
  deriving DecidableEq, Repr, Inhabited

/-- Project a full `Ctx` to its PC-free `DepthCtx`. -/
def Ctx.toDepth (ctx : Ctx) : DepthCtx :=
  { depth := ctx.depth, lbls := ctx.lbls.map (·.savedDepth) }

/-- Advance value depth in `DepthCtx`. -/
def DepthCtx.pushDepth (dctx : DepthCtx) (k : Nat) : DepthCtx :=
  { dctx with depth := dctx.depth + k }

/-- Advance value depth in `Ctx`. -/
def Ctx.pushDepth (ctx : Ctx) (k : Nat) : Ctx :=
  { ctx with depth := ctx.depth + k }

/-- Prepend `sig.length` copies of `d` to `lbls` in the same newest-first order as
`pushTypes` / `pushTBlocks`. -/
def pushGroupDepths (d : Nat) : List (List Ty) → List Nat → List Nat
  | [], acc => acc
  | _ :: sig, acc => pushGroupDepths d sig (d :: acc)

/-- Bitmask `(2^n - 1)` as `UInt64` for `n ≤ 64`. -/
def widthMask (n : Nat) : UInt64 :=
  if n == 64 then 0xffffffffffffffff else (1 <<< n.toUInt64) - 1

/-- Map `CmpOp` to its `CmpCode` (`0..9`). -/
def cmpCode : CmpOp → CmpCode
  | .eq => 0
  | .ne => 1
  | .ult => 2
  | .ule => 3
  | .ugt => 4
  | .uge => 5
  | .slt => 6
  | .sle => 7
  | .sgt => 8
  | .sge => 9

/-- Convert de Bruijn index `i` at value depth `depth` to frame `Slot`. -/
def slotOf (depth i : Nat) : Slot :=
  UInt16.ofNat (depth - 1 - i)

/-- Source operand in a jump parallel move. -/
inductive JumpSrc where
  | slot (s : Slot)
  | imm (v : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Convert `Arg K t` to `JumpSrc`. -/
def jumpSrcOfArg (depth : Nat) {t : Ty} : Arg K t → JumpSrc
  | .var i => .slot (slotOf depth i)
  | .imm c => .imm (encVal c)

/-- Collect active `(dst, src)` moves for `jump`, dropping self-moves (`dst == s`). -/
def collectJumpMoves (depth dstBase : Nat) :
    {ts : List Ty} → Tup (Arg K) ts → List (Slot × JumpSrc)
  | [], () => []
  | _ :: _, (a, as) =>
    let dst := UInt16.ofNat dstBase
    let src := jumpSrcOfArg depth a
    let rest := collectJumpMoves depth (dstBase + 1) as
    match src with
    | .slot s => if dst == s then rest else (dst, src) :: rest
    | .imm _ => (dst, src) :: rest

/-- Syntactic check that no move reads a slot written by an earlier move in the list. -/
def noOverwrite (written : List Slot) : List (Slot × JumpSrc) → Bool
  | [] => true
  | (d, src) :: rest =>
    let ok := match src with
      | .slot s => !written.contains s
      | .imm _ => true
    ok && noOverwrite (d :: written) rest

/-- Number of instructions emitted by `emitJumpMoves`. -/
def sizeJumpMoves (depth dstBase : Nat) {ts : List Ty} (args : Tup (Arg K) ts) : Nat :=
  let moves := collectJumpMoves depth dstBase args
  if noOverwrite [] moves then moves.length + 1 else 2 * moves.length + 1

/-- Instruction count overhead to materialize an `Arg` into a scratch slot (`0` for `.var`,
`1` for `.imm`). -/
def argImmCost {t : Ty} : Arg K t → Nat
  | .var _ => 0
  | .imm _ => 1

/-- Number of instructions emitted by `emitRet`. -/
def sizeRet : {rs : List Ty} → Tup (Arg K) rs → Nat
  | [], () => 1
  | [_], (.var _, ()) => 1
  | rs, _ => rs.length + 1

/-- Look up a function index in `fnTable` matching `(f, as, bs)`. -/
def lookupFnIdx (fnTable : List FnEntry) (f : Sym) (as bs : List Ty) : Option Nat :=
  match fnTable.find? (fun (nm, _, as', bs') =>
      nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
  | some (_, idx, _, _) => some idx
  | none => none

/-- Auxiliary index-carrying lookup in `ctTable` matching `(tbl, as, bs)`. -/
def lookupCallTableIdxAux : Nat → List CallTableKey → CallTable → List Ty → List Ty → Option Nat
  | _, [], _, _, _ => none
  | idx, k :: ks, tbl, as, bs =>
    if CallTableKey.beq k (tbl, as, bs) then some idx
    else lookupCallTableIdxAux (idx + 1) ks tbl as bs

/-- Look up a call-table index in `ctTable` matching `(tbl, as, bs)`. -/
def lookupCallTableIdx (ctTable : List CallTableKey) (tbl : CallTable)
    (as bs : List Ty) : Option Nat :=
  lookupCallTableIdxAux 0 ctTable tbl as bs

mutual
/-- Collect all `(tbl, as, bs)` call-table sites in `tf` (deduplicated, preserving order). -/
def collectTFlatCallTables {rs : List Ty} (acc : List CallTableKey) :
    TFlat rs → List CallTableKey
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callInd _ _ _ k =>
    collectTFlatCallTables acc k
  | .callTable tbl (as := as) bs _ _ k =>
    let key : CallTableKey := (tbl, as, bs)
    let acc' := if acc.any (CallTableKey.beq key) then acc else acc ++ [key]
    collectTFlatCallTables acc' k
  | .stackalloc _ _ _ body k =>
    collectTFlatCallTables (collectTFlatCallTables acc body) k
  | .jnz _ t e => collectTFlatCallTables (collectTFlatCallTables acc t) e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => acc
  | .group bodies k => collectTFlatCallTables (collectTBlocksCallTables acc bodies) k

/-- Collect all `(tbl, as, bs)` call-table sites in `TBlocks`. -/
def collectTBlocksCallTables {rs : List Ty} (acc : List CallTableKey) :
    {sig : List (List Ty)} → TBlocks rs sig → List CallTableKey
  | _, .nil => acc
  | _, .cons b bs => collectTBlocksCallTables (collectTFlatCallTables acc b) bs
end

/-- Collect all `(tbl, as, bs)` call-table sites across a list of `TFlatFn`s. -/
def collectFnsCallTables (fns : List TFlatFn) : List CallTableKey :=
  fns.foldl (fun acc fn => collectTFlatCallTables acc fn.body) []

/-- Resolve each target symbol in `k.1.targets` to its function index in `fnTable`. -/
def resolveCallTable (fnTable : List FnEntry) (k : CallTableKey) : Array UInt32 :=
  (k.1.targets.map fun f =>
    match lookupFnIdx fnTable f k.2.1 k.2.2 with
    | some idx => UInt32.ofNat idx
    | none => 0).toArray

/-- Resolve all collected call-table keys against `fnTable`. -/
def resolveCallTables (fnTable : List FnEntry) (ctKeys : List CallTableKey) :
    Array (Array UInt32) :=
  (ctKeys.map (resolveCallTable fnTable)).toArray

/-- Look up the `Nat` list element at index `i`. -/
def listNatGet? : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listNatGet? xs k

/-- Look up `LblInfo` at de Bruijn label index `j`. -/
def listLblGet? : List LblInfo → Nat → Option LblInfo
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listLblGet? xs k

/-! ## Compilation Errors & `TFlat` Validation / Reification -/

/-- Compilation failure reasons returned by `compile` and `QbeToRB64.compileModule`. -/
inductive CompileError where
  | hasExterns (names : List String)
  | hasExits (names : List String)
  | duplicateFnNames
  | unsupportedSig (fn : String)
  | unsupportedConstruct (fn : String) (detail : String)
  | illScoped (fn : String)
  | unknownCall (fn callee : String)
  | codeOverflow
  | slotOverflow (fn : String)
  deriving DecidableEq, Repr, Inhabited

mutual
/-- Find the first unsupported construct in `TFlat`, returning a diagnostic `CompileError`. -/
def checkTFlatErr (sigs : List SigEntry) (fnName : String) {rs : List Ty} :
    TFlat rs → Except CompileError Unit
  | .let_ op k =>
    if opCodeFiSupported op.code then checkTFlatErr sigs fnName k
    else .error (.unsupportedConstruct fnName "unsupported OpCode")
  | .roAddr _ _ => .error (.unsupportedConstruct fnName "roAddr not supported")
  | .fnAddr _ _ => .error (.unsupportedConstruct fnName "fnAddr not supported")
  | .stackalloc _ _ _ _ _ => .error (.unsupportedConstruct fnName "unsupported stackalloc")
  | .load t _ k =>
    if tyFiMemSupported t then checkTFlatErr sigs fnName k
    else .error (.unsupportedConstruct fnName "unsupported load type")
  | .store (t := t) _ _ k =>
    if tyFiMemSupported t then checkTFlatErr sigs fnName k
    else .error (.unsupportedConstruct fnName "unsupported store type")
  | .call f (as := as) bs _ k _ =>
    if sigs.any (SigEntry.beq (f, as, bs)) then checkTFlatErr sigs fnName k
    else .error (.unknownCall fnName f)
  | .callTable tbl (as := as) bs _ _ k =>
    if !(as.length < 65536 && bs.length < 65536) then
      .error (.slotOverflow fnName)
    else
      match tbl.targets.find? (fun f => !sigs.any (SigEntry.beq (f, as, bs))) with
      | some f => .error (.unknownCall fnName f)
      | none => checkTFlatErr sigs fnName k
  | .callInd _ _ _ _ => .error (.unsupportedConstruct fnName "callInd not supported")
  | .jnz _ t e => do
    checkTFlatErr sigs fnName t
    checkTFlatErr sigs fnName e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => .ok ()
  | .group bodies k => do
    checkTBlocksErr sigs fnName bodies
    checkTFlatErr sigs fnName k

/-- Find the first unsupported construct in `TBlocks`. -/
def checkTBlocksErr (sigs : List SigEntry) (fnName : String) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Except CompileError Unit
  | _, .nil => .ok ()
  | _, .cons b bs => do
    checkTFlatErr sigs fnName b
    checkTBlocksErr sigs fnName bs
end

/-- Extract a `TFlatFn` from a `Module` `Fn` via a single `reifyFunc`. -/
def fnToTFlatFn (fn : Fn) : TFlatFn :=
  ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

/-- Signature entry `(name, as, rs)` of a `TFlatFn`. -/
def tflatFnSig (fn : TFlatFn) : SigEntry :=
  (fn.name, fn.as, fn.rs)

/-- Check pairwise distinctness of function and extern names for flat compilation. -/
def checkTFlatNamesNodup (externs : List Extern) (fns : List TFlatFn) : Bool :=
  listNodup (fns.map (·.name) ++ externs.map Extern.name)

/-- Validate function parameter/return type support and arity bounds. -/
def checkFnSigAndSlots (fnName : Sym) (as rs : List Ty) : Except CompileError Unit :=
  if !(as.all tyFiSupported && rs.all tyFiSupported) then
    .error (.unsupportedSig fnName)
  else if !(as.length < 65536 && rs.length < 65536) then
    .error (.slotOverflow fnName)
  else
    .ok ()

/-- Validate a single `TFlatFn` against `sigs` without running `reifyFunc`. -/
def checkTFlatFnErr (sigs : List SigEntry) (fn : TFlatFn) : Except CompileError Unit :=
  match checkFnSigAndSlots fn.name fn.as fn.rs with
  | .error e => .error e
  | .ok () =>
    if !fn.wfCheck then .error (.illScoped fn.name)
    else checkTFlatErr sigs fn.name fn.body

/-- Validate all `TFlatFn` definitions in `fns` sequentially. -/
def checkTFlatFns (sigs : List SigEntry) : List TFlatFn → Except CompileError Unit
  | [] => .ok ()
  | fn :: rest =>
    match checkTFlatFnErr sigs fn with
    | .error e => .error e
    | .ok () => checkTFlatFns sigs rest

/-- Reify and validate a single `Fn` in one pass (`1x reifyFunc`). -/
def reifyCheckFnErr (sigs : List SigEntry) (fn : Fn) : Except CompileError TFlatFn :=
  match checkFnSigAndSlots fn.name fn.as fn.rs with
  | .error e => .error e
  | .ok () =>
    let tf := reifyFunc fn.body
    if !(tf.wfCheck (pushTypes fn.as []) []) then
      .error (.illScoped fn.name)
    else
      match checkTFlatErr sigs fn.name tf with
      | .error e => .error e
      | .ok () => .ok ⟨fn.name, fn.as, fn.rs, tf⟩

/-- Reify and validate all `fns` sequentially, calling `reifyFunc` at most once per function. -/
def reifyCheckFns (sigs : List SigEntry) : List Fn → Except CompileError (List TFlatFn)
  | [] => .ok []
  | fn :: rest =>
    match reifyCheckFnErr sigs fn with
    | .error e => .error e
    | .ok ff =>
      match reifyCheckFns sigs rest with
      | .error e => .error e
      | .ok rest' => .ok (ff :: rest')

mutual
/-- Check that `tf` contains no `.callTable` instructions (used by backends without `callTable`). -/
def tflatNoCallTable {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callInd _ _ _ k =>
    tflatNoCallTable k
  | .callTable _ _ _ _ _ => false
  | .stackalloc _ _ _ body k => tflatNoCallTable body && tflatNoCallTable k
  | .jnz _ t e => tflatNoCallTable t && tflatNoCallTable e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k => tblocksNoCallTable bodies && tflatNoCallTable k

/-- Check that `bodies` contains no `.callTable` instructions. -/
def tblocksNoCallTable {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatNoCallTable b && tblocksNoCallTable bs
end

/-- Reify and validate a single `Fn` in one pass (`1x reifyFunc`), rejecting `.callTable`. -/
def reifyCheckFnErrNoCallTable (sigs : List SigEntry) (fn : Fn) : Except CompileError TFlatFn :=
  match reifyCheckFnErr sigs fn with
  | .error e => .error e
  | .ok ff =>
    if tflatNoCallTable ff.body then .ok ff
    else .error (.unsupportedConstruct fn.name "callTable not supported")

/-- Reify and validate all `fns` sequentially, rejecting `.callTable`. -/
def reifyCheckFnsNoCallTable (sigs : List SigEntry) : List Fn → Except CompileError (List TFlatFn)
  | [] => .ok []
  | fn :: rest =>
    match reifyCheckFnErrNoCallTable sigs fn with
    | .error e => .error e
    | .ok ff =>
      match reifyCheckFnsNoCallTable sigs rest with
      | .error e => .error e
      | .ok rest' => .ok (ff :: rest')

/-! ## Unified SLRO + `fnAddr` + `callInd` + `stackalloc` Frontend Helpers -/

/-- Packed `.rodata`/`.data.rel.ro` symbol table entry: `(symbolName, byteOffset)`. -/
abbrev RoEntry := Sym × Nat

/-- Default 16-byte-aligned linear-memory guest stack top (`64 KiB`). -/
def defaultFastStackSp : UInt64 := 0x0000000000010000

/-- Round stack byte offset `off` up to the next multiple of `align` (`align > 0`). -/
def stackAlignUp (off align : Nat) : Nat :=
  ((off + align - 1) / align) * align

/-- Look up the byte offset of `.rodata` symbol `sym` in `roTable`. -/
def lookupRoOff (roTable : List RoEntry) (sym : Sym) : Option Nat :=
  match roTable.find? (fun (nm, _) => nm == sym) with
  | some (_, off) => some off
  | none => none

/-- Look up the function index of symbol `sym` by name in `fnTable` (for `.fnAddr`). -/
def lookupFnNameIdx (fnTable : List FnEntry) (sym : Sym) : Option Nat :=
  match fnTable.find? (fun (nm, _, _, _) => nm == sym) with
  | some (_, idx, _, _) => some idx
  | none => none

/-- Linearly assign aligned byte offsets (matching `packRodataImageAux`) to `RodataDef`s. -/
def buildRoTableAux (cur : Nat) : List RodataDef → Except String (List RoEntry × Nat)
  | [] => .ok ([], cur)
  | d :: ds =>
    if !d.alignOk then
      .error s!"buildRoTable: invalid alignment {d.align} for {d.name}"
    else
      let aligned := alignUp cur d.align
      let sz := d.byteSize
      if !(aligned + sz < 2 ^ 32) then
        .error s!"buildRoTable: offset overflow for {d.name}"
      else
        match buildRoTableAux (aligned + sz) ds with
        | .error e => .error e
        | .ok (rest, endCur) => .ok ((d.name, aligned) :: rest, endCur)

/-- Build the position-independent `.rodata` symbol-offset table and total packed byte size. -/
def buildRoTable (ds : List RodataDef) : Except String (List RoEntry × Nat) :=
  if !listNodup (ds.map RodataDef.name) then
    .error "buildRoTable: duplicate rodata symbol name"
  else
    buildRoTableAux 0 ds

/-- Maximum alignment across a list of `RodataDef`s (always a power of two in `[1, 4096]`). -/
def roMaxAlign (ds : List RodataDef) : Nat :=
  ds.foldl (fun acc d => max acc d.align) 1

mutual
/-- Lexical high-water-mark stack byte offset required by `tf` starting from `spCur`. -/
def tflatMaxStackBytes (spCur : Nat) {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .call _ _ _ k _ | .callTable _ _ _ _ k | .callInd _ _ _ k =>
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

/-- 16-byte-aligned per-function static stack slab size for `tf`. -/
def fnStackSlabBytes {rs : List Ty} (tf : TFlat rs) : Nat :=
  stackAlignUp (tflatMaxStackBytes 0 tf) 16

/-- Unified compiler context carrying value depth, label PCs, function table, call-table keys,
position-independent `.rodata` symbol offsets, and lexical stack slab cursor `stackOff`. -/
structure RoCtx where
  depth : Nat
  lbls : List LblInfo
  fnTable : List FnEntry
  ctTable : List CallTableKey := []
  roTable : List RoEntry := []
  stackOff : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Project a `RoCtx` to its PC-free `DepthCtx`. -/
def RoCtx.toDepth (ctx : RoCtx) : DepthCtx :=
  { depth := ctx.depth, lbls := ctx.lbls.map (·.savedDepth) }

/-- Advance value depth in `RoCtx`. -/
def RoCtx.pushDepth (ctx : RoCtx) (k : Nat) : RoCtx :=
  { ctx with depth := ctx.depth + k }

mutual
/-- Unified supported `TFlat` predicate enabling `.roAddr`, `.fnAddr`, `.callInd`, `.callTable`,
`.call`, and `.stackalloc` (`checkStackAllocOk`). -/
def tflatFiRoSupported (sigs : List SigEntry) (fnNames roNames : List Sym)
    {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => opCodeFiSupported op.code && tflatFiRoSupported sigs fnNames roNames k
  | .roAddr sym k => roNames.contains sym && tflatFiRoSupported sigs fnNames roNames k
  | .fnAddr sym k => fnNames.contains sym && tflatFiRoSupported sigs fnNames roNames k
  | .load t _ k => tyFiMemSupported t && tflatFiRoSupported sigs fnNames roNames k
  | .store (t := t) _ _ k => tyFiMemSupported t && tflatFiRoSupported sigs fnNames roNames k
  | .call f (as := as) bs _ k _ =>
    sigs.any (SigEntry.beq (f, as, bs)) && tflatFiRoSupported sigs fnNames roNames k
  | .callTable tbl (as := as) bs _ _ k =>
    as.length < 65536 && bs.length < 65536 &&
    tbl.targets.all (fun f => sigs.any (SigEntry.beq (f, as, bs))) &&
    tflatFiRoSupported sigs fnNames roNames k
  | .callInd _ (as := as) bs _ k =>
    as.length < 65536 && bs.length < 65536 &&
    tflatFiRoSupported sigs fnNames roNames k
  | .stackalloc size align ts body k =>
    checkStackAllocOk size align &&
    ts.all tyFiSupported &&
    ts.length < 65536 &&
    tflatFiRoSupported sigs fnNames roNames body &&
    tflatFiRoSupported sigs fnNames roNames k
  | .jnz _ t e =>
    tflatFiRoSupported sigs fnNames roNames t && tflatFiRoSupported sigs fnNames roNames e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k =>
    tblocksFiRoSupported sigs fnNames roNames bodies && tflatFiRoSupported sigs fnNames roNames k

/-- Unified supported `TBlocks` predicate for `.roAddr`/`.fnAddr`/`.callInd`/`.stackalloc`. -/
def tblocksFiRoSupported (sigs : List SigEntry) (fnNames roNames : List Sym)
    {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs =>
    tflatFiRoSupported sigs fnNames roNames b && tblocksFiRoSupported sigs fnNames roNames bs
end

/-- Unified supported `Fn` predicate for `compileModuleRo`. -/
def fnFiRoSupported (sigs : List SigEntry) (fnNames roNames : List Sym) (fn : Fn) : Bool :=
  let tf := reifyFunc fn.body
  fn.as.all tyFiSupported &&
  fn.rs.all tyFiSupported &&
  tf.wfCheck (pushTypes fn.as []) [] &&
  tflatFiRoSupported sigs fnNames roNames tf

/-- Unified supported `Module` predicate for `compileModuleRo` (no `ModuleNoStackAlloc` gate!). -/
def moduleFiRoSupported (M : Module) : Bool :=
  let sigs := M.fns.map Fn.sig
  let fnNames := M.fns.map Fn.name
  let roNames := M.rodata.map RodataDef.name
  M.externs.isEmpty &&
  M.checkNamesNodup &&
  listNodup roNames &&
  M.rodata.all RodataDef.alignOk &&
  M.fns.all (fnFiRoSupported sigs fnNames roNames)

/-- Method alias `M.fiRoSupported` for the unified Ro + FnPtr + StackAlloc fragment. -/
def _root_.LeanQbe.T.Module.fiRoSupported (M : Module) : Bool :=
  moduleFiRoSupported M

mutual
/-- Diagnostic validator for `compileModuleRo` accepting `.roAddr`, `.fnAddr`, `.callInd`,
`.callTable`, `.call`, and `.stackalloc`. -/
def checkTFlatRoErr (sigs : List SigEntry) (fnNames roNames : List Sym)
    (fnName : String) {rs : List Ty} : TFlat rs → Except CompileError Unit
  | .let_ op k =>
    if opCodeFiSupported op.code then checkTFlatRoErr sigs fnNames roNames fnName k
    else .error (.unsupportedConstruct fnName "unsupported OpCode")
  | .roAddr sym k =>
    if roNames.contains sym then checkTFlatRoErr sigs fnNames roNames fnName k
    else .error (.unsupportedConstruct fnName s!"unknown rodata symbol {sym}")
  | .fnAddr sym k =>
    if fnNames.contains sym then checkTFlatRoErr sigs fnNames roNames fnName k
    else .error (.unknownCall fnName sym)
  | .load t _ k =>
    if tyFiMemSupported t then checkTFlatRoErr sigs fnNames roNames fnName k
    else .error (.unsupportedConstruct fnName "unsupported load type")
  | .store (t := t) _ _ k =>
    if tyFiMemSupported t then checkTFlatRoErr sigs fnNames roNames fnName k
    else .error (.unsupportedConstruct fnName "unsupported store type")
  | .call f (as := as) bs _ k _ =>
    if sigs.any (SigEntry.beq (f, as, bs)) then checkTFlatRoErr sigs fnNames roNames fnName k
    else .error (.unknownCall fnName f)
  | .callTable tbl (as := as) bs _ _ k =>
    if !(as.length < 65536 && bs.length < 65536) then
      .error (.slotOverflow fnName)
    else
      match tbl.targets.find? (fun f => !sigs.any (SigEntry.beq (f, as, bs))) with
      | some f => .error (.unknownCall fnName f)
      | none => checkTFlatRoErr sigs fnNames roNames fnName k
  | .callInd _ (as := as) bs _ k =>
    if !(as.length < 65536 && bs.length < 65536) then
      .error (.slotOverflow fnName)
    else
      checkTFlatRoErr sigs fnNames roNames fnName k
  | .stackalloc size align ts body k =>
    if !checkStackAllocOk size align then
      .error (.unsupportedConstruct fnName "invalid stackalloc size/align")
    else if !(ts.all tyFiSupported && ts.length < 65536) then
      .error (.unsupportedSig fnName)
    else do
      checkTFlatRoErr sigs fnNames roNames fnName body
      checkTFlatRoErr sigs fnNames roNames fnName k
  | .jnz _ t e => do
    checkTFlatRoErr sigs fnNames roNames fnName t
    checkTFlatRoErr sigs fnNames roNames fnName e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => .ok ()
  | .group bodies k => do
    checkTBlocksRoErr sigs fnNames roNames fnName bodies
    checkTFlatRoErr sigs fnNames roNames fnName k

/-- Block-list companion of `checkTFlatRoErr`. -/
def checkTBlocksRoErr (sigs : List SigEntry) (fnNames roNames : List Sym)
    (fnName : String) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Except CompileError Unit
  | _, .nil => .ok ()
  | _, .cons b bs => do
    checkTFlatRoErr sigs fnNames roNames fnName b
    checkTBlocksRoErr sigs fnNames roNames fnName bs
end

/-- Validate a single `TFlatFn` for unified Ro + FnPtr + StackAlloc compilation. -/
def checkTFlatRoFnErr (sigs : List SigEntry) (fnNames roNames : List Sym)
    (fn : TFlatFn) : Except CompileError Unit :=
  match checkFnSigAndSlots fn.name fn.as fn.rs with
  | .error e => .error e
  | .ok () =>
    if !fn.wfCheck then .error (.illScoped fn.name)
    else checkTFlatRoErr sigs fnNames roNames fn.name fn.body

/-- Validate all `TFlatFn` definitions in `fns` for unified Ro + FnPtr + StackAlloc compilation. -/
def checkTFlatRoFns (sigs : List SigEntry) (fnNames roNames : List Sym) :
    List TFlatFn → Except CompileError Unit
  | [] => .ok ()
  | fn :: rest =>
    match checkTFlatRoFnErr sigs fnNames roNames fn with
    | .error e => .error e
    | .ok () => checkTFlatRoFns sigs fnNames roNames rest

/-- Reify and validate a single `Fn` in one pass for unified Ro + FnPtr + StackAlloc compilation. -/
def reifyCheckFnRoErr (sigs : List SigEntry) (fnNames roNames : List Sym)
    (fn : Fn) : Except CompileError TFlatFn :=
  match checkFnSigAndSlots fn.name fn.as fn.rs with
  | .error e => .error e
  | .ok () =>
    let tf := reifyFunc fn.body
    if !(tf.wfCheck (pushTypes fn.as []) []) then
      .error (.illScoped fn.name)
    else
      match checkTFlatRoErr sigs fnNames roNames fn.name tf with
      | .error e => .error e
      | .ok () => .ok ⟨fn.name, fn.as, fn.rs, tf⟩

/-- Reify and validate all `fns` sequentially for unified Ro + FnPtr + StackAlloc compilation. -/
def reifyCheckFnsRo (sigs : List SigEntry) (fnNames roNames : List Sym) :
    List Fn → Except CompileError (List TFlatFn)
  | [] => .ok []
  | fn :: rest =>
    match reifyCheckFnRoErr sigs fnNames roNames fn with
    | .error e => .error e
    | .ok ff =>
      match reifyCheckFnsRo sigs fnNames roNames rest with
      | .error e => .error e
      | .ok rest' => .ok (ff :: rest')

end LeanQbe.T.FastInterp
