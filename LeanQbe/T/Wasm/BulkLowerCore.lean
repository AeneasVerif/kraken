module

public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Wasm.Validate

/-!
# Verified WebAssembly VM-Context & Bulk-Memory IR Emitters (`LeanQbe.T.Wasm.BulkLowerCore`)

Pure VM-context SFI ABI helpers (`labelSig`, `zeroArgs`, `appendZeroLocals`, `mkTrapExpr`,
`mkStatusTrapExpr`), value-stack/checked-bounds primitives (`SVal`, `CheckedBnd`, `WLabel`,
`WLowerCtx`, `WCont`, `pop*`, `getLocal`, `setLocal`), and target-independent IR emitters
(`emitLoadMemLen`, `emitLoadAuxBase`, `withAuxBase`, `emitAuxBounds`, `emitMemAddrUnchecked`,
`emitMemBounds`, `emitMemSize`, `emitMemZeroPage`, `emitMemGrow*`, `emitMemFill*`,
`emitMemCopy*`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

public section

namespace LeanQbe.T.Wasm

/-! ## Lowered Sandbox ABI & Stack Values -/

/-- Join/loop block parameter signature carrying `(fuel, ...locals, ...branchArgs)`. -/
@[expose, reducible] def labelSig (locTys argTys : List WValTy) : List Ty :=
  T.i64 :: (locTys.map WValTy.toTy ++ argTys.map WValTy.toTy)

/-- Zero-initialized `Arg V` tuple matching `ts.map WValTy.toTy`. -/
@[expose] def zeroArgs {V : Ty → Type} : (ts : List WValTy) → Tup (Arg V) (ts.map WValTy.toTy)
  | [] => ()
  | t :: ts => (t.zeroArg, zeroArgs ts)

/-- Append zero-initialized extra locals to function parameters without `List.map` casts. -/
@[expose] def appendZeroLocals {V : Ty → Type} :
    (ps ls : List WValTy) → Tup (Arg V) (ps.map WValTy.toTy) →
    Tup (Arg V) ((ps ++ ls).map WValTy.toTy)
  | [], ls, _ => zeroArgs ls
  | _ :: ps, ls, p => (p.1, appendZeroLocals ps ls p.2)

/-- Emit a clean trap/error return `(code, fuel, 0, ...)` preserving all host registers/memory. -/
@[expose, reducible] def mkTrapExpr {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (code : BitVec 32) (fuel : Arg V T.i64) : Expr V L (wasmRetSig retTys) :=
  .ret (.imm code, fuel, zeroArgs retTys)

/-- Propagate a callee's non-zero `(status, remFuel)` trap return cleanly. -/
@[expose, reducible] def mkStatusTrapExpr {V : Ty → Type} {L : List Ty → Type}
    (retTys : List WValTy) (status : Arg V T.i32) (fuel : Arg V T.i64) :
    Expr V L (wasmRetSig retTys) :=
  .ret (status, fuel, zeroArgs retTys)

/-- Typed operand on the lowered WebAssembly value stack. `origin` records the Wasm local index
when an `i32` value came directly from `local.get`/`local.tee`, enabling checked-mode bounds
coalescing while keeping PHOAS structure identical across instantiations. -/
inductive SVal (V : Ty → Type) where
  | i32 (a : Arg V T.i32) (origin : Option Nat := none)
  | i64 (a : Arg V T.i64)

/-- Wrap an `Arg V t.toTy` as an `SVal V` with no local origin. -/
@[expose, reducible] def SVal.ofArg {V : Ty → Type} (t : WValTy) : Arg V t.toTy → SVal V :=
  WValTy.casesOn (motive := fun t => Arg V t.toTy → SVal V) t (fun a => .i32 a none) .i64

/-- Syntactic base-address target for checked-mode bounds coalescing. -/
inductive BndTarget where
  | local_ (idx : Nat)
  | const (c : BitVec 32)

/-- Extract the syntactic bounds-coalescing target of an `SVal`. -/
@[expose] def SVal.bndTarget {V : Ty → Type} (v : SVal V) : Option BndTarget :=
  SVal.casesOn v
    (fun a orig => Arg.casesOn a (fun _ => Option.casesOn orig none fun i => some (.local_ i))
      fun c => some (.const c))
    (fun _ => none)

/-- Look up the maximum proven `off + bytes` bound for local `i` in `xs` (`0` if absent). -/
@[expose] def lookupLocalAux : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | p :: rest, i => if p.1 == i then p.2 else lookupLocalAux rest i

/-- Record `off + bytes ≤ e` for local `i` in `xs`, retaining the maximum bound. -/
@[expose] def recordLocalAux : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], i, e => [(i, e)]
  | p :: rest, i, e =>
    if p.1 == i then (p.1, max p.2 e) :: rest else p :: recordLocalAux rest i e

/-- Remove any cached bounds entries for local `i` (called on `local.set`/`local.tee`). -/
@[expose] def invalidateLocalAux (i : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: rest =>
    if p.1 == i then invalidateLocalAux i rest else p :: invalidateLocalAux i rest

/-- Read bit `i` of a sparse `Bool` local-modification mask (`false` beyond tail). -/
@[expose] def maskGet : List Bool → Nat → Bool
  | [], _ => false
  | b :: bs, n => Nat.casesOn n b (maskGet bs)

/-- Retain only cached bounds for locals NOT marked modified in `mask`. -/
@[expose] def filterMaskLocals (mask : List Bool) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: rest =>
    if maskGet mask p.1 then filterMaskLocals mask rest else p :: filterMaskLocals mask rest

/-- Monotone checked-mode bounds already proven `≤ curLen` along the current path:
`locals` maps Wasm local index `i` to the maximum `off + bytes` proven for `locs[i]`,
and `constMax` tracks the maximum `c + off + bytes` proven for constant-base accesses. -/
structure CheckedBnd where
  locals : List (Nat × Nat) := []
  constMax : Nat := 0

/-- Empty checked-bounds state. -/
@[expose, reducible] def CheckedBnd.empty : CheckedBnd := {}

/-- Maximum proven `off + bytes` for local `i` (`0` if unknown). -/
@[expose, reducible] def CheckedBnd.lookupLocal (cb : CheckedBnd) (i : Nat) : Nat :=
  lookupLocalAux cb.locals i

/-- Record `locs[i] + e ≤ curLen`. -/
@[expose, reducible] def CheckedBnd.recordLocal (cb : CheckedBnd) (i e : Nat) : CheckedBnd :=
  { cb with locals := recordLocalAux cb.locals i e }

/-- Record `e ≤ curLen` for constant-base accesses. -/
@[expose, reducible] def CheckedBnd.recordConst (cb : CheckedBnd) (e : Nat) : CheckedBnd :=
  { cb with constMax := max cb.constMax e }

/-- Invalidate local `i` after `local.set`/`local.tee` (preserves `constMax` by monotonicity). -/
@[expose, reducible] def CheckedBnd.invalidate (cb : CheckedBnd) (i : Nat) : CheckedBnd :=
  { cb with locals := invalidateLocalAux i cb.locals }

/-- Update `cb` for `local.set q` / `local.tee q`: invalidate `q` and, when the stored `.i32`
operand carries `origin = some p` (`p ≠ q`) with `0 < cb.lookupLocal p`, inherit `p`'s proven
bound for `q`. -/
@[expose, reducible] def CheckedBnd.copyOnSet (cb : CheckedBnd) (q : Nat)
    (orig : Option Nat) : CheckedBnd :=
  let b := Option.casesOn orig 0 fun p => if p == q then 0 else cb.lookupLocal p
  let cb1 := cb.invalidate q
  if 0 < b then cb1.recordLocal q b else cb1

/-- Retain `constMax` and locals unmodified by `mask` across a structured control join or loop
header. -/
@[expose, reducible] def CheckedBnd.filterMask (cb : CheckedBnd) (mask : List Bool) : CheckedBnd :=
  { cb with locals := filterMaskLocals mask cb.locals }

/-- Clear `origin = some idx` on any stacked operand after local `idx` is overwritten. -/
@[expose] def clearStkOrigin {V : Ty → Type} (idx : Nat) : List (SVal V) → List (SVal V)
  | [] => []
  | v :: rest =>
    SVal.casesOn v (fun a o => Option.casesOn o (.i32 a none) fun j =>
      if j == idx then .i32 a none else .i32 a (some j)) .i64 :: clearStkOrigin idx rest

/-- Clear `origin = some j` for every local `j` marked modified in `mask`. -/
@[expose] def clearStkOriginMask {V : Ty → Type} (mask : List Bool) :
    List (SVal V) → List (SVal V)
  | [] => []
  | v :: rest =>
    SVal.casesOn v (fun a o => Option.casesOn o (.i32 a none) fun j =>
      if maskGet mask j then .i32 a none else .i32 a (some j)) .i64 ::
      clearStkOriginMask mask rest

/-- Tag an `SVal` with `origin = some idx` if it is an `.i32` (for `local.tee`). -/
@[expose, reducible] def setSValOrigin {V : Ty → Type} (idx : Nat) (v : SVal V) : SVal V :=
  SVal.casesOn v (fun a _ => .i32 a (some idx)) .i64

/-- Extract the local origin tag of an `i32` operand (`none` for `i64` or untagged `i32`). -/
@[expose, reducible] def SVal.i32Origin {V : Ty → Type} (v : SVal V) : Option Nat :=
  SVal.casesOn v (fun _ orig => orig) (fun _ => none)

/-- Set bit `idx` in a sparse `Bool` local-modification mask (`[]` represents all `false`). -/
@[expose] def setMaskBit : Nat → List Bool → List Bool
  | 0, bs => List.casesOn bs [true] fun _ rest => true :: rest
  | i + 1, bs => match bs with
    | [] => false :: setMaskBit i []
    | b :: rest => b :: setMaskBit i rest

mutual
/-- Accumulate local indices targeted by `.local_set` / `.local_tee` inside `instr` (bounded
by `n`). -/
@[expose] def writtenInstr (n : Nat) (acc : List Bool) : WInstr → List Bool
  | .local_set idx | .local_tee idx => if idx < n then setMaskBit idx acc else acc
  | .block _ body | .loop _ body => writtenSeq n acc body
  | .if_ _ t e => writtenSeq n (writtenSeq n acc t) e
  | _ => acc

/-- Accumulate local indices written across an instruction sequence (bounded by `n`). -/
@[expose] def writtenSeq (n : Nat) (acc : List Bool) : List WInstr → List Bool
  | [] => acc
  | i :: rest => writtenSeq n (writtenInstr n acc i) rest
end

/-- Pure syntactic scanner collecting the sparse `Bool` mask of locals written in `instrs`
(bounded by `n`). -/
@[expose] def writtenLocals (n : Nat) (instrs : List WInstr) : List Bool :=
  writtenSeq n [] instrs

/-- Filter `locTys` to only the locals marked `true` in `mask` (missing tail entries default to
`false`). -/
@[expose] def maskedLocTys : List Bool → List WValTy → List WValTy
  | [], _ => []
  | b :: ms, ts => List.casesOn ts [] fun t ts =>
    if b then t :: maskedLocTys ms ts else maskedLocTys ms ts

/-- Project a tuple of local `Arg V` values down to the subset selected by `mask`. -/
@[expose] def tupMaskProject {V : Ty → Type} :
    (mask : List Bool) → (ts : List WValTy) →
    Tup (Arg V) (ts.map WValTy.toTy) → Tup (Arg V) ((maskedLocTys mask ts).map WValTy.toTy)
  | [], _, _ => ()
  | b :: ms, ts, locs =>
    List.casesOn (motive := fun ts =>
      Tup (Arg V) (ts.map WValTy.toTy) → Tup (Arg V) ((maskedLocTys (b :: ms) ts).map WValTy.toTy))
      ts (fun _ => ())
      (fun t ts locs =>
        let tail := tupMaskProject ms ts locs.2
        Bool.casesOn (motive := fun b =>
          Tup (Arg V) ((if b then t :: maskedLocTys ms ts else maskedLocTys ms ts).map WValTy.toTy))
          b tail (locs.1, tail)) locs

/-- Merge updated `mask`-selected locals `upd` back into outer `locs`, keeping unmodified locals
bound directly to their outer SSA `Arg V t`. -/
@[expose] def tupMaskMerge {V : Ty → Type} :
    (mask : List Bool) → (ts : List WValTy) →
    Tup (Arg V) (ts.map WValTy.toTy) → Tup (Arg V) ((maskedLocTys mask ts).map WValTy.toTy) →
    Tup (Arg V) (ts.map WValTy.toTy)
  | [], _, locs, _ => locs
  | b :: ms, ts, locs, upd =>
    List.casesOn (motive := fun ts =>
      Tup (Arg V) (ts.map WValTy.toTy) →
      Tup (Arg V) ((maskedLocTys (b :: ms) ts).map WValTy.toTy) →
      Tup (Arg V) (ts.map WValTy.toTy)) ts (fun _ _ => ())
      (fun t ts locs upd => Bool.casesOn (motive := fun b =>
        Tup (Arg V) ((if b then t :: maskedLocTys ms ts else maskedLocTys ms ts).map WValTy.toTy) →
        Tup (Arg V) ((t :: ts).map WValTy.toTy)) b
        (fun upd => (locs.1, tupMaskMerge ms ts locs.2 upd))
        (fun upd => (upd.1, tupMaskMerge ms ts locs.2 upd.2)) upd) locs upd

/-- Lowered structured control label pairing its branch signature and modified-locals mask with
an `Expr` label. -/
structure WLabel (V : Ty → Type) (L : List Ty → Type) (locTys : List WValTy) where
  argTys : List WValTy
  modMask : List Bool
  lbl : L (labelSig (maskedLocTys modMask locTys) argTys)

/-- Lowering context shared across a single function body. -/
structure WLowerCtx where
  types : List WFuncTy
  funcs : List WFunc
  hasMem : Bool
  memMaxBytes : BitVec 64
  globals : List WGlobalDecl
  locTys : List WValTy
  retTys : List WValTy
  auxBytes : Nat := 0

/-- Continuation type passed to instruction emitters. -/
abbrev WCont (V : Ty → Type) (L : List Ty → Type) (locTys retTys : List WValTy) :=
  Arg V T.i64 → Tup (Arg V) (locTys.map WValTy.toTy) → List (SVal V) → CheckedBnd →
  Expr V L (wasmRetSig retTys)

/-- Pop an `i32` operand from `stk` (ignoring local origin). -/
@[expose] def pop32 {V : Ty → Type} (stk : List (SVal V)) : Option (Arg V T.i32 × List (SVal V)) :=
  List.casesOn stk none fun v rest => SVal.casesOn v (fun a _ => some (a, rest)) fun _ => none

/-- Pop an `i32` operand along with its local origin tag from `stk`. -/
@[expose] def pop32WithOrigin {V : Ty → Type} (stk : List (SVal V)) :
    Option (Arg V T.i32 × Option Nat × List (SVal V)) :=
  List.casesOn stk none fun v rest =>
    SVal.casesOn v (fun a orig => some (a, orig, rest)) fun _ => none

/-- Pop an `i64` operand from `stk`. -/
@[expose] def pop64 {V : Ty → Type} (stk : List (SVal V)) : Option (Arg V T.i64 × List (SVal V)) :=
  List.casesOn stk none fun v rest => SVal.casesOn v (fun _ _ => none) fun a => some (a, rest)

/-- Pop an operand matching expected type `t` from `stk`. -/
@[expose] def popExpectS {V : Ty → Type} (t : WValTy) (stk : List (SVal V)) :
    Option (Arg V t.toTy × List (SVal V)) :=
  WValTy.casesOn (motive := fun t => List (SVal V) → Option (Arg V t.toTy × List (SVal V))) t
    (fun s => List.casesOn s none fun v r => SVal.casesOn v (fun a _ => some (a, r)) fun _ => none)
    (fun s => List.casesOn s none fun v r => SVal.casesOn v (fun _ _ => none) fun a => some (a, r))
    stk

/-- Pop `ts` (bottom-to-top WebAssembly order) from `stk` into `Tup (Arg V) (ts.map toTy)`. -/
@[expose] def popArgsAux {V : Ty → Type} :
    (ts : List WValTy) → List (SVal V) →
    Option (Tup (Arg V) (ts.map WValTy.toTy) × List (SVal V))
  | [], stk => some ((), stk)
  | t :: ts, stk =>
    (popArgsAux ts stk).bind fun p1 =>
      (popExpectS t p1.2).bind fun p2 => some ((p2.1, p1.1), p2.2)

/-- Push `Tup (Arg V) (ts.map toTy)` onto `stk` matching `popArgsAux`. -/
@[expose] def pushArgsAux {V : Ty → Type} :
    (ts : List WValTy) → Tup (Arg V) (ts.map WValTy.toTy) → List (SVal V) → List (SVal V)
  | [], _, stk => stk
  | t :: ts, p, stk => pushArgsAux ts p.2 (SVal.ofArg t p.1 :: stk)

/-- Look up local variable `idx` in `locs`, tagging `.i32` results with `origin = some orig`. -/
@[expose] def getLocalWithOrigin {V : Ty → Type} (orig : Nat) :
    (ts : List WValTy) → Tup (Arg V) (ts.map WValTy.toTy) → Nat → Option (SVal V)
  | [], _, _ => none
  | t :: _, locs, 0 =>
    WValTy.casesOn (motive := fun t => Arg V t.toTy → Option (SVal V)) t
      (fun a => some (.i32 a (some orig))) (fun a => some (.i64 a)) locs.1
  | _ :: ts, locs, idx + 1 => getLocalWithOrigin orig ts locs.2 idx

/-- Look up local variable `idx` in `locs` (tagging `.i32` results with `origin = some idx`). -/
@[expose, reducible] def getLocal {V : Ty → Type}
    (ts : List WValTy) (locs : Tup (Arg V) (ts.map WValTy.toTy)) (idx : Nat) : Option (SVal V) :=
  getLocalWithOrigin idx ts locs idx

/-- Update local variable `idx` in `locs`. -/
@[expose] def setLocal {V : Ty → Type} :
    (ts : List WValTy) → Tup (Arg V) (ts.map WValTy.toTy) → Nat → SVal V →
    Option (Tup (Arg V) (ts.map WValTy.toTy))
  | [], _, _, _ => none
  | t :: ts, locs, idx, v =>
    Nat.casesOn idx
      (fun locs => WValTy.casesOn (motive := fun t => Tup (Arg V) ((t :: ts).map WValTy.toTy) →
        Option (Tup (Arg V) ((t :: ts).map WValTy.toTy))) t
        (fun p => SVal.casesOn v (fun x _ => some (x, p.2)) fun _ => none)
        (fun p => SVal.casesOn v (fun _ _ => none) fun x => some (x, p.2)) locs)
      (fun idx' locs => (setLocal ts locs.2 idx' v).bind fun as' => some (locs.1, as')) locs

/-! ## VM-Context & Bulk-Memory IR Emitters -/

/-- Load current `memLen` from `[vmCtx + 8]`. -/
@[expose] def emitLoadMemLen {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (vmCtx : Arg V T.i64) (k : Arg V T.i64 → Expr V L rs) : Expr V L rs :=
  .let_ (.mk (.add T.i64) (vmCtx, .imm 8#64, ())) fun pLen =>
  .load T.i64 (.var pLen.1) fun memLen =>
    k (.var memLen)

/-- Load isolated auxiliary runtime buffer base `auxBase` from `[vmCtx + 24]`. -/
@[expose] def emitLoadAuxBase {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (vmCtx : Arg V T.i64) (k : Arg V T.i64 → Expr V L rs) : Expr V L rs :=
  .let_ (.mk (.add T.i64) (vmCtx, .imm 24#64, ())) fun pAux =>
  .load T.i64 (.var pAux.1) fun auxBase =>
    k (.var auxBase)

/-- Load `auxBase` from `[vmCtx + 24]` when `ctx.auxBytes > 0`, otherwise pass `0#64`. -/
@[expose, reducible] def withAuxBase {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ctx : WLowerCtx) (vmCtx : Arg V T.i64) (k : Arg V T.i64 → Expr V L rs) : Expr V L rs :=
  if ctx.auxBytes == 0 then k (.imm 0#64) else emitLoadAuxBase vmCtx k

/-- 64-bit overflow-free bounds check into isolated auxiliary state `[auxBase, auxBase + auxBytes)`
verifying `zext32(idx32) + arg.offset + bytes ≤ᵤ auxBytes` before forming `auxBase + zext32(idx32) +
arg.offset`; traps cleanly (`status = 1#32`) on OOB. -/
@[expose] def emitAuxBounds {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (auxBase fuel : Arg V T.i64) (auxBytes : Nat) (idx32 : Arg V T.i32)
    (arg : WMemArg) (bytes : Nat) (kOk : Arg V T.i64 → Expr V L (wasmRetSig retTys)) :
    Expr V L (wasmRetSig retTys) :=
  .let_ (.mk (.zext 32 64) (idx32, ())) fun idx64 =>
  .let_ (.mk (.add T.i64) (.var idx64.1, .imm (BitVec.ofNat 64 (arg.offset.toNat + bytes)), ()))
    fun endOff =>
  .let_ (.mk (.cmp .ule T.i64) (.var endOff.1, .imm (BitVec.ofNat 64 auxBytes), ())) fun inBnd =>
  .jnz (.var inBnd.1)
    (.let_ (.mk (.add T.i64) (.var idx64.1, .imm (BitVec.ofNat 64 arg.offset.toNat), ())) fun ea =>
     .let_ (.mk (.add T.i64) (auxBase, .var ea.1, ())) fun ptr =>
       kOk (.var ptr.1))
    (mkTrapExpr retTys 1#32 fuel)

/-- Unchecked linear-memory pointer computation `memBase + zext32(idx32) + arg.offset`, used only
when `zext32(idx32) + arg.offset + bytes ≤ curLen` is already established by `CheckedBnd`. -/
@[expose] def emitMemAddrUnchecked {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (memBase : Arg V T.i64) (idx32 : Arg V T.i32) (arg : WMemArg)
    (kOk : Arg V T.i64 → Expr V L rs) : Expr V L rs :=
  .let_ (.mk (.zext 32 64) (idx32, ())) fun idx64 =>
  .let_ (.mk (.add T.i64) (.var idx64.1, .imm (BitVec.ofNat 64 arg.offset.toNat), ())) fun ea =>
  .let_ (.mk (.add T.i64) (memBase, .var ea.1, ())) fun ptr =>
    kOk (.var ptr.1)

/-- 64-bit SFI memory bounds check via entry-snapshot `memLen0` fast path + cold `[vmCtx + 8]`
reload slow path: verifies `zext32(idx) + checkEnd ≤ᵤ curLen` before forming host pointer
`memBase + zext32(idx) + arg.offset`. Preserves 100% strict Wasm OOB-trap semantics across
`memory.grow` without reloading `[vmCtx + 8]` on the hot path. Never wraps for `checkEnd ≤ 2^32+8`.
The join-block shape deliberately keeps the hot/cold bounds check self-contained (hidden from
lexical mid-end passes like `pathCondOpt`). -/
@[expose] def emitMemBounds {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (vmCtx memBase memLen0 fuel : Arg V T.i64) (idx32 : Arg V T.i32) (arg : WMemArg)
    (checkEnd : Nat) (kOk : Arg V T.i64 → Expr V L (wasmRetSig retTys)) :
    Expr V L (wasmRetSig retTys) :=
  .let_ (.mk (.zext 32 64) (idx32, ())) fun idx64 =>
  .let_ (.mk (.add T.i64) (.var idx64.1, .imm (BitVec.ofNat 64 checkEnd), ())) fun endOff =>
  .group (sig := [[]])
    (fun _ => .cons (fun _ =>
      .let_ (.mk (.add T.i64) (.var idx64.1, .imm (BitVec.ofNat 64 arg.offset.toNat), ())) fun ea =>
      .let_ (.mk (.add T.i64) (memBase, .var ea.1, ())) fun ptr =>
        kOk (.var ptr.1)) .nil)
    (fun jOk =>
      .let_ (.mk (.cmp .ule T.i64) (.var endOff.1, memLen0, ())) fun inBnd0 =>
      .jnz (.var inBnd0.1)
        (.jump jOk.1 ())
        (emitLoadMemLen vmCtx fun curLen =>
          .let_ (.mk (.cmp .ule T.i64) (.var endOff.1, curLen, ())) fun inBnd =>
          .jnz (.var inBnd.1) (.jump jOk.1 ()) (mkTrapExpr retTys 1#32 fuel)))

/-- Emit `memory.size` (`0x3F 0x00`): load `memLen` from `[vmCtx + 8]` and divide by 65536. -/
@[expose] def emitMemSize {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (vmCtx : Arg V T.i64) (k : Arg V T.i32 → Expr V L rs) : Expr V L rs :=
  .let_ (.mk (.add T.i64) (vmCtx, .imm 8#64, ())) fun pLen =>
  .load T.i64 (.var pLen.1) fun memLen =>
  .let_ (.mk (.lshr T.i64) (.var memLen, .imm 16#64, ())) fun pages64 =>
  .let_ (.mk (.trunc 64 32) (.var pages64.1, ())) fun pages32 =>
    k (.var pages32.1)

/-- Zero-initialize one 64 KiB page starting at `pagePtr` (`8192` 8-byte stores), then jump
into `kDone`. -/
@[expose] def emitMemZeroPage {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pagePtr : Arg V T.i64) (kDone : Expr V L rs) : Expr V L rs :=
  .group (sig := [[]])
    (fun _ => .cons (fun _ => kDone) .nil)
    (fun jDone =>
      .group (sig := [[T.i64, T.i64]])
        (fun lZero =>
          .cons (fun zxs =>
            let zRem : Arg V T.i64 := .var zxs.1
            let zPtr : Arg V T.i64 := .var zxs.2.1
            .let_ (.mk (.cmp .eq T.i64) (zRem, .imm 0#64, ())) fun zDone =>
            .jnz (.var zDone.1)
              (.jump jDone.1 ())
              (.store (t := T.i64) (.imm 0#64) zPtr
                (.let_ (.mk (.sub T.i64) (zRem, .imm 8#64, ())) fun zRemN =>
                 .let_ (.mk (.add T.i64) (zPtr, .imm 8#64, ())) fun zPtrN =>
                   .jump lZero.1 (.var zRemN.1, .var zPtrN.1, ())))) .nil)
        (fun lZero => .jump lZero.1 (.imm 65536#64, pagePtr, ())))

/-- Fuel-metered per-page loop for `memory.grow`: pre-checks `delta64 ≤ᵤ fuel` before touching
memory so out-of-fuel (`status = 2`) traps atomically with zero pages zeroed, otherwise zeroes
`delta64` 64 KiB pages from `startPtr`, stores `newLen` to `[pLen]`, and jumps to
`jDone (remFuel, oldPages32)`. -/
@[expose] def emitMemGrowLoop {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (jDone : L [T.i64, T.i32]) (pLen newLen : Arg V T.i64) (oldPages32 : Arg V T.i32)
    (fuel delta64 startPtr : Arg V T.i64) : Expr V L (wasmRetSig retTys) :=
  .let_ (.mk (.cmp .ule T.i64) (delta64, fuel, ())) fun hasFuel =>
  .jnz (.var hasFuel.1)
    (.group (sig := [[T.i64, T.i64, T.i64]])
      (fun lPage =>
        .cons (fun pxs =>
          let fHdr : Arg V T.i64 := .var pxs.1
          let pRem : Arg V T.i64 := .var pxs.2.1
          let pPtr : Arg V T.i64 := .var pxs.2.2.1
          .let_ (.mk (.cmp .eq T.i64) (pRem, .imm 0#64, ())) fun pDone =>
          .jnz (.var pDone.1)
            (.store (t := T.i64) newLen pLen (.jump jDone (fHdr, oldPages32, ())))
            (.let_ (.mk (.cmp .eq T.i64) (fHdr, .imm 0#64, ())) fun outFuel =>
             .jnz (.var outFuel.1)
               (mkTrapExpr retTys 2#32 fHdr)
               (.let_ (.mk (.sub T.i64) (fHdr, .imm 1#64, ())) fun fNext =>
                emitMemZeroPage pPtr
                  (.let_ (.mk (.sub T.i64) (pRem, .imm 1#64, ())) fun pRemN =>
                   .let_ (.mk (.add T.i64) (pPtr, .imm 65536#64, ())) fun pPtrN =>
                     .jump lPage.1 (.var fNext.1, .var pRemN.1, .var pPtrN.1, ()))))) .nil)
      (fun lPage => .jump lPage.1 (fuel, delta64, startPtr, ())))
    (mkTrapExpr retTys 2#32 (.imm 0#64))

/-- Emit `memory.grow` (`0x40 0x00`): grows `memLen` up to `min(memCap, memMaxBytes)`,
zero-initializing each newly exposed page with per-page `fuel` metering, updating `[vmCtx + 8]`,
and returning old page count or `-1` (`0xFFFFFFFF`). -/
@[expose] def emitMemGrow {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (memMaxBytes : BitVec 64) (vmCtx memBase fuel : Arg V T.i64) (delta32 : Arg V T.i32)
    (k : Arg V T.i64 → Arg V T.i32 → Expr V L (wasmRetSig retTys)) :
    Expr V L (wasmRetSig retTys) :=
  .group (sig := [[T.i64, T.i32]])
    (fun _ => .cons (fun xs => k (.var xs.1) (.var xs.2.1)) .nil)
    (fun jDone =>
      .let_ (.mk (.add T.i64) (vmCtx, .imm 8#64, ())) fun pLen =>
      .load T.i64 (.var pLen.1) fun memLen =>
      .let_ (.mk (.add T.i64) (vmCtx, .imm 16#64, ())) fun pCap =>
      .load T.i64 (.var pCap.1) fun memCap =>
      .let_ (.mk (.lshr T.i64) (.var memLen, .imm 16#64, ())) fun oldPages64 =>
      .let_ (.mk (.trunc 64 32) (.var oldPages64.1, ())) fun oldPages32 =>
      .let_ (.mk (.cmp .eq T.i32) (delta32, .imm 0#32, ())) fun isZero =>
      .jnz (.var isZero.1)
        (.jump jDone.1 (fuel, .var oldPages32.1, ()))
        (.let_ (.mk (.zext 32 64) (delta32, ())) fun delta64 =>
         .let_ (.mk (.shl T.i64) (.var delta64.1, .imm 16#64, ())) fun growBytes =>
         .let_ (.mk (.add T.i64) (.var memLen, .var growBytes.1, ())) fun newLen =>
         .let_ (.mk (.cmp .ule T.i64) (.var memLen, .var newLen.1, ())) fun noWrap =>
         .let_ (.mk (.cmp .ule T.i64) (.var newLen.1, .var memCap, ())) fun leCap =>
         .let_ (.mk (.cmp .ule T.i64) (.var newLen.1, .imm memMaxBytes, ())) fun leMax =>
         .let_ (.mk (.and .bool) (.var noWrap.1, .var leCap.1, ())) fun ok1 =>
         .let_ (.mk (.and .bool) (.var ok1.1, .var leMax.1, ())) fun okAll =>
         .jnz (.var okAll.1)
           (.let_ (.mk (.add T.i64) (memBase, .var memLen, ())) fun startPtr =>
             emitMemGrowLoop retTys jDone.1 (.var pLen.1) (.var newLen.1) (.var oldPages32.1)
               fuel (.var delta64.1) (.var startPtr.1))
           (.jump jDone.1 (fuel, .imm 0xFFFFFFFF#32, ()))))

/-- Tail byte-fill loop (`0..7` remaining bytes), exiting to `jAfter (remFuel)`. -/
@[expose] def emitMemFillTail {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (jAfter : L [T.i64]) (byteVal : Arg V T.i8) (fuel rem0 dstPtr0 : Arg V T.i64) :
    Expr V L (wasmRetSig retTys) :=
  .group (sig := [[T.i64, T.i64, T.i64]])
    (fun lLoop =>
      .cons (fun lxs =>
        let fHdr : Arg V T.i64 := .var lxs.1
        let rem : Arg V T.i64 := .var lxs.2.1
        let ptr : Arg V T.i64 := .var lxs.2.2.1
        .let_ (.mk (.cmp .eq T.i64) (rem, .imm 0#64, ())) fun isDone =>
        .jnz (.var isDone.1)
          (.jump jAfter (fHdr, ()))
          (.let_ (.mk (.cmp .eq T.i64) (fHdr, .imm 0#64, ())) fun outFuel =>
           .jnz (.var outFuel.1)
             (mkTrapExpr retTys 2#32 fHdr)
             (.let_ (.mk (.sub T.i64) (fHdr, .imm 1#64, ())) fun fNext =>
              .store (t := T.i8) byteVal ptr
                (.let_ (.mk (.sub T.i64) (rem, .imm 1#64, ())) fun remN =>
                 .let_ (.mk (.add T.i64) (ptr, .imm 1#64, ())) fun ptrN =>
                   .jump lLoop.1 (.var fNext.1, .var remN.1, .var ptrN.1, ()))))) .nil)
    (fun lLoop => .jump lLoop.1 (fuel, rem0, dstPtr0, ()))

/-- Fuel-metered 8-byte word-chunked fill loop (`1` fuel per 8B word + `0..7`B tail) for
`memory.fill`, exiting to `jAfter (remFuel)`. -/
@[expose] def emitMemFillLoop {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (jAfter : L [T.i64]) (byteVal : Arg V T.i8) (fuel n64 dstPtr0 : Arg V T.i64) :
    Expr V L (wasmRetSig retTys) :=
  .let_ (.mk (.zext 8 64) (byteVal, ())) fun byte64 =>
  .let_ (.mk (.mul T.i64) (.var byte64.1, .imm 0x0101010101010101#64, ())) fun word64 =>
  .group (sig := [[T.i64, T.i64, T.i64]])
    (fun lWord =>
      .cons (fun wxs =>
        let fHdr : Arg V T.i64 := .var wxs.1
        let rem : Arg V T.i64 := .var wxs.2.1
        let ptr : Arg V T.i64 := .var wxs.2.2.1
        .let_ (.mk (.cmp .ult T.i64) (rem, .imm 8#64, ())) fun isTail =>
        .jnz (.var isTail.1)
          (emitMemFillTail retTys jAfter byteVal fHdr rem ptr)
          (.let_ (.mk (.cmp .eq T.i64) (fHdr, .imm 0#64, ())) fun outFuel =>
           .jnz (.var outFuel.1)
             (mkTrapExpr retTys 2#32 fHdr)
             (.let_ (.mk (.sub T.i64) (fHdr, .imm 1#64, ())) fun fNext =>
              .store (t := T.i64) (.var word64.1) ptr
                (.let_ (.mk (.sub T.i64) (rem, .imm 8#64, ())) fun remN =>
                 .let_ (.mk (.add T.i64) (ptr, .imm 8#64, ())) fun ptrN =>
                   .jump lWord.1 (.var fNext.1, .var remN.1, .var ptrN.1, ()))))) .nil)
    (fun lWord => .jump lWord.1 (fuel, n64, dstPtr0, ()))

/-- Check up front that `fuel ≥ (n64 >>> 3) + (n64 &&& 7#64)` before executing a chunked bulk
memory loop (`memory.fill`/`memory.copy`), returning `status = 2` with zero guest writes on OOF. -/
@[expose] def emitBulkFuelCheck {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (fuel n64 : Arg V T.i64) (kOk : Expr V L (wasmRetSig retTys)) :
    Expr V L (wasmRetSig retTys) :=
  .let_ (.mk (.lshr T.i64) (n64, .imm 3#64, ())) fun nWords =>
  .let_ (.mk (.and T.i64) (n64, .imm 7#64, ())) fun nTail =>
  .let_ (.mk (.add T.i64) (.var nWords.1, .var nTail.1, ())) fun needFuel =>
  .let_ (.mk (.cmp .ule T.i64) (.var needFuel.1, fuel, ())) fun hasFuel =>
  .jnz (.var hasFuel.1) kOk (mkTrapExpr retTys 2#32 (.imm 0#64))

/-- Emit `memory.fill` (`0xFC 0x0B 0x00`): checks `zext32(dst) + zext32(n) ≤ᵤ memLen` in 64-bit
and verifies upfront fuel sufficiency before filling `n` bytes with `val & 0xFF`; traps with zero
writes on OOB or OOF. -/
@[expose] def emitMemFill {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (vmCtx memBase fuel : Arg V T.i64) (dst32 val32 n32 : Arg V T.i32)
    (k : Arg V T.i64 → Expr V L (wasmRetSig retTys)) : Expr V L (wasmRetSig retTys) :=
  emitLoadMemLen vmCtx fun memLen =>
    .let_ (.mk (.zext 32 64) (dst32, ())) fun dst64 =>
    .let_ (.mk (.zext 32 64) (n32, ())) fun n64 =>
    .let_ (.mk (.add T.i64) (.var dst64.1, .var n64.1, ())) fun endOff =>
    .let_ (.mk (.cmp .ule T.i64) (.var endOff.1, memLen, ())) fun inBnd =>
    .jnz (.var inBnd.1)
      (emitBulkFuelCheck retTys fuel (.var n64.1)
        (.let_ (.mk (.trunc 32 8) (val32, ())) fun byteVal =>
         .let_ (.mk (.add T.i64) (memBase, .var dst64.1, ())) fun dstPtr0 =>
         .group (sig := [[T.i64]])
           (fun _ => .cons (fun xs => k (.var xs.1)) .nil)
           (fun (jAfter, ()) =>
             emitMemFillLoop retTys jAfter (.var byteVal.1) fuel (.var n64.1) (.var dstPtr0.1))))
      (mkTrapExpr retTys 1#32 fuel)

/-- Shared forward (`fwd = true`) / backward (`fwd = false`) fuel-metered tail byte-copy loop
(`0..7` remaining bytes) for `memory.copy`. -/
@[expose] def emitMemCopyTail {V : Ty → Type} {L : List Ty → Type} (fwd : Bool)
    (retTys : List WValTy) (jAfter : L [T.i64])
    (fuel rem0 dstPtr0 srcPtr0 : Arg V T.i64) : Expr V L (wasmRetSig retTys) :=
  .group (sig := [[T.i64, T.i64, T.i64, T.i64]])
    (fun lLoop =>
      .cons (fun lxs =>
        let fHdr : Arg V T.i64 := .var lxs.1
        let rem : Arg V T.i64 := .var lxs.2.1
        let dPtr : Arg V T.i64 := .var lxs.2.2.1
        let sPtr : Arg V T.i64 := .var lxs.2.2.2.1
        .let_ (.mk (.cmp .eq T.i64) (rem, .imm 0#64, ())) fun isDone =>
        .jnz (.var isDone.1)
          (.jump jAfter (fHdr, ()))
          (.let_ (.mk (.cmp .eq T.i64) (fHdr, .imm 0#64, ())) fun outFuel =>
           .jnz (.var outFuel.1)
             (mkTrapExpr retTys 2#32 fHdr)
             (.let_ (.mk (.sub T.i64) (fHdr, .imm 1#64, ())) fun fNext =>
              .let_ (.mk (.sub T.i64) (rem, .imm 1#64, ())) fun remN =>
              if fwd then
                .load T.i8 sPtr fun b =>
                .store (t := T.i8) (.var b) dPtr
                  (.let_ (.mk (.add T.i64) (dPtr, .imm 1#64, ())) fun dPtrN =>
                   .let_ (.mk (.add T.i64) (sPtr, .imm 1#64, ())) fun sPtrN =>
                     .jump lLoop.1 (.var fNext.1, .var remN.1, .var dPtrN.1, .var sPtrN.1, ()))
              else
                .let_ (.mk (.sub T.i64) (dPtr, .imm 1#64, ())) fun dPtrP =>
                .let_ (.mk (.sub T.i64) (sPtr, .imm 1#64, ())) fun sPtrP =>
                .load T.i8 (.var sPtrP.1) fun b =>
                .store (t := T.i8) (.var b) (.var dPtrP.1)
                  (.jump lLoop.1 (.var fNext.1, .var remN.1, .var dPtrP.1, .var sPtrP.1, ())))))
        .nil)
    (fun lLoop => .jump lLoop.1 (fuel, rem0, dstPtr0, srcPtr0, ()))

/-- Shared forward (`fwd = true`) / backward (`fwd = false`) fuel-metered 8-byte word-chunked
copy loop (`1` fuel per 8B word + `0..7`B byte tail) for `memory.copy`. Overlap-safe even for
`1..7`B offsets because each `T.i64` load completes before the corresponding `T.i64` store. -/
@[expose] def emitMemCopyLoop {V : Ty → Type} {L : List Ty → Type} (fwd : Bool)
    (retTys : List WValTy) (jAfter : L [T.i64])
    (fuel n64 dstPtr0 srcPtr0 : Arg V T.i64) : Expr V L (wasmRetSig retTys) :=
  .group (sig := [[T.i64, T.i64, T.i64, T.i64]])
    (fun lWord =>
      .cons (fun wxs =>
        let fHdr : Arg V T.i64 := .var wxs.1
        let rem : Arg V T.i64 := .var wxs.2.1
        let dPtr : Arg V T.i64 := .var wxs.2.2.1
        let sPtr : Arg V T.i64 := .var wxs.2.2.2.1
        .let_ (.mk (.cmp .ult T.i64) (rem, .imm 8#64, ())) fun isTail =>
        .jnz (.var isTail.1)
          (emitMemCopyTail fwd retTys jAfter fHdr rem dPtr sPtr)
          (.let_ (.mk (.cmp .eq T.i64) (fHdr, .imm 0#64, ())) fun outFuel =>
           .jnz (.var outFuel.1)
             (mkTrapExpr retTys 2#32 fHdr)
             (.let_ (.mk (.sub T.i64) (fHdr, .imm 1#64, ())) fun fNext =>
              .let_ (.mk (.sub T.i64) (rem, .imm 8#64, ())) fun remN =>
              if fwd then
                .load T.i64 sPtr fun w =>
                .store (t := T.i64) (.var w) dPtr
                  (.let_ (.mk (.add T.i64) (dPtr, .imm 8#64, ())) fun dPtrN =>
                   .let_ (.mk (.add T.i64) (sPtr, .imm 8#64, ())) fun sPtrN =>
                     .jump lWord.1 (.var fNext.1, .var remN.1, .var dPtrN.1, .var sPtrN.1, ()))
              else
                .let_ (.mk (.sub T.i64) (dPtr, .imm 8#64, ())) fun dPtrP =>
                .let_ (.mk (.sub T.i64) (sPtr, .imm 8#64, ())) fun sPtrP =>
                .load T.i64 (.var sPtrP.1) fun w =>
                .store (t := T.i64) (.var w) (.var dPtrP.1)
                  (.jump lWord.1 (.var fNext.1, .var remN.1, .var dPtrP.1, .var sPtrP.1, ())))))
        .nil)
    (fun lWord => .jump lWord.1 (fuel, n64, dstPtr0, srcPtr0, ()))

/-- Emit `memory.copy` (`0xFC 0x0A 0x00 0x00`): checks `zext32(dst) + zext32(n) ≤ᵤ memLen`,
`zext32(src) + zext32(n) ≤ᵤ memLen`, and upfront fuel sufficiency before executing overlap-safe
forward/backward copy; traps with zero writes on OOB or OOF. -/
@[expose] def emitMemCopy {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (vmCtx memBase fuel : Arg V T.i64) (dst32 src32 n32 : Arg V T.i32)
    (k : Arg V T.i64 → Expr V L (wasmRetSig retTys)) : Expr V L (wasmRetSig retTys) :=
  emitLoadMemLen vmCtx fun memLen =>
    .let_ (.mk (.zext 32 64) (dst32, ())) fun dst64 =>
    .let_ (.mk (.zext 32 64) (src32, ())) fun src64 =>
    .let_ (.mk (.zext 32 64) (n32, ())) fun n64 =>
    .let_ (.mk (.add T.i64) (.var dst64.1, .var n64.1, ())) fun dstEnd =>
    .let_ (.mk (.add T.i64) (.var src64.1, .var n64.1, ())) fun srcEnd =>
    .let_ (.mk (.cmp .ule T.i64) (.var dstEnd.1, memLen, ())) fun okDst =>
    .let_ (.mk (.cmp .ule T.i64) (.var srcEnd.1, memLen, ())) fun okSrc =>
    .let_ (.mk (.and .bool) (.var okDst.1, .var okSrc.1, ())) fun inBnd =>
    .jnz (.var inBnd.1)
      (emitBulkFuelCheck retTys fuel (.var n64.1)
        (.group (sig := [[T.i64]])
          (fun _ => .cons (fun xs => k (.var xs.1)) .nil)
          (fun (jAfter, ()) =>
            .let_ (.mk (.cmp .ule T.i64) (.var dst64.1, .var src64.1, ())) fun isFwd =>
            .jnz (.var isFwd.1)
              (.let_ (.mk (.add T.i64) (memBase, .var dst64.1, ())) fun dFwd =>
               .let_ (.mk (.add T.i64) (memBase, .var src64.1, ())) fun sFwd =>
                 emitMemCopyLoop true retTys jAfter fuel (.var n64.1) (.var dFwd.1) (.var sFwd.1))
              (.let_ (.mk (.add T.i64) (memBase, .var dstEnd.1, ())) fun dBwd =>
               .let_ (.mk (.add T.i64) (memBase, .var srcEnd.1, ())) fun sBwd =>
                 emitMemCopyLoop false retTys jAfter fuel (.var n64.1)
                   (.var dBwd.1) (.var sBwd.1)))))
      (mkTrapExpr retTys 1#32 fuel)

end LeanQbe.T.Wasm
