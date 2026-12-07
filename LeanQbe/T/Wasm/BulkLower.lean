module

public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Wasm.Validate
public import LeanQbe.T.Legal
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.LegalWfBaseLemmas1
public import LeanQbe.T.Module

/-!
# Verified WebAssembly VM-Context & Bulk-Memory IR Lowering (`LeanQbe.T.Wasm.BulkLower`)

Defines the VM-context SFI sandbox ABI (`(vmCtx, fuel, ...wasmParams)` returning
`(status, remFuel, ...wasmResults)` with `vmCtx` pointing to `[memBase, memLen, memCap]`),
shared lowering types/stack helpers, and target-independent IR emitters for:
* `emitLoadMemLen`: loads `memLen` from `[vmCtx + 8]` (with `memBase` hoisted once per function).
* `emitMemBounds`: 64-bit overflow-free linear-memory bounds checks.
* `emitMemSize`: returns current page count `memLen >>> 16`.
* `emitMemGrow`: grows linear memory up to `min(memCap, memMaxBytes)`, zero-initializing newly
  exposed pages (`8192` 8-byte stores/page) with per-page `fuel` metering, updating `[vmCtx + 8]`,
  and returning old page count or `-1` (`0xFFFFFFFF`).
* `emitMemFill`: bounds-checked, fuel-metered byte fill (`0xFC 0x0B 0x00`).
* `emitMemCopy`: bounds-checked, overlap-safe forward/backward copy (`0xFC 0x0A 0x00 0x00`).

Also proves `Wf` and `supportsSource` preservation for all VM-context and bulk-memory emitters.
-/

set_option autoImplicit false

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
  | [], ls, () => zeroArgs ls
  | _ :: ps, ls, (a, as) => (a, appendZeroLocals ps ls as)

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

/-- WebAssembly value type tag of an `SVal`. -/
@[expose, reducible] def SVal.ty {V : Ty → Type} : SVal V → WValTy
  | .i32 _ _ => .i32
  | .i64 _ => .i64

/-- Wrap an `Arg V t.toTy` as an `SVal V` with no local origin. -/
@[expose, reducible] def SVal.ofArg {V : Ty → Type} : (t : WValTy) → Arg V t.toTy → SVal V
  | .i32, a => .i32 a none
  | .i64, a => .i64 a

/-- Syntactic base-address target for checked-mode bounds coalescing. -/
inductive BndTarget where
  | local_ (idx : Nat)
  | const (c : BitVec 32)
  deriving DecidableEq, Repr

/-- Extract the syntactic bounds-coalescing target of an `SVal`. -/
@[expose] def SVal.bndTarget {V : Ty → Type} : SVal V → Option BndTarget
  | .i32 (.imm c) _ => some (.const c)
  | .i32 (.var _) (some i) => some (.local_ i)
  | _ => none

/-- Look up the maximum proven `off + bytes` bound for local `i` in `xs` (`0` if absent). -/
@[expose] def lookupLocalAux : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (j, e) :: rest, i => if j == i then e else lookupLocalAux rest i

/-- Record `off + bytes ≤ e` for local `i` in `xs`, retaining the maximum bound. -/
@[expose] def recordLocalAux : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], i, e => [(i, e)]
  | (j, old) :: rest, i, e =>
    if j == i then (j, max old e) :: rest else (j, old) :: recordLocalAux rest i e

/-- Remove any cached bounds entries for local `i` (called on `local.set`/`local.tee`). -/
@[expose] def invalidateLocalAux (i : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (j, e) :: rest =>
    if j == i then invalidateLocalAux i rest else (j, e) :: invalidateLocalAux i rest

/-- Read bit `i` of a sparse `Bool` local-modification mask (`false` beyond tail). -/
@[expose] def maskGet : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => maskGet bs i

/-- Retain only cached bounds for locals NOT marked modified in `mask`. -/
@[expose] def filterMaskLocals (mask : List Bool) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (j, e) :: rest =>
    if maskGet mask j then filterMaskLocals mask rest else (j, e) :: filterMaskLocals mask rest

/-- Monotone checked-mode bounds already proven `≤ curLen` along the current path:
`locals` maps Wasm local index `i` to the maximum `off + bytes` proven for `locs[i]`,
and `constMax` tracks the maximum `c + off + bytes` proven for constant-base accesses. -/
structure CheckedBnd where
  locals : List (Nat × Nat) := []
  constMax : Nat := 0
  deriving DecidableEq, Repr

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
  let b := match orig with
    | some p => if p == q then 0 else cb.lookupLocal p
    | none => 0
  let cb1 := cb.invalidate q
  if 0 < b then cb1.recordLocal q b else cb1

/-- Retain `constMax` and locals unmodified by `mask` across a structured control join or loop
header. -/
@[expose, reducible] def CheckedBnd.filterMask (cb : CheckedBnd) (mask : List Bool) : CheckedBnd :=
  { cb with locals := filterMaskLocals mask cb.locals }

/-- Clear `origin = some idx` on any stacked operand after local `idx` is overwritten. -/
@[expose] def clearStkOrigin {V : Ty → Type} (idx : Nat) : List (SVal V) → List (SVal V)
  | [] => []
  | .i32 a (some j) :: rest =>
    (if j == idx then .i32 a none else .i32 a (some j)) :: clearStkOrigin idx rest
  | v :: rest => v :: clearStkOrigin idx rest

/-- Clear `origin = some j` for every local `j` marked modified in `mask`. -/
@[expose] def clearStkOriginMask {V : Ty → Type} (mask : List Bool) :
    List (SVal V) → List (SVal V)
  | [] => []
  | .i32 a (some j) :: rest =>
    (if maskGet mask j then .i32 a none else .i32 a (some j)) :: clearStkOriginMask mask rest
  | v :: rest => v :: clearStkOriginMask mask rest

/-- Tag an `SVal` with `origin = some idx` if it is an `.i32` (for `local.tee`). -/
@[expose, reducible] def setSValOrigin {V : Ty → Type} (idx : Nat) : SVal V → SVal V
  | .i32 a _ => .i32 a (some idx)
  | .i64 a => .i64 a

/-- Extract the local origin tag of an `i32` operand (`none` for `i64` or untagged `i32`). -/
@[expose, reducible] def SVal.i32Origin {V : Ty → Type} : SVal V → Option Nat
  | .i32 _ orig => orig
  | .i64 _ => none

/-- Set bit `idx` in a sparse `Bool` local-modification mask (`[]` represents all `false`). -/
@[expose] def setMaskBit : Nat → List Bool → List Bool
  | 0, [] => [true]
  | 0, _ :: bs => true :: bs
  | i + 1, [] => false :: setMaskBit i []
  | i + 1, b :: bs => b :: setMaskBit i bs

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
  | _ :: _, [] => []
  | b :: ms, t :: ts => if b then t :: maskedLocTys ms ts else maskedLocTys ms ts

/-- Project a tuple of local `Arg V` values down to the subset selected by `mask`. -/
@[expose] def tupMaskProject {V : Ty → Type} :
    (mask : List Bool) → (ts : List WValTy) →
    Tup (Arg V) (ts.map WValTy.toTy) → Tup (Arg V) ((maskedLocTys mask ts).map WValTy.toTy)
  | [], _, _ => ()
  | _ :: _, [], () => ()
  | true :: ms, _ :: ts, (a, as) => (a, tupMaskProject ms ts as)
  | false :: ms, _ :: ts, (_, as) => tupMaskProject ms ts as

/-- Merge updated `mask`-selected locals `upd` back into outer `locs`, keeping unmodified locals
bound directly to their outer SSA `Arg V t`. -/
@[expose] def tupMaskMerge {V : Ty → Type} :
    (mask : List Bool) → (ts : List WValTy) →
    Tup (Arg V) (ts.map WValTy.toTy) → Tup (Arg V) ((maskedLocTys mask ts).map WValTy.toTy) →
    Tup (Arg V) (ts.map WValTy.toTy)
  | [], _, locs, _ => locs
  | _ :: _, [], (), () => ()
  | true :: ms, _ :: ts, (_, as), (b, bs) => (b, tupMaskMerge ms ts as bs)
  | false :: ms, _ :: ts, (a, as), bs => (a, tupMaskMerge ms ts as bs)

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
@[expose] def pop32 {V : Ty → Type} : List (SVal V) → Option (Arg V T.i32 × List (SVal V))
  | .i32 a _ :: rest => some (a, rest)
  | _ => none

/-- Pop an `i32` operand along with its local origin tag from `stk`. -/
@[expose] def pop32WithOrigin {V : Ty → Type} :
    List (SVal V) → Option (Arg V T.i32 × Option Nat × List (SVal V))
  | .i32 a orig :: rest => some (a, orig, rest)
  | _ => none

/-- Pop an `i64` operand from `stk`. -/
@[expose] def pop64 {V : Ty → Type} : List (SVal V) → Option (Arg V T.i64 × List (SVal V))
  | .i64 a :: rest => some (a, rest)
  | _ => none

/-- Pop an operand matching expected type `t` from `stk`. -/
@[expose] def popExpectS {V : Ty → Type} (t : WValTy) (stk : List (SVal V)) :
    Option (Arg V t.toTy × List (SVal V)) :=
  match t, stk with
  | .i32, .i32 a _ :: rest => some (a, rest)
  | .i64, .i64 a :: rest => some (a, rest)
  | _, _ => none

/-- Pop `ts` (bottom-to-top WebAssembly order) from `stk` into `Tup (Arg V) (ts.map toTy)`. -/
@[expose] def popArgsAux {V : Ty → Type} :
    (ts : List WValTy) → List (SVal V) →
    Option (Tup (Arg V) (ts.map WValTy.toTy) × List (SVal V))
  | [], stk => some ((), stk)
  | t :: ts, stk => do
    let (tail, stk1) ← popArgsAux ts stk
    let (hd, stk2) ← popExpectS t stk1
    some ((hd, tail), stk2)

/-- Push `Tup (Arg V) (ts.map toTy)` onto `stk` matching `popArgsAux`. -/
@[expose] def pushArgsAux {V : Ty → Type} :
    (ts : List WValTy) → Tup (Arg V) (ts.map WValTy.toTy) → List (SVal V) → List (SVal V)
  | [], (), stk => stk
  | t :: ts, (a, as), stk => pushArgsAux ts as (SVal.ofArg t a :: stk)

/-- Look up local variable `idx` in `locs`, tagging `.i32` results with `origin = some orig`. -/
@[expose] def getLocalWithOrigin {V : Ty → Type} (orig : Nat) :
    (ts : List WValTy) → Tup (Arg V) (ts.map WValTy.toTy) → Nat → Option (SVal V)
  | [], (), _ => none
  | t :: _, (a, _), 0 =>
    match t, a with
    | .i32, a => some (.i32 a (some orig))
    | .i64, a => some (.i64 a)
  | _ :: ts, (_, as), idx + 1 => getLocalWithOrigin orig ts as idx

/-- Look up local variable `idx` in `locs` (tagging `.i32` results with `origin = some idx`). -/
@[expose, reducible] def getLocal {V : Ty → Type}
    (ts : List WValTy) (locs : Tup (Arg V) (ts.map WValTy.toTy)) (idx : Nat) : Option (SVal V) :=
  getLocalWithOrigin idx ts locs idx

/-- Update local variable `idx` in `locs`. -/
@[expose] def setLocal {V : Ty → Type} :
    (ts : List WValTy) → Tup (Arg V) (ts.map WValTy.toTy) → Nat → SVal V →
    Option (Tup (Arg V) (ts.map WValTy.toTy))
  | [], (), _, _ => none
  | .i32 :: _, (_, as), 0, .i32 a _ => some (a, as)
  | .i64 :: _, (_, as), 0, .i64 a => some (a, as)
  | _ :: _, (_, _), 0, _ => none
  | _t :: ts, (a, as), idx + 1, v => do
    let as' ← setLocal ts as idx v
    some (a, as')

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
    (fun (jOk, ()) =>
      .let_ (.mk (.cmp .ule T.i64) (.var endOff.1, memLen0, ())) fun inBnd0 =>
      .jnz (.var inBnd0.1)
        (.jump jOk ())
        (emitLoadMemLen vmCtx fun curLen =>
          .let_ (.mk (.cmp .ule T.i64) (.var endOff.1, curLen, ())) fun inBnd =>
          .jnz (.var inBnd.1) (.jump jOk ()) (mkTrapExpr retTys 1#32 fuel)))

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
    (fun (jDone, ()) =>
      .group (sig := [[T.i64, T.i64]])
        (fun (lZero, ()) =>
          .cons (fun zxs =>
            let zRem : Arg V T.i64 := .var zxs.1
            let zPtr : Arg V T.i64 := .var zxs.2.1
            .let_ (.mk (.cmp .eq T.i64) (zRem, .imm 0#64, ())) fun zDone =>
            .jnz (.var zDone.1)
              (.jump jDone ())
              (.store (t := T.i64) (.imm 0#64) zPtr
                (.let_ (.mk (.sub T.i64) (zRem, .imm 8#64, ())) fun zRemN =>
                 .let_ (.mk (.add T.i64) (zPtr, .imm 8#64, ())) fun zPtrN =>
                   .jump lZero (.var zRemN.1, .var zPtrN.1, ())))) .nil)
        (fun (lZero, ()) => .jump lZero (.imm 65536#64, pagePtr, ())))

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
      (fun (lPage, ()) =>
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
                     .jump lPage (.var fNext.1, .var pRemN.1, .var pPtrN.1, ()))))) .nil)
      (fun (lPage, ()) => .jump lPage (fuel, delta64, startPtr, ())))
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
    (fun (jDone, ()) =>
      .let_ (.mk (.add T.i64) (vmCtx, .imm 8#64, ())) fun pLen =>
      .load T.i64 (.var pLen.1) fun memLen =>
      .let_ (.mk (.add T.i64) (vmCtx, .imm 16#64, ())) fun pCap =>
      .load T.i64 (.var pCap.1) fun memCap =>
      .let_ (.mk (.lshr T.i64) (.var memLen, .imm 16#64, ())) fun oldPages64 =>
      .let_ (.mk (.trunc 64 32) (.var oldPages64.1, ())) fun oldPages32 =>
      .let_ (.mk (.cmp .eq T.i32) (delta32, .imm 0#32, ())) fun isZero =>
      .jnz (.var isZero.1)
        (.jump jDone (fuel, .var oldPages32.1, ()))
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
             emitMemGrowLoop retTys jDone (.var pLen.1) (.var newLen.1) (.var oldPages32.1)
               fuel (.var delta64.1) (.var startPtr.1))
           (.jump jDone (fuel, .imm 0xFFFFFFFF#32, ()))))

/-- Tail byte-fill loop (`0..7` remaining bytes), exiting to `jAfter (remFuel)`. -/
@[expose] def emitMemFillTail {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (jAfter : L [T.i64]) (byteVal : Arg V T.i8) (fuel rem0 dstPtr0 : Arg V T.i64) :
    Expr V L (wasmRetSig retTys) :=
  .group (sig := [[T.i64, T.i64, T.i64]])
    (fun (lLoop, ()) =>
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
                   .jump lLoop (.var fNext.1, .var remN.1, .var ptrN.1, ()))))) .nil)
    (fun (lLoop, ()) => .jump lLoop (fuel, rem0, dstPtr0, ()))

/-- Fuel-metered 8-byte word-chunked fill loop (`1` fuel per 8B word + `0..7`B tail) for
`memory.fill`, exiting to `jAfter (remFuel)`. -/
@[expose] def emitMemFillLoop {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (jAfter : L [T.i64]) (byteVal : Arg V T.i8) (fuel n64 dstPtr0 : Arg V T.i64) :
    Expr V L (wasmRetSig retTys) :=
  .let_ (.mk (.zext 8 64) (byteVal, ())) fun byte64 =>
  .let_ (.mk (.mul T.i64) (.var byte64.1, .imm 0x0101010101010101#64, ())) fun word64 =>
  .group (sig := [[T.i64, T.i64, T.i64]])
    (fun (lWord, ()) =>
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
                   .jump lWord (.var fNext.1, .var remN.1, .var ptrN.1, ()))))) .nil)
    (fun (lWord, ()) => .jump lWord (fuel, n64, dstPtr0, ()))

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
    (fun (lLoop, ()) =>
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
                     .jump lLoop (.var fNext.1, .var remN.1, .var dPtrN.1, .var sPtrN.1, ()))
              else
                .let_ (.mk (.sub T.i64) (dPtr, .imm 1#64, ())) fun dPtrP =>
                .let_ (.mk (.sub T.i64) (sPtr, .imm 1#64, ())) fun sPtrP =>
                .load T.i8 (.var sPtrP.1) fun b =>
                .store (t := T.i8) (.var b) (.var dPtrP.1)
                  (.jump lLoop (.var fNext.1, .var remN.1, .var dPtrP.1, .var sPtrP.1, ())))))
        .nil)
    (fun (lLoop, ()) => .jump lLoop (fuel, rem0, dstPtr0, srcPtr0, ()))

/-- Shared forward (`fwd = true`) / backward (`fwd = false`) fuel-metered 8-byte word-chunked
copy loop (`1` fuel per 8B word + `0..7`B byte tail) for `memory.copy`. Overlap-safe even for
`1..7`B offsets because each `T.i64` load completes before the corresponding `T.i64` store. -/
@[expose] def emitMemCopyLoop {V : Ty → Type} {L : List Ty → Type} (fwd : Bool)
    (retTys : List WValTy) (jAfter : L [T.i64])
    (fuel n64 dstPtr0 srcPtr0 : Arg V T.i64) : Expr V L (wasmRetSig retTys) :=
  .group (sig := [[T.i64, T.i64, T.i64, T.i64]])
    (fun (lWord, ()) =>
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
                     .jump lWord (.var fNext.1, .var remN.1, .var dPtrN.1, .var sPtrN.1, ()))
              else
                .let_ (.mk (.sub T.i64) (dPtr, .imm 8#64, ())) fun dPtrP =>
                .let_ (.mk (.sub T.i64) (sPtr, .imm 8#64, ())) fun sPtrP =>
                .load T.i64 (.var sPtrP.1) fun w =>
                .store (t := T.i64) (.var w) (.var dPtrP.1)
                  (.jump lWord (.var fNext.1, .var remN.1, .var dPtrP.1, .var sPtrP.1, ())))))
        .nil)
    (fun (lWord, ()) => .jump lWord (fuel, n64, dstPtr0, srcPtr0, ()))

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

/-! ## Relational Stack & Well-Formedness (`Wf`) Preservation -/

section WfHelpers

theorem ArgRel.mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, p ∈ G')
    {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} : ArgRel G t a₁ a₂ → ArgRel G' t a₁ a₂
  | .var hv => .var (hG _ hv)
  | .imm _ => .imm _

theorem TRel_ArgRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, p ∈ G') :
    {ts : List Ty} → {xs₁ : Tup (Arg V₁) ts} → {xs₂ : Tup (Arg V₂) ts} →
    TRel (ArgRel G) xs₁ xs₂ → TRel (ArgRel G') xs₁ xs₂
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => .cons (ArgRel.mono hG h) (TRel_ArgRel_mono hG hs)

/-- Relational correspondence between lowered operand stack items (preserving local origin tags).
-/
@[expose] def SValRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) : SVal V₁ → SVal V₂ → Prop
  | .i32 a₁ o₁, .i32 a₂ o₂ => o₁ = o₂ ∧ ArgRel G T.i32 a₁ a₂
  | .i64 a₁, .i64 a₂ => ArgRel G T.i64 a₁ a₂
  | _, _ => False

theorem SValRel.mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, p ∈ G')
    {v₁ : SVal V₁} {v₂ : SVal V₂} : SValRel G v₁ v₂ → SValRel G' v₁ v₂ := by
  cases v₁ <;> cases v₂ <;> simp only [SValRel]
  · exact fun ⟨ho, ha⟩ => ⟨ho, ArgRel.mono hG ha⟩
  · exact id
  · exact id
  · exact ArgRel.mono hG

theorem SValRel.ofArg {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (t : WValTy) {a₁ : Arg V₁ t.toTy}
    {a₂ : Arg V₂ t.toTy} (h : ArgRel G t.toTy a₁ a₂) :
    SValRel G (SVal.ofArg t a₁) (SVal.ofArg t a₂) := by
  cases t <;> simp_all [SValRel]

theorem SValRel.bndTarget_eq {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {v₁ : SVal V₁} {v₂ : SVal V₂} (hv : SValRel G v₁ v₂) :
    v₁.bndTarget = v₂.bndTarget := by
  cases v₁ <;> cases v₂ <;> simp only [SValRel] at hv <;> try contradiction
  · rcases hv with ⟨rfl, ha⟩; cases ha <;> cases ‹Option Nat› <;> rfl
  · rfl

theorem SValRel.setOrigin {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (idx : Nat)
    {v₁ : SVal V₁} {v₂ : SVal V₂} (hv : SValRel G v₁ v₂) :
    SValRel G (setSValOrigin idx v₁) (setSValOrigin idx v₂) := by
  cases v₁ <;> cases v₂ <;> simp_all [SValRel]

theorem SValRel.i32Origin_eq {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {v₁ : SVal V₁} {v₂ : SVal V₂} (hv : SValRel G v₁ v₂) :
    v₁.i32Origin = v₂.i32Origin := by
  cases v₁ <;> cases v₂ <;> simp_all [SValRel, SVal.i32Origin]

/-- Pointwise relation over two lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    {xs : List α} → {ys : List β} → ListRel R xs ys → ListRel S xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab hrest => .cons (h _ _ hab) (hrest.imp h)

/-- Relational correspondence across WebAssembly operand stacks. -/
@[expose, reducible] def StkRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) (s₁ : List (SVal V₁))
    (s₂ : List (SVal V₂)) : Prop := ListRel (SValRel G) s₁ s₂

theorem StkRel.mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, p ∈ G')
    {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) : StkRel G' s₁ s₂ :=
  hs.imp fun _ _ => SValRel.mono hG

theorem StkRel.map_bndTarget_eq {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) :
    s₁.map SVal.bndTarget = s₂.map SVal.bndTarget := by
  induction hs with
  | nil => rfl
  | cons hv _ ih => simp only [List.map_cons, hv.bndTarget_eq, ih]

theorem clearStkOrigin_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (idx : Nat) :
    {s₁ : List (SVal V₁)} → {s₂ : List (SVal V₂)} → StkRel G s₁ s₂ →
    StkRel G (clearStkOrigin idx s₁) (clearStkOrigin idx s₂)
  | [], [], .nil => .nil
  | v₁ :: _, v₂ :: _, .cons hv hr => by
    have ih := clearStkOrigin_rel idx hr
    cases v₁ <;> cases v₂ <;> simp only [SValRel] at hv
    · rcases hv with ⟨rfl, ha⟩
      cases ‹Option Nat› <;> simp only [clearStkOrigin]
      · exact .cons ⟨rfl, ha⟩ ih
      · split <;> exact .cons ⟨rfl, ha⟩ ih
    · exact .cons hv ih

theorem clearStkOriginMask_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (mask : List Bool) :
    {s₁ : List (SVal V₁)} → {s₂ : List (SVal V₂)} → StkRel G s₁ s₂ →
    StkRel G (clearStkOriginMask mask s₁) (clearStkOriginMask mask s₂)
  | [], [], .nil => .nil
  | v₁ :: _, v₂ :: _, .cons hv hr => by
    have ih := clearStkOriginMask_rel mask hr
    cases v₁ <;> cases v₂ <;> simp only [SValRel] at hv
    · rcases hv with ⟨rfl, ha⟩
      cases ‹Option Nat› <;> simp only [clearStkOriginMask]
      · exact .cons ⟨rfl, ha⟩ ih
      · split <;> exact .cons ⟨rfl, ha⟩ ih
    · exact .cons hv ih

/-- Relational correspondence across structured control labels. -/
@[expose] def LabRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (D : Ctx L₁ L₂)
    (locTys : List WValTy) (l₁ : WLabel V₁ L₁ locTys) (l₂ : WLabel V₂ L₂ locTys) : Prop :=
  ∃ (ha : l₁.argTys = l₂.argTys) (hm : l₁.modMask = l₂.modMask),
    ⟨labelSig (maskedLocTys l₁.modMask locTys) l₁.argTys,
      l₁.lbl, hm ▸ ha ▸ l₂.lbl⟩ ∈ D

theorem LabRel.mono {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {D D' : Ctx L₁ L₂}
    (hD : ∀ p ∈ D, p ∈ D') {locTys : List WValTy} {l₁ : WLabel V₁ L₁ locTys}
    {l₂ : WLabel V₂ L₂ locTys} : LabRel D locTys l₁ l₂ → LabRel D' locTys l₁ l₂
  | ⟨ha, hm, hmem⟩ => ⟨ha, hm, hD _ hmem⟩

/-- Relational correspondence across label stacks. -/
@[expose, reducible] def LabsRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (D : Ctx L₁ L₂)
    (locTys : List WValTy) (ls₁ : List (WLabel V₁ L₁ locTys)) (ls₂ : List (WLabel V₂ L₂ locTys)) :
    Prop := ListRel (LabRel D locTys) ls₁ ls₂

theorem LabsRel.mono {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {D D' : Ctx L₁ L₂}
    (hD : ∀ p ∈ D, p ∈ D') {locTys : List WValTy} {ls₁ : List (WLabel V₁ L₁ locTys)}
    {ls₂ : List (WLabel V₂ L₂ locTys)} (hls : LabsRel D locTys ls₁ ls₂) :
    LabsRel D' locTys ls₁ ls₂ := hls.imp fun _ _ => LabRel.mono hD

/-- Monotonicity-aware well-formedness invariant on lowering continuations. -/
@[expose] def ContWf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (locTys retTys : List WValTy)
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂) (k₁ : WCont V₁ L₁ locTys retTys)
    (k₂ : WCont V₂ L₂ locTys retTys) : Prop :=
  ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
    ∀ {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
      {locs₁ : Tup (Arg V₁) (locTys.map WValTy.toTy)}
      {locs₂ : Tup (Arg V₂) (locTys.map WValTy.toTy)}
      {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)} {cb : CheckedBnd},
      ArgRel G' T.i64 f₁ f₂ → TRel (ArgRel G') locs₁ locs₂ → StkRel G' stk₁ stk₂ →
      Wf G' D' (k₁ f₁ locs₁ stk₁ cb) (k₂ f₂ locs₂ stk₂ cb)

theorem ContWf.mono {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {locTys retTys : List WValTy}
    {G G' : Ctx V₁ V₂} {D D' : Ctx L₁ L₂} (hG : ∀ p ∈ G, p ∈ G') (hD : ∀ p ∈ D, p ∈ D')
    {k₁ : WCont V₁ L₁ locTys retTys} {k₂ : WCont V₂ L₂ locTys retTys}
    (hk : ContWf locTys retTys G D k₁ k₂) : ContWf locTys retTys G' D' k₁ k₂ :=
  fun hG' hD' => hk (fun p hp => hG' p (hG p hp)) (fun p hp => hD' p (hD p hp))

theorem zeroArgs_rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    ∀ ts, TRel (ArgRel G) (zeroArgs (V := V₁) ts) (zeroArgs (V := V₂) ts)
  | [] => .nil | t :: ts => .cons (by cases t <;> exact .imm _) (zeroArgs_rel G ts)

theorem appendZeroLocals_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (ps ls : List WValTy) {a₁ : Tup (Arg V₁) (ps.map WValTy.toTy)}
      {a₂ : Tup (Arg V₂) (ps.map WValTy.toTy)}, TRel (ArgRel G) a₁ a₂ →
      TRel (ArgRel G) (appendZeroLocals ps ls a₁) (appendZeroLocals ps ls a₂)
  | [], ls, (), (), _ => zeroArgs_rel G ls
  | _ :: ps, ls, (_, _), (_, _), .cons ha has => .cons ha (appendZeroLocals_rel ps ls has)

theorem varsTup_rel_nil {V₁ V₂ : Ty → Type} :
    ∀ {ts : List Ty} {xs₁ : Tup V₁ ts} {xs₂ : Tup V₂ ts},
      TRel (ArgRel (Tup.zip xs₁ xs₂)) (varsTup xs₁) (varsTup xs₂)
  | [], (), () => .nil
  | _ :: _, (_, _), (_, _) =>
    .cons (.var List.mem_cons_self)
      (TRel_ArgRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) varsTup_rel_nil)

theorem varsTup_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {ts : List Ty} {xs₁ : Tup V₁ ts} {xs₂ : Tup V₂ ts},
      TRel (ArgRel (Tup.zip xs₁ xs₂ ++ G)) (varsTup xs₁) (varsTup xs₂)
  | [], (), () => .nil
  | _ :: _, (_, _), (_, _) =>
    .cons (.var List.mem_cons_self)
      (TRel_ArgRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) varsTup_rel)

theorem tupAppend_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {as bs : List Ty} {a₁ : Tup (Arg V₁) as} {a₂ : Tup (Arg V₂) as} {b₁ : Tup (Arg V₁) bs}
      {b₂ : Tup (Arg V₂) bs}, TRel (ArgRel G) a₁ a₂ → TRel (ArgRel G) b₁ b₂ →
      TRel (ArgRel G) (tupAppend a₁ b₁) (tupAppend a₂ b₂)
  | [], _, (), (), _, _, _, hb => hb
  | _ :: _, _, (_, _), (_, _), _, _, .cons ha has, hb => .cons ha (tupAppend_rel has hb)

theorem tupSplit_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {as bs : List Ty} {zs₁ : Tup (Arg V₁) (as ++ bs)} {zs₂ : Tup (Arg V₂) (as ++ bs)},
      TRel (ArgRel G) zs₁ zs₂ →
      TRel (ArgRel G) (tupSplit (as := as) (bs := bs) zs₁).1
                      (tupSplit (as := as) (bs := bs) zs₂).1 ∧
      TRel (ArgRel G) (tupSplit (as := as) (bs := bs) zs₁).2
                      (tupSplit (as := as) (bs := bs) zs₂).2
  | [], _, _, _, hz => ⟨.nil, hz⟩
  | _ :: _, _, (_, _), (_, _), .cons ha hzs =>
    let ⟨h1, h2⟩ := tupSplit_rel hzs; ⟨.cons ha h1, h2⟩

theorem tupMaskProject_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (mask : List Bool) (ts : List WValTy)
      {l₁ : Tup (Arg V₁) (ts.map WValTy.toTy)} {l₂ : Tup (Arg V₂) (ts.map WValTy.toTy)},
      TRel (ArgRel G) l₁ l₂ →
      TRel (ArgRel G) (tupMaskProject mask ts l₁) (tupMaskProject mask ts l₂)
  | [], _, _, _, _ => .nil
  | _ :: _, [], (), (), .nil => .nil
  | true :: ms, _ :: ts, (_, _), (_, _), .cons ha has =>
    .cons ha (tupMaskProject_rel ms ts has)
  | false :: ms, _ :: ts, (_, _), (_, _), .cons _ has =>
    tupMaskProject_rel ms ts has

theorem tupMaskMerge_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (mask : List Bool) (ts : List WValTy)
      {o₁ : Tup (Arg V₁) (ts.map WValTy.toTy)} {o₂ : Tup (Arg V₂) (ts.map WValTy.toTy)}
      {n₁ : Tup (Arg V₁) ((maskedLocTys mask ts).map WValTy.toTy)}
      {n₂ : Tup (Arg V₂) ((maskedLocTys mask ts).map WValTy.toTy)},
      TRel (ArgRel G) o₁ o₂ → TRel (ArgRel G) n₁ n₂ →
      TRel (ArgRel G) (tupMaskMerge mask ts o₁ n₁) (tupMaskMerge mask ts o₂ n₂)
  | [], _, _, _, (), (), ho, .nil => ho
  | _ :: _, [], (), (), (), (), .nil, .nil => .nil
  | true :: ms, _ :: ts, (_, _), (_, _), (_, _), (_, _), .cons _ ho, .cons hb hn =>
    .cons hb (tupMaskMerge_rel ms ts ho hn)
  | false :: ms, _ :: ts, (_, _), (_, _), _, _, .cons ha ho, hn =>
    .cons ha (tupMaskMerge_rel ms ts ho hn)

theorem popAny_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s₁ : List (SVal V₁)}
    {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) :
    (s₁ = [] ∧ s₂ = []) ∨
    (∃ v₁ v₂ t₁ t₂, s₁ = v₁ :: t₁ ∧ s₂ = v₂ :: t₂ ∧ SValRel G v₁ v₂ ∧ StkRel G t₁ t₂) := by
  cases hs with
  | nil => exact Or.inl ⟨rfl, rfl⟩ | cons hv hr => exact Or.inr ⟨_, _, _, _, rfl, rfl, hv, hr⟩

private theorem pop32_eq {V : Ty → Type} (s : List (SVal V)) :
    pop32 s = popExpectS .i32 s := by cases s with | nil => rfl | cons v _ => cases v <;> rfl

private theorem pop64_eq {V : Ty → Type} (s : List (SVal V)) :
    pop64 s = popExpectS .i64 s := by cases s with | nil => rfl | cons v _ => cases v <;> rfl

theorem popExpectS_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (t : WValTy) {s₁ : List (SVal V₁)}
    {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) :
    (popExpectS t s₁ = none ∧ popExpectS t s₂ = none) ∨
    (∃ a₁ a₂ r₁ r₂, popExpectS t s₁ = some (a₁, r₁) ∧ popExpectS t s₂ = some (a₂, r₂) ∧
      ArgRel G t.toTy a₁ a₂ ∧ StkRel G r₁ r₂) := by
  rcases popAny_rel hs with ⟨rfl, rfl⟩ | ⟨v₁, v₂, _, _, rfl, rfl, hv, hr⟩
  · cases t <;> exact Or.inl ⟨rfl, rfl⟩
  · cases t <;> cases v₁ <;> cases v₂ <;> simp only [SValRel] at hv <;> first
    | exact Or.inr ⟨_, _, _, _, rfl, rfl, hv.2, hr⟩
    | exact Or.inr ⟨_, _, _, _, rfl, rfl, hv, hr⟩
    | exact Or.inl ⟨rfl, rfl⟩

theorem pop32WithOrigin_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s₁ : List (SVal V₁)}
    {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) :
    (pop32WithOrigin s₁ = none ∧ pop32WithOrigin s₂ = none) ∨
    (∃ a₁ a₂ orig r₁ r₂, pop32WithOrigin s₁ = some (a₁, orig, r₁) ∧
      pop32WithOrigin s₂ = some (a₂, orig, r₂) ∧ ArgRel G T.i32 a₁ a₂ ∧ StkRel G r₁ r₂) := by
  rcases popAny_rel hs with ⟨rfl, rfl⟩ | ⟨v₁, v₂, _, _, rfl, rfl, hv, hr⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · cases v₁ with
    | i32 a₁ o₁ =>
      cases v₂ with
      | i32 a₂ o₂ => rcases hv with ⟨rfl, ha⟩; exact Or.inr ⟨_, _, _, _, _, rfl, rfl, ha, hr⟩
      | i64 _ => cases hv
    | i64 _ =>
      cases v₂ with
      | i32 _ _ => cases hv
      | i64 _ => exact Or.inl ⟨rfl, rfl⟩

theorem pop32_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)}
    (hs : StkRel G s₁ s₂) :
    (pop32 s₁ = none ∧ pop32 s₂ = none) ∨ (∃ a₁ a₂ r₁ r₂, pop32 s₁ = some (a₁, r₁) ∧
      pop32 s₂ = some (a₂, r₂) ∧ ArgRel G T.i32 a₁ a₂ ∧ StkRel G r₁ r₂) := by
  simpa only [pop32_eq] using popExpectS_rel .i32 hs

theorem pop64_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)}
    (hs : StkRel G s₁ s₂) :
    (pop64 s₁ = none ∧ pop64 s₂ = none) ∨ (∃ a₁ a₂ r₁ r₂, pop64 s₁ = some (a₁, r₁) ∧
      pop64 s₂ = some (a₂, r₂) ∧ ArgRel G T.i64 a₁ a₂ ∧ StkRel G r₁ r₂) := by
  simpa only [pop64_eq] using popExpectS_rel .i64 hs

theorem popArgsAux_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (ts : List WValTy) {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)}, StkRel G s₁ s₂ →
      (popArgsAux ts s₁ = none ∧ popArgsAux ts s₂ = none) ∨
      (∃ a₁ a₂ r₁ r₂, popArgsAux ts s₁ = some (a₁, r₁) ∧ popArgsAux ts s₂ = some (a₂, r₂) ∧
        TRel (ArgRel G) a₁ a₂ ∧ StkRel G r₁ r₂)
  | [], _, _, hs => Or.inr ⟨(), (), _, _, rfl, rfl, .nil, hs⟩
  | t :: ts, _, _, hs => by
    rcases popArgsAux_rel ts hs with ⟨hn1, hn2⟩ | ⟨t₁, t₂, u₁, u₂, hp1, hp2, ht, hu⟩
    · exact Or.inl ⟨by simp [popArgsAux, hn1], by simp [popArgsAux, hn2]⟩
    · rcases popExpectS_rel t hu with ⟨hn1, hn2⟩ | ⟨hd₁, hd₂, r₁, r₂, he1, he2, hhd, hr⟩
      · exact Or.inl ⟨by simp [popArgsAux, hp1, hn1], by simp [popArgsAux, hp2, hn2]⟩
      · exact Or.inr ⟨(hd₁, t₁), (hd₂, t₂), r₁, r₂,
          by simp [popArgsAux, hp1, he1], by simp [popArgsAux, hp2, he2], .cons hhd ht, hr⟩

theorem pushArgsAux_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (ts : List WValTy) {a₁ : Tup (Arg V₁) (ts.map WValTy.toTy)}
      {a₂ : Tup (Arg V₂) (ts.map WValTy.toTy)} {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)},
      TRel (ArgRel G) a₁ a₂ → StkRel G s₁ s₂ →
      StkRel G (pushArgsAux ts a₁ s₁) (pushArgsAux ts a₂ s₂)
  | [], (), (), _, _, .nil, hs => hs
  | t :: ts, (_, _), (_, _), _, _, .cons ha has, hs =>
    pushArgsAux_rel ts has (.cons (SValRel.ofArg t ha) hs)

theorem getLocalWithOrigin_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (orig : Nat) :
    ∀ (ts : List WValTy) {l₁ : Tup (Arg V₁) (ts.map WValTy.toTy)}
      {l₂ : Tup (Arg V₂) (ts.map WValTy.toTy)} (idx : Nat), TRel (ArgRel G) l₁ l₂ →
      (getLocalWithOrigin orig ts l₁ idx = none ∧ getLocalWithOrigin orig ts l₂ idx = none) ∨
      (∃ v₁ v₂, getLocalWithOrigin orig ts l₁ idx = some v₁ ∧
        getLocalWithOrigin orig ts l₂ idx = some v₂ ∧ SValRel G v₁ v₂)
  | [], (), (), _, _ => Or.inl ⟨rfl, rfl⟩
  | .i32 :: _, (_, _), (_, _), 0, .cons ha _ => Or.inr ⟨_, _, rfl, rfl, ⟨rfl, ha⟩⟩
  | .i64 :: _, (_, _), (_, _), 0, .cons ha _ => Or.inr ⟨_, _, rfl, rfl, ha⟩
  | _ :: ts, (_, _), (_, _), idx + 1, .cons _ hls => getLocalWithOrigin_rel orig ts idx hls

theorem getLocal_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    (ts : List WValTy) {l₁ : Tup (Arg V₁) (ts.map WValTy.toTy)}
    {l₂ : Tup (Arg V₂) (ts.map WValTy.toTy)} (idx : Nat) (h : TRel (ArgRel G) l₁ l₂) :
    (getLocal ts l₁ idx = none ∧ getLocal ts l₂ idx = none) ∨
    (∃ v₁ v₂, getLocal ts l₁ idx = some v₁ ∧ getLocal ts l₂ idx = some v₂ ∧ SValRel G v₁ v₂) :=
  getLocalWithOrigin_rel idx ts idx h

theorem setLocal_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (ts : List WValTy) {l₁ : Tup (Arg V₁) (ts.map WValTy.toTy)}
      {l₂ : Tup (Arg V₂) (ts.map WValTy.toTy)} (idx : Nat) {v₁ : SVal V₁} {v₂ : SVal V₂},
      TRel (ArgRel G) l₁ l₂ → SValRel G v₁ v₂ →
      (setLocal ts l₁ idx v₁ = none ∧ setLocal ts l₂ idx v₂ = none) ∨
      (∃ l₁' l₂', setLocal ts l₁ idx v₁ = some l₁' ∧ setLocal ts l₂ idx v₂ = some l₂' ∧
        TRel (ArgRel G) l₁' l₂')
  | [], (), (), _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | t :: _, (_, _), (_, _), 0, v₁, v₂, .cons _ hls, hv => by
    cases t <;> cases v₁ <;> cases v₂ <;> simp only [setLocal, SValRel] at hv ⊢ <;> first
    | exact Or.inr ⟨_, _, rfl, rfl, .cons hv.2 hls⟩
    | exact Or.inr ⟨_, _, rfl, rfl, .cons hv hls⟩
    | exact Or.inl ⟨trivial, trivial⟩
  | _ :: ts, (_, _), (_, _), idx + 1, v₁, v₂, .cons ha hls, hv => by
    rcases setLocal_rel ts idx hls hv with ⟨hn1, hn2⟩ | ⟨l₁', l₂', hs1, hs2, hr⟩
    · exact Or.inl ⟨by simp [setLocal, hn1], by simp [setLocal, hn2]⟩
    · exact Or.inr ⟨_, _, by simp [setLocal, hs1], by simp [setLocal, hs2], .cons ha hr⟩

theorem LabsRel_getElem?_rel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {D : Ctx L₁ L₂}
    {locTys : List WValTy} {labs₁ : List (WLabel V₁ L₁ locTys)} {labs₂ : List (WLabel V₂ L₂ locTys)}
    (hlabs : LabsRel D locTys labs₁ labs₂) : ∀ (depth : Nat),
      (labs₁[depth]? = none ∧ labs₂[depth]? = none) ∨
      (∃ l₁ l₂, labs₁[depth]? = some l₁ ∧ labs₂[depth]? = some l₂ ∧ LabRel D locTys l₁ l₂) := by
  induction hlabs with
  | nil => intro _; left; simp
  | cons hd _ ih =>
    intro d; cases d with | zero => exact Or.inr ⟨_, _, rfl, rfl, hd⟩ | succ d => simpa using ih d

theorem wf_let1 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a u : Ty} (code : OpCode [a] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} (hx : ArgRel G a x₁ x₂)
    {k₁ : Tup V₁ [u] → Expr V₁ L₁ rs} {k₂ : Tup V₂ [u] → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' u (.var y₁) (.var y₂) →
      Wf G' D (k₁ (y₁, ())) (k₂ (y₂, ()))) :
    Wf G D (.let_ (.mk code (x₁, ())) k₁) (.let_ (.mk code (x₂, ())) k₂) :=
  .let_ (.mk code (.cons hx .nil)) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ =>
    hk (fun _ hp => .tail _ hp) r₁ r₂ (.var List.mem_cons_self)

theorem wf_let2 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b u : Ty} (code : OpCode [a, b] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} {y₁ : Arg V₁ b} {y₂ : Arg V₂ b}
    (hx : ArgRel G a x₁ x₂) (hy : ArgRel G b y₁ y₂)
    {k₁ : Tup V₁ [u] → Expr V₁ L₁ rs} {k₂ : Tup V₂ [u] → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ r₁ r₂, ArgRel G' u (.var r₁) (.var r₂) →
      Wf G' D (k₁ (r₁, ())) (k₂ (r₂, ()))) :
    Wf G D (.let_ (.mk code (x₁, y₁, ())) k₁) (.let_ (.mk code (x₂, y₂, ())) k₂) :=
  .let_ (.mk code (.cons hx (.cons hy .nil))) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ =>
    hk (fun _ hp => .tail _ hp) r₁ r₂ (.var List.mem_cons_self)

theorem wf_let3 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b c u : Ty} (code : OpCode [a, b, c] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} {y₁ : Arg V₁ b} {y₂ : Arg V₂ b}
    {z₁ : Arg V₁ c} {z₂ : Arg V₂ c} (hx : ArgRel G a x₁ x₂) (hy : ArgRel G b y₁ y₂)
    (hz : ArgRel G c z₁ z₂) {k₁ : Tup V₁ [u] → Expr V₁ L₁ rs} {k₂ : Tup V₂ [u] → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ r₁ r₂, ArgRel G' u (.var r₁) (.var r₂) →
      Wf G' D (k₁ (r₁, ())) (k₂ (r₂, ()))) :
    Wf G D (.let_ (.mk code (x₁, y₁, z₁, ())) k₁) (.let_ (.mk code (x₂, y₂, z₂, ())) k₂) :=
  .let_ (.mk code (.cons hx (.cons hy (.cons hz .nil)))) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ =>
    hk (fun _ hp => .tail _ hp) r₁ r₂ (.var List.mem_cons_self)

theorem wf_load {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (t : Ty) {a₁ : Arg V₁ T.i64} {a₂ : Arg V₂ T.i64}
    (ha : ArgRel G T.i64 a₁ a₂) {k₁ : V₁ t → Expr V₁ L₁ rs} {k₂ : V₂ t → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ v₁ v₂, ArgRel G' t (.var v₁) (.var v₂) →
      Wf G' D (k₁ v₁) (k₂ v₂)) : Wf G D (.load t a₁ k₁) (.load t a₂ k₂) :=
  .load t ha fun v₁ v₂ => hk (fun _ hp => .tail _ hp) v₁ v₂ (.var List.mem_cons_self)

theorem mkTrapExpr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) (code : BitVec 32) {f₁ : Arg V₁ T.i64}
    {f₂ : Arg V₂ T.i64} (hf : ArgRel G T.i64 f₁ f₂) :
    Wf G D (mkTrapExpr (L := L₁) retTys code f₁) (mkTrapExpr (L := L₂) retTys code f₂) :=
  .ret (.cons (.imm _) (.cons hf (zeroArgs_rel G retTys)))

macro "wasm_mem" : tactic => `(tactic| (
  (try dsimp only [Tup.zip, List.cons_append, List.nil_append] at *)
  (try simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false, false_or, true_or, or_true, or_assoc])
  (repeat' first
  | exact True.intro
  | exact rfl
  | assumption
  | exact Or.inl True.intro
  | exact Or.inl rfl
  | exact Or.inl (by assumption)
  | (apply Or.inl
     (first | exact True.intro | exact rfl | assumption | grind (gen := 48) (ematch := 32))
     done)
  | apply Or.inr
  | grind (gen := 48) (ematch := 32))
  done))

macro "wasm_sub" : tactic => `(tactic| (intro _ _hq; wasm_mem))

macro "wasm_arg" : tactic => `(tactic| (
  (try dsimp only); first
  | exact ArgRel.imm _
  | (refine ArgRel.var ?_
     · wasm_mem)
  | (refine ArgRel.mono ?_ (by assumption)
     · wasm_sub)))

theorem TRel.step {α : Type} {f g : α → Type} {R : (a : α) → f a → g a → Prop}
    {a : α} {as : List α} {xs : Tup f (a :: as)} {ys : Tup g (a :: as)}
    (hx : R a xs.1 ys.1) (hxs : TRel R xs.2 ys.2) : TRel R xs ys := .cons hx hxs

macro "wasm_tr" : tactic => `(tactic| (
  (try dsimp only); repeat (first
  | exact .nil
  | (refine TRel.step ?_ ?_
     · wasm_arg)
  | (refine TRel.argRel_weaken ?_ (by assumption)
     · wasm_sub))))

macro "wasm_wf_step" : tactic => `(tactic| (
  (try dsimp only); first
  | exact .hlt
  | (refine mkTrapExpr_wf _ _ ?_
     · wasm_arg)
  | (refine .ret ?_
     · wasm_tr)
  | (refine .jump ?_ ?_
     · wasm_mem
     · wasm_tr)
  | (refine .jnz ?_ ?_ ?_
     · wasm_arg)
  | (refine .store ?_ ?_ ?_
     · wasm_arg
     · wasm_arg)
  | (refine wf_load _ ?_ fun _ _ _ _ => ?_
     · wasm_arg)
  | (refine wf_let1 _ ?_ fun _ _ _ _ => ?_
     · wasm_arg)
  | (refine wf_let2 _ ?_ ?_ fun _ _ _ _ => ?_
     · wasm_arg
     · wasm_arg)
  | (refine wf_let3 _ ?_ ?_ ?_ fun _ _ _ _ => ?_
     · wasm_arg
     · wasm_arg
     · wasm_arg)))

macro "wasm_wf!" : tactic => `(tactic| repeat (any_goals wasm_wf_step))

theorem emitLoadMemLen_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ : Arg V₁ T.i64} {vc₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ ml₁ ml₂,
      ArgRel G' T.i64 ml₁ ml₂ → Wf G' D (k₁ ml₁) (k₂ ml₂)) :
    Wf G D (emitLoadMemLen vc₁ k₁) (emitLoadMemLen vc₂ k₂) := by
  dsimp only [emitLoadMemLen]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem emitLoadAuxBase_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ : Arg V₁ T.i64} {vc₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ ab₁ ab₂,
      ArgRel G' T.i64 ab₁ ab₂ → Wf G' D (k₁ ab₁) (k₂ ab₂)) :
    Wf G D (emitLoadAuxBase vc₁ k₁) (emitLoadAuxBase vc₂ k₂) := by
  dsimp only [emitLoadAuxBase]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem withAuxBase_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (ctx : WLowerCtx) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ : Arg V₁ T.i64} {vc₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ ab₁ ab₂,
      ArgRel G' T.i64 ab₁ ab₂ → Wf G' D (k₁ ab₁) (k₂ ab₂)) :
    Wf G D (withAuxBase ctx vc₁ k₁) (withAuxBase ctx vc₂ k₂) := by
  by_cases h0 : ctx.auxBytes == 0
  · simp only [withAuxBase, h0, ↓reduceIte]; exact hk (fun _ h => h) _ _ (.imm _)
  · simp only [withAuxBase, h0, Bool.false_eq_true, ↓reduceIte]; exact emitLoadAuxBase_wf hvc hk

theorem emitAuxBounds_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {ab₁ f₁ : Arg V₁ T.i64} {ab₂ f₂ : Arg V₂ T.i64}
    (hab : ArgRel G T.i64 ab₁ ab₂) (hf : ArgRel G T.i64 f₁ f₂) (auxBytes : Nat)
    {i₁ : Arg V₁ T.i32} {i₂ : Arg V₂ T.i32} (hi : ArgRel G T.i32 i₁ i₂)
    (arg : WMemArg) (bytes : Nat)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ p₁ p₂, ArgRel G' T.i64 p₁ p₂ → Wf G' D (k₁ p₁) (k₂ p₂)) :
    Wf G D (emitAuxBounds retTys ab₁ f₁ auxBytes i₁ arg bytes k₁)
           (emitAuxBounds retTys ab₂ f₂ auxBytes i₂ arg bytes k₂) := by
  dsimp only [emitAuxBounds]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem emitMemAddrUnchecked_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {mb₁ : Arg V₁ T.i64} {mb₂ : Arg V₂ T.i64}
    (hmb : ArgRel G T.i64 mb₁ mb₂) {i₁ : Arg V₁ T.i32} {i₂ : Arg V₂ T.i32}
    (hi : ArgRel G T.i32 i₁ i₂) (arg : WMemArg)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ rs} {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ p₁ p₂, ArgRel G' T.i64 p₁ p₂ → Wf G' D (k₁ p₁) (k₂ p₂)) :
    Wf G D (emitMemAddrUnchecked mb₁ i₁ arg k₁) (emitMemAddrUnchecked mb₂ i₂ arg k₂) := by
  dsimp only [emitMemAddrUnchecked]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem emitMemBounds_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {vc₁ mb₁ ml₁ f₁ : Arg V₁ T.i64}
    {vc₂ mb₂ ml₂ f₂ : Arg V₂ T.i64} (hvc : ArgRel G T.i64 vc₁ vc₂)
    (hmb : ArgRel G T.i64 mb₁ mb₂) (hml : ArgRel G T.i64 ml₁ ml₂) (hf : ArgRel G T.i64 f₁ f₂)
    {i₁ : Arg V₁ T.i32} {i₂ : Arg V₂ T.i32} (hi : ArgRel G T.i32 i₁ i₂)
    (arg : WMemArg) (checkEnd : Nat)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ p₁ p₂,
      ArgRel G' T.i64 p₁ p₂ → Wf G' D' (k₁ p₁) (k₂ p₂)) :
    Wf G D (emitMemBounds retTys vc₁ mb₁ ml₁ f₁ i₁ arg checkEnd k₁)
           (emitMemBounds retTys vc₂ mb₂ ml₂ f₂ i₂ arg checkEnd k₂) := by
  dsimp only [emitMemBounds]; wasm_wf!
  refine .group (sig := [[]])
    (fun _ _ => .cons (fun _ _ => by
      wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemSize_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ : Arg V₁ T.i64} {vc₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂)
    {k₁ : Arg V₁ T.i32 → Expr V₁ L₁ rs} {k₂ : Arg V₂ T.i32 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ p₁ p₂, ArgRel G' T.i32 p₁ p₂ → Wf G' D (k₁ p₁) (k₂ p₂)) :
    Wf G D (emitMemSize vc₁ k₁) (emitMemSize vc₂ k₂) := by
  dsimp only [emitMemSize]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem emitMemZeroPage_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ T.i64} {p₂ : Arg V₂ T.i64}
    (hp : ArgRel G T.i64 p₁ p₂) {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs} (hk : Wf G D k₁ k₂) :
    Wf G D (emitMemZeroPage p₁ k₁) (emitMemZeroPage p₂ k₂) := by
  refine .group (sig := [[]]) (fun _ _ => .cons (fun _ _ => hk.weaken_D fun _ h => by wasm_mem)
    .nil) fun _ _ => .group (sig := [[T.i64, T.i64]])
      (fun _ _ => .cons (fun ⟨_, _, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ => by wasm_wf!) .nil) fun _ _ => by wasm_wf!

theorem emitMemGrowLoop_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64, T.i32]} {j₂ : L₂ [T.i64, T.i32]}
    (hj : ⟨[T.i64, T.i32], j₁, j₂⟩ ∈ D) {pl₁ nl₁ f₁ d₁ sp₁ : Arg V₁ T.i64}
    {pl₂ nl₂ f₂ d₂ sp₂ : Arg V₂ T.i64} {op₁ : Arg V₁ T.i32} {op₂ : Arg V₂ T.i32}
    (hpl : ArgRel G T.i64 pl₁ pl₂) (hnl : ArgRel G T.i64 nl₁ nl₂) (hop : ArgRel G T.i32 op₁ op₂)
    (hf : ArgRel G T.i64 f₁ f₂) (hd : ArgRel G T.i64 d₁ d₂) (hsp : ArgRel G T.i64 sp₁ sp₂) :
    Wf G D (emitMemGrowLoop retTys j₁ pl₁ nl₁ op₁ f₁ d₁ sp₁)
           (emitMemGrowLoop retTys j₂ pl₂ nl₂ op₂ f₂ d₂ sp₂) := by
  dsimp only [emitMemGrowLoop]; wasm_wf!
  refine .group (sig := [[T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, ⟨⟩⟩ ⟨_, _, _, ⟨⟩⟩ => by
      wasm_wf!; exact emitMemZeroPage_wf (by wasm_arg) (by wasm_wf!)) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemGrow_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) (memMaxBytes : BitVec 64) {vc₁ mb₁ f₁ : Arg V₁ T.i64}
    {vc₂ mb₂ f₂ : Arg V₂ T.i64} (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂)
    (hf : ArgRel G T.i64 f₁ f₂) {d₁ : Arg V₁ T.i32} {d₂ : Arg V₂ T.i32} (hd : ArgRel G T.i32 d₁ d₂)
    {k₁ : Arg V₁ T.i64 → Arg V₁ T.i32 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Arg V₂ T.i32 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ {f₁' f₂' r₁ r₂},
      ArgRel G' T.i64 f₁' f₂' → ArgRel G' T.i32 r₁ r₂ → Wf G' D' (k₁ f₁' r₁) (k₂ f₂' r₂)) :
    Wf G D (emitMemGrow retTys memMaxBytes vc₁ mb₁ f₁ d₁ k₁)
           (emitMemGrow retTys memMaxBytes vc₂ mb₂ f₂ d₂ k₂) :=
  .group (sig := [[T.i64, T.i32]])
    (fun _ _ => .cons (fun ⟨_, _, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ => by apply hk <;> first | wasm_sub | wasm_arg)
      .nil)
    fun _ _ => by
      dsimp only [emitMemGrow]
      repeat (any_goals (first
        | (refine emitMemGrowLoop_wf retTys ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | wasm_mem | wasm_arg)
        | wasm_wf_step))

theorem emitMemFillTail_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64]} {j₂ : L₂ [T.i64]}
    (hj : ⟨[T.i64], j₁, j₂⟩ ∈ D) {bv₁ : Arg V₁ T.i8} {bv₂ : Arg V₂ T.i8}
    {f₁ r₁ dp₁ : Arg V₁ T.i64} {f₂ r₂ dp₂ : Arg V₂ T.i64} (hbv : ArgRel G T.i8 bv₁ bv₂)
    (hf : ArgRel G T.i64 f₁ f₂) (hr : ArgRel G T.i64 r₁ r₂) (hdp : ArgRel G T.i64 dp₁ dp₂) :
    Wf G D (emitMemFillTail retTys j₁ bv₁ f₁ r₁ dp₁) (emitMemFillTail retTys j₂ bv₂ f₂ r₂ dp₂) :=
  .group (sig := [[T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, ⟨⟩⟩ ⟨_, _, _, ⟨⟩⟩ => by wasm_wf!) .nil) fun _ _ => by wasm_wf!

theorem emitMemFillLoop_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64]} {j₂ : L₂ [T.i64]}
    (hj : ⟨[T.i64], j₁, j₂⟩ ∈ D) {bv₁ : Arg V₁ T.i8} {bv₂ : Arg V₂ T.i8}
    {f₁ n₁ dp₁ : Arg V₁ T.i64} {f₂ n₂ dp₂ : Arg V₂ T.i64} (hbv : ArgRel G T.i8 bv₁ bv₂)
    (hf : ArgRel G T.i64 f₁ f₂) (hn : ArgRel G T.i64 n₁ n₂) (hdp : ArgRel G T.i64 dp₁ dp₂) :
    Wf G D (emitMemFillLoop retTys j₁ bv₁ f₁ n₁ dp₁) (emitMemFillLoop retTys j₂ bv₂ f₂ n₂ dp₂) := by
  dsimp only [emitMemFillLoop]; wasm_wf!
  refine .group (sig := [[T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, ⟨⟩⟩ ⟨_, _, _, ⟨⟩⟩ => by
      wasm_wf!
      exact emitMemFillTail_wf retTys (List.mem_cons_of_mem _ hj)
        (by wasm_arg) (by wasm_arg) (by wasm_arg) (by wasm_arg)) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemFill_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {vc₁ mb₁ f₁ : Arg V₁ T.i64} {vc₂ mb₂ f₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂) (hf : ArgRel G T.i64 f₁ f₂)
    {d₁ v₁ n₁ : Arg V₁ T.i32} {d₂ v₂ n₂ : Arg V₂ T.i32} (hd : ArgRel G T.i32 d₁ d₂)
    (hv : ArgRel G T.i32 v₁ v₂) (hn : ArgRel G T.i32 n₁ n₂)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ {f₁' f₂'},
      ArgRel G' T.i64 f₁' f₂' → Wf G' D' (k₁ f₁') (k₂ f₂')) :
    Wf G D (emitMemFill retTys vc₁ mb₁ f₁ d₁ v₁ n₁ k₁)
           (emitMemFill retTys vc₂ mb₂ f₂ d₂ v₂ n₂ k₂) :=
  emitLoadMemLen_wf hvc fun h1 _ _ _ => by
    have hmb' := ArgRel.mono h1 hmb; have hf' := ArgRel.mono h1 hf
    have hd' := ArgRel.mono h1 hd; have hv' := ArgRel.mono h1 hv; have hn' := ArgRel.mono h1 hn
    wasm_wf!
    refine .group (sig := [[T.i64]]) (fun _ _ => .cons (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by
      apply hk <;> first
        | (intro _ hq; exact (by wasm_sub : ∀ p ∈ _, p ∈ _) _ (h1 _ hq))
        | wasm_sub | wasm_arg) .nil)
      fun _ _ => by refine emitMemFillLoop_wf retTys ?_ ?_ ?_ ?_ ?_ <;> first | wasm_mem | wasm_arg

theorem emitMemCopyTail_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (fwd : Bool)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64]} {j₂ : L₂ [T.i64]}
    (hj : ⟨[T.i64], j₁, j₂⟩ ∈ D) {f₁ r₁ dp₁ sp₁ : Arg V₁ T.i64} {f₂ r₂ dp₂ sp₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂) (hr : ArgRel G T.i64 r₁ r₂) (hdp : ArgRel G T.i64 dp₁ dp₂)
    (hsp : ArgRel G T.i64 sp₁ sp₂) :
    Wf G D (emitMemCopyTail fwd retTys j₁ f₁ r₁ dp₁ sp₁)
           (emitMemCopyTail fwd retTys j₂ f₂ r₂ dp₂ sp₂) :=
  .group (sig := [[T.i64, T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ => by
      dsimp only; cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wasm_wf!) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemCopyLoop_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (fwd : Bool)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64]} {j₂ : L₂ [T.i64]}
    (hj : ⟨[T.i64], j₁, j₂⟩ ∈ D) {f₁ n₁ dp₁ sp₁ : Arg V₁ T.i64} {f₂ n₂ dp₂ sp₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂) (hn : ArgRel G T.i64 n₁ n₂) (hdp : ArgRel G T.i64 dp₁ dp₂)
    (hsp : ArgRel G T.i64 sp₁ sp₂) :
    Wf G D (emitMemCopyLoop fwd retTys j₁ f₁ n₁ dp₁ sp₁)
           (emitMemCopyLoop fwd retTys j₂ f₂ n₂ dp₂ sp₂) :=
  .group (sig := [[T.i64, T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ => by
      dsimp only; wasm_wf!
      · exact emitMemCopyTail_wf fwd retTys (List.mem_cons_of_mem _ hj)
          (by wasm_arg) (by wasm_arg) (by wasm_arg) (by wasm_arg)
      · cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wasm_wf!) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemCopy_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {vc₁ mb₁ f₁ : Arg V₁ T.i64} {vc₂ mb₂ f₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂) (hf : ArgRel G T.i64 f₁ f₂)
    {d₁ s₁ n₁ : Arg V₁ T.i32} {d₂ s₂ n₂ : Arg V₂ T.i32} (hd : ArgRel G T.i32 d₁ d₂)
    (hs : ArgRel G T.i32 s₁ s₂) (hn : ArgRel G T.i32 n₁ n₂)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ {f₁' f₂'},
      ArgRel G' T.i64 f₁' f₂' → Wf G' D' (k₁ f₁') (k₂ f₂')) :
    Wf G D (emitMemCopy retTys vc₁ mb₁ f₁ d₁ s₁ n₁ k₁)
           (emitMemCopy retTys vc₂ mb₂ f₂ d₂ s₂ n₂ k₂) :=
  emitLoadMemLen_wf hvc fun h1 _ _ _ => by
    have hmb' := ArgRel.mono h1 hmb; have hf' := ArgRel.mono h1 hf
    have hd' := ArgRel.mono h1 hd; have hs' := ArgRel.mono h1 hs; have hn' := ArgRel.mono h1 hn
    wasm_wf!
    refine .group (sig := [[T.i64]]) (fun _ _ => .cons (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by
      apply hk <;> first
        | (intro _ hq; exact (by wasm_sub : ∀ p ∈ _, p ∈ _) _ (h1 _ hq))
        | wasm_sub | wasm_arg) .nil)
      fun _ _ => by
        wasm_wf! <;> refine emitMemCopyLoop_wf _ retTys ?_ ?_ ?_ ?_ ?_ <;>
          first | wasm_mem | wasm_arg

end WfHelpers

/-! ## Target-Independent `supportsSource` Preservation -/

section SupportsSourceHelpers

theorem supportsTy_le64 {lt : LegalTarget} (hv : lt.valid = true) {n : Nat} (hn : n ≤ 64) :
    lt.supportsTy (.bits n) = true := by
  have h64 : 64 ∈ lt.bitWidths := by
    simp only [LegalTarget.valid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.2
  simp only [LegalTarget.supportsTy, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact ⟨⟨64, h64, hn⟩, hn⟩

theorem WValTy.toTy_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (w : WValTy) :
    lt.supportsTy w.toTy = true := by cases w <;> exact supportsTy_le64 hv (by omega)

theorem list_map_toTy_supportsTy {lt : LegalTarget} (hv : lt.valid = true) :
    ∀ ts : List WValTy, (ts.map WValTy.toTy).all lt.supportsTy = true
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨t.toTy_supportsTy hv, list_map_toTy_supportsTy hv ts⟩

theorem wasmRetSig_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (rs : List WValTy) :
    (wasmRetSig rs).all lt.supportsTy = true := by
  simp only [wasmRetSig, List.all_cons, Bool.and_eq_true]
  exact ⟨supportsTy_le64 hv (by omega), supportsTy_le64 hv (by omega),
    list_map_toTy_supportsTy hv rs⟩

theorem wasmAbiParams_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (ft : WFuncTy) :
    (wasmAbiParams ft).all lt.supportsTy = true := by
  simp only [wasmAbiParams, List.cons_append, List.nil_append, List.all_cons, Bool.and_eq_true]
  exact ⟨supportsTy_le64 hv (by omega), supportsTy_le64 hv (by omega),
    list_map_toTy_supportsTy hv ft.params⟩

theorem labelSig_supportsTy {lt : LegalTarget} (hv : lt.valid = true)
    (locTys argTys : List WValTy) : (labelSig locTys argTys).all lt.supportsTy = true := by
  simp only [labelSig, List.all_cons, List.all_append, Bool.and_eq_true]
  exact ⟨supportsTy_le64 hv (by omega),
    list_map_toTy_supportsTy hv locTys, list_map_toTy_supportsTy hv argTys⟩

theorem labelSig_supportsTy_pair {lt : LegalTarget} (hv : lt.valid = true)
    (locTys argTys : List WValTy) :
    lt.supportsTy T.i64 = true ∧
      (locTys.map WValTy.toTy ++ argTys.map WValTy.toTy).all lt.supportsTy = true := by
  have h := labelSig_supportsTy hv locTys argTys
  simp only [labelSig, List.all_cons, Bool.and_eq_true] at h; exact h

local macro "tflat_let_ss_proof" : tactic => `(tactic| (
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true, List.length_cons, List.length_nil,
    Nat.zero_add]; exact ⟨by assumption, by assumption⟩))

theorem tflat_let1_ss (lt : LegalTarget) {rs : List Ty} {a u : Ty} (code : OpCode [a] [u])
    (x : Arg K a) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, ())) k) nv nl).supportsSource lt = true := by tflat_let_ss_proof

theorem tflat_let2_ss (lt : LegalTarget) {rs : List Ty} {a b u : Ty} (code : OpCode [a, b] [u])
    (x : Arg K a) (y : Arg K b) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, y, ())) k) nv nl).supportsSource lt = true := by
  tflat_let_ss_proof

theorem tflat_let3_ss (lt : LegalTarget) {rs : List Ty} {a b c u : Ty}
    (code : OpCode [a, b, c] [u]) (x : Arg K a) (y : Arg K b) (z : Arg K c)
    {k : Tup K [u] → Expr K KL rs} {nv nl : Nat} (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, y, z, ())) k) nv nl).supportsSource lt = true := by
  tflat_let_ss_proof

theorem tflat_load_ss (lt : LegalTarget) {rs : List Ty} (t : Ty) (a : Arg K T.i64)
    {k : K t → Expr K KL rs} {nv nl : Nat} (ht : lt.supportsTy t = true) (hb : t.bytes ≤ 2 ^ 64)
    (hk : (toTFlat (k nv) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.load t a k) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨ht, hb⟩, hk⟩

theorem tflat_store_ss (lt : LegalTarget) {rs : List Ty} {t : Ty} (v : Arg K t) (a : Arg K T.i64)
    {k : Expr K KL rs} {nv nl : Nat} (ht : lt.supportsTy t = true) (hb : t.bytes ≤ 2 ^ 64)
    (hk : (toTFlat k nv nl).supportsSource lt = true) :
    (toTFlat (.store (t := t) v a k) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨ht, hb⟩, hk⟩

theorem tflat_jnz_ss (lt : LegalTarget) {rs : List Ty} (c : Arg K .bool)
    {t e : Expr K KL rs} {nv nl : Nat} (ht : (toTFlat t nv nl).supportsSource lt = true)
    (he : (toTFlat e nv nl).supportsSource lt = true) :
    (toTFlat (.jnz c t e) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true]; exact ⟨ht, he⟩

theorem tflat_jump_ss (lt : LegalTarget) {rs ts : List Ty} (j : KL ts) (args : Tup (Arg K) ts)
    {nv nl : Nat} (hts : ts.all lt.supportsTy = true) :
    (toTFlat (rs := rs) (.jump j args) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource]; exact hts

theorem tflat_group1_ss (lt : LegalTarget) {rs : List Ty} (ts : List Ty)
    (bodies : Tup KL [ts] → Blocks K KL rs [ts]) (k : Tup KL [ts] → Expr K KL rs) {nv nl : Nat}
    (hts : ts.all lt.supportsTy = true)
    (hb : (match bodies (nl, ()) with
      | .cons b .nil =>
        (toTFlat (b (Tup.levels ts nv)) (nv + ts.length) (nl + 1)).supportsSource lt) = true)
    (hk : (toTFlat (k (nl, ())) nv (nl + 1)).supportsSource lt = true) :
    (toTFlat (.group (sig := [ts]) bodies k) nv nl).supportsSource lt = true := by
  cases hEq : bodies (nl, ()) with | cons b bs =>
  cases bs; simp only [toTFlat, hEq, toTBlocks, TFlat.supportsSource, TBlocks.supportsSource,
    List.length_cons, List.length_nil, Nat.zero_add, Bool.and_eq_true, Tup.levels]
  exact ⟨⟨by simpa [List.all_cons, List.all_nil] using hts,
    ⟨hts, by simpa [hEq] using hb⟩, trivial⟩, hk⟩

theorem mkTrapExpr_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (code : BitVec 32) (f : Arg K T.i64) (nv nl : Nat) :
    (toTFlat (mkTrapExpr (L := KL) retTys code f) nv nl).supportsSource lt = true := by
  simpa [mkTrapExpr, toTFlat, TFlat.supportsSource] using wasmRetSig_supportsTy hv retTys

theorem mkStatusTrapExpr_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (st : Arg K T.i32) (f : Arg K T.i64) (nv nl : Nat) :
    (toTFlat (mkStatusTrapExpr (L := KL) retTys st f) nv nl).supportsSource lt = true := by
  simpa [mkStatusTrapExpr, toTFlat, TFlat.supportsSource] using wasmRetSig_supportsTy hv retTys

theorem tflat_ret_ss (lt : LegalTarget) {rs : List Ty} (args : Tup (Arg K) rs)
    {nv nl : Nat} (hrs : rs.all lt.supportsTy = true) :
    (toTFlat (.ret args) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource]; exact hrs

theorem tflat_call_ss (lt : LegalTarget) {rs as bs : List Ty} (f : Sym)
    (args : Tup (Arg K) as) {k : Tup K bs → Expr K KL rs} {nv nl : Nat}
    (has : as.all lt.supportsTy = true) (hbs : bs.all lt.supportsTy = true)
    (hk : (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl).supportsSource lt = true) :
    (toTFlat (.call f args k) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true]; exact ⟨⟨has, hbs⟩, hk⟩

theorem supportsTy_bool {lt : LegalTarget} : lt.supportsTy .bool = true := by
  simp [LegalTarget.supportsTy]

macro "tflat_op_ss" hv:ident : tactic => `(tactic| (
  simp only [LegalTarget.supportsOpCode, Bool.and_eq_true]; repeat' constructor
  all_goals first
    | assumption | exact supportsTy_le64 $hv (by omega) | exact supportsTy_bool | decide))

macro "tflat_step_ss" hv:ident : tactic => `(tactic| first
  | assumption | (apply_assumption; done)
  | exact mkTrapExpr_ss $hv _ _ _ _ _ | exact mkStatusTrapExpr_ss $hv _ _ _ _ _
  | (refine tflat_let1_ss _ _ _ ?_ ?_; focus (tflat_op_ss $hv))
  | (refine tflat_let2_ss _ _ _ _ ?_ ?_; focus (tflat_op_ss $hv))
  | (refine tflat_let3_ss _ _ _ _ _ ?_ ?_; focus (tflat_op_ss $hv))
  | refine tflat_load_ss _ _ _ (supportsTy_le64 $hv (by omega)) (by decide) ?_
  | refine tflat_store_ss _ _ _ (supportsTy_le64 $hv (by omega)) (by decide) ?_
  | refine tflat_jnz_ss _ _ ?_ ?_
  | refine tflat_call_ss _ _ _ (wasmAbiParams_supportsTy $hv _) (wasmRetSig_supportsTy $hv _) ?_
  | exact tflat_ret_ss _ _ (wasmRetSig_supportsTy $hv _)
  | exact tflat_jump_ss _ _ _ (labelSig_supportsTy $hv _ _)
  | exact labelSig_supportsTy_pair $hv _ _)

macro "tflat_builder_ss!" hv:ident : tactic => `(tactic| repeat tflat_step_ss $hv)

local macro "tflat_tys_ss" hv:ident : tactic =>
  `(tactic| simp only [List.all_cons, List.all_nil, Bool.and_eq_true,
    (supportsTy_le64 $hv (by omega) : LegalTarget.supportsTy _ T.i8 = true),
    (supportsTy_le64 $hv (by omega) : LegalTarget.supportsTy _ T.i32 = true),
    (supportsTy_le64 $hv (by omega) : LegalTarget.supportsTy _ T.i64 = true), and_self])

local macro "tflat_bulk_op_ss" hv:ident : tactic => `(tactic| first
  | exact (Bool.and_eq_true _ _).mpr
      ⟨supportsTy_le64 $hv (by omega), supportsTy_le64 $hv (by omega)⟩
  | exact supportsTy_le64 $hv (by omega)
  | (simp only [LegalTarget.supportsOpCode]; exact supportsTy_bool)
  | exact supportsTy_bool)

local macro "tflat_bulk_step_ss" hv:ident : tactic => `(tactic| first
  | assumption | (apply_assumption; done)
  | exact mkTrapExpr_ss $hv _ _ _ _ _ | exact mkStatusTrapExpr_ss $hv _ _ _ _ _
  | (refine tflat_let1_ss _ _ _ ?_ ?_; focus (tflat_bulk_op_ss $hv))
  | (refine tflat_let2_ss _ _ _ _ ?_ ?_; focus (tflat_bulk_op_ss $hv))
  | (refine tflat_let3_ss _ _ _ _ _ ?_ ?_; focus (tflat_bulk_op_ss $hv))
  | refine tflat_load_ss _ _ _ (supportsTy_le64 $hv (by omega)) (by decide) ?_
  | refine tflat_store_ss _ _ _ (supportsTy_le64 $hv (by omega)) (by decide) ?_
  | refine tflat_jnz_ss _ _ ?_ ?_
  | refine tflat_call_ss _ _ _ (wasmAbiParams_supportsTy $hv _) (wasmRetSig_supportsTy $hv _) ?_
  | exact tflat_ret_ss _ _ (wasmRetSig_supportsTy $hv _)
  | (refine tflat_jump_ss _ _ _ ?_; tflat_tys_ss $hv)
  | exact labelSig_supportsTy $hv _ _
  | exact labelSig_supportsTy_pair $hv _ _)

local macro "tflat_bulk_ss!" hv:ident : tactic =>
  `(tactic| repeat (any_goals tflat_bulk_step_ss $hv))

local macro "tflat_group_bulk_ss!" hv:ident : tactic =>
  `(tactic| (refine tflat_group1_ss _ _ _ _ ?_ ?_ ?_; · tflat_tys_ss $hv
             all_goals (try dsimp only)
             tflat_bulk_ss! $hv))

theorem emitLoadMemLen_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ml nv' nl', (toTFlat (k ml) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitLoadMemLen vmCtx k) nv nl).supportsSource lt = true := fun _ _ => by
  tflat_bulk_ss! hv

theorem emitLoadAuxBase_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ab nv' nl', (toTFlat (k ab) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitLoadAuxBase vmCtx k) nv nl).supportsSource lt = true := fun _ _ => by
  tflat_bulk_ss! hv

theorem withAuxBase_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (ctx : WLowerCtx) (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ab nv' nl', (toTFlat (k ab) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (withAuxBase ctx vmCtx k) nv nl).supportsSource lt = true := fun nv nl => by
  by_cases h0 : ctx.auxBytes == 0
  · simp only [withAuxBase, h0, ↓reduceIte]; exact hk _ nv nl
  · simp only [withAuxBase, h0, Bool.false_eq_true, ↓reduceIte]
    exact emitLoadAuxBase_ss hv vmCtx k hk nv nl

theorem emitAuxBounds_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (ab f : Arg K T.i64) (auxBytes : Nat) (idx : Arg K T.i32) (arg : WMemArg) (bytes : Nat)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitAuxBounds retTys ab f auxBytes idx arg bytes k) nv nl).supportsSource lt = true :=
  fun _ _ => by simp only [emitAuxBounds]; tflat_bulk_ss! hv

theorem emitMemAddrUnchecked_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (mb : Arg K T.i64) (idx : Arg K T.i32) (arg : WMemArg)
    (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemAddrUnchecked mb idx arg k) nv nl).supportsSource lt = true := fun _ _ => by
  simp only [emitMemAddrUnchecked]; tflat_bulk_ss! hv

theorem emitMemBounds_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb ml0 f : Arg K T.i64) (idx : Arg K T.i32) (arg : WMemArg) (checkEnd : Nat)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemBounds retTys vmCtx mb ml0 f idx arg checkEnd k) nv nl).supportsSource lt =
      true := fun _ _ => by
  simp only [emitMemBounds]; tflat_bulk_ss! hv
  refine tflat_group1_ss _ _ _ _ (by tflat_tys_ss hv) (by tflat_bulk_ss! hv) (by tflat_bulk_ss! hv)

theorem emitMemSize_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitMemSize vmCtx k) nv nl).supportsSource lt = true := fun _ _ => by
  tflat_bulk_ss! hv

theorem emitMemZeroPage_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (pagePtr : Arg K T.i64) (kDone : Expr K KL rs)
    (hk : ∀ nv' nl', (toTFlat kDone nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitMemZeroPage pagePtr kDone) nv nl).supportsSource lt = true :=
  fun _ _ => by simp only [emitMemZeroPage]; tflat_group_bulk_ss! hv; tflat_group_bulk_ss! hv

theorem emitMemGrowLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jDone : KL [T.i64, T.i32]) (pLen newLen : Arg K T.i64) (oldPages32 : Arg K T.i32)
    (fuel delta64 startPtr : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemGrowLoop retTys jDone pLen newLen oldPages32 fuel delta64 startPtr) nv
      nl).supportsSource lt = true := fun _ _ => by
  simp only [emitMemGrowLoop]; tflat_bulk_ss! hv; tflat_group_bulk_ss! hv
  exact emitMemZeroPage_ss hv _ _ (fun _ _ => by tflat_bulk_ss! hv) _ _

theorem emitMemGrow_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (memMaxBytes : BitVec 64) (vmCtx mb f : Arg K T.i64) (delta32 : Arg K T.i32)
    (k : Arg K T.i64 → Arg K T.i32 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' r nv' nl', (toTFlat (k f' r) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemGrow retTys memMaxBytes vmCtx mb f delta32 k) nv nl).supportsSource lt =
      true := fun _ _ => by
  simp only [emitMemGrow, emitMemGrowLoop]; tflat_group_bulk_ss! hv; tflat_group_bulk_ss! hv
  exact emitMemZeroPage_ss hv _ _ (fun _ _ => by tflat_bulk_ss! hv) _ _

theorem emitMemFillTail_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jAfter : KL [T.i64]) (byteVal : Arg K T.i8) (f rem0 dstPtr0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemFillTail retTys jAfter byteVal f rem0 dstPtr0) nv nl).supportsSource lt =
      true := fun _ _ => by simp only [emitMemFillTail]; tflat_group_bulk_ss! hv

theorem emitMemFillLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jAfter : KL [T.i64]) (byteVal : Arg K T.i8) (f n64 dstPtr0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemFillLoop retTys jAfter byteVal f n64 dstPtr0) nv nl).supportsSource lt =
      true := fun _ _ => by
  simp only [emitMemFillLoop]; tflat_bulk_ss! hv
  refine tflat_group1_ss _ _ _ _ ?_ ?_ ?_
  · tflat_tys_ss hv
  · tflat_bulk_ss! hv
    exact emitMemFillTail_ss hv _ _ _ _ _ _ _ _
  · tflat_bulk_ss! hv

theorem emitMemFill_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb f : Arg K T.i64) (dst32 val32 n32 : Arg K T.i32)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' nv' nl', (toTFlat (k f') nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemFill retTys vmCtx mb f dst32 val32 n32 k) nv nl).supportsSource lt = true :=
  emitLoadMemLen_ss hv vmCtx _ fun _ _ _ => by
    tflat_bulk_ss! hv
    refine tflat_group1_ss _ _ _ _ ?_ ?_ ?_
    · tflat_tys_ss hv
    · exact hk _ _ _
    · exact emitMemFillLoop_ss hv _ _ _ _ _ _ _ _

theorem emitMemCopyTail_ss {lt : LegalTarget} (hv : lt.valid = true) (fwd : Bool)
    (retTys : List WValTy) (jAfter : KL [T.i64]) (f rem0 dp0 sp0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemCopyTail fwd retTys jAfter f rem0 dp0 sp0) nv nl).supportsSource lt = true :=
  fun _ _ => by
    simp only [emitMemCopyTail]; tflat_group_bulk_ss! hv
    cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tflat_bulk_ss! hv

theorem emitMemCopyLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (fwd : Bool)
    (retTys : List WValTy) (jAfter : KL [T.i64]) (f n64 dp0 sp0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemCopyLoop fwd retTys jAfter f n64 dp0 sp0) nv nl).supportsSource lt = true :=
  fun _ _ => by
    simp only [emitMemCopyLoop]
    refine tflat_group1_ss _ _ _ _ ?_ ?_ ?_
    · tflat_tys_ss hv
    · tflat_bulk_ss! hv
      · exact emitMemCopyTail_ss hv _ _ _ _ _ _ _ _ _
      · dsimp only; cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tflat_bulk_ss! hv
    · tflat_bulk_ss! hv

theorem emitMemCopy_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb f : Arg K T.i64) (dst32 src32 n32 : Arg K T.i32)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' nv' nl', (toTFlat (k f') nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemCopy retTys vmCtx mb f dst32 src32 n32 k) nv nl).supportsSource lt = true :=
  emitLoadMemLen_ss hv vmCtx _ fun _ _ _ => by
    tflat_bulk_ss! hv; tflat_group_bulk_ss! hv <;> tflat_bulk_ss! hv <;>
      exact emitMemCopyLoop_ss hv _ _ _ _ _ _ _ _ _

end SupportsSourceHelpers

end LeanQbe.T.Wasm
