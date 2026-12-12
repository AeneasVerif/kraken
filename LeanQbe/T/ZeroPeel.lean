module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.TFlatShiftKit
public import LeanQbe.T.ZeroPeelAffine

/-!
# Mid-End Constant-Fill Widening & Bounded 1st-Iter Loop Peeling

Standalone typed-IR (`TFlat`) mid-end optimization pass `Func.zeroPeel` (and configurable
`Func.zeroPeelWith`, `Fn.zeroPeel`, `TFlat.zeroPeelWith`) combining two loop transforms:

1. **Contiguous Constant-Fill Loop Widening (`widenFillSingle`):**
   Detects single-block counted loops (`.group (sig := [[i64]]) (.cons body .nil) (.jump 0 init)`)
   that store a constant `i8`/`i16`/`i32`/`i64` splatted value to `base + ((off + i) <<< s)`
   (`s ∈ {0, 1, 2, 3}`, commuted forms supported) while incrementing `i` by `1` toward `bound`
   (`.ult`/`.ule`/`.ugt`/`.uge`). Prepends a pre-loop executing unrolled `i64` stores
   (`unrollN := 8`, i.e., `64` bytes/iter) while `(bound - i) ≥u stepK`, then branches to the
   original scalar loop (at label `1`) to handle `0..stepK-1` tail iterations and normal exit.

2. **Bounded 1st-Iteration Loop Peeling (`peelSingle`):**
   For single-block loops with `zpLoops body == 0`, `zpSize body ≤ peelBudget` (default `36`),
   `countJump0 k == 1`, `!hasGroup k`, and (by default, `peelImmOnly := true`) an immediate
   argument at the loop entry `.jump 0`, unrolls the first iteration directly into the entry arm
   (`inlineJump0`) without modifying outer `.group` back-edges (exposing constant/0-iter fast paths
   such as single-byte `readLeb128`).

3. **Constant-Trip Full Loop Unrolling (`constUnrollSingle`):**
   Detects single-block counted loops (`ts0 = [i32]` or `[i64]`) where both the initial
   value (`initArg`, resolved through local constant propagation) and loop bound (`.imm bnd`)
   are compile-time constants with exact trip count `1 ≤ trip ≤ constUnrollMaxTrip` (`16`) and
   step body size `zpSize (stripJnzTrue body) ≤ constUnrollMaxBody` (`28`) within
   `trip * sz ≤ constUnrollBudget` (`280`), fully unrolling the loop into straight-line code
   with no loop wrapper and unshifted exit labels (gated per-function on
   `zpSize tf ≤ constUnrollMaxFnSize` and `zpJnz tf ≤ constUnrollMaxFnJnz` to avoid switch-heavy
   function bloat). Order-preserving counted unrolling (`unrollCountedSingle`) is likewise gated
   on `zpJnz (stripJnzTrue body) == 0`.

Correctness (`LeanQbe/T/ZeroPeelLemmas.lean`): `Func.zeroPeel_wf`, `Func.zeroPeel_spec`,
`Func.zeroPeel_callsOk`, `Fn.zeroPeel_wf`, `Fn.zeroPeel_spec`, `Fn.zeroPeel_callsOk`, and
`Module.zeroPeel_ok`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- Configuration parameters for `Func.zeroPeelWith`. -/
structure ZeroPeelConfig where
  /-- Number of unrolled `i64` stores per wide-loop iteration (`0 < unrollN ≤ 64` enables
  constant-fill widening; default `8` = `64` bytes per iteration). -/
  unrollN : Nat := 8
  /-- Maximum `TFlat` node count of a single-block loop body eligible for 1st-iter peeling
  (`0` disables loop peeling; default `36`). -/
  peelBudget : Nat := 36
  /-- Restrict 1st-iter peeling to entry jumps passing at least one immediate operand
  (default `true`). -/
  peelImmOnly : Bool := true
  /-- Skip rewriting functions with `zpSize tf ≥ maxFnSize` to bound compile time and code
  size (default `4000`). -/
  maxFnSize : Nat := 4000
  /-- Maximum trip count (`1 ≤ trip ≤ constUnrollMaxTrip`) eligible for constant-trip full
  unrolling (`0` disables; default `16`). -/
  constUnrollMaxTrip : Nat := 16
  /-- Maximum `zpSize (stripJnzTrue body)` eligible for constant-trip full unrolling
  (default `28`). -/
  constUnrollMaxBody : Nat := 28
  /-- Maximum `trip * zpSize (stripJnzTrue body)` budget for constant-trip full unrolling
  (default `280`). -/
  constUnrollBudget : Nat := 280
  /-- Maximum whole-function `zpSize tf` eligible for constant-trip full unrolling
  (oversized switch-heavy functions skip `constUnrollSingle`; default `450`). -/
  constUnrollMaxFnSize : Nat := 450
  /-- Maximum whole-function `zpJnz tf` eligible for constant-trip full unrolling
  (default `36`). -/
  constUnrollMaxFnJnz : Nat := 36
  /-- Maximum switch-prefix peel count (`2 ≤ K ≤ switchPeelMax`) for constant-IV
  strict-`<u` counted loops (`0` disables; default `8`). -/
  switchPeelMax : Nat := 8
  /-- Maximum bounded-step unroll count (`2 ≤ K ≤ boundedStepMax`) for constant-step
  `sh += C; sh <u M` loops (`0` disables; default `4`). -/
  boundedStepMax : Nat := 4
  deriving Repr, DecidableEq, Inhabited

namespace ZeroPeel

/-! ## De Bruijn variable shifting and 1st-iteration inlining -/

export TFlatShiftKit (shiftArgAbove tArgShift shiftTupAbove shiftTFlat shiftTBlocks
  shiftLabelsTFlat shiftLabelsTBlocks)

/-- Bind an operand tuple evaluated at depth `d` via `.copy` instructions before `body`. -/
@[expose] def letBindTup {rs : List Ty} :
    {ts : List Ty} → Tup (Arg K) ts → Nat → TFlat rs → TFlat rs
  | [], (), _, body => body
  | t :: _, (a, as), d, body =>
    .let_ (op1 (.copy t) (shiftArgAbove 0 d a)) (letBindTup as (d + 1) body)

/-- Replace label-`0` tail jumps in `k` (assuming `!hasGroup k`) with a 1-step inlined copy of
`body` parameterized by `ts0`. -/
@[expose]
def inlineJump0 {rs : List Ty} (body : TFlat rs) (ts0 : List Ty) : Nat → TFlat rs → TFlat rs
  | d, .let_ (ts := ts) op k => .let_ op (inlineJump0 body ts0 (d + ts.length) k)
  | d, .roAddr sym k => .roAddr sym (inlineJump0 body ts0 (d + 1) k)
  | d, .fnAddr sym k => .fnAddr sym (inlineJump0 body ts0 (d + 1) k)
  | d, .load t a k => .load t a (inlineJump0 body ts0 (d + 1) k)
  | d, .store v a k => .store v a (inlineJump0 body ts0 d k)
  | d, .call f bs (hint := h) args k =>
    .call f bs (hint := h) args (inlineJump0 body ts0 (d + bs.length) k)
  | d, .callTable tbl bs idx args k =>
    .callTable tbl bs idx args (inlineJump0 body ts0 (d + bs.length) k)
  | d, .callInd fn bs args k =>
    .callInd fn bs args (inlineJump0 body ts0 (d + bs.length) k)
  | d, .stackalloc size align ts b k =>
    .stackalloc size align ts b (inlineJump0 body ts0 (d + ts.length) k)
  | d, .jnz c t e => .jnz c (inlineJump0 body ts0 d t) (inlineJump0 body ts0 d e)
  | d, .jump (ts := ts) j args =>
    if j == 0 then
      if h : ts = ts0 then
        letBindTup (h ▸ args) 0 (shiftTFlat ts0.length d body)
      else .jump j args
    else .jump j args
  | _, .ret vs => .ret vs
  | _, .exit f args => .exit f args
  | _, .hlt => .hlt
  | _, .group bs k => .group bs k

/-! ## Structural predicates & size/loop metrics -/

/-- True iff an operand tuple contains at least one `.imm` operand. -/
@[expose] def tupHasImm : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => false
  | _ :: _, (.imm _, _) => true
  | _ :: _, (.var _, rest) => tupHasImm rest

/-- True iff some label-`0` jump in `tf` passes at least one `.imm` operand. -/
@[expose] def kJump0HasImm {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k =>
    kJump0HasImm k
  | .jnz _ t e => kJump0HasImm t || kJump0HasImm e
  | .jump j args => j == 0 && tupHasImm args
  | _ => false

/-- True iff `tf` contains any nested `.group` node outside nested block bodies. -/
@[expose] def hasGroup {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k => hasGroup k
  | .jnz _ t e => hasGroup t || hasGroup e
  | .group _ _ => true
  | _ => false

/-- Count occurrences of `.jump 0` in `tf` (without entering nested `.group`s). -/
@[expose] def countJump0 {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k => countJump0 k
  | .jnz _ t e => countJump0 t + countJump0 e
  | .jump 0 _ => 1
  | _ => 0

mutual
/-- Node count of a `TFlat` term. -/
@[expose] def zpSize {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => 1 + zpSize k
  | .stackalloc _ _ _ b k => 1 + zpSize b + zpSize k
  | .jnz _ t e => 1 + zpSize t + zpSize e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 1
  | .group bodies k => 1 + zpSizeB bodies + zpSize k

/-- Block-list companion of `zpSize`. -/
@[expose] def zpSizeB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => zpSize b + zpSizeB bs
end

mutual
/-- Count `.jnz` branch nodes in a `TFlat` term (including nested `.group` blocks). -/
@[expose] def zpJnz {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => zpJnz k
  | .stackalloc _ _ _ b k => zpJnz b + zpJnz k
  | .jnz _ t e => 1 + zpJnz t + zpJnz e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bodies k => zpJnzB bodies + zpJnz k

/-- Block-list companion of `zpJnz`. -/
@[expose] def zpJnzB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => zpJnz b + zpJnzB bs
end

mutual
/-- Count explicit jumps to de Bruijn label `l` in a `TFlat` term. -/
@[expose] def zpJumps (l : Nat) {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k => zpJumps l k
  | .jnz _ t e => zpJumps l t + zpJumps l e
  | .jump j _ => if j == l then 1 else 0
  | .ret _ | .exit _ _ | .hlt => 0
  | .group (sig := sig) bodies k => zpJumpsB (l + sig.length) bodies + zpJumps (l + sig.length) k

/-- Block-list companion of `zpJumps`. -/
@[expose] def zpJumpsB (l : Nat) {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => zpJumps l b + zpJumpsB l bs
end

mutual
/-- Count single-block self-jumping loops inside a `TFlat` term. -/
@[expose] def zpLoops {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => zpLoops k
  | .stackalloc _ _ _ b k => zpLoops b + zpLoops k
  | .jnz _ t e => zpLoops t + zpLoops e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group (sig := [_]) (.cons b .nil) k =>
    (if zpJumps 0 b > 0 then 1 else 0) + zpLoops b + zpLoops k
  | .group bodies k => zpLoopsB bodies + zpLoops k

/-- Block-list companion of `zpLoops`. -/
@[expose] def zpLoopsB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => zpLoops b + zpLoopsB bs
end

/-! ## Constant-fill pattern matcher & wide-store builder -/

/-- True iff `c` is a deterministic, total (UB-free) bitvector/pair/bool opcode whose
weakest precondition unconditionally supplies its computed output tuple. -/
@[expose] def isTotalPureOp : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .copy _ => true
  | _, _, .add t | _, _, .sub t | _, _, .mul t | _, _, .neg t
  | _, _, .shl t | _, _, .lshr t | _, _, .ashr t | _, _, .rotl t | _, _, .rotr t => !t.hasFloat
  | _, _, .and _ | _, _, .or _ | _, _, .xor _ | _, _, .not _
  | _, _, .ternlog _ _ | _, _, .fshl _ | _, _, .fshr _
  | _, _, .clz _ | _, _, .cls _ | _, _, .rbit _ | _, _, .ctz _ | _, _, .popcnt _ => true
  | _, _, .cmp _ t _ _ => !t.hasFloat
  | _, _, .select _ | _, _, .blend _ _ _ | _, _, .ofBool _ => true
  | _, _, .zext m n | _, _, .sext m n => decide (m ≤ n)
  | _, _, .trunc m n => decide (n ≤ m)
  | _, _, .addc _ | _, _, .subb _ | _, _, .umulw _ | _, _, .smulw _
  | _, _, .udiv0 _ | _, _, .sdiv0 _ | _, _, .mkpair _ _ | _, _, .unpair _ _ => true
  | _, _, _ => false

/-- Symbolic 64-bit value expression relative to a single-argument (`i : i64`) loop body. -/
inductive Sym64
  | loopI
  | outer (idx0 : Nat)
  | const (v : BitVec 64)
  | add (a b : Sym64)
  | shlConst (a : Sym64) (s : Nat)
  | cmpU (lt : Bool) (bound : Arg K i64)
  | other
  deriving Inhabited

/-- Resolve an operand against symbolic loop-local stack `env` (`loopI` at `env.size`).
Only `i64` variables become `.loopI` or `.outer`, ensuring outer operands preserve `i64` type. -/
@[expose] def argToSym64 (env : Array Sym64) : {t : Ty} → Arg K t → Sym64
  | .bits 64, .imm v => .const v
  | t, .var idx =>
    let d := env.size
    if idx < d then env[d - 1 - idx]!
    else if t == i64 then
      if idx == d then .loopI
      else .outer (idx - (d + 1))
    else .other
  | _, .imm _ => .other

/-- Convert a loop-invariant symbolic value back to an `Arg K i64` in the `.group`-enclosing
variable scope (index `0` at `.group` entry). -/
@[expose] def symToOuterArg64 : Sym64 → Option (Arg K i64)
  | .outer idx0 => some (.var idx0)
  | .const v => some (.imm v)
  | _ => none

/-- Match `loopI` or `off + loopI` / `loopI + off` with loop-invariant `off`. -/
@[expose] def matchOffLoop : Sym64 → Option (Option (Arg K i64))
  | .loopI => some none
  | .add a b =>
    match a, b with
    | .loopI, x => (symToOuterArg64 x).map some
    | x, .loopI => (symToOuterArg64 x).map some
    | _, _ => none
  | _ => none

/-- Match `base + (idx <<< sExpected)` (or `base + idx` when `sExpected = 0`, in either order). -/
@[expose] def matchAddr (sExpected : Nat) : Sym64 → Option (Arg K i64 × Option (Arg K i64))
  | .add x y =>
    let check (p idx : Sym64) : Option (Arg K i64 × Option (Arg K i64)) :=
      match symToOuterArg64 p with
      | some base =>
        if sExpected == 0 then (matchOffLoop idx).map (base, ·)
        else match idx with
          | .shlConst inner s =>
            if s == sExpected then (matchOffLoop inner).map (base, ·) else none
          | _ => none
      | none => none
    match check x y with
    | some r => some r
    | none => check y x
  | _ => none

/-- Match `loopI + 1` or `1 + loopI`. -/
@[expose] def matchInc1 : Sym64 → Bool
  | .add .loopI (.const 1#64) => true
  | .add (.const 1#64) .loopI => true
  | _ => false

/-- Core symbolic evaluator for single-result 64-bit integer/compare operations. -/
@[expose] def evalSymOp1 (env : Array Sym64) {ts : List Ty} (op : Op K ts) : Option Sym64 :=
  let ⟨code, args⟩ := op
  match code with
  | .copy t =>
    if h : t = i64 then some (argToSym64 env (h ▸ args).1) else none
  | .add t =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      some (.add (argToSym64 env a) (argToSym64 env b))
    else none
  | .shl t =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      some (match argToSym64 env b with
        | .const v => .shlConst (argToSym64 env a) (v.toNat % 64)
        | _ => .other)
    else none
  | .cmp o t _ _ =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      let sa := argToSym64 env a
      let sb := argToSym64 env b
      some <| (match o, sa, sb with
        | .ult, .loopI, _ => (symToOuterArg64 sb).map (Sym64.cmpU true)
        | .ule, .loopI, _ => (symToOuterArg64 sb).map (Sym64.cmpU false)
        | .ugt, _, .loopI => (symToOuterArg64 sa).map (Sym64.cmpU true)
        | .uge, _, .loopI => (symToOuterArg64 sa).map (Sym64.cmpU false)
        | _, _, _ => none).getD .other
    else none
  | _ => none

/-- Abstractly evaluate `op` to a list of `Sym64` values matching `ts.length`. -/
@[expose] def evalSymOp (env : Array Sym64) {ts : List Ty} (op : Op K ts) : List Sym64 :=
  match ts, evalSymOp1 env op with
  | [_], some s => [s]
  | _, _ => ts.map fun _ => .other

/-- Recognized constant-fill scalar loop specification. -/
structure FillSpec where
  isLt : Bool
  bound : Arg K i64
  base : Arg K i64
  off? : Option (Arg K i64)
  shift : Nat
  fill64 : BitVec 64

/-- Replicate a constant `i8`/`i16`/`i32`/`i64` fill scalar to a 64-bit word and return its
element log2 byte size `shift ∈ {0, 1, 2, 3}`. -/
@[expose] def splatVal64 : {t : Ty} → Val t → Option (Nat × BitVec 64)
  | .bits 8, v =>
    let x : BitVec 64 := v.setWidth 64
    let x2 := x ||| (x <<< 8)
    let x4 := x2 ||| (x2 <<< 16)
    some (0, x4 ||| (x4 <<< 32))
  | .bits 16, v =>
    let x : BitVec 64 := v.setWidth 64
    let x2 := x ||| (x <<< 16)
    some (1, x2 ||| (x2 <<< 32))
  | .bits 32, v =>
    let x : BitVec 64 := v.setWidth 64
    some (2, x ||| (x <<< 32))
  | .bits 64, v => some (3, v)
  | _, _ => none

/-- Verify that `k` executes only total pure `.let_` bindings and tail-jumps to label `0`
with `loopI + 1`. -/
@[expose] def checkJump0Inc1 {rs : List Ty} (env : Array Sym64) : TFlat rs → Bool
  | .let_ op k =>
    isTotalPureOp op.code && checkJump0Inc1 (env ++ (evalSymOp env op).toArray) k
  | .jump (ts := [.bits 64]) 0 (nextArg, ()) => matchInc1 (argToSym64 env nextArg)
  | _ => false

/-- Recognize a total-pure `.let_` prefix ending in a constant fill `.store` followed by
`checkJump0Inc1`. -/
@[expose] def matchBodyTail {rs : List Ty} (env : Array Sym64) (isLt : Bool) (bound : Arg K i64) :
    TFlat rs → Option FillSpec
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchBodyTail (env ++ (evalSymOp env op).toArray) isLt bound k
    else none
  | .store valArg addrArg cont =>
    match valArg with
    | .imm v =>
      match splatVal64 v with
      | some (shift, fill64) =>
        match matchAddr shift (argToSym64 env addrArg) with
        | some (base, off?) =>
          if checkJump0Inc1 env cont then some { isLt, bound, base, off?, shift, fill64 }
          else none
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- Recognize a counted fill loop body: pure `.let_` header, `.jnz` on `i <u bound` or `i ≤u bound`,
and a `matchBodyTail` true arm. -/
@[expose] def matchFillBody {rs : List Ty} (env : Array Sym64) : TFlat rs → Option FillSpec
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchFillBody (env ++ (evalSymOp env op).toArray) k
    else none
  | .jnz c t _ =>
    match argToSym64 env c with
    | .cmpU isLt bnd => matchBodyTail env isLt bnd t
    | _ => none
  | _ => none

/-- Helper emitting the remaining sequential 64-bit stores after the first store. -/
@[expose] def mkStoreChainGoRest {rs : List Ty} (fill64 : BitVec 64) (stepK : Nat) :
    Nat → Nat → Nat → TFlat rs
  | _, 0, curIDepth =>
    .let_ (op2 (.add i64) (.var curIDepth) (.imm (BitVec.ofNat 64 stepK)))
      (.jump (ts := [i64]) 0 (.var 0, ()))
  | m, r + 1, curIDepth =>
    .let_ (op2 (.add i64) (.var (m - 1)) (.imm (BitVec.ofNat 64 (8 * m))))
      (.store (t := i64) (.imm fill64) (.var 0)
        (mkStoreChainGoRest fill64 stepK (m + 1) r (curIDepth + 1)))

/-- Emit `n` sequential 64-bit stores from `basePtr` at `0, 8, ..., 8*(n-1)` given `basePtr` at var
index `0` and `i` at `iDepth`, then jump back to label `0` with `i + stepK`. -/
@[expose] def mkStoreChain {rs : List Ty} (fill64 : BitVec 64) (stepK : Nat) : Nat → Nat → TFlat rs
  | 0, _ => .hlt
  | 1, iDepth =>
    .store (t := i64) (.imm fill64) (.var 0)
      (.let_ (op2 (.add i64) (.var iDepth) (.imm (BitVec.ofNat 64 stepK)))
        (.jump (ts := [i64]) 0 (.var 0, ())))
  | r + 2, iDepth =>
    .store (t := i64) (.imm fill64) (.var 0) (mkStoreChainGoRest fill64 stepK 1 (r + 1) iDepth)

/-- Build the wide-loop body (`label 0` of inner `.group`, while `label 1` is the bottom-tested
scalar tail loop and `label 2` is the shared exit join block), assuming `limit = bound - stepK`
is at `.var 0` of the enclosing scope (`GOuter'`) and `spec.base` / `spec.off?` / `spec.bound`
are already shifted into `GOuter'`. -/
@[expose] def mkWideBody {rs : List Ty} (spec : FillSpec) (unrollN : Nat) : TFlat rs :=
  let k64 := 8 >>> spec.shift
  let stepK := unrollN * k64
  let cmpOp : CmpOp := if spec.isLt then .ult else .ule
  let h : (Ty.bits 64).mask = Ty.bool := rfl
  let withBase (d : Nat) (idxVar : Arg K i64) : TFlat rs :=
    .let_ (op2 (.add i64) (tArgShift d spec.base) idxVar)
      (mkStoreChain spec.fill64 stepK unrollN d)
  let withShift (d : Nat) (idxVar : Arg K i64) : TFlat rs :=
    if spec.shift == 0 then withBase d idxVar
    else
      .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 spec.shift)))
        (withBase (d + 1) (.var 0))
  let bodyTrue : TFlat rs :=
    match spec.off? with
    | none => withShift 2 (.var 1)
    | some off =>
      .let_ (op2 (.add i64) (.var 1) (tArgShift 2 off))
        (withShift 3 (.var 0))
  .let_ (op2 (.ule i64) (.var 0) (.var 1))
    (.jnz (.var 0) bodyTrue
      (.let_ (op2 (.cmp cmpOp (.bits 64) .bool h) (.var 1) (tArgShift 2 spec.bound))
        (.jnz (.var 0)
          (.jump (ts := [i64]) 1 (.var 2, ()))
          (.jump (ts := [i64]) 2 (.var 2, ())))))

/-! ## Extended `u32`/multi-store constant-fill widening & order-preserving unrolling -/

mutual
/-- True iff `tf` contains at least one `.store` instruction. -/
@[expose] def hasStore {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => hasStore k
  | .stackalloc _ _ _ b k => hasStore b || hasStore k
  | .store _ _ _ => true
  | .jnz _ t e => hasStore t || hasStore e
  | .group bs k => hasStoreB bs || hasStore k
  | _ => false

/-- Block-list companion of `hasStore`. -/
@[expose] def hasStoreB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => hasStore b || hasStoreB bs
end

/-- Symbolic expression relative to a single-argument (`i : .bits w`, `w ∈ {32, 64}`) loop. -/
inductive SymExt
  | loopI
  | loopZext64
  | outer64 (idx0 : Nat)
  | outer32 (idx0 : Nat)
  | const64 (v : BitVec 64)
  | const32 (v : BitVec 32)
  | add64 (a b : SymExt)
  | add32 (a b : SymExt)
  | shlConst64 (a : SymExt) (s : Nat)
  | cmpU64 (isLt : Bool) (bound : Arg K i64)
  | cmpU32 (isLt : Bool) (bound : Arg K i32)
  | other
  deriving Inhabited

/-- Resolve an operand against loop-local `env` (`loopI` of width `32`/`64` at `env.size`). -/
@[expose] def argToSym (is32 : Bool) (env : Array SymExt) : {t : Ty} → Arg K t → SymExt
  | .bits 64, .imm v => .const64 v
  | .bits 32, .imm v => .const32 v
  | t, .var idx =>
    let d := env.size
    if idx < d then env[d - 1 - idx]!
    else if idx == d then
      if (is32 && t == i32) || (!is32 && t == i64) then .loopI else .other
    else if t == i64 then .outer64 (idx - (d + 1))
    else if t == i32 then .outer32 (idx - (d + 1))
    else .other
  | _, .imm _ => .other

/-- Convert a loop-invariant symbolic value to an `Arg K i64` in `.group`-enclosing scope. -/
@[expose] def symToOuterArg64Ext : SymExt → Option (Arg K i64)
  | .outer64 idx0 => some (.var idx0)
  | .const64 v => some (.imm v)
  | _ => none

/-- Convert a loop-invariant symbolic value to an `Arg K i32` in `.group`-enclosing scope. -/
@[expose] def symToOuterArg32 : SymExt → Option (Arg K i32)
  | .outer32 idx0 => some (.var idx0)
  | .const32 v => some (.imm v)
  | _ => none

/-- Match the widened 64-bit loop index (`loopZext64` when `is32`, `loopI` when `!is32`). -/
@[expose] def isLoopIdx64 (is32 : Bool) : SymExt → Bool
  | .loopZext64 => is32
  | .loopI => !is32
  | _ => false

/-- Match `loopIdx64` or `off + loopIdx64` / `loopIdx64 + off` with loop-invariant `off`. -/
@[expose] def matchOffLoopExt (is32 : Bool) : SymExt → Option (Option (Arg K i64))
  | .add64 a b =>
    if isLoopIdx64 is32 a then (symToOuterArg64Ext b).map some
    else if isLoopIdx64 is32 b then (symToOuterArg64Ext a).map some
    else none
  | s => if isLoopIdx64 is32 s then some none else none

/-- Match `base + (idx <<< sExpected)` (or `base + idx` when `sExpected = 0`). -/
@[expose] def matchAddrExt (is32 : Bool) (sExpected : Nat) :
    SymExt → Option (Arg K i64 × Option (Arg K i64))
  | .add64 x y =>
    let check (p idx : SymExt) : Option (Arg K i64 × Option (Arg K i64)) :=
      match symToOuterArg64Ext p with
      | some base =>
        if sExpected == 0 then (matchOffLoopExt is32 idx).map (base, ·)
        else match idx with
          | .shlConst64 inner s =>
            if s == sExpected then (matchOffLoopExt is32 inner).map (base, ·) else none
          | _ => none
      | none => none
    match check x y with
    | some r => some r
    | none => check y x
  | _ => none

/-- Match `loopI + 1` or `1 + loopI` at the IV width (`i32` or `i64`). -/
@[expose] def matchInc1Ext (is32 : Bool) : SymExt → Bool
  | .add32 .loopI (.const32 1#32) => is32
  | .add32 (.const32 1#32) .loopI => is32
  | .add64 .loopI (.const64 1#64) => !is32
  | .add64 (.const64 1#64) .loopI => !is32
  | _ => false

/-- Symbolic evaluator for single-result 32/64-bit ops + `zext 32 64`. -/
@[expose] def evalSymOp1Ext (is32 : Bool) (env : Array SymExt) {ts : List Ty} (op : Op K ts) :
    Option SymExt :=
  let ⟨code, args⟩ := op
  match code with
  | .copy t =>
    if h : t = i64 then some (argToSym is32 env (h ▸ args).1)
    else if h : t = i32 then some (argToSym is32 env (h ▸ args).1)
    else none
  | .zext m n =>
    if hm : m = 32 then
      if n == 64 then
        let arg := (hm ▸ args).1
        match argToSym is32 env arg with
        | .loopI => if is32 then some .loopZext64 else none
        | _ => none
      else none
    else none
  | .add t =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      some (.add64 (argToSym is32 env a) (argToSym is32 env b))
    else if h : t = i32 then
      let (a, b, ()) := h ▸ args
      some (.add32 (argToSym is32 env a) (argToSym is32 env b))
    else none
  | .shl t =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      some (match argToSym is32 env b with
        | .const64 v => .shlConst64 (argToSym is32 env a) (v.toNat % 64)
        | _ => .other)
    else none
  | .cmp o t _ _ =>
    if h : t = i64 then
      if is32 then none
      else
        let (a, b, ()) := h ▸ args
        let sa := argToSym false env a
        let sb := argToSym false env b
        some <| (match o, sa, sb with
          | .ult, .loopI, _ => (symToOuterArg64Ext sb).map (SymExt.cmpU64 true)
          | .ule, .loopI, _ => (symToOuterArg64Ext sb).map (SymExt.cmpU64 false)
          | .ugt, _, .loopI => (symToOuterArg64Ext sa).map (SymExt.cmpU64 true)
          | .uge, _, .loopI => (symToOuterArg64Ext sa).map (SymExt.cmpU64 false)
          | _, _, _ => none).getD .other
    else if h : t = i32 then
      if !is32 then none
      else
        let (a, b, ()) := h ▸ args
        let sa := argToSym true env a
        let sb := argToSym true env b
        some <| (match o, sa, sb with
          | .ult, .loopI, _ => (symToOuterArg32 sb).map (SymExt.cmpU32 true)
          | .ule, .loopI, _ => (symToOuterArg32 sb).map (SymExt.cmpU32 false)
          | .ugt, _, .loopI => (symToOuterArg32 sa).map (SymExt.cmpU32 true)
          | .uge, _, .loopI => (symToOuterArg32 sa).map (SymExt.cmpU32 false)
          | _, _, _ => none).getD .other
    else none
  | _ => none

/-- Abstractly evaluate `op` to a list of `SymExt` values matching `ts.length`. -/
@[expose] def evalSymOpExt (is32 : Bool) (env : Array SymExt) {ts : List Ty} (op : Op K ts) :
    List SymExt :=
  match ts, evalSymOp1Ext is32 env op with
  | [_], some s => [s]
  | _, _ => ts.map fun _ => .other

/-- One contiguous constant-fill stream inside a loop body. -/
structure StoreSpec where
  base : Arg K i64
  off? : Option (Arg K i64)
  shift : Nat
  fill64 : BitVec 64

/-- Loop bound descriptor parameterized by IV width (`i32` or `i64`). -/
inductive FillBound
  | b32 (isLt : Bool) (bnd : Arg K i32)
  | b64 (isLt : Bool) (bnd : Arg K i64)

/-- Verify pure `.let_` tail ending in `.jump 0 (loopI + 1)` at IV width `32`/`64`. -/
@[expose] def checkJump0Inc1Ext (is32 : Bool) (env : Array SymExt) {rs : List Ty} : TFlat rs → Bool
  | .let_ op k =>
    isTotalPureOp op.code &&
      checkJump0Inc1Ext is32 (env ++ (evalSymOpExt is32 env op).toArray) k
  | .jump (ts := [.bits w]) 0 (nextArg, ()) =>
    w == (if is32 then 32 else 64) && matchInc1Ext is32 (argToSym is32 env nextArg)
  | _ => false

/-- Match `1..8` constant-fill stores interleaved with pure `.let_`s
ending in `checkJump0Inc1Ext`. -/
@[expose]
def matchMultiBodyTail (is32 : Bool) (env : Array SymExt) (acc : List StoreSpec) {rs : List Ty} :
    TFlat rs → Option (List StoreSpec)
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchMultiBodyTail is32 (env ++ (evalSymOpExt is32 env op).toArray) acc k
    else none
  | .store valArg addrArg cont =>
    if acc.length ≥ 8 then none
    else match valArg with
      | .imm v =>
        match splatVal64 v with
        | some (shift, fill64) =>
          match matchAddrExt is32 shift (argToSym is32 env addrArg) with
          | some (base, off?) =>
            let st : StoreSpec := { base, off?, shift, fill64 }
            if checkJump0Inc1Ext is32 env cont then some (st :: acc).reverse
            else matchMultiBodyTail is32 env (st :: acc) cont
          | none => none
        | none => none
      | _ => none
  | _ => none

/-- Match a pure `.let_` prefix + `.jnz` on `i <u bnd` / `i ≤u bnd` + `matchMultiBodyTail`. -/
@[expose] def matchMultiFillBody (is32 : Bool) (env : Array SymExt) {rs : List Ty} :
    TFlat rs → Option (FillBound × List StoreSpec)
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchMultiFillBody is32 (env ++ (evalSymOpExt is32 env op).toArray) k
    else none
  | .jnz c t _ =>
    match argToSym is32 env c with
    | .cmpU32 isLt bnd =>
      if is32 then (matchMultiBodyTail true env [] t).map (FillBound.b32 isLt bnd, ·)
      else none
    | .cmpU64 isLt bnd =>
      if !is32 then (matchMultiBodyTail false env [] t).map (FillBound.b64 isLt bnd, ·)
      else none
    | _ => none
  | _ => none

/-- Remaining sequential 64-bit stores continuing into `cont pushed`. -/
@[expose] def mkSeqStoresGo {rs : List Ty} (fill64 : BitVec 64) :
    Nat → Nat → (Nat → TFlat rs) → TFlat rs
  | m, 0, cont => cont (m - 1)
  | m, r + 1, cont =>
    .let_ (op2 (.add i64) (.var (m - 1)) (.imm (BitVec.ofNat 64 (8 * m))))
      (.store (t := i64) (.imm fill64) (.var 0)
        (mkSeqStoresGo fill64 (m + 1) r cont))

/-- Emit `n64` sequential `i64` stores from `ptr0` at `.var 0`, then pass pushed depth to `cont`. -/
@[expose] def mkSeqStores {rs : List Ty} (fill64 : BitVec 64) :
    Nat → (Nat → TFlat rs) → TFlat rs
  | 0, _ => .hlt
  | r + 1, cont =>
    .store (t := i64) (.imm fill64) (.var 0) (mkSeqStoresGo fill64 1 r cont)

/-- Emit sequential 64-bit store chains for every stream in `stores`, then jump to label `0`
with `i + stepK`. -/
@[expose] def emitWideStreams {rs : List Ty} (w stepK : Nat) :
    List StoreSpec → Nat → Nat → Nat → TFlat rs
  | [], _, iDepth, _ =>
    .let_ (op2 (.add (.bits w)) (.var iDepth) (.imm (BitVec.ofNat w stepK)))
      (.jump (ts := [.bits w]) 0 (.var 0, ()))
  | st :: rest, d, iDepth, i64Depth =>
    let n64 := stepK / (8 >>> st.shift)
    let afterOff (d1 iD1 i64D1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
      let afterShift (d2 iD2 i64D2 : Nat) (scaledVar : Arg K i64) : TFlat rs :=
        .let_ (op2 (.add i64) (tArgShift d2 st.base) scaledVar)
          (mkSeqStores st.fill64 n64 (fun pushed =>
            emitWideStreams w stepK rest (d2 + 1 + pushed)
              (iD2 + 1 + pushed) (i64D2 + 1 + pushed)))
      if st.shift == 0 then afterShift d1 iD1 i64D1 idxVar
      else
        .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 st.shift)))
          (afterShift (d1 + 1) (iD1 + 1) (i64D1 + 1) (.var 0))
    match st.off? with
    | none => afterOff d iDepth i64Depth (.var i64Depth)
    | some off =>
      .let_ (op2 (.add i64) (.var i64Depth) (tArgShift d off))
        (afterOff (d + 1) (iDepth + 1) (i64Depth + 1) (.var 0))

/-- Wide-loop body for `w ∈ {32, 64}` and `1..8` constant-fill streams (`label 0` = wide,
`label 1` = bottom-tested scalar tail, `label 2` = shared exit), assuming `limit = bound - stepK`
is at `.var 0` of `GOuter'` and `bound` / `stores` are shifted into `GOuter'`. -/
@[expose] def mkMultiWideBody {rs : List Ty} (w : Nat) (isLt : Bool) (bound : Arg K (.bits w))
    (stores : List StoreSpec) (stepK : Nat) : TFlat rs :=
  let hMask : (Ty.bits w).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let bodyTrue : TFlat rs :=
    if w == 32 then
      .let_ (op1 (.zext 32 64) (.var 1))
        (emitWideStreams w stepK stores 3 2 0)
    else
      emitWideStreams w stepK stores 2 1 1
  .let_ (op2 (.cmp .ule (.bits w) .bool hMask) (.var 0) (.var 1))
    (.jnz (.var 0) bodyTrue
      (.let_ (op2 (.cmp cmpOp (.bits w) .bool hMask) (.var 1) (tArgShift 2 bound))
        (.jnz (.var 0)
          (.jump (ts := [.bits w]) 1 (.var 2, ()))
          (.jump (ts := [.bits w]) 2 (.var 2, ())))))

/-- All unordered pairs `(x, y)` with `x` preceding `y` in `xs`. -/
@[expose] def allIdxPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ allIdxPairs xs

/-- Emit runtime pairwise disjointness checks `(hi_a ≤u lo_b) || (hi_b ≤u lo_a)` over recorded
`(loLvl, hiLvl)` pairs; falls back to `jump 1 initArg` if any pair may overlap. -/
@[expose] def mkPairChecks {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w)) :
    List ((Nat × Nat) × (Nat × Nat)) → Nat → TFlat rs
  | [], d => .jump (ts := [.bits w]) 0 (tArgShift d initArg, ())
  | ((loA, hiA), (loB, hiB)) :: rest, d =>
    let hM : i64.mask = Ty.bool := rfl
    .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - 1 - hiA)) (.var (d - 1 - loB)))
      (.let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - hiB)) (.var (d - loA)))
        (.let_ (op2 (.or .bool) (.var 1) (.var 0))
          (.jnz (.var 0)
            (mkPairChecks w initArg rest (d + 3))
            (.jump (ts := [.bits w]) 1 (tArgShift (d + 3) initArg, ())))))

/-- Compute `[lo_a, hi_a)` bounds for each stream and check no-wrap (`lo_a ≤u hi_a`), then emit
pairwise disjointness checks. -/
@[expose] def mkStreamBounds {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w))
    (rem64Lvl init64Lvl : Nat) :
    List StoreSpec → Nat → List (Nat × Nat) → TFlat rs
  | [], d, ivs => mkPairChecks w initArg (allIdxPairs ivs) d
  | st :: rest, d, ivs =>
    let hM : i64.mask = Ty.bool := rfl
    let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
      let withScaled (d2 : Nat) (scaledVar : Arg K i64) : TFlat rs :=
        .let_ (op2 (.add i64) (tArgShift d2 st.base) scaledVar)
          (let loLvl := d2
           let d3 := d2 + 1
           let afterTot (d4 : Nat) (totVar : Arg K i64) : TFlat rs :=
             .let_ (op2 (.add i64) (.var (d4 - 1 - loLvl)) totVar)
               (let hiLvl := d4
                let d5 := d4 + 1
                .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d5 - 1 - loLvl)) (.var 0))
                  (.jnz (.var 0)
                    (mkStreamBounds w initArg rem64Lvl init64Lvl rest (d5 + 1)
                      ((loLvl, hiLvl) :: ivs))
                    (.jump (ts := [.bits w]) 1 (tArgShift (d5 + 1) initArg, ()))))
           if st.shift == 0 then afterTot d3 (.var (d3 - 1 - rem64Lvl))
           else
             .let_ (op2 (.shl i64) (.var (d3 - 1 - rem64Lvl)) (.imm (BitVec.ofNat 64 st.shift)))
               (afterTot (d3 + 1) (.var 0)))
      if st.shift == 0 then withScaled d1 idxVar
      else
        .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 st.shift)))
          (withScaled (d1 + 1) (.var 0))
    match st.off? with
    | none => withIdx d (.var (d - 1 - init64Lvl))
    | some off =>
      .let_ (op2 (.add i64) (.var (d - 1 - init64Lvl)) (tArgShift d off))
        (withIdx (d + 1) (.var 0))

/-- Compute runtime disjointness checks inside `.group wb` after `cmpOp`, `rem ≥u stepK`, and
`limit = bound - stepK` have pushed 4 outer locals (`rem` at `.var 2`); `stores` and `initArg` are
already shifted by 4. Passes to `label 0` (`wb`) or falls back to `label 1` (`doWhileBody`). -/
@[expose] def mkDisjointCheckAfterStep {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w))
    (stores : List StoreSpec) : TFlat rs :=
  let hM64 : i64.mask = Ty.bool := rfl
  if hw : w = 32 then
    .let_ (op1 (.zext 32 64) (.var 2))
      (.let_ (op1 (.zext 32 64) (tArgShift 1 (hw ▸ initArg)))
        (mkStreamBounds w initArg 0 1 stores 2 []))
  else if hw : w = 64 then
    .let_ (op2 (.cmp .ule i64 .bool hM64) (.var 2) (.imm (BitVec.ofNat 64 (2 ^ 60 - 1))))
      (.jnz (.var 0)
        (.let_ (op1 (.copy i64) (.var 3))
          (.let_ (op1 (.copy i64) (tArgShift 2 (show Arg K (.bits 64) from hw ▸ initArg)))
            (mkStreamBounds w initArg 1 2 stores 3 [])))
        (.jump (ts := [.bits w]) 1 (tArgShift 1 initArg, ())))
  else .jump (ts := [.bits w]) 1 (initArg, ())

/-- Compute `(stepK, ok)` for `stores` given `unrollN`: ensures `1 ≤ n64 ≤ 64` and
`n64 * (8 >>> s.shift) = stepK` for every stream `s ∈ stores`. -/
@[expose] def computeMultiStepK (unrollN : Nat) (stores : List StoreSpec) : Nat :=
  let minSh := stores.foldl (fun m s => min m s.shift) 3
  let maxSh := stores.foldl (fun m s => max m s.shift) 0
  let maxK64 := 8 >>> minSh
  let mult :=
    if stores.length ≤ 1 then min unrollN 64
    else if maxSh == minSh then min unrollN 4
    else 1
  mult * maxK64

/-! ## Order-preserving `U×` counted loop unrolling (`unrollCountedSingle`) -/

/-- Verify an inner join entry block `k1` only executes pure `.let_`s/loads/stores/`.jnz` and
jumps to local label `0` or outer loop label `targetL` (with `loopI + 1`). -/
@[expose] def checkJoinEntry0 (is32 : Bool) (env : Array SymExt) (targetL : Nat) {rs : List Ty} :
    TFlat rs → Bool
  | .let_ op k =>
    isTotalPureOp op.code &&
      checkJoinEntry0 is32 (env ++ (evalSymOpExt is32 env op).toArray) targetL k
  | .load _ _ k => checkJoinEntry0 is32 (env.push .other) targetL k
  | .store _ _ k => checkJoinEntry0 is32 env targetL k
  | .jnz _ t e => checkJoinEntry0 is32 env targetL t && checkJoinEntry0 is32 env targetL e
  | .jump (ts := ts) j args =>
    if j == 0 then true
    else if j == targetL then
      match ts, args with
      | [.bits w], (nextArg, ()) =>
        w == (if is32 then 32 else 64) && matchInc1Ext is32 (argToSym is32 env nextArg)
      | _, _ => false
    else false
  | _ => false

/-- Verify every exit of `tf` is a jump to loop label `targetL` passing `loopI + 1`, allowing
loads, stores, branches, and single-block acyclic join `.group`s. -/
@[expose]
def checkTrueArmCounted (is32 : Bool) (env : Array SymExt) (targetL : Nat) {rs : List Ty} :
    TFlat rs → Bool
  | .let_ op k =>
    isTotalPureOp op.code &&
      checkTrueArmCounted is32 (env ++ (evalSymOpExt is32 env op).toArray) targetL k
  | .load _ _ k => checkTrueArmCounted is32 (env.push .other) targetL k
  | .store _ _ k => checkTrueArmCounted is32 env targetL k
  | .jnz _ t e =>
    checkTrueArmCounted is32 env targetL t && checkTrueArmCounted is32 env targetL e
  | .jump (ts := ts) j args =>
    j == targetL &&
      match ts, args with
      | [.bits w], (nextArg, ()) =>
        w == (if is32 then 32 else 64) && matchInc1Ext is32 (argToSym is32 env nextArg)
      | _, _ => false
  | .group (sig := [ts1]) (.cons b1 .nil) k1 =>
    zpJumps 0 b1 == 0 &&
      checkTrueArmCounted is32 (env ++ (ts1.map fun _ => .other).toArray) (targetL + 1) b1 &&
      checkJoinEntry0 is32 env (targetL + 1) k1
  | _ => false

mutual
/-- Count jumps to `targetL` across `TFlat` (entering non-loop `.group`s). -/
@[expose] def countJumpTarget (targetL : Nat) {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k =>
    countJumpTarget targetL k
  | .jnz _ t e => countJumpTarget targetL t + countJumpTarget targetL e
  | .jump j _ => if j == targetL then 1 else 0
  | .group (sig := sig) bs k =>
    countJumpTargetB (targetL + sig.length) bs + countJumpTarget (targetL + sig.length) k
  | _ => 0

/-- Block-list companion of `countJumpTarget`. -/
@[expose] def countJumpTargetB (targetL : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countJumpTarget targetL b + countJumpTargetB targetL bs
end

/-- Match a counted loop body `(header + jnz cond trueArm falseArm)` with single exit
`jump 0 (loopI + 1)` in `trueArm`. -/
@[expose] def matchCountedBody (is32 : Bool) (env : Array SymExt) {rs : List Ty} :
    TFlat rs → Option FillBound
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchCountedBody is32 (env ++ (evalSymOpExt is32 env op).toArray) k
    else none
  | .jnz c t _ =>
    if countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t then
      match argToSym is32 env c with
      | .cmpU32 isLt bnd => if is32 then some (.b32 isLt bnd) else none
      | .cmpU64 isLt bnd => if !is32 then some (.b64 isLt bnd) else none
      | _ => none
    else none
  | _ => none

/-- Extract `header + trueArm` from a matched counted loop body, dropping the `.jnz` exit arm. -/
@[expose] def stripJnzTrue {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ op k => .let_ op (stripJnzTrue k)
  | .jnz _ t _ => t
  | tf => tf

/-- Extract `header + falseArm` from a matched counted loop body, keeping header pure lets. -/
@[expose] def stripJnzFalse {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ op k => .let_ op (stripJnzFalse k)
  | .jnz _ _ e => e
  | tf => tf

mutual
/-- Replace `jump targetL (nextArg, ())` across `tf` (including nested acyclic `.group`s) with
`nextBody` bound to `nextArg`. -/
@[expose] def inlineJumpTarget {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (targetL d : Nat) : TFlat rs → TFlat rs
  | .let_ (ts := ts) op k => .let_ op (inlineJumpTarget nextBody ivTy targetL (d + ts.length) k)
  | .roAddr sym k => .roAddr sym (inlineJumpTarget nextBody ivTy targetL (d + 1) k)
  | .fnAddr sym k => .fnAddr sym (inlineJumpTarget nextBody ivTy targetL (d + 1) k)
  | .load t a k => .load t a (inlineJumpTarget nextBody ivTy targetL (d + 1) k)
  | .store v a k => .store v a (inlineJumpTarget nextBody ivTy targetL d k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) args (inlineJumpTarget nextBody ivTy targetL (d + bs.length) k)
  | .callTable tbl bs idx args k =>
    .callTable tbl bs idx args (inlineJumpTarget nextBody ivTy targetL (d + bs.length) k)
  | .callInd fn bs args k =>
    .callInd fn bs args (inlineJumpTarget nextBody ivTy targetL (d + bs.length) k)
  | .stackalloc size align ts b k =>
    .stackalloc size align ts b (inlineJumpTarget nextBody ivTy targetL (d + ts.length) k)
  | .jnz c t e =>
    .jnz c (inlineJumpTarget nextBody ivTy targetL d t)
      (inlineJumpTarget nextBody ivTy targetL d e)
  | .jump (ts := ts) j args =>
    if j == targetL then
      if h : ts = [ivTy] then
        letBindTup (h ▸ args) 0 (shiftTFlat 1 (d + 1) (shiftLabelsTFlat 0 targetL nextBody))
      else .jump j args
    else .jump j args
  | .group (sig := sig) bs k =>
    .group (inlineJumpTargetB nextBody ivTy (targetL + sig.length) d bs)
      (inlineJumpTarget nextBody ivTy (targetL + sig.length) d k)
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt

/-- Block-list companion of `inlineJumpTarget`. -/
@[expose] def inlineJumpTargetB {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (targetL d : Nat) : {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (inlineJumpTarget nextBody ivTy targetL (d + ts.length) b)
      (inlineJumpTargetB nextBody ivTy targetL d bs)
end

/-- Chain `u` sequential inlined copies of `stepBody`, ending with `jump 0 (i_u, ())`. -/
@[expose] def mkUnrollChain {rs : List Ty} (stepBody : TFlat rs) (ivTy : Ty) : Nat → TFlat rs
  | 0 => .jump (ts := [ivTy]) 0 (.var 0, ())
  | u + 1 => inlineJumpTarget (mkUnrollChain stepBody ivTy u) ivTy 0 0 stepBody

/-- Convert a matched counted loop body (`i <u/≤u bound`) into a bottom-tested `do-while`
scalar tail body (`label 0` = loop self, `label 1` = shared exit join block). -/
@[expose] def mkDoWhileBody {rs : List Ty} (w : Nat) (isLt : Bool)
    (bound : Arg K (.bits w)) (body : TFlat rs) : TFlat rs :=
  let hMw : (Ty.bits w).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let stepBody := shiftLabelsTFlat 1 1 (stripJnzTrue body)
  let jumpOrExit : TFlat rs :=
    .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) (.var 0) (tArgShift 1 bound))
      (.jnz (.var 0)
        (.jump (ts := [.bits w]) 0 (.var 1, ()))
        (.jump (ts := [.bits w]) 1 (.var 1, ())))
  inlineJumpTarget jumpOrExit (.bits w) 0 0 stepBody

/-- Wrap `innerK` in `[exitBlk := stripJnzFalse body]` (`label 1`) and
`[doWhileBody := mkDoWhileBody ...]` (`label 0`). -/
@[expose] def mkDoWhileTail {rs : List Ty} (w : Nat) (isLt : Bool)
    (bound : Arg K (.bits w)) (body innerK : TFlat rs) : TFlat rs :=
  let exitBlk := stripJnzFalse body
  let doWhileBody := mkDoWhileBody w isLt bound body
  .group (sig := [[.bits w]]) (.cons exitBlk .nil)
    (.group (sig := [[.bits w]]) (.cons doWhileBody .nil) innerK)

/-- Build `u×`-unrolled loop body + bottom-tested scalar tail (`label 0` = do-while tail,
`label 1` = shared exit), precomputing `limit = bound - u` once outside the loop so the
`rem < u` edge enters the scalar tail directly without re-testing `c0 := (init < bound)`. -/
@[expose] def mkUnrollWrapper {rs : List Ty} (w : Nat) (isLt : Bool)
    (initArg bound : Arg K (.bits w)) (body : TFlat rs) (u : Nat) : TFlat rs :=
  let hMw : (Ty.bits w).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let stepBody := stripJnzTrue body
  let chain := .let_ (op1 (.copy (.bits w)) (.var 1))
    (shiftTFlat 1 6 (mkUnrollChain stepBody (.bits w) u))
  let wb : TFlat rs :=
    .let_ (op2 (.cmp .ule (.bits w) .bool hMw) (.var 0) (.var 1))
      (.jnz (.var 0) chain
        (.let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) (.var 1) (tArgShift 6 bound))
          (.jnz (.var 0)
            (.jump (ts := [.bits w]) 1 (.var 2, ()))
            (.jump (ts := [.bits w]) 2 (.var 2, ())))))
  let innerK : TFlat rs :=
    .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) initArg bound)
      (.jnz (.var 0)
        (.let_ (op2 (.sub (.bits w)) (tArgShift 1 bound) (tArgShift 1 initArg))
          (.let_ (op2 (.cmp .uge (.bits w) .bool hMw) (.var 0) (.imm (BitVec.ofNat w u)))
            (.jnz (.var 0)
              (.let_ (op2 (.sub (.bits w)) (tArgShift 3 bound) (.imm (BitVec.ofNat w u)))
                (.group (sig := [[.bits w]]) (.cons wb .nil)
                  (.jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ()))))
              (.jump (ts := [.bits w]) 0 (tArgShift 3 initArg, ())))))
        (.jump (ts := [.bits w]) 1 (tArgShift 1 initArg, ())))
  mkDoWhileTail w isLt bound body innerK

/-- Check if `tf` is the true arm of a `CopyWiden`-eligible 1-IV `u32`/`u64` copy loop (`1..4`
copy streams, plus optional constant `u32` poison store to `srcAddr` when single `u32` stream)
ending in `jump 0 (loopI + 1)`. -/
@[expose] def isCopyLikeTail (is32 : Bool) (env : Array SymExt)
    (loaded : Array (Option (Bool × Arg K i64 × Option (Arg K i64))))
    (nStreams : Nat) (singleU32Src? : Option (Arg K i64 × Option (Arg K i64)))
    (hasPoison : Bool) {rs : List Ty} : TFlat rs → Bool
  | .let_ (ts := ts) op k =>
    if isTotalPureOp op.code then
      let syms := (evalSymOpExt is32 env op).toArray
      let lds := match ts, op with
        | [_], ⟨.copy t, (a, ())⟩ =>
          if t == i32 || t == i64 then
            match a with
            | .var idx =>
              if idx < loaded.size then #[loaded[loaded.size - 1 - idx]!] else #[none]
            | .imm _ => #[none]
          else #[none]
        | _, _ => (ts.map fun _ => none).toArray
      isCopyLikeTail is32 (env ++ syms) (loaded ++ lds) nStreams singleU32Src? hasPoison k
    else false
  | .load t a k =>
    if hasPoison then false
    else if t == i32 then
      match matchAddrExt is32 2 (argToSym is32 env a) with
      | some addr =>
        isCopyLikeTail is32 (env.push .other) (loaded.push (some (false, addr)))
          nStreams singleU32Src? false k
      | none => false
    else if t == i64 then
      match matchAddrExt is32 3 (argToSym is32 env a) with
      | some addr =>
        isCopyLikeTail is32 (env.push .other) (loaded.push (some (true, addr)))
          nStreams singleU32Src? false k
      | none => false
    else false
  | .store (t := t) v a k =>
    if hasPoison then false
    else
      let poisonOk : Bool :=
        if t == i32 && nStreams == 1 then
          match singleU32Src?, argToSym is32 env v, matchAddrExt is32 2 (argToSym is32 env a) with
          | some srcAddr, .const32 _, some pAddr => pAddr == srcAddr
          | _, _, _ => false
        else false
      if poisonOk then
        isCopyLikeTail is32 env loaded nStreams singleU32Src? true k
      else match v with
        | .var idx =>
          if idx < loaded.size then
            match loaded[loaded.size - 1 - idx]! with
            | some (is64, srcAddr) =>
              if nStreams < 4 && t == (if is64 then i64 else i32) &&
                  (matchAddrExt is32 (if is64 then 3 else 2) (argToSym is32 env a)).isSome then
                let sSrc? := if nStreams == 0 && !is64 then some srcAddr else none
                isCopyLikeTail is32 env loaded (nStreams + 1) sSrc? false k
              else false
            | none => false
          else false
        | .imm _ => false
  | .jump (ts := [.bits w]) 0 (nextArg, ()) =>
    nStreams ≥ 1 && w == (if is32 then 32 else 64) && matchInc1Ext is32 (argToSym is32 env nextArg)
  | _ => false

/-- Check if `body` is a `CopyWiden`-eligible 1-IV `u32`/`u64` copy loop body. -/
@[expose] def isCopyLikeBody (is32 : Bool) (env : Array SymExt) {rs : List Ty} : TFlat rs → Bool
  | .let_ op k =>
    if isTotalPureOp op.code then
      isCopyLikeBody is32 (env ++ (evalSymOpExt is32 env op).toArray) k
    else false
  | .jnz c t _ =>
    match argToSym is32 env c with
    | .cmpU32 _ _ =>
      if is32 then isCopyLikeTail true env (Array.replicate env.size none) 0 none false t else false
    | .cmpU64 _ _ =>
      if !is32 then isCopyLikeTail false env (Array.replicate env.size none) 0 none false t
      else false
    | _ => false
  | _ => false

/-- True iff single-block group `(ts0, body, k)` is a `CopyWiden`-eligible 1-IV copy (or
copy+poison) loop that `ZeroPeel.unrollCountedSingle` / `peelSingle` must leave untouched for
`CopyWiden`. -/
@[expose] def isCopyLikeSingle {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) : Bool :=
  match ts0, k with
  | [.bits 32], .jump (ts := [.bits 32]) 0 _ => isCopyLikeBody true #[] body
  | [.bits 64], .jump (ts := [.bits 64]) 0 _ => isCopyLikeBody false #[] body
  | _, _ => false

/-- True iff operand `a` references a variable marked `true` in `tainted`. -/
@[expose] def argUsesTaint (tainted : Array Bool) {t : Ty} : Arg K t → Bool
  | .imm _ => false
  | .var idx => if idx < tainted.size then tainted[tainted.size - 1 - idx]! else false

/-- Tuple companion of `argUsesTaint`. -/
@[expose] def tupUsesTaint (tainted : Array Bool) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => false
  | _ :: _, (a, r) => argUsesTaint tainted a || tupUsesTaint tainted r

mutual
/-- Conservative intra-body taint check: returns `true` if any `.store` address depends
on an earlier `.load` result (directly or through `.let_`s). -/
@[expose] def hasIndirectStoreAux (tainted : Array Bool) {rs : List Ty} : TFlat rs → Bool
  | .let_ (ts := ts) op k =>
    let hasT := tupUsesTaint tainted op.args
    hasIndirectStoreAux (tainted ++ (ts.map fun _ => hasT).toArray) k
  | .load _ _ k => hasIndirectStoreAux (tainted.push true) k
  | .store _ a k => argUsesTaint tainted a || hasIndirectStoreAux tainted k
  | .call _ bs _ k _ => hasIndirectStoreAux (tainted ++ (bs.map fun _ => false).toArray) k
  | .jnz _ t e => hasIndirectStoreAux tainted t || hasIndirectStoreAux tainted e
  | .group bs k => hasIndirectStoreBAux tainted bs || hasIndirectStoreAux tainted k
  | _ => false

/-- Block-list companion of `hasIndirectStoreAux`. -/
@[expose] def hasIndirectStoreBAux (tainted : Array Bool) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons (ts := ts) b bs =>
    hasIndirectStoreAux (tainted ++ (ts.map fun _ => false).toArray) b ||
    hasIndirectStoreBAux tainted bs
end

/-- True iff `tf` contains any `.store` whose address depends on a `.load` within `tf`. -/
@[expose] def hasIndirectStore {rs : List Ty} (tf : TFlat rs) : Bool :=
  hasIndirectStoreAux #[] tf

/-- Maximum `zpSize (stripJnzTrue body)` eligible for `2×` unrolling of pure read-only
single-block counted loops (`!hasStore step`). -/
@[expose]
def unrollPureMaxSize : Nat := 16

/-- Attempt order-preserving `2×`/`4×` unrolling on a single-block counted loop `(body, k)`
(straight-line non-indirect store loops up to `zpSize ≤ 64`, pure read-only inner loops up to
`zpSize ≤ unrollPureMaxSize` at `2×`). -/
@[expose]
def unrollCountedSingle (unrollN : Nat) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) :
    Option (TFlat rs) :=
  if unrollN < 2 || unrollN > 64 then none
  else
    let step := stripJnzTrue body
    let fls := stripJnzFalse body
    let sz := zpSize step
    let hasSt := hasStore step
    if zpLoops step > 0 || zpJnz step > 0 || zpJumps 0 fls > 0 ||
        (hasSt && hasIndirectStore step) ||
        sz > (if hasSt then 64 else unrollPureMaxSize) then none
    else
      let u := if hasSt && sz ≤ 36 then min unrollN 4 else min unrollN 2
      if u < 2 then none
      else match ts0, k with
        | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
          match matchCountedBody true #[] body with
          | some (.b32 isLt bnd) => some (mkUnrollWrapper 32 isLt initArg bnd body u)
          | _ => none
        | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
          match matchCountedBody false #[] body with
          | some (.b64 isLt bnd) => some (mkUnrollWrapper 64 isLt initArg bnd body u)
          | _ => none
        | _, _ =>
          ZeroPeelUnroll2.unrollCounted2Single unrollN sz (zpLoops step) (zpJnz step)
            (zpJumps 0 fls) hasSt (hasIndirectStore step) ts0 body k

mutual
/-- Remove dead label `dl` (`zpJumps dl tf == 0`) by decrementing every label index `j > dl`. -/
@[expose] def unshiftLabelsTFlat (dl : Nat) {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ op k => .let_ op (unshiftLabelsTFlat dl k)
  | .roAddr sym k => .roAddr sym (unshiftLabelsTFlat dl k)
  | .fnAddr sym k => .fnAddr sym (unshiftLabelsTFlat dl k)
  | .load t a k => .load t a (unshiftLabelsTFlat dl k)
  | .store v a k => .store v a (unshiftLabelsTFlat dl k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) args (unshiftLabelsTFlat dl k)
  | .callTable tbl bs idx args k => .callTable tbl bs idx args (unshiftLabelsTFlat dl k)
  | .callInd fn bs args k => .callInd fn bs args (unshiftLabelsTFlat dl k)
  | .stackalloc size align ts b k => .stackalloc size align ts b (unshiftLabelsTFlat dl k)
  | .jnz c t e => .jnz c (unshiftLabelsTFlat dl t) (unshiftLabelsTFlat dl e)
  | .jump j args => .jump (if j > dl then j - 1 else j) args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group (sig := sig) bs k =>
    .group (unshiftLabelsTBlocks (dl + sig.length) bs)
      (unshiftLabelsTFlat (dl + sig.length) k)

/-- Block-list companion of `unshiftLabelsTFlat`. -/
@[expose] def unshiftLabelsTBlocks (dl : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (unshiftLabelsTFlat dl b) (unshiftLabelsTBlocks dl bs)
end

/-! ## Constant-trip full loop unrolling (`constUnrollSingle`) -/

/-- Compile-time constant scalar assignment aligned with local `TFlat` bindings. -/
abbrev ConstEnv := Array (Option ((t : Ty) × Val t))

/-- Look up a compile-time constant scalar value for `a` against `env`. -/
@[expose] def resolveConstVal (env : ConstEnv) : {t : Ty} → Arg K t → Option (Val t)
  | _, .imm v => some v
  | t, .var idx =>
    if idx < env.size then
      match env[env.size - 1 - idx]! with
      | some entry => if h : entry.1 = t then some (h ▸ entry.2) else none
      | none => none
    else none

/-- Fold a binary `i32`/`i64` constant op if both operands resolve in `env`. -/
@[expose] def evalConstBitsBin (env : ConstEnv) (t : Ty) (args : Tup (Arg K) [t, t])
    (f32 : BitVec 32 → BitVec 32 → BitVec 32) (f64 : BitVec 64 → BitVec 64 → BitVec 64) :
    Option ((t : Ty) × Val t) :=
  if h : t = i32 then
    let (a, b, ()) := h ▸ args
    match resolveConstVal env a, resolveConstVal env b with
    | some va, some vb => some ⟨i32, f32 va vb⟩
    | _, _ => none
  else if h : t = i64 then
    let (a, b, ()) := h ▸ args
    match resolveConstVal env a, resolveConstVal env b with
    | some va, some vb => some ⟨i64, f64 va vb⟩
    | _, _ => none
  else none

/-- Constant-fold single-result `i32`/`i64` `.copy`, `.add`, `.sub` instructions. -/
@[expose] def evalConstOp1 (env : ConstEnv) {ts : List Ty} (op : Op K ts) :
    Option ((t : Ty) × Val t) :=
  let ⟨code, args⟩ := op
  match code with
  | .copy t => (resolveConstVal env args.1).map fun v => ⟨t, v⟩
  | .add t => evalConstBitsBin env t args (· + ·) (· + ·)
  | .sub t => evalConstBitsBin env t args (· - ·) (· - ·)
  | _ => none

/-- Abstractly evaluate `op` to a list of optional typed constant values aligned with `ts`. -/
@[expose] def evalConstOp (env : ConstEnv) {ts : List Ty} (op : Op K ts) :
    List (Option ((t : Ty) × Val t)) :=
  match ts, evalConstOp1 env op with
  | [_], some r => [some r]
  | _, _ => ts.map fun _ => none

/-- Compute exact non-wrapping constant loop trip count (`none` if 0 trips or `.ule` wrap). -/
@[expose] def constTripCount? (w : Nat) (isLt : Bool) (initVal bndVal : BitVec w) :
    Option Nat :=
  if isLt then
    if initVal.toNat < bndVal.toNat then some (bndVal.toNat - initVal.toNat) else none
  else
    if initVal.toNat ≤ bndVal.toNat && bndVal.toNat + 1 < 2 ^ w then
      some (bndVal.toNat - initVal.toNat + 1)
    else none

/-- Chain `u` sequential inlined copies of `stepBody`, ending with `exitBody`. -/
@[expose] def mkConstUnrollChain {rs : List Ty} (stepBody exitBody : TFlat rs) (ivTy : Ty) :
    Nat → TFlat rs
  | 0 => exitBody
  | u + 1 => inlineJumpTarget (mkConstUnrollChain stepBody exitBody ivTy u) ivTy 0 0 stepBody

/-- Build straight-line unrolled code for a constant-trip counted loop of width `w`. -/
@[expose] def constUnrollArm (cfg : ZeroPeelConfig) (constEnv : ConstEnv) {rs : List Ty}
    (w : Nat) (isLt : Bool) (initArg bnd : Arg K (.bits w)) (body : TFlat rs) :
    Option (TFlat rs) :=
  let step := stripJnzTrue body
  let sz := zpSize step
  let fls := stripJnzFalse body
  match resolveConstVal constEnv initArg, bnd with
  | some initVal, .imm bndVal =>
    match constTripCount? w isLt initVal bndVal with
    | some trip =>
      if 1 ≤ trip && trip ≤ cfg.constUnrollMaxTrip && trip * sz ≤ cfg.constUnrollBudget then
        let exitBody := unshiftLabelsTFlat 0 fls
        some (letBindTup (ts := [.bits w]) (.imm initVal, ()) 0
          (mkConstUnrollChain step exitBody (.bits w) trip))
      else none
    | none => none
  | _, _ => none

/-- Attempt full constant-trip unrolling (`1 ≤ trip ≤ cfg.constUnrollMaxTrip`) of a single-block
counted loop `(body, k)` into straight-line code with no loop wrapper. -/
@[expose] def constUnrollSingle (cfg : ZeroPeelConfig) (constEnv : ConstEnv) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if cfg.unrollN == 0 || cfg.constUnrollMaxTrip == 0 ||
      cfg.constUnrollMaxBody == 0 || cfg.constUnrollBudget == 0 then none
  else
    let step := stripJnzTrue body
    let fls := stripJnzFalse body
    if zpLoops step > 0 || zpSize step > cfg.constUnrollMaxBody || zpJumps 0 fls > 0 then none
    else match ts0, k with
      | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
        match matchCountedBody true #[] body with
        | some (.b32 isLt bnd) => constUnrollArm cfg constEnv 32 isLt initArg bnd body
        | _ => none
      | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
        match matchCountedBody false #[] body with
        | some (.b64 isLt bnd) => constUnrollArm cfg constEnv 64 isLt initArg bnd body
        | _ => none
      | _, _ => none

/-! ## Switch-prefix head peeling & tail IV specialization (`tryPeelSwitchPrefix`) -/

/-- Statically evaluate a comparison between `loopI` (known `lo ≤ loopI.toNat`) and constant `c`. -/
@[expose] def evalCmpIvGe (o : CmpOp) (lo c : Nat) (ivOnLeft : Bool) : Option Bool :=
  match o, ivOnLeft with
  | .eq, _ => if c < lo then some false else none
  | .ne, _ => if c < lo then some true else none
  | .ult, true | .ugt, false => if c ≤ lo then some false else none
  | .ule, true | .uge, false => if c < lo then some false else none
  | .ugt, true | .ult, false => if c < lo then some true else none
  | .uge, true | .ule, false => if c ≤ lo then some true else none
  | _, _ => none

/-- Specialize a bitvector comparison against an immediate when `lo ≤ loopI.toNat`. -/
@[expose] def specCmpOpBits (w lo d w' : Nat) (o : CmpOp) (a b : Arg K (.bits w')) :
    Op K [.bool] :=
  if w' == w then
    let res? : Option Bool :=
      match a, b with
      | .var i, .imm c => if i == d then evalCmpIvGe o lo c.toNat true else none
      | .imm c, .var i => if i == d then evalCmpIvGe o lo c.toNat false else none
      | _, _ => none
    match res? with
    | some bv => ⟨.copy .bool, (.imm bv, ())⟩
    | none => ⟨.cmp o (.bits w') .bool rfl, (a, b, ())⟩
  else ⟨.cmp o (.bits w') .bool rfl, (a, b, ())⟩

/-- Replace a comparison of `loopI` (at var index `d`, known `lo ≤ loopI.toNat`) against an
immediate with a constant `.copy .bool (.imm bv)` when statically determined. -/
@[expose] def specCmpOp (w lo d : Nat) {ts : List Ty} (op : Op K ts) : Op K ts :=
  let ⟨code, args⟩ := op
  match code, args with
  | .cmp o tc m hm, args =>
    match tc, hm, args with
    | .bits w', hm, (a, b, ()) => hm.symm ▸ specCmpOpBits w lo d w' o a b
    | tc, hm, args => ⟨.cmp o tc m hm, args⟩
  | code, args => ⟨code, args⟩

mutual
/-- Specialize comparisons on `loopI` (at var index `d`, known `lo ≤ loopI.toNat`) to constants. -/
@[expose] def specIvGeConst (w lo : Nat) {rs : List Ty} (d : Nat) : TFlat rs → TFlat rs
  | .let_ (ts := ts) op k =>
    .let_ (specCmpOp w lo d op) (specIvGeConst w lo (d + ts.length) k)
  | .roAddr sym k => .roAddr sym (specIvGeConst w lo (d + 1) k)
  | .fnAddr sym k => .fnAddr sym (specIvGeConst w lo (d + 1) k)
  | .load t a k => .load t a (specIvGeConst w lo (d + 1) k)
  | .store v a k => .store v a (specIvGeConst w lo d k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) args (specIvGeConst w lo (d + bs.length) k)
  | .callTable tbl bs idx args k =>
    .callTable tbl bs idx args (specIvGeConst w lo (d + bs.length) k)
  | .callInd fn bs args k =>
    .callInd fn bs args (specIvGeConst w lo (d + bs.length) k)
  | .stackalloc size align ts b k =>
    .stackalloc size align ts (specIvGeConst w lo (d + 1) b) (specIvGeConst w lo (d + ts.length) k)
  | .jnz c t e => .jnz c (specIvGeConst w lo d t) (specIvGeConst w lo d e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bs k => .group (specIvGeConstB w lo d bs) (specIvGeConst w lo d k)

/-- Block-list companion of `specIvGeConst`. -/
@[expose] def specIvGeConstB (w lo : Nat) {rs : List Ty} (d : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (specIvGeConst w lo (d + ts.length) b) (specIvGeConstB w lo d bs)
end

/-- Replace the loop-exit `.jnz` false arm of a matched counted loop body with
`.jump exitL (.var d, ())` targeting a shared exit join block parameterized by `loopI`. -/
@[expose] def replaceJnzFalseWithExit {rs : List Ty} (ivTy : Ty) (exitL : Nat) :
    Nat → TFlat rs → TFlat rs
  | d, .let_ (ts := ts) op k =>
    .let_ op (replaceJnzFalseWithExit ivTy exitL (d + ts.length) k)
  | d, .jnz c t _ => .jnz c t (.jump (ts := [ivTy]) exitL (.var d, ()))
  | _, tf => tf

/-- Chain `k` peeled iterations of `bodyWithExit` (each testing the loop guard and jumping to
shared exit label `1` on exit), ending with `.jump 0 (.var 0, ())` into the specialized tail
loop. -/
@[expose] def mkPeelPrefixChain {rs : List Ty} (bodyWithExit : TFlat rs) (ivTy : Ty) :
    Nat → TFlat rs
  | 0 => .jump (ts := [ivTy]) 0 (.var 0, ())
  | k + 1 => inlineJumpTarget (mkPeelPrefixChain bodyWithExit ivTy k) ivTy 0 0 bodyWithExit

mutual
/-- Scan `tf` (with `loopI` of width `w` at var index `d`) for comparisons of `loopI` against
constants `c ∈ [initNat, initNat + maxK)`, returning `(hitCount, maxRequiredLo)`. -/
@[expose] def scanIvCmp (w initNat maxK : Nat) {rs : List Ty} (d : Nat) : TFlat rs → Nat × Nat
  | .let_ (ts := ts) op k =>
    let cur : Option Nat :=
      match ts, op with
      | [.bool], ⟨.cmp o (.bits w') .bool _, (a, b, ())⟩ =>
        if w' == w then
          let check (c : Nat) (ivLeft : Bool) : Option Nat :=
            if initNat ≤ c && c < initNat + maxK then
              match o, ivLeft with
              | .eq, _ | .ne, _ => some (c + 1)
              | .ult, true | .ugt, false => if initNat < c then some c else none
              | .ule, true | .uge, false => some (c + 1)
              | .ugt, true | .ult, false => some (c + 1)
              | .uge, true | .ule, false => if initNat < c then some c else none
              | _, _ => none
            else none
          match a, b with
          | .var i, .imm c => if i == d then check c.toNat true else none
          | .imm c, .var i => if i == d then check c.toNat false else none
          | _, _ => none
        else none
      | _, _ => none
    let (hits, mx) := scanIvCmp w initNat maxK (d + ts.length) k
    match cur with
    | some lo => (hits + 1, max mx lo)
    | none => (hits, mx)
  | .roAddr _ k | .fnAddr _ k => scanIvCmp w initNat maxK (d + 1) k
  | .load _ _ k => scanIvCmp w initNat maxK (d + 1) k
  | .store _ _ k => scanIvCmp w initNat maxK d k
  | .call _ bs _ k _ | .callTable _ bs _ _ k | .callInd _ bs _ k =>
    scanIvCmp w initNat maxK (d + bs.length) k
  | .stackalloc _ _ ts b k =>
    let (h1, m1) := scanIvCmp w initNat maxK (d + 1) b
    let (h2, m2) := scanIvCmp w initNat maxK (d + ts.length) k
    (h1 + h2, max m1 m2)
  | .jnz _ t e =>
    let (h1, m1) := scanIvCmp w initNat maxK d t
    let (h2, m2) := scanIvCmp w initNat maxK d e
    (h1 + h2, max m1 m2)
  | .group bs k =>
    let (h1, m1) := scanIvCmpB w initNat maxK d bs
    let (h2, m2) := scanIvCmp w initNat maxK d k
    (h1 + h2, max m1 m2)
  | _ => (0, 0)

/-- Block-list companion of `scanIvCmp`. -/
@[expose] def scanIvCmpB (w initNat maxK : Nat) {rs : List Ty} (d : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat × Nat
  | _, .nil => (0, 0)
  | _, .cons (ts := ts) b bs =>
    let (h1, m1) := scanIvCmp w initNat maxK (d + ts.length) b
    let (h2, m2) := scanIvCmpB w initNat maxK d bs
    (h1 + h2, max m1 m2)
end

/-- Extract `(headerDepth, trueArm)` from a matched counted loop body. -/
@[expose] def getJnzTrueWithDepth {rs : List Ty} : Nat → TFlat rs → Option (Nat × TFlat rs)
  | d, .let_ (ts := ts) _ k => getJnzTrueWithDepth (d + ts.length) k
  | d, .jnz _ t _ => some (d, t)
  | _, _ => none

/-- Width-polymorphic worker for `tryPeelSwitchPrefix`. -/
@[expose] def tryPeelSwitchPrefixArm (cfg : ZeroPeelConfig) (constEnv : ConstEnv) {rs : List Ty}
    (w : Nat) (initArg : Arg K (.bits w)) (body : TFlat rs) : Option (TFlat rs) :=
  let step := stripJnzTrue body
  let sz := zpSize step
  match resolveConstVal constEnv initArg, getJnzTrueWithDepth 0 body with
  | some initVal, some (dHdr, tArm) =>
    let (hits, maxLo) := scanIvCmp w initVal.toNat cfg.switchPeelMax dHdr tArm
    let peelK := maxLo - initVal.toNat
    if hits ≥ 2 && 2 ≤ peelK && peelK ≤ cfg.switchPeelMax &&
        initVal.toNat + peelK < 2 ^ w && peelK * sz ≤ 320 then
      let exitBlk := stripJnzFalse body
      let bodyExit := replaceJnzFalseWithExit (.bits w) 1 0 body
      let tailBody := specIvGeConst w maxLo 0 bodyExit
      let peeledEntry :=
        letBindTup (ts := [.bits w]) (.imm initVal, ()) 0
          (mkPeelPrefixChain bodyExit (.bits w) peelK)
      some (.group (sig := [[.bits w]]) (.cons exitBlk .nil)
        (.group (sig := [[.bits w]]) (.cons tailBody .nil) peeledEntry))
    else none
  | _, _ => none

/-- Peel `K` (`2 ≤ K ≤ cfg.switchPeelMax`) head iterations of a constant-IV strict-`<u`
(`isLt = true`) counted loop containing a multi-case switch on `loopI`, sharing a single exit
join block (`stripJnzFalse body`) and specializing the tail loop (`loopI ≥ initVal + K`) via
`specIvGeConst`. -/
@[expose] def tryPeelSwitchPrefix (cfg : ZeroPeelConfig) (constEnv : ConstEnv) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if cfg.peelBudget == 0 || cfg.switchPeelMax < 2 then none
  else
    let step := stripJnzTrue body
    let fls := stripJnzFalse body
    if zpLoops step > 0 || zpJnz step < 2 || zpSize step > 64 || zpJumps 0 fls > 0 then none
    else match ts0, k with
      | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
        match matchCountedBody true #[] body with
        | some (.b32 true _) => tryPeelSwitchPrefixArm cfg constEnv 32 initArg body
        | _ => none
      | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
        match matchCountedBody false #[] body with
        | some (.b64 true _) => tryPeelSwitchPrefixArm cfg constEnv 64 initArg body
        | _ => none
      | _, _ => none

/-! ## Bounded-step unrolling with shared exit join (`unrollBoundedStep`, 1–4B LEB128 fast path) -/

/-- Lightweight symbolic tag for recognizing bounded-step backedges (`sh += C; sh <u M`). -/
inductive StepSym
  | paramAdd (pIdx : Nat) (stepC : Nat)
  | cmpLtBound (pIdx : Nat) (stepC : Nat) (bndM : Nat) (isLe : Bool)
  | other
  deriving Inhabited

/-- Look up a symbolic tag at de Bruijn index `idx` relative to `env`. -/
@[expose] def lookupStepSym (env : Array StepSym) (idx : Nat) : StepSym :=
  if idx < env.size then env[env.size - 1 - idx]! else .other

/-- Convert local de Bruijn index `idx` at depth `d` into loop param index `0 .. nParams-1`. -/
@[expose] def argToParamIdx (nParams d idx : Nat) : Option Nat :=
  if d ≥ nParams && d - nParams ≤ idx && idx < d then
    some (nParams - 1 - (idx - (d - nParams)))
  else none

/-- Abstractly evaluate `op` for bounded-step detection (`param + imm`, `step <u imm`). -/
@[expose] def evalStepSymOp (nParams d : Nat) (env : Array StepSym) {ts : List Ty}
    (op : Op K ts) : List StepSym :=
  match ts, op with
  | [.bits 64], ⟨.add (.bits 64), (a, b, ())⟩ =>
    let r :=
      match a, b with
      | .var i, .imm c => (argToParamIdx nParams d i).map fun p => StepSym.paramAdd p c.toNat
      | .imm c, .var i => (argToParamIdx nParams d i).map fun p => StepSym.paramAdd p c.toNat
      | _, _ => none
    [r.getD .other]
  | [.bool], ⟨.cmp o (.bits 64) .bool _, (a, b, ())⟩ =>
    let check (s : StepSym) (m : Nat) (isLe : Bool) : Option StepSym :=
      match s with
      | .paramAdd p c => some (.cmpLtBound p c m isLe)
      | _ => none
    let r :=
      match o, a, b with
      | .ult, .var i, .imm m => check (lookupStepSym env i) m.toNat false
      | .ugt, .imm m, .var i => check (lookupStepSym env i) m.toNat false
      | .ule, .var i, .imm m => check (lookupStepSym env i) m.toNat true
      | .uge, .imm m, .var i => check (lookupStepSym env i) m.toNat true
      | _, _, _ => none
    [r.getD .other]
  | _, _ => ts.map fun _ => .other

/-- Extract the `n`-th operand (0-based) from an argument tuple. -/
@[expose] def getTupArgAt : {ts : List Ty} → Tup (Arg K) ts → Nat → Option ((t : Ty) × Arg K t)
  | [], (), _ => none
  | t :: _, (a, _), 0 => some ⟨t, a⟩
  | _ :: _, (_, r), n + 1 => getTupArgAt r n

/-- Heuristic scan along the unique backedge spine for `sh2 = sh + C; sh2 <u/≤u M; jnz`. -/
@[expose] def findBoundedStep {rs : List Ty} (nParams d : Nat) (env : Array StepSym) :
    TFlat rs → Option (Nat × Nat × Nat × Bool)
  | .let_ (ts := ts) op k =>
    findBoundedStep nParams (d + ts.length) (env ++ (evalStepSymOp nParams d env op).toArray) k
  | .load _ _ k => findBoundedStep nParams (d + 1) (env.push .other) k
  | .store _ _ k => findBoundedStep nParams d env k
  | .jnz c t e =>
    let stepMatch : Option (Nat × Nat × Nat × Bool) :=
      match c with
      | .var ci =>
        match lookupStepSym env ci, t with
        | .cmpLtBound pIdx stepC bndM isLe, .jump 0 backArgs =>
          if zpJumps 0 e == 0 && stepC > 0 then
            match getTupArgAt backArgs pIdx with
            | some ⟨.bits 64, .var bi⟩ =>
              match lookupStepSym env bi with
              | .paramAdd p2 c2 =>
                if p2 == pIdx && c2 == stepC then some (pIdx, stepC, bndM, isLe) else none
              | _ => none
            | _ => none
          else none
        | _, _ => none
      | _ => none
    match stepMatch with
    | some r => some r
    | none =>
      if zpJumps 0 t == 1 && zpJumps 0 e == 0 then findBoundedStep nParams d env t
      else if zpJumps 0 e == 1 && zpJumps 0 t == 0 then findBoundedStep nParams d env e
      else none
  | _ => none

/-- Remap a variable at depth `extra` inside an outlined join block with loop-local span `span`
and 2 captured `i64` variables `i0, i1 < span` (`i0` -> param 0 = index `extra + 1`,
`i1` -> param 1 = index `extra`, outer vars `≥ extra + span` ->
`extra + 2 + (idx - extra - span)`). -/
@[expose] def remapArg2 (span i0 i1 extra : Nat) : {t : Ty} → Arg K t → Option (Arg K t)
  | _, .imm v => some (.imm v)
  | t, .var idx =>
    if idx < extra then some (.var idx)
    else
      let rel := idx - extra
      if rel < span then
        if t == i64 then
          if rel == i0 then some (.var (extra + 1))
          else if rel == i1 then some (.var extra)
          else none
        else none
      else
        some (.var (extra + 2 + (rel - span)))

/-- Tuple companion of `remapArg2`. -/
@[expose] def remapTup2 (span i0 i1 extra : Nat) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg K) ts)
  | [], () => some ()
  | _ :: _, (a, rest) =>
    match remapArg2 span i0 i1 extra a, remapTup2 span i0 i1 extra rest with
    | some a', some rest' => some (a', rest')
    | _, _ => none

mutual
/-- Remap free loop-local variables in `tf` (with `span` loop locals) into a 2-param `[i64, i64]`
outlined join block. -/
@[expose] def remapTFlat2 (span i0 i1 : Nat) {rs : List Ty} (extra : Nat) :
    TFlat rs → Option (TFlat rs)
  | .let_ (ts := ts) op k =>
    match remapTup2 span i0 i1 extra op.args, remapTFlat2 span i0 i1 (extra + ts.length) k with
    | some args', some k' => some (.let_ ⟨op.code, args'⟩ k')
    | _, _ => none
  | .roAddr sym k => (remapTFlat2 span i0 i1 (extra + 1) k).map (.roAddr sym)
  | .fnAddr sym k => (remapTFlat2 span i0 i1 (extra + 1) k).map (.fnAddr sym)
  | .load t a k =>
    match remapArg2 span i0 i1 extra a, remapTFlat2 span i0 i1 (extra + 1) k with
    | some a', some k' => some (.load t a' k')
    | _, _ => none
  | .store v a k =>
    match remapArg2 span i0 i1 extra v, remapArg2 span i0 i1 extra a,
        remapTFlat2 span i0 i1 extra k with
    | some v', some a', some k' => some (.store v' a' k')
    | _, _, _ => none
  | .call f bs (hint := h) args k =>
    match remapTup2 span i0 i1 extra args, remapTFlat2 span i0 i1 (extra + bs.length) k with
    | some args', some k' => some (.call f bs (hint := h) args' k')
    | _, _ => none
  | .callTable tbl bs idx args k =>
    match remapArg2 span i0 i1 extra idx, remapTup2 span i0 i1 extra args,
        remapTFlat2 span i0 i1 (extra + bs.length) k with
    | some idx', some args', some k' => some (.callTable tbl bs idx' args' k')
    | _, _, _ => none
  | .callInd fn bs args k =>
    match remapArg2 span i0 i1 extra fn, remapTup2 span i0 i1 extra args,
        remapTFlat2 span i0 i1 (extra + bs.length) k with
    | some fn', some args', some k' => some (.callInd fn' bs args' k')
    | _, _, _ => none
  | .stackalloc size align ts b k =>
    match remapTFlat2 span i0 i1 (extra + 1) b, remapTFlat2 span i0 i1 (extra + ts.length) k with
    | some b', some k' => some (.stackalloc size align ts b' k')
    | _, _ => none
  | .jnz c t e =>
    match remapArg2 span i0 i1 extra c, remapTFlat2 span i0 i1 extra t,
        remapTFlat2 span i0 i1 extra e with
    | some c', some t', some e' => some (.jnz c' t' e')
    | _, _, _ => none
  | .jump j args =>
    (remapTup2 span i0 i1 extra args).map (.jump j)
  | .ret vs => (remapTup2 span i0 i1 extra vs).map .ret
  | .exit f args => (remapTup2 span i0 i1 extra args).map (.exit f)
  | .hlt => some .hlt
  | .group bs k =>
    match remapTBlocks2 span i0 i1 extra bs, remapTFlat2 span i0 i1 extra k with
    | some bs', some k' => some (.group bs' k')
    | _, _ => none

/-- Block-list companion of `remapTFlat2`. -/
@[expose] def remapTBlocks2 (span i0 i1 : Nat) {rs : List Ty} (extra : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Option (TBlocks rs sig)
  | _, .nil => some .nil
  | _, .cons (ts := ts) b bs =>
    match remapTFlat2 span i0 i1 (extra + ts.length) b, remapTBlocks2 span i0 i1 extra bs with
    | some b', some bs' => some (.cons b' bs')
    | _, _ => none
end

/-- Heuristic scan collecting free loop-local variable indices in `[extra, extra + span)`. -/
@[expose] def collectFreeArg (extra span : Nat) {t : Ty} (a : Arg K t)
    (acc : List (Nat × Ty)) : List (Nat × Ty) :=
  match a with
  | .imm _ => acc
  | .var idx =>
    if extra ≤ idx && idx < extra + span then
      let rel := idx - extra
      if acc.any (fun p => p.1 == rel) then acc else (rel, t) :: acc
    else acc

/-- Tuple companion of `collectFreeArg`. -/
@[expose] def collectFreeTup (extra span : Nat) :
    {ts : List Ty} → Tup (Arg K) ts → List (Nat × Ty) → List (Nat × Ty)
  | [], (), acc => acc
  | _ :: _, (a, rest), acc => collectFreeTup extra span rest (collectFreeArg extra span a acc)

mutual
/-- Collect distinct free loop-local variables referenced by `tf` (up to `span`). -/
@[expose] def collectFreeLocal (span : Nat) {rs : List Ty} (extra : Nat) :
    TFlat rs → List (Nat × Ty) → List (Nat × Ty)
  | .let_ (ts := ts) op k, acc =>
    collectFreeLocal span (extra + ts.length) k (collectFreeTup extra span op.args acc)
  | .roAddr _ k, acc | .fnAddr _ k, acc => collectFreeLocal span (extra + 1) k acc
  | .load _ a k, acc =>
    collectFreeLocal span (extra + 1) k (collectFreeArg extra span a acc)
  | .store v a k, acc =>
    collectFreeLocal span extra k
      (collectFreeArg extra span a (collectFreeArg extra span v acc))
  | .call _ bs args k _, acc =>
    collectFreeLocal span (extra + bs.length) k (collectFreeTup extra span args acc)
  | .callTable _ bs idx args k, acc =>
    collectFreeLocal span (extra + bs.length) k
      (collectFreeArg extra span idx (collectFreeTup extra span args acc))
  | .callInd fn bs args k, acc =>
    collectFreeLocal span (extra + bs.length) k
      (collectFreeArg extra span fn (collectFreeTup extra span args acc))
  | .stackalloc _ _ ts b k, acc =>
    collectFreeLocal span (extra + ts.length) k (collectFreeLocal span (extra + 1) b acc)
  | .jnz c t e, acc =>
    collectFreeLocal span extra e
      (collectFreeLocal span extra t (collectFreeArg extra span c acc))
  | .jump _ args, acc => collectFreeTup extra span args acc
  | .ret vs, acc => collectFreeTup extra span vs acc
  | .exit _ args, acc => collectFreeTup extra span args acc
  | .hlt, acc => acc
  | .group bs k, acc =>
    collectFreeLocal span extra k (collectFreeLocalB span extra bs acc)

/-- Block-list companion of `collectFreeLocal`. -/
@[expose] def collectFreeLocalB (span : Nat) {rs : List Ty} (extra : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → List (Nat × Ty) → List (Nat × Ty)
  | _, .nil, acc => acc
  | _, .cons (ts := ts) b bs, acc =>
    collectFreeLocalB span extra bs (collectFreeLocal span (extra + ts.length) b acc)
end

/-- Find the first `i64` index in `localTys` (for padding 0-free-var continuations). -/
@[expose] def firstI64Idx : Nat → List Ty → Option Nat
  | _, [] => none
  | i, t :: rest => if t == i64 then some i else firstI64Idx (i + 1) rest

/-- Pick `(i0, i1)` covering the free loop-local `i64` variables of `e`. -/
@[expose] def pickTwoI64Locals {rs : List Ty} (localTys : List Ty) (e : TFlat rs) :
    Option (Nat × Nat) :=
  match collectFreeLocal localTys.length 0 e [] with
  | [] => (firstI64Idx 0 localTys).map fun i => (i, i)
  | [(i0, t0)] => if t0 == i64 then some (i0, i0) else none
  | [(i0, t0), (i1, t1)] => if t0 == i64 && t1 == i64 then some (i0, i1) else none
  | _ => none

/-- Walk the unique backedge spine of `body` tracking `localTys`, outlining the first large
non-backedge exit continuation (`zpSize e > 2`, `zpJumps 0 e == 0`) with `≤ 2` `i64` free locals
into a `[i64, i64]` join block (`label 1`) and shifting outer labels `≥ 1` along the skeleton. -/
@[expose] def outlineSpine {rs : List Ty} (localTys : List Ty) :
    TFlat rs → Option (TFlat rs × TFlat rs)
  | .let_ (ts := ts) op k =>
    (outlineSpine (pushTypes ts localTys) k).map fun (doneBlk, k') => (doneBlk, .let_ op k')
  | .load t a k =>
    (outlineSpine (t :: localTys) k).map fun (doneBlk, k') => (doneBlk, .load t a k')
  | .store v a k =>
    (outlineSpine localTys k).map fun (doneBlk, k') => (doneBlk, .store v a k')
  | .jnz c t e =>
    if zpJumps 0 t == 1 && zpJumps 0 e == 0 then
      if zpSize e > 2 then
        match pickTwoI64Locals localTys e with
        | some (i0, i1) =>
          if checkArg localTys i64 (.var i0) && checkArg localTys i64 (.var i1) then
            match remapTFlat2 localTys.length i0 i1 0 e with
            | some doneBlk =>
              some (doneBlk, .jnz c (shiftLabelsTFlat 1 1 t)
                (.jump (ts := [i64, i64]) 1 (.var i0, .var i1, ())))
            | none => none
          else none
        | none => none
      else
        (outlineSpine localTys t).map fun (doneBlk, t') =>
          (doneBlk, .jnz c t' (shiftLabelsTFlat 1 1 e))
    else if zpJumps 0 e == 1 && zpJumps 0 t == 0 then
      if zpSize t > 2 then
        match pickTwoI64Locals localTys t with
        | some (i0, i1) =>
          if checkArg localTys i64 (.var i0) && checkArg localTys i64 (.var i1) then
            match remapTFlat2 localTys.length i0 i1 0 t with
            | some doneBlk =>
              some (doneBlk, .jnz c (.jump (ts := [i64, i64]) 1 (.var i0, .var i1, ()))
                (shiftLabelsTFlat 1 1 e))
            | none => none
          else none
        | none => none
      else
        (outlineSpine localTys e).map fun (doneBlk, e') =>
          (doneBlk, .jnz c (shiftLabelsTFlat 1 1 t) e')
    else none
  | _ => none

/-- Apply `inlineJump0 body ts0 0` `n` times to `k`. -/
@[expose] def inlineJump0N {rs : List Ty} (body : TFlat rs) (ts0 : List Ty) :
    Nat → TFlat rs → TFlat rs
  | 0, k => k
  | n + 1, k => inlineJump0N body ts0 n (inlineJump0 body ts0 0 k)

/-- Unroll a bounded-step loop (`sh += C; sh <u/≤u M` with `2 ≤ trip ≤ cfg.boundedStepMax`,
such as 1–4B LEB128 decoders) by outlining its large exit continuation into a shared `[i64, i64]`
join block and applying `inlineJump0N` `trip` times. -/
@[expose] def unrollBoundedStep (cfg : ZeroPeelConfig) (constEnv : ConstEnv) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if cfg.peelBudget == 0 || cfg.boundedStepMax < 2 || zpJumps 0 body != 1 ||
      countJump0 k != 1 || hasGroup k then none
  else
    match k with
    | .jump (ts := tsK) 0 initArgs =>
      if hTs : tsK = ts0 then
        match findBoundedStep ts0.length ts0.length #[] body with
        | some (pIdx, stepC, bndM, isLe) =>
          match getTupArgAt initArgs pIdx with
          | some ⟨.bits 64, initA⟩ =>
            match resolveConstVal constEnv initA with
            | some initV =>
              let trip? : Option Nat :=
                if isLe then
                  if initV.toNat ≤ bndM then some ((bndM - initV.toNat) / stepC + 1) else none
                else
                  if initV.toNat < bndM then
                    some ((bndM - initV.toNat + stepC - 1) / stepC)
                  else none
              match trip? with
              | some trip =>
                if 2 ≤ trip && trip ≤ cfg.boundedStepMax then
                  let skelBudget := max cfg.peelBudget 36
                  match outlineSpine (pushTypes ts0 []) body with
                  | some (doneBlk, bodySkel) =>
                    if !hasGroup bodySkel && zpLoops bodySkel == 0 &&
                        zpSize bodySkel ≤ skelBudget then
                      let k0 : TFlat rs := .jump (ts := ts0) 0 (hTs ▸ initArgs)
                      some (.group (sig := [[i64, i64]]) (.cons doneBlk .nil)
                        (.group (sig := [ts0]) (.cons bodySkel .nil)
                          (inlineJump0N bodySkel ts0 trip k0)))
                    else none
                  | none =>
                    if !hasGroup body && zpLoops body == 0 && zpSize body ≤ skelBudget then
                      some (.group (sig := [ts0]) (.cons body .nil)
                        (inlineJump0N body ts0 trip k))
                    else none
                else none
              | none => none
            | none => none
          | _ => none
        | none => none
      else none
    | _ => none

/-! ## Single-node rules and bottom-up `TFlat` pass -/

/-- Emit `count` constant stores of type `t` and value `v` starting at `(ptr0 + byteOff)` with
byte `stride`, then pass `(ptrDepth', nextByteOff)` to `cont`. -/
@[expose] def mkConstStoreRun {rs : List Ty} (t : Ty) (v : Val t) (stride : Nat) :
    Nat → Nat → Nat → (Nat → Nat → TFlat rs) → TFlat rs
  | 0 => fun ptrDepth byteOff cont => cont ptrDepth byteOff
  | r + 1 => fun ptrDepth byteOff cont =>
    if byteOff == 0 then
      .store (t := t) (.imm v) (.var ptrDepth)
        (mkConstStoreRun t v stride r ptrDepth (byteOff + stride) cont)
    else
      .let_ (op2 (.add i64) (.var ptrDepth) (.imm (BitVec.ofNat 64 byteOff)))
        (.store (t := t) (.imm v) (.var 0)
          (mkConstStoreRun t v stride r (ptrDepth + 1) (byteOff + stride) cont))

/-- Emit straight-line `64`-bit stores (plus scalar tail stores) for a small constant-trip
single-store fill of `trip` elements from `initVal`. -/
@[expose] def mkSmallFill {rs : List Ty} (w : Nat) (initVal : BitVec w) (trip : Nat)
    (st : StoreSpec) (fls : TFlat rs) : TFlat rs :=
  let k64 := 8 >>> st.shift
  let n64 := trip / k64
  let rem := trip % k64
  let init64 : BitVec 64 := initVal.setWidth 64
  let emitEnd (pushed : Nat) : TFlat rs :=
    .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
      (shiftTFlat 1 pushed (unshiftLabelsTFlat 0 fls))
  let emitRem (p1 off1 baseDepth : Nat) : TFlat rs :=
    match st.shift with
    | 0 => mkConstStoreRun (.bits 8) (st.fill64.setWidth 8) 1 rem p1 off1
             fun p2 _ => emitEnd (baseDepth + p2)
    | 1 => mkConstStoreRun (.bits 16) (st.fill64.setWidth 16) 2 rem p1 off1
             fun p2 _ => emitEnd (baseDepth + p2)
    | 2 => mkConstStoreRun (.bits 32) (st.fill64.setWidth 32) 4 rem p1 off1
             fun p2 _ => emitEnd (baseDepth + p2)
    | _ => mkConstStoreRun i64 st.fill64 8 rem p1 off1
             fun p2 _ => emitEnd (baseDepth + p2)
  let emitStores (baseDepth : Nat) : TFlat rs :=
    mkConstStoreRun i64 st.fill64 8 n64 0 0 fun p1 off1 => emitRem p1 off1 baseDepth
  match st.off? with
  | none =>
    .let_ (op2 (.add i64) st.base (.imm (init64 <<< st.shift))) (emitStores 1)
  | some off =>
    .let_ (op2 (.add i64) off (.imm init64))
      (if st.shift == 0 then
         .let_ (op2 (.add i64) (tArgShift 1 st.base) (.var 0)) (emitStores 2)
       else
         .let_ (op2 (.shl i64) (.var 0) (.imm (BitVec.ofNat 64 st.shift)))
           (.let_ (op2 (.add i64) (tArgShift 2 st.base) (.var 0)) (emitStores 3)))

/-- Attempt straight-line small-fill unrolling (`1 ≤ trip`, `bytes ≤ 16 * unrollN`) for a
single-store constant-fill loop `(body, initArg, isLt, bnd, st)` against `constEnv`. -/
@[expose] def trySmallConstFill {rs : List Ty} (unrollN : Nat) (constEnv : ConstEnv)
    (w : Nat) (isLt : Bool) (initArg bnd : Arg K (.bits w))
    (st : StoreSpec) (body : TFlat rs) : Option (TFlat rs) :=
  let fls := stripJnzFalse body
  if zpJumps 0 fls > 0 then none
  else
    match resolveConstVal constEnv initArg, resolveConstVal constEnv bnd with
    | some iv, some bv =>
      match constTripCount? w isLt iv bv with
      | some trip =>
        if 1 ≤ trip && trip * (1 <<< st.shift) ≤ 16 * unrollN then
          some (mkSmallFill w iv trip st fls)
        else none
      | none => none
    | _, _ => none

/-- Standalone small constant-trip single-store fill unroller (`trySmallConstFill` on a single-block
counted `u32`/`u64` fill group), reusable post-`Canon` by `CopyWiden` for `base + constOff`. -/
@[expose] def trySmallConstFillSingle (unrollN : Nat) (constEnv : ConstEnv) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if unrollN == 0 || unrollN > 64 then none
  else
    match ts0, k with
    | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
      match matchMultiFillBody true #[] body with
      | some (.b32 isLt bnd, [st]) => trySmallConstFill unrollN constEnv 32 isLt initArg bnd st body
      | _ => none
    | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
      match matchFillBody #[] body with
      | some spec =>
        let st : StoreSpec :=
          { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
        trySmallConstFill unrollN constEnv 64 spec.isLt initArg spec.bound st body
      | none => none
    | _, _ => none

/-- Track whether each local `i64` binding was produced by `add/sub _ (.imm c)` with `c ≠ 0`
(used to defer `base + constOff` small fills past `Canon` so `i = 0` and `i = 1..15` stay on the
same base pointer for 16B-aligned `stp` pairing on Arm64). -/
@[expose] def evalHasConstOffOp (hasOff : Array Bool) {ts : List Ty} (op : Op K ts) : List Bool :=
  match ts, op with
  | [.bits 64], ⟨.copy (.bits 64), (a, ())⟩ =>
    match a with
    | .var idx => [if idx < hasOff.size then hasOff[hasOff.size - 1 - idx]! else false]
    | .imm _ => [false]
  | [.bits 64], ⟨.add (.bits 64), (a, b, ())⟩ =>
    match a, b with
    | .var _, .imm c | .imm c, .var _ => [c != 0#64]
    | _, _ => [false]
  | [.bits 64], ⟨.sub (.bits 64), (.var _, .imm c, ())⟩ => [c != 0#64]
  | _, _ => ts.map fun _ => false

/-- True iff `(ts0, body, k)` is a single-store small constant-trip fill (`initVal == 0`,
`off?.isNone`) whose base pointer has a non-zero constant offset in `hasOff` (deferred to
`CopyWiden` after `Canon` to prevent `str [x1]` + unaligned `stp [base, #off+8]` splitting). -/
@[expose] def isDeferredBaseOffSmallFill (unrollN : Nat) (constEnv : ConstEnv)
    (hasOff : Array Bool) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) : Bool :=
  let baseHasOff : Arg K i64 → Bool
    | .var idx => idx < hasOff.size && hasOff[hasOff.size - 1 - idx]!
    | .imm _ => false
  let checkStore {w : Nat} (isLt : Bool) (initArg bnd : Arg K (.bits w)) (st : StoreSpec) : Bool :=
    st.off?.isNone && baseHasOff st.base && zpJumps 0 (stripJnzFalse body) == 0 &&
      match resolveConstVal constEnv initArg, resolveConstVal constEnv bnd with
      | some iv, some bv =>
        iv == 0#w &&
          match constTripCount? w isLt iv bv with
          | some trip => 2 ≤ trip && trip * (1 <<< st.shift) ≤ 16 * unrollN
          | none => false
      | _, _ => false
  if unrollN == 0 || unrollN > 64 then false
  else
    match ts0, k with
    | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
      match matchMultiFillBody true #[] body with
      | some (.b32 isLt bnd, [st]) => checkStore isLt initArg bnd st
      | _ => false
    | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
      match matchFillBody #[] body with
      | some spec =>
        let st : StoreSpec :=
          { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
        checkStore spec.isLt initArg spec.bound st
      | none => false
    | _, _ => false

/-- Build the 64-bit wide-fill wrapper with bottom-tested scalar tail and hoisted `limit`. -/
@[expose] def mkWideWrapper {rs : List Ty} (spec : FillSpec) (unrollN : Nat)
    (initArg : Arg K i64) (body : TFlat rs) : TFlat rs :=
  let k64 := 8 >>> spec.shift
  let stepK := unrollN * k64
  let cmpOp : CmpOp := if spec.isLt then .ult else .ule
  let h : (Ty.bits 64).mask = Ty.bool := rfl
  let spec4 : FillSpec :=
    { spec with bound := tArgShift 4 spec.bound
                base := tArgShift 4 spec.base
                off? := spec.off?.map (tArgShift 4) }
  let wb := mkWideBody spec4 unrollN
  let innerK : TFlat rs :=
    .let_ (op2 (.cmp cmpOp (.bits 64) .bool h) initArg spec.bound)
      (.jnz (.var 0)
        (.let_ (op2 (.sub i64) (tArgShift 1 spec.bound) (tArgShift 1 initArg))
          (.let_ (op2 (.uge i64) (.var 0) (.imm (BitVec.ofNat 64 stepK)))
            (.jnz (.var 0)
              (.let_ (op2 (.sub i64) (tArgShift 3 spec.bound) (.imm (BitVec.ofNat 64 stepK)))
                (.group (sig := [[i64]]) (.cons wb .nil)
                  (.jump (ts := [i64]) 0 (tArgShift 4 initArg, ()))))
              (.jump (ts := [i64]) 0 (tArgShift 3 initArg, ())))))
        (.jump (ts := [i64]) 1 (tArgShift 1 initArg, ())))
  mkDoWhileTail 64 spec.isLt spec.bound body innerK

/-- Build single- or multi-store wide-fill wrapper with hoisted `limit = bound - stepK`,
runtime pairwise disjointness guard (for `≥ 2` streams), and bottom-tested scalar tail. -/
@[expose] def mkMultiWideWrapper {rs : List Ty} (w : Nat) (isLt : Bool)
    (initArg bound : Arg K (.bits w)) (stores : List StoreSpec)
    (stepK : Nat) (body : TFlat rs) : TFlat rs :=
  let hMw : (Ty.bits w).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let stores4 : List StoreSpec := stores.map fun st =>
    { st with base := tArgShift 4 st.base, off? := st.off?.map (tArgShift 4) }
  let wb := mkMultiWideBody w isLt (tArgShift 4 bound) stores4 stepK
  let innerK : TFlat rs :=
    .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) initArg bound)
      (.jnz (.var 0)
        (.let_ (op2 (.sub (.bits w)) (tArgShift 1 bound) (tArgShift 1 initArg))
          (.let_ (op2 (.cmp .uge (.bits w) .bool hMw) (.var 0) (.imm (BitVec.ofNat w stepK)))
            (.jnz (.var 0)
              (.let_ (op2 (.sub (.bits w)) (tArgShift 3 bound) (.imm (BitVec.ofNat w stepK)))
                (.group (sig := [[.bits w]]) (.cons wb .nil)
                  (if stores.length ≤ 1 then
                     .jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ())
                   else
                     mkDisjointCheckAfterStep w (tArgShift 4 initArg) stores4)))
              (.jump (ts := [.bits w]) 0 (tArgShift 3 initArg, ())))))
        (.jump (ts := [.bits w]) 1 (tArgShift 1 initArg, ())))
  mkDoWhileTail w isLt bound body innerK

/-- Attempt `u32` single-store or `u32`/`u64` multi-store constant-fill widening (or small-fill
straight-line unroll when `constEnv` fixes a small trip count) on `(body, k)`. -/
@[expose] def widenFillExt (unrollN : Nat) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs)
    (constEnv : ConstEnv := #[]) : Option (TFlat rs) :=
  if unrollN == 0 || unrollN > 64 then none
  else
    match ts0, k with
    | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
      match matchMultiFillBody true #[] body with
      | some (.b32 isLt bnd, stores) =>
        if 1 ≤ stores.length && stores.length ≤ 8 then
          let small? := match stores with
            | [st] => trySmallConstFill unrollN constEnv 32 isLt initArg bnd st body
            | _ => none
          match small? with
          | some g => some g
          | none =>
            if zpJumps 0 (stripJnzFalse body) == 0 then
              let stepK := computeMultiStepK unrollN stores
              some (mkMultiWideWrapper 32 isLt initArg bnd stores stepK body)
            else none
        else none
      | _ => none
    | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
      match matchMultiFillBody false #[] body with
      | some (.b64 isLt bnd, stores) =>
        if 2 ≤ stores.length && stores.length ≤ 8 &&
            zpJumps 0 (stripJnzFalse body) == 0 then
          let stepK := computeMultiStepK unrollN stores
          some (mkMultiWideWrapper 64 isLt initArg bnd stores stepK body)
        else none
      | _ => none
    | _, _ => none

/-- Attempt constant-fill loop widening (or small-fill straight-line unroll when `constEnv` fixes
a small trip count) on a single-block group `(body, k)`. -/
@[expose] def widenFillSingle (unrollN : Nat) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs)
    (constEnv : ConstEnv := #[]) : Option (TFlat rs) :=
  if unrollN == 0 || unrollN > 64 then none
  else
    match ts0, k with
    | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
      match matchFillBody #[] body with
      | some spec =>
        let st : StoreSpec :=
          { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
        match trySmallConstFill unrollN constEnv 64 spec.isLt initArg spec.bound st body with
        | some g => some g
        | none =>
          if zpJumps 0 (stripJnzFalse body) == 0 then
            some (mkWideWrapper spec unrollN initArg body)
          else none
      | none => none
    | _, _ => none

/-- Attempt bounded 1st-iteration loop peeling on a single-block group `(body, k)`. -/
@[expose] def peelSingle (cfg : ZeroPeelConfig) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) :
    Option (TFlat rs) :=
  if cfg.peelBudget > 0 && zpLoops body == 0 && zpSize body ≤ cfg.peelBudget &&
      countJump0 k == 1 && !hasGroup k && (!cfg.peelImmOnly || kJump0HasImm k) then
    some (.group (sig := [ts0]) (.cons body .nil) (inlineJump0 body ts0 0 k))
  else
    none

mutual
/-- Constant-tracking bottom-up worker for `zpeelTF`. -/
@[expose] def zpeelTFAux (cfg : ZeroPeelConfig) (constEnv : ConstEnv)
    (hasOff : Array Bool := #[]) {rs : List Ty} :
    TFlat rs → TFlat rs
  | .let_ op k =>
    .let_ op (zpeelTFAux cfg (constEnv ++ (evalConstOp constEnv op).toArray)
      (hasOff ++ (evalHasConstOffOp hasOff op).toArray) k)
  | .roAddr sym k => .roAddr sym (zpeelTFAux cfg (constEnv.push none) (hasOff.push false) k)
  | .fnAddr sym k => .fnAddr sym (zpeelTFAux cfg (constEnv.push none) (hasOff.push false) k)
  | .load t a k => .load t a (zpeelTFAux cfg (constEnv.push none) (hasOff.push false) k)
  | .store v a k => .store v a (zpeelTFAux cfg constEnv hasOff k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) args (zpeelTFAux cfg (constEnv ++ (bs.map fun _ => none).toArray)
      (hasOff ++ (bs.map fun _ => false).toArray) k)
  | .callTable tbl bs idx args k =>
    .callTable tbl bs idx args (zpeelTFAux cfg (constEnv ++ (bs.map fun _ => none).toArray)
      (hasOff ++ (bs.map fun _ => false).toArray) k)
  | .callInd fn bs args k =>
    .callInd fn bs args (zpeelTFAux cfg (constEnv ++ (bs.map fun _ => none).toArray)
      (hasOff ++ (bs.map fun _ => false).toArray) k)
  | .stackalloc size align ts b k =>
    .stackalloc size align ts (zpeelTFAux cfg (constEnv.push none) (hasOff.push false) b)
      (zpeelTFAux cfg (constEnv ++ (ts.map fun _ => none).toArray)
        (hasOff ++ (ts.map fun _ => false).toArray) k)
  | .jnz c t e => .jnz c (zpeelTFAux cfg constEnv hasOff t) (zpeelTFAux cfg constEnv hasOff e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group (sig := sig) bs k =>
    let bs' := zpeelBsAux cfg constEnv hasOff bs
    let k' := zpeelTFAux cfg constEnv hasOff k
    match sig, bs' with
    | [ts0], .cons body .nil =>
      if isDeferredBaseOffSmallFill cfg.unrollN constEnv hasOff ts0 body k' then
        .group (sig := [ts0]) (.cons body .nil) k'
      else
        match constUnrollSingle cfg constEnv ts0 body k' with
        | some g => g
        | none =>
          match widenFillSingle cfg.unrollN ts0 body k' constEnv with
          | some g => g
          | none =>
            match widenFillExt cfg.unrollN ts0 body k' constEnv with
            | some g => g
            | none =>
              match ZeroPeelAffine.widenAffine cfg.unrollN ts0 body k' with
              | some g => g
              | none =>
                if isCopyLikeSingle ts0 body k' then
                  .group (sig := [ts0]) (.cons body .nil) k'
                else
                  match unrollCountedSingle cfg.unrollN ts0 body k' with
                  | some g => g
                  | none =>
                    match tryPeelSwitchPrefix cfg constEnv ts0 body k' with
                    | some g => g
                    | none =>
                      match unrollBoundedStep cfg constEnv ts0 body k' with
                      | some g => g
                      | none =>
                        match peelSingle cfg ts0 body k' with
                        | some g => g
                        | none => .group (sig := [ts0]) (.cons body .nil) k'
    | _, _ => .group bs' k'

/-- Block-list companion of `zpeelTFAux`. -/
@[expose] def zpeelBsAux (cfg : ZeroPeelConfig) (constEnv : ConstEnv)
    (hasOff : Array Bool := #[]) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (zpeelTFAux cfg (constEnv ++ (ts.map fun _ => none).toArray)
      (hasOff ++ (ts.map fun _ => false).toArray) b)
      (zpeelBsAux cfg constEnv hasOff bs)
end

/-- Bottom-up constant-unroll + wide-fill + counted-unroll + 1st-iter loop-peeling rewrite on
`TFlat rs`. -/
@[expose] def zpeelTF (cfg : ZeroPeelConfig) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  zpeelTFAux cfg #[] #[] tf

/-- Block-list companion of `zpeelTF`. -/
@[expose] def zpeelBs (cfg : ZeroPeelConfig) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig :=
  zpeelBsAux cfg #[] #[]

/-- Effective per-function config: disables `constUnrollSingle` when the enclosing function exceeds
`cfg.constUnrollMaxFnSize` or `cfg.constUnrollMaxFnJnz`, preserving widening/peeling/straight-line
counted unrolling on large switch-heavy functions. -/
@[expose] def effConfig (cfg : ZeroPeelConfig) {rs : List Ty} (tf : TFlat rs) :
    ZeroPeelConfig :=
  if zpSize tf ≤ cfg.constUnrollMaxFnSize && zpJnz tf ≤ cfg.constUnrollMaxFnJnz then
    cfg
  else
    { cfg with constUnrollMaxTrip := 0 }

end ZeroPeel

/-- Apply wide constant-fill vectorization/unrolling and bounded 1st-iteration loop peeling
directly on a `TFlat` term. -/
@[expose] def TFlat.zeroPeelWith (cfg : ZeroPeelConfig := {}) {rs : List Ty} (tf : TFlat rs) :
    TFlat rs :=
  if ZeroPeel.zpSize tf < cfg.maxFnSize then
    ZeroPeel.zpeelTF (ZeroPeel.effConfig cfg tf) tf
  else tf

/-- Apply `ZeroPeel` to a closed `Func` with explicit configuration `cfg`. Reifies once; falls back
unchanged if `wfCheck` fails or `zpSize tf ≥ cfg.maxFnSize`. -/
@[expose] def Func.zeroPeelWith (cfg : ZeroPeelConfig := {}) {as rs : List Ty} (f : Func as rs) :
    Func as rs :=
  let tf := reifyFunc f
  if tf.wfCheck (pushTypes as []) [] && ZeroPeel.zpSize tf < cfg.maxFnSize then
    denoteFunc (ZeroPeel.zpeelTF (ZeroPeel.effConfig cfg tf) tf)
  else
    f

/-- Apply default `ZeroPeel` (`unrollN := 8`, `peelBudget := 36`, `peelImmOnly := true`,
`maxFnSize := 4000`) to a closed `Func`. -/
@[expose] def Func.zeroPeel {as rs : List Ty} (f : Func as rs) (cfg : ZeroPeelConfig := {}) :
    Func as rs :=
  Func.zeroPeelWith cfg f

/-- Apply `ZeroPeel` to a named function `Fn`, preserving `name`, `as`, and `rs`. -/
@[expose] def Fn.zeroPeel (fn : Fn) (cfg : ZeroPeelConfig := {}) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.zeroPeel fn.body cfg⟩

end LeanQbe.T
