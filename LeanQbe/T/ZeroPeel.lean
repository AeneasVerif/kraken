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
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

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
  deriving Inhabited

namespace ZeroPeel

/-! ## De Bruijn variable shifting and 1st-iteration inlining -/

export TFlatShiftKit (shiftArgAbove tArgShift shiftTupAbove shiftTFlat shiftTBlocks
  shiftLabelsTFlat shiftLabelsTBlocks)
/-- Bind an operand tuple evaluated at depth `d` via `.copy` instructions before `body`. -/
@[expose] def letBindTup {rs : List Ty} {ts : List Ty} :
    Tup (Arg K) ts → Nat → TFlat rs → TFlat rs :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Nat → TFlat rs → TFlat rs) ts
    (fun _ _ body => body)
    (fun t _ xs d body =>
      .let_ (op1 (.copy t) (shiftArgAbove 0 d xs.1)) (letBindTup xs.2 (d + 1) body))
termination_by structural ts
/-- Replace label-`0` tail jumps in `k` (assuming `!hasGroup k`) with a 1-step inlined copy of
`body` parameterized by `ts0`. -/
@[expose]
def inlineJump0 {rs : List Ty} (body : TFlat rs) (ts0 : List Ty) (d : Nat) (tf : TFlat rs) :
    TFlat rs := TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k => .let_ op (inlineJump0 body ts0 (d + ts.length) k))
    (fun sym k => .roAddr sym (inlineJump0 body ts0 (d + 1) k))
    (fun sym k => .fnAddr sym (inlineJump0 body ts0 (d + 1) k))
    (fun t a k => .load t a (inlineJump0 body ts0 (d + 1) k))
    (fun v a k => .store v a (inlineJump0 body ts0 d k))
    (fun f _ bs args k h => .call f bs (hint := h) args (inlineJump0 body ts0 (d + bs.length) k))
    (fun tbl _ bs idx args k =>
      .callTable tbl bs idx args (inlineJump0 body ts0 (d + bs.length) k))
    (fun fn _ bs args k => .callInd fn bs args (inlineJump0 body ts0 (d + bs.length) k))
    (fun size align ts b k =>
      .stackalloc size align ts b (inlineJump0 body ts0 (d + ts.length) k))
    (fun c t e => .jnz c (inlineJump0 body ts0 d t) (inlineJump0 body ts0 d e))
    (fun {ts} j args =>
      if j == 0 then
        if h : ts = ts0 then letBindTup (h ▸ args) 0 (shiftTFlat ts0.length d body)
        else .jump j args
      else .jump j args)
    (fun vs => .ret vs) (fun f _ args => .exit f args) .hlt (fun bs k => .group bs k)
termination_by structural tf

/-! ## Structural predicates & size/loop metrics -/
/-- True iff an operand tuple contains at least one `.imm` operand. -/
@[expose] def tupHasImm {ts : List Ty} : Tup (Arg K) ts → Bool :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Bool) ts (fun _ => false) fun _ _ xs =>
    Arg.casesOn xs.1 (fun _ => tupHasImm xs.2) (fun _ => true)
termination_by structural ts
/-- True iff some label-`0` jump in `tf` passes at least one `.imm` operand. -/
@[expose] def kJump0HasImm {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => kJump0HasImm k) (fun _ k => kJump0HasImm k) (fun _ k => kJump0HasImm k)
    (fun _ _ k => kJump0HasImm k) (fun _ _ k => kJump0HasImm k)
    (fun _ _ _ _ k _ => kJump0HasImm k) (fun _ _ _ _ _ k => kJump0HasImm k)
    (fun _ _ _ _ k => kJump0HasImm k) (fun _ _ _ _ k => kJump0HasImm k)
    (fun _ t e => kJump0HasImm t || kJump0HasImm e) (fun j args => j == 0 && tupHasImm args)
    (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf
/-- True iff `tf` contains any nested `.group` node outside nested block bodies. -/
@[expose] def hasGroup {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => hasGroup k) (fun _ k => hasGroup k) (fun _ k => hasGroup k)
    (fun _ _ k => hasGroup k) (fun _ _ k => hasGroup k)
    (fun _ _ _ _ k _ => hasGroup k) (fun _ _ _ _ _ k => hasGroup k)
    (fun _ _ _ _ k => hasGroup k) (fun _ _ _ _ k => hasGroup k)
    (fun _ t e => hasGroup t || hasGroup e)
    (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => true)
termination_by structural tf
/-- Count occurrences of `.jump 0` in `tf` (without entering nested `.group`s). -/
@[expose] def countJump0 {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => countJump0 k) (fun _ k => countJump0 k) (fun _ k => countJump0 k)
    (fun _ _ k => countJump0 k) (fun _ _ k => countJump0 k)
    (fun _ _ _ _ k _ => countJump0 k) (fun _ _ _ _ _ k => countJump0 k)
    (fun _ _ _ _ k => countJump0 k) (fun _ _ _ _ k => countJump0 k)
    (fun _ t e => countJump0 t + countJump0 e) (fun j _ => if j == 0 then 1 else 0)
    (fun _ => 0) (fun _ _ _ => 0) 0 (fun _ _ => 0)
termination_by structural tf

mutual
/-- Node count of a `TFlat` term. -/
@[expose] def zpSize {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => 1 + zpSize k) (fun _ k => 1 + zpSize k) (fun _ k => 1 + zpSize k)
    (fun _ _ k => 1 + zpSize k) (fun _ _ k => 1 + zpSize k)
    (fun _ _ _ _ k _ => 1 + zpSize k) (fun _ _ _ _ _ k => 1 + zpSize k)
    (fun _ _ _ _ k => 1 + zpSize k) (fun _ _ _ b k => 1 + zpSize b + zpSize k)
    (fun _ t e => 1 + zpSize t + zpSize e) (fun _ _ => 1) (fun _ => 1) (fun _ _ _ => 1) 1
    (fun bodies k => 1 + zpSizeB bodies + zpSize k)
termination_by structural tf
/-- Block-list companion of `zpSize`. -/
@[expose] def zpSizeB {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) : Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) tb 0 fun b bs => zpSize b + zpSizeB bs
termination_by structural tb
end

mutual
/-- Count `.jnz` branch nodes in a `TFlat` term (including nested `.group` blocks). -/
@[expose] def zpJnz {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => zpJnz k) (fun _ k => zpJnz k) (fun _ k => zpJnz k)
    (fun _ _ k => zpJnz k) (fun _ _ k => zpJnz k)
    (fun _ _ _ _ k _ => zpJnz k) (fun _ _ _ _ _ k => zpJnz k)
    (fun _ _ _ _ k => zpJnz k) (fun _ _ _ b k => zpJnz b + zpJnz k)
    (fun _ t e => 1 + zpJnz t + zpJnz e) (fun _ _ => 0) (fun _ => 0) (fun _ _ _ => 0) 0
    (fun bodies k => zpJnzB bodies + zpJnz k)
termination_by structural tf
/-- Block-list companion of `zpJnz`. -/
@[expose] def zpJnzB {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) : Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) tb 0 fun b bs => zpJnz b + zpJnzB bs
termination_by structural tb
end

mutual
/-- Count explicit jumps to de Bruijn label `l` in a `TFlat` term. -/
@[expose] def zpJumps (l : Nat) {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => zpJumps l k) (fun _ k => zpJumps l k) (fun _ k => zpJumps l k)
    (fun _ _ k => zpJumps l k) (fun _ _ k => zpJumps l k)
    (fun _ _ _ _ k _ => zpJumps l k) (fun _ _ _ _ _ k => zpJumps l k)
    (fun _ _ _ _ k => zpJumps l k) (fun _ _ _ _ k => zpJumps l k)
    (fun _ t e => zpJumps l t + zpJumps l e) (fun j _ => if j == l then 1 else 0)
    (fun _ => 0) (fun _ _ _ => 0) 0
    (fun {sig} bodies k => zpJumpsB (l + sig.length) bodies + zpJumps (l + sig.length) k)
termination_by structural tf
/-- Block-list companion of `zpJumps`. -/
@[expose] def zpJumpsB (l : Nat) {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) :
    Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) tb 0 fun b bs => zpJumps l b + zpJumpsB l bs
termination_by structural tb
end

mutual
/-- Count single-block self-jumping loops inside a `TFlat` term. -/
@[expose] def zpLoops {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => zpLoops k) (fun _ k => zpLoops k) (fun _ k => zpLoops k)
    (fun _ _ k => zpLoops k) (fun _ _ k => zpLoops k)
    (fun _ _ _ _ k _ => zpLoops k) (fun _ _ _ _ _ k => zpLoops k)
    (fun _ _ _ _ k => zpLoops k) (fun _ _ _ b k => zpLoops b + zpLoops k)
    (fun _ t e => zpLoops t + zpLoops e) (fun _ _ => 0) (fun _ => 0) (fun _ _ _ => 0) 0
    (fun bodies k =>
      TBlocks.casesOn (motive_2 := fun _ _ => Nat) bodies (zpLoops k) fun b bs =>
        TBlocks.casesOn (motive_2 := fun _ _ => Nat) bs
          ((if zpJumps 0 b > 0 then 1 else 0) + zpLoops b + zpLoops k)
          fun b2 bs2 => zpLoops b + zpLoops b2 + zpLoopsB bs2 + zpLoops k)
termination_by structural tf
/-- Block-list companion of `zpLoops`. -/
@[expose] def zpLoopsB {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) : Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) tb 0 fun b bs => zpLoops b + zpLoopsB bs
termination_by structural tb
end

/-! ## Constant-fill pattern matcher & wide-store builder -/
/-- True iff `c` is a deterministic, total (UB-free) bitvector/pair/bool opcode whose
weakest precondition unconditionally supplies its computed output tuple. -/
@[expose] def isTotalPureOp {as rs : List Ty} (c : OpCode as rs) : Bool :=
  ZeroPeelAffine.isTotalPureOp c

set_option genCtorIdx true in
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
@[expose] def argToSym64 (env : Array Sym64) {t : Ty} (a : Arg K t) : Sym64 := Arg.casesOn a
    (fun idx =>
      let d := env.size
      if idx < d then env[d - 1 - idx]!
      else if t == i64 then
        if idx == d then .loopI
        else .outer (idx - (d + 1))
      else .other)
    (fun v => Ty.casesOn (motive := fun t => Val t → Sym64) t
        (fun _ => .other) (fun w x => if h : w = 64 then .const (h ▸ x) else .other)
        (fun _ _ => .other) (fun _ _ _ => .other) v)
/-- Convert a loop-invariant symbolic value back to an `Arg K i64` in the `.group`-enclosing
variable scope (index `0` at `.group` entry). -/
@[expose] def symToOuterArg64 (s : Sym64) : Option (Arg K i64) :=
  Sym64.casesOn s none (fun idx0 => some (.var idx0)) (fun v => some (.imm v))
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) none
/-- Match `loopI` or `off + loopI` / `loopI + off` with loop-invariant `off`. -/
@[expose] def matchOffLoop (s : Sym64) : Option (Option (Arg K i64)) :=
  Sym64.casesOn s (some none) (fun _ => none) (fun _ => none)
    (fun a b => Sym64.casesOn a ((symToOuterArg64 b).map some)
        (fun _ => Sym64.casesOn b ((symToOuterArg64 a).map some) (fun _ => none) (fun _ => none)
          (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) none)
        (fun _ => Sym64.casesOn b ((symToOuterArg64 a).map some) (fun _ => none) (fun _ => none)
          (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) none)
        (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) none)
    (fun _ _ => none) (fun _ _ => none) none
set_option backward.match.sparseCases true in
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
@[expose] def matchInc1 (s : Sym64) : Bool :=
  let onOne (v : BitVec 64) (r : Bool) : Bool :=
    Nat.casesOn v.toNat false fun m => Nat.casesOn m r fun _ => false
  Sym64.casesOn s false (fun _ => false) (fun _ => false)
    (fun a b => Sym64.casesOn a
        (Sym64.casesOn b false (fun _ => false) (fun v => onOne v true)
          (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false)
        (fun _ => false)
        (fun v => onOne v (Sym64.casesOn b true (fun _ => false) (fun _ => false)
          (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false))
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false)
    (fun _ _ => false) (fun _ _ => false) false

set_option backward.match.sparseCases true in
/-- Core symbolic evaluator for single-result 64-bit integer/compare operations. -/
@[expose] def evalSymOp1 (env : Array Sym64) {ts : List Ty} (op : Op K ts) : Option Sym64 :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option Sym64 := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option Sym64 := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option Sym64 := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option Sym64 := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option Sym64 := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option Sym64 := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → Option Sym64 := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option Sym64 := fun _ _ => none
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option Sym64) op.code
    (fun t args => if h : t = i64 then some (argToSym64 env (h ▸ args).1) else none)
    (fun t args =>
      if h : t = i64 then
        let (a, b, ()) := h ▸ args
        some (.add (argToSym64 env a) (argToSym64 env b))
      else none)
    d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none)
    (fun t args =>
      if h : t = i64 then
        let (a, b, ()) := h ▸ args
        some (Sym64.casesOn (argToSym64 env b) .other (fun _ => .other)
          (fun v => .shlConst (argToSym64 env a) (v.toNat % 64))
          (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other) .other)
      else none)
    d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun o t _ _ args =>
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
      else none)
    (fun _ _ => none) (fun _ _ _ _ => none) dExt dExt dExt (fun _ _ => none)
    dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t
    op.args
/-- Abstractly evaluate `op` to a list of `Sym64` values matching `ts.length`. -/
@[expose] def evalSymOp (env : Array Sym64) {ts : List Ty} (op : Op K ts) : List Sym64 :=
  let fb := ts.map fun _ => .other
  List.casesOn ts fb fun _ rest =>
    List.casesOn rest (Option.casesOn (evalSymOp1 env op) fb fun s => [s]) fun _ _ => fb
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
@[expose] def checkJump0Inc1 {rs : List Ty} (env : Array Sym64) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun op k =>
      isTotalPureOp op.code && checkJump0Inc1 (env ++ (evalSymOp env op).toArray) k)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun {ts} j args =>
      match ts, j, args with
      | [.bits 64], 0, (nextArg, ()) => matchInc1 (argToSym64 env nextArg)
      | _, _, _ => false)
    (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf
/-- Recognize a total-pure `.let_` prefix ending in a constant fill `.store` followed by
`checkJump0Inc1`. -/
@[expose] def matchBodyTail {rs : List Ty} (env : Array Sym64) (isLt : Bool) (bound : Arg K i64)
    (tf : TFlat rs) : Option FillSpec := TFlat.casesOn (motive_1 := fun _ => Option FillSpec) tf
    (fun op k =>
      if isTotalPureOp op.code then matchBodyTail (env ++ (evalSymOp env op).toArray) isLt bound k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun valArg addrArg cont =>
      Arg.casesOn valArg (fun _ => none) fun v =>
        Option.casesOn (splatVal64 v) none fun sf =>
          Option.casesOn (matchAddr sf.1 (argToSym64 env addrArg)) none fun bo =>
            if checkJump0Inc1 env cont then
              some { isLt, bound, base := bo.1, off? := bo.2, shift := sf.1, fill64 := sf.2 }
            else none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none)
    (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf
/-- Recognize a counted fill loop body: pure `.let_` header, `.jnz` on `i <u bound` or `i ≤u bound`,
and a `matchBodyTail` true arm. -/
@[expose] def matchFillBody {rs : List Ty} (env : Array Sym64) (tf : TFlat rs) : Option FillSpec :=
  TFlat.casesOn (motive_1 := fun _ => Option FillSpec) tf
    (fun op k =>
      if isTotalPureOp op.code then matchFillBody (env ++ (evalSymOp env op).toArray) k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t _ =>
      Sym64.casesOn (argToSym64 env c) none (fun _ => none) (fun _ => none) (fun _ _ => none)
        (fun _ _ => none) (fun isLt bnd => matchBodyTail env isLt bnd t) none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf
/-- Helper emitting the remaining sequential 64-bit stores after the first store. -/
@[expose] def mkStoreChainGoRest {rs : List Ty} (fill64 : BitVec 64) (stepK : Nat) :
    Nat → Nat → Nat → TFlat rs
  | _, 0, curIDepth => .let_ (op2 (.add i64) (.var curIDepth) (.imm (BitVec.ofNat 64 stepK)))
      (.jump (ts := [i64]) 0 (.var 0, ()))
  | m, r + 1, curIDepth => .let_ (op2 (.add i64) (.var (m - 1)) (.imm (BitVec.ofNat 64 (8 * m))))
      (.store (t := i64) (.imm fill64) (.var 0)
        (mkStoreChainGoRest fill64 stepK (m + 1) r (curIDepth + 1)))
/-- Emit `n` sequential 64-bit stores from `basePtr` at `0, 8, ..., 8*(n-1)` given `basePtr` at var
index `0` and `i` at `iDepth`, then jump back to label `0` with `i + stepK`. -/
@[expose] def mkStoreChain {rs : List Ty} (fill64 : BitVec 64) (stepK : Nat) : Nat → Nat → TFlat rs
  | 0, _ => .hlt
  | 1, iDepth => .store (t := i64) (.imm fill64) (.var 0)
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
    else .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 spec.shift)))
        (withBase (d + 1) (.var 0))
  let bodyTrue : TFlat rs :=
    Option.casesOn spec.off? (withShift 2 (.var 1)) fun off =>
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
@[expose] def hasStore {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => hasStore k) (fun _ k => hasStore k) (fun _ k => hasStore k)
    (fun _ _ k => hasStore k) (fun _ _ _ => true)
    (fun _ _ _ _ k _ => hasStore k) (fun _ _ _ _ _ k => hasStore k)
    (fun _ _ _ _ k => hasStore k) (fun _ _ _ b k => hasStore b || hasStore k)
    (fun _ t e => hasStore t || hasStore e)
    (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
    (fun bs k => hasStoreB bs || hasStore k)
termination_by structural tf
/-- Block-list companion of `hasStore`. -/
@[expose] def hasStoreB {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb false fun b bs => hasStore b || hasStoreB bs
termination_by structural tb
end

set_option genCtorIdx true in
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
@[expose] def argToSym (is32 : Bool) (env : Array SymExt) {t : Ty} (a : Arg K t) : SymExt :=
  Arg.casesOn a
    (fun idx =>
      let d := env.size
      if idx < d then env[d - 1 - idx]!
      else if idx == d then
        if (is32 && t == i32) || (!is32 && t == i64) then .loopI else .other
      else if t == i64 then .outer64 (idx - (d + 1))
      else if t == i32 then .outer32 (idx - (d + 1))
      else .other)
    (fun v => Ty.casesOn (motive := fun t => Val t → SymExt) t
        (fun _ => .other)
        (fun w x =>
          if h : w = 64 then .const64 (h ▸ x)
          else if h : w = 32 then .const32 (h ▸ x)
          else .other)
        (fun _ _ => .other) (fun _ _ _ => .other) v)
/-- Convert a loop-invariant symbolic value to an `Arg K i64` in `.group`-enclosing scope. -/
@[expose] def symToOuterArg64Ext (s : SymExt) : Option (Arg K i64) :=
  SymExt.casesOn s none none (fun idx0 => some (.var idx0)) (fun _ => none)
    (fun v => some (.imm v)) (fun _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) none
/-- Convert a loop-invariant symbolic value to an `Arg K i32` in `.group`-enclosing scope. -/
@[expose] def symToOuterArg32 (s : SymExt) : Option (Arg K i32) :=
  SymExt.casesOn s none none (fun _ => none) (fun idx0 => some (.var idx0))
    (fun _ => none) (fun v => some (.imm v)) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) none
/-- Match the widened 64-bit loop index (`loopZext64` when `is32`, `loopI` when `!is32`). -/
@[expose] def isLoopIdx64 (is32 : Bool) (s : SymExt) : Bool :=
  SymExt.casesOn s (!is32) is32 (fun _ => false) (fun _ => false) (fun _ => false)
    (fun _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false) false
/-- Match `loopIdx64` or `off + loopIdx64` / `loopIdx64 + off` with loop-invariant `off`. -/
@[expose] def matchOffLoopExt (is32 : Bool) (s : SymExt) : Option (Option (Arg K i64)) :=
  let fb := if isLoopIdx64 is32 s then some none else none
  SymExt.casesOn s fb fb (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun a b =>
      if isLoopIdx64 is32 a then (symToOuterArg64Ext b).map some
      else if isLoopIdx64 is32 b then (symToOuterArg64Ext a).map some
      else none)
    (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) fb
set_option backward.match.sparseCases true in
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
@[expose] def matchInc1Ext (is32 : Bool) (s : SymExt) : Bool :=
  let d1 : Nat → Bool := fun _ => false
  let d2 : SymExt → SymExt → Bool := fun _ _ => false
  let on1_32 (v : BitVec 32) (r : Bool) : Bool :=
    Nat.casesOn v.toNat false fun m => Nat.casesOn m r fun _ => false
  let on1_64 (v : BitVec 64) (r : Bool) : Bool :=
    Nat.casesOn v.toNat false fun m => Nat.casesOn m r fun _ => false
  let ifLoop (x : SymExt) (r : Bool) : Bool :=
    SymExt.casesOn (motive := fun _ => Bool) x r false d1 d1 (fun _ => false) (fun _ => false)
      d2 d2 (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false
  SymExt.casesOn (motive := fun _ => Bool) s false false d1 d1 (fun _ => false) (fun _ => false)
    (fun a b => SymExt.casesOn (motive := fun _ => Bool) a
        (SymExt.casesOn (motive := fun _ => Bool) b false false d1 d1
          (fun v => on1_64 v (!is32)) (fun _ => false) d2 d2 (fun _ _ => false)
          (fun _ _ => false) (fun _ _ => false) false)
        false d1 d1 (fun v => on1_64 v (ifLoop b (!is32))) (fun _ => false) d2 d2
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false)
    (fun a b => SymExt.casesOn (motive := fun _ => Bool) a
        (SymExt.casesOn (motive := fun _ => Bool) b false false d1 d1 (fun _ => false)
          (fun v => on1_32 v is32) d2 d2 (fun _ _ => false)
          (fun _ _ => false) (fun _ _ => false) false)
        false d1 d1 (fun _ => false) (fun v => on1_32 v (ifLoop b is32)) d2 d2
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false

set_option backward.match.sparseCases true in
/-- Symbolic evaluator for single-result 32/64-bit ops + `zext 32 64`. -/
@[expose] def evalSymOp1Ext (is32 : Bool) (env : Array SymExt) {ts : List Ty} (op : Op K ts) :
    Option SymExt :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option SymExt := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option SymExt := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option SymExt := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option SymExt := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option SymExt := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option SymExt := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → Option SymExt := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option SymExt := fun _ _ => none
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option SymExt) op.code
    (fun t args =>
      if h : t = i64 then some (argToSym is32 env (h ▸ args).1)
      else if h : t = i32 then some (argToSym is32 env (h ▸ args).1)
      else none)
    (fun t args =>
      if h : t = i64 then
        let (a, b, ()) := h ▸ args
        some (.add64 (argToSym is32 env a) (argToSym is32 env b))
      else if h : t = i32 then
        let (a, b, ()) := h ▸ args
        some (.add32 (argToSym is32 env a) (argToSym is32 env b))
      else none)
    d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none)
    (fun t args =>
      if h : t = i64 then
        let (a, b, ()) := h ▸ args
        some (SymExt.casesOn (argToSym is32 env b) .other .other (fun _ => .other) (fun _ => .other)
          (fun v => .shlConst64 (argToSym is32 env a) (v.toNat % 64)) (fun _ => .other)
          (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other)
          (fun _ _ => .other) .other)
      else none)
    d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun o t _ _ args =>
      if h : t = i64 then
        if is32 then none
        else let (a, b, ()) := h ▸ args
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
        else let (a, b, ()) := h ▸ args
          let sa := argToSym true env a
          let sb := argToSym true env b
          some <| (match o, sa, sb with
            | .ult, .loopI, _ => (symToOuterArg32 sb).map (SymExt.cmpU32 true)
            | .ule, .loopI, _ => (symToOuterArg32 sb).map (SymExt.cmpU32 false)
            | .ugt, _, .loopI => (symToOuterArg32 sa).map (SymExt.cmpU32 true)
            | .uge, _, .loopI => (symToOuterArg32 sa).map (SymExt.cmpU32 false)
            | _, _, _ => none).getD .other
      else none)
    (fun _ _ => none) (fun _ _ _ _ => none)
    (fun m n args =>
      if hm : m = 32 then
        if n == 64 then
          SymExt.casesOn (argToSym is32 env (hm ▸ args).1)
            (if is32 then some .loopZext64 else none) none (fun _ => none) (fun _ => none)
            (fun _ => none) (fun _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
            (fun _ _ => none) (fun _ _ => none) none
        else none
      else none)
    dExt dExt (fun _ _ => none) dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t
    op.args
/-- Abstractly evaluate `op` to a list of `SymExt` values matching `ts.length`. -/
@[expose] def evalSymOpExt (is32 : Bool) (env : Array SymExt) {ts : List Ty} (op : Op K ts) :
    List SymExt :=
  let fb := ts.map fun _ => .other
  List.casesOn ts fb fun _ rest =>
    List.casesOn rest (Option.casesOn (evalSymOp1Ext is32 env op) fb fun s => [s]) fun _ _ => fb
/-- One contiguous constant-fill stream inside a loop body. -/
structure StoreSpec where
  base : Arg K i64
  off? : Option (Arg K i64)
  shift : Nat
  fill64 : BitVec 64

set_option genCtorIdx true in
/-- Loop bound descriptor parameterized by IV width (`i32` or `i64`). -/
inductive FillBound
  | b32 (isLt : Bool) (bnd : Arg K i32)
  | b64 (isLt : Bool) (bnd : Arg K i64)
/-- Verify pure `.let_` tail ending in `.jump 0 (loopI + 1)` at IV width `32`/`64`. -/
@[expose] def checkJump0Inc1Ext (is32 : Bool) (env : Array SymExt) {rs : List Ty}
    (tf : TFlat rs) : Bool := TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun op k => isTotalPureOp op.code &&
        checkJump0Inc1Ext is32 (env ++ (evalSymOpExt is32 env op).toArray) k)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun {ts} j args =>
      match ts, j, args with
      | [.bits w], 0, (nextArg, ()) =>
        w == (if is32 then 32 else 64) && matchInc1Ext is32 (argToSym is32 env nextArg)
      | _, _, _ => false)
    (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf
/-- Match `1..8` constant-fill stores interleaved with pure `.let_`s
ending in `checkJump0Inc1Ext`. -/
@[expose]
def matchMultiBodyTail (is32 : Bool) (env : Array SymExt) (acc : List StoreSpec) {rs : List Ty}
    (tf : TFlat rs) : Option (List StoreSpec) :=
  TFlat.casesOn (motive_1 := fun _ => Option (List StoreSpec)) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchMultiBodyTail is32 (env ++ (evalSymOpExt is32 env op).toArray) acc k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun valArg addrArg cont =>
      if acc.length ≥ 8 then none
      else Arg.casesOn valArg (fun _ => none) fun v =>
        Option.casesOn (splatVal64 v) none fun sf =>
          Option.casesOn (matchAddrExt is32 sf.1 (argToSym is32 env addrArg)) none fun bo =>
            let st : StoreSpec := { base := bo.1, off? := bo.2, shift := sf.1, fill64 := sf.2 }
            if checkJump0Inc1Ext is32 env cont then some (st :: acc).reverse
            else matchMultiBodyTail is32 env (st :: acc) cont)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none)
    (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf
/-- Match a pure `.let_` prefix + `.jnz` on `i <u bnd` / `i ≤u bnd` + `matchMultiBodyTail`. -/
@[expose] def matchMultiFillBody (is32 : Bool) (env : Array SymExt) {rs : List Ty}
    (tf : TFlat rs) : Option (FillBound × List StoreSpec) :=
  TFlat.casesOn (motive_1 := fun _ => Option (FillBound × List StoreSpec)) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchMultiFillBody is32 (env ++ (evalSymOpExt is32 env op).toArray) k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t _ => SymExt.casesOn (argToSym is32 env c) none none (fun _ => none) (fun _ => none)
        (fun _ => none) (fun _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
        (fun isLt bnd =>
          if !is32 then (matchMultiBodyTail false env [] t).map (FillBound.b64 isLt bnd, ·)
          else none)
        (fun isLt bnd =>
          if is32 then (matchMultiBodyTail true env [] t).map (FillBound.b32 isLt bnd, ·)
          else none)
        none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf
/-- Remaining sequential 64-bit stores continuing into `cont pushed`. -/
@[expose] def mkSeqStoresGo {rs : List Ty} (fill64 : BitVec 64) :
    Nat → Nat → (Nat → TFlat rs) → TFlat rs
  | m, 0, cont => cont (m - 1)
  | m, r + 1, cont => .let_ (op2 (.add i64) (.var (m - 1)) (.imm (BitVec.ofNat 64 (8 * m))))
      (.store (t := i64) (.imm fill64) (.var 0)
        (mkSeqStoresGo fill64 (m + 1) r cont))
/-- Emit `n64` sequential `i64` stores from `ptr0` at `.var 0`, then pass pushed depth to `cont`. -/
@[expose] def mkSeqStores {rs : List Ty} (fill64 : BitVec 64) :
    Nat → (Nat → TFlat rs) → TFlat rs
  | 0, _ => .hlt
  | r + 1, cont => .store (t := i64) (.imm fill64) (.var 0) (mkSeqStoresGo fill64 1 r cont)
/-- Emit sequential 64-bit store chains for every stream in `stores`, then jump to label `0`
with `i + stepK`. -/
@[expose] def emitWideStreams {rs : List Ty} (w stepK : Nat)
    (rem : List StoreSpec) (d iDepth i64Depth : Nat) : TFlat rs := List.casesOn rem
    (.let_ (op2 (.add (.bits w)) (.var iDepth) (.imm (BitVec.ofNat w stepK)))
      (.jump (ts := [.bits w]) 0 (.var 0, ())))
    fun st rest =>
      let n64 := stepK / (8 >>> st.shift)
      let afterOff (d1 iD1 i64D1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
        let afterShift (d2 iD2 i64D2 : Nat) (scaledVar : Arg K i64) : TFlat rs :=
          .let_ (op2 (.add i64) (tArgShift d2 st.base) scaledVar)
            (mkSeqStores st.fill64 n64 (fun pushed =>
              emitWideStreams w stepK rest (d2 + 1 + pushed)
                (iD2 + 1 + pushed) (i64D2 + 1 + pushed)))
        if st.shift == 0 then afterShift d1 iD1 i64D1 idxVar
        else .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 st.shift)))
            (afterShift (d1 + 1) (iD1 + 1) (i64D1 + 1) (.var 0))
      Option.casesOn st.off? (afterOff d iDepth i64Depth (.var i64Depth)) fun off =>
        .let_ (op2 (.add i64) (.var i64Depth) (tArgShift d off))
          (afterOff (d + 1) (iDepth + 1) (i64Depth + 1) (.var 0))
termination_by structural rem
/-- Wide-loop body for `w ∈ {32, 64}` and `1..8` constant-fill streams (`label 0` = wide,
`label 1` = bottom-tested scalar tail, `label 2` = shared exit), assuming `limit = bound - stepK`
is at `.var 0` of `GOuter'` and `bound` / `stores` are shifted into `GOuter'`. -/
@[expose] def mkMultiWideBody {rs : List Ty} (w : Nat) (isLt : Bool) (bound : Arg K (.bits w))
    (stores : List StoreSpec) (stepK : Nat) : TFlat rs :=
  let hMask : (Ty.bits w).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let bodyTrue : TFlat rs :=
    if w == 32 then .let_ (op1 (.zext 32 64) (.var 1))
        (emitWideStreams w stepK stores 3 2 0)
    else emitWideStreams w stepK stores 2 1 1
  .let_ (op2 (.cmp .ule (.bits w) .bool hMask) (.var 0) (.var 1))
    (.jnz (.var 0) bodyTrue
      (.let_ (op2 (.cmp cmpOp (.bits w) .bool hMask) (.var 1) (tArgShift 2 bound))
        (.jnz (.var 0)
          (.jump (ts := [.bits w]) 1 (.var 2, ()))
          (.jump (ts := [.bits w]) 2 (.var 2, ())))))
/-- All unordered pairs `(x, y)` with `x` preceding `y` in `xs`. -/
@[expose] def allIdxPairs {α : Type} (xs : List α) : List (α × α) :=
  List.casesOn xs [] fun x rest => rest.map (x, ·) ++ allIdxPairs rest
termination_by structural xs

/-- Emit runtime pairwise disjointness checks `(hi_a ≤u lo_b) || (hi_b ≤u lo_a)` over recorded
`(loLvl, hiLvl)` pairs; falls back to `jump 1 initArg` if any pair may overlap. -/
@[expose] def mkPairChecks {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w))
    (ps : List ((Nat × Nat) × (Nat × Nat))) (d : Nat) : TFlat rs :=
  List.casesOn ps (.jump (ts := [.bits w]) 0 (tArgShift d initArg, ())) fun p rest =>
    let hM : i64.mask = Ty.bool := rfl
    .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - 1 - p.1.2)) (.var (d - 1 - p.2.1)))
      (.let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - p.2.2)) (.var (d - p.1.1)))
        (.let_ (op2 (.or .bool) (.var 1) (.var 0))
          (.jnz (.var 0)
            (mkPairChecks w initArg rest (d + 3))
            (.jump (ts := [.bits w]) 1 (tArgShift (d + 3) initArg, ())))))
termination_by structural ps

/-- Compute `[lo_a, hi_a)` bounds for each stream and check no-wrap (`lo_a ≤u hi_a`), then emit
pairwise disjointness checks. -/
@[expose] def mkStreamBounds {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w))
    (rem64Lvl init64Lvl : Nat) (rem : List StoreSpec) (d : Nat) (ivs : List (Nat × Nat)) :
    TFlat rs :=
  List.casesOn rem (mkPairChecks w initArg (allIdxPairs ivs) d) fun st rest =>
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
           else .let_ (op2 (.shl i64) (.var (d3 - 1 - rem64Lvl)) (.imm (BitVec.ofNat 64 st.shift)))
               (afterTot (d3 + 1) (.var 0)))
      if st.shift == 0 then withScaled d1 idxVar
      else .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 st.shift)))
          (withScaled (d1 + 1) (.var 0))
    Option.casesOn st.off? (withIdx d (.var (d - 1 - init64Lvl))) fun off =>
      .let_ (op2 (.add i64) (.var (d - 1 - init64Lvl)) (tArgShift d off))
        (withIdx (d + 1) (.var 0))
termination_by structural rem

/-- Compute runtime disjointness checks inside `.group wb` after `cmpOp`, `rem ≥u stepK`, and
`limit = bound - stepK` have pushed 4 outer locals (`rem` at `.var 2`); `stores` and `initArg` are
already shifted by 4. Passes to `label 0` (`wb`) or falls back to `label 1` (`doWhileBody`). -/
@[expose] def mkDisjointCheckAfterStep {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w))
    (stores : List StoreSpec) : TFlat rs :=
  let hM64 : i64.mask = Ty.bool := rfl
  if hw : w = 32 then .let_ (op1 (.zext 32 64) (.var 2))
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
  let mult := if stores.length ≤ 1 then min unrollN 64
    else if maxSh == minSh then min unrollN 4
    else 1
  mult * maxK64

/-! ## Order-preserving `U×` counted loop unrolling (`unrollCountedSingle`) -/

/-- Verify an inner join entry block `k1` only executes pure `.let_`s/loads/stores/`.jnz` and
jumps to local label `0` or outer loop label `targetL` (with `loopI + 1`). -/
@[expose] def checkJoinEntry0 (is32 : Bool) (env : Array SymExt) (targetL : Nat) {rs : List Ty}
    (tf : TFlat rs) : Bool := TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun op k => isTotalPureOp op.code &&
        checkJoinEntry0 is32 (env ++ (evalSymOpExt is32 env op).toArray) targetL k)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ k => checkJoinEntry0 is32 (env.push .other) targetL k)
    (fun _ _ k => checkJoinEntry0 is32 env targetL k)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun _ t e => checkJoinEntry0 is32 env targetL t && checkJoinEntry0 is32 env targetL e)
    (fun {ts} j args =>
      if j == 0 then true
      else if j == targetL then
        match ts, args with
        | [.bits w], (nextArg, ()) =>
          w == (if is32 then 32 else 64) && matchInc1Ext is32 (argToSym is32 env nextArg)
        | _, _ => false
      else false)
    (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf

set_option backward.match.sparseCases true in
/-- Verify every exit of `tf` is a jump to loop label `targetL` passing `loopI + 1`, allowing
loads, stores, branches, and single-block acyclic join `.group`s. -/
@[expose] def checkTrueArmCounted (is32 : Bool) (env : Array SymExt) (targetL : Nat)
    {rs : List Ty} : TFlat rs → Bool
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
@[expose] def countJumpTarget (targetL : Nat) {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => countJumpTarget targetL k) (fun _ k => countJumpTarget targetL k)
    (fun _ k => countJumpTarget targetL k) (fun _ _ k => countJumpTarget targetL k)
    (fun _ _ k => countJumpTarget targetL k) (fun _ _ _ _ k _ => countJumpTarget targetL k)
    (fun _ _ _ _ _ k => countJumpTarget targetL k) (fun _ _ _ _ k => countJumpTarget targetL k)
    (fun _ _ _ _ k => countJumpTarget targetL k)
    (fun _ t e => countJumpTarget targetL t + countJumpTarget targetL e)
    (fun j _ => if j == targetL then 1 else 0) (fun _ => 0) (fun _ _ _ => 0) 0
    (fun {sig} bs k =>
      countJumpTargetB (targetL + sig.length) bs + countJumpTarget (targetL + sig.length) k)
termination_by structural tf

/-- Block-list companion of `countJumpTarget`. -/
@[expose] def countJumpTargetB (targetL : Nat) {rs : List Ty} {sig : List (List Ty)}
    (tb : TBlocks rs sig) : Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) tb 0 fun b bs =>
    countJumpTarget targetL b + countJumpTargetB targetL bs
termination_by structural tb
end

/-- Match a counted loop body `(header + jnz cond trueArm falseArm)` with single exit
`jump 0 (loopI + 1)` in `trueArm`. -/
@[expose] def matchCountedBody (is32 : Bool) (env : Array SymExt) {rs : List Ty} (tf : TFlat rs) :
    Option FillBound := TFlat.casesOn (motive_1 := fun _ => Option FillBound) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchCountedBody is32 (env ++ (evalSymOpExt is32 env op).toArray) k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t _ =>
      if countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t then
        SymExt.casesOn (argToSym is32 env c) none none (fun _ => none) (fun _ => none)
          (fun _ => none) (fun _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
          (fun isLt bnd => if !is32 then some (.b64 isLt bnd) else none)
          (fun isLt bnd => if is32 then some (.b32 isLt bnd) else none)
          none
      else none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Extract `header + trueArm` from a matched counted loop body, dropping the `.jnz` exit arm. -/
@[expose] def stripJnzTrue {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun op k => .let_ op (stripJnzTrue k))
    (fun s k => .roAddr s k) (fun s k => .fnAddr s k) (fun t a k => .load t a k)
    (fun v a k => .store v a k) (fun f _ bs a k h => .call f bs (hint := h) a k)
    (fun tbl _ bs i a k => .callTable tbl bs i a k) (fun fn _ bs a k => .callInd fn bs a k)
    (fun sz al ts b k => .stackalloc sz al ts b k) (fun _ t _ => t)
    (fun j a => .jump j a) (fun vs => .ret vs) (fun f _ a => .exit f a) .hlt
    (fun bs k => .group bs k)
termination_by structural tf

/-- Extract `header + falseArm` from a matched counted loop body, keeping header pure lets. -/
@[expose] def stripJnzFalse {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun op k => .let_ op (stripJnzFalse k))
    (fun s k => .roAddr s k) (fun s k => .fnAddr s k) (fun t a k => .load t a k)
    (fun v a k => .store v a k) (fun f _ bs a k h => .call f bs (hint := h) a k)
    (fun tbl _ bs i a k => .callTable tbl bs i a k) (fun fn _ bs a k => .callInd fn bs a k)
    (fun sz al ts b k => .stackalloc sz al ts b k) (fun _ _ e => e)
    (fun j a => .jump j a) (fun vs => .ret vs) (fun f _ a => .exit f a) .hlt
    (fun bs k => .group bs k)
termination_by structural tf

mutual
/-- Replace `jump targetL (nextArg, ())` across `tf` (including nested acyclic `.group`s) with
`nextBody` bound to `nextArg`. -/
@[expose] def inlineJumpTarget {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (targetL d : Nat) (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k => .let_ op (inlineJumpTarget nextBody ivTy targetL (d + ts.length) k))
    (fun sym k => .roAddr sym (inlineJumpTarget nextBody ivTy targetL (d + 1) k))
    (fun sym k => .fnAddr sym (inlineJumpTarget nextBody ivTy targetL (d + 1) k))
    (fun t a k => .load t a (inlineJumpTarget nextBody ivTy targetL (d + 1) k))
    (fun v a k => .store v a (inlineJumpTarget nextBody ivTy targetL d k))
    (fun f _ bs args k h =>
      .call f bs (hint := h) args (inlineJumpTarget nextBody ivTy targetL (d + bs.length) k))
    (fun tbl _ bs idx args k =>
      .callTable tbl bs idx args (inlineJumpTarget nextBody ivTy targetL (d + bs.length) k))
    (fun fn _ bs args k =>
      .callInd fn bs args (inlineJumpTarget nextBody ivTy targetL (d + bs.length) k))
    (fun size align ts b k =>
      .stackalloc size align ts b (inlineJumpTarget nextBody ivTy targetL (d + ts.length) k))
    (fun c t e => .jnz c (inlineJumpTarget nextBody ivTy targetL d t)
        (inlineJumpTarget nextBody ivTy targetL d e))
    (fun {ts} j args =>
      if j == targetL then
        if h : ts = [ivTy] then
          letBindTup (h ▸ args) 0 (shiftTFlat 1 (d + 1) (shiftLabelsTFlat 0 targetL nextBody))
        else .jump j args
      else .jump j args)
    (fun vs => .ret vs) (fun f _ args => .exit f args) .hlt
    (fun {sig} bs k => .group (inlineJumpTargetB nextBody ivTy (targetL + sig.length) d bs)
        (inlineJumpTarget nextBody ivTy (targetL + sig.length) d k))
termination_by structural tf

/-- Block-list companion of `inlineJumpTarget`. -/
@[expose] def inlineJumpTargetB {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (targetL d : Nat) {sig : List (List Ty)} (tb : TBlocks rs sig) : TBlocks rs sig :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil fun {ts} {_} b bs =>
    .cons (inlineJumpTarget nextBody ivTy targetL (d + ts.length) b)
      (inlineJumpTargetB nextBody ivTy targetL d bs)
termination_by structural tb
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
  let wb : TFlat rs := .let_ (op2 (.cmp .ule (.bits w) .bool hMw) (.var 0) (.var 1))
      (.jnz (.var 0) chain
        (.let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) (.var 1) (tArgShift 6 bound))
          (.jnz (.var 0)
            (.jump (ts := [.bits w]) 1 (.var 2, ()))
            (.jump (ts := [.bits w]) 2 (.var 2, ())))))
  let innerK : TFlat rs := .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) initArg bound)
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

/-- Extract source variable index of a `copy i32`/`copy i64` op (non-recursive helper for
`isCopyLikeTail`). -/
@[expose] def copyLikeIdx {ts : List Ty} (op : Op K ts) : Option Nat :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option Nat := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option Nat := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option Nat := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option Nat := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option Nat := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option Nat := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → Option Nat := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option Nat := fun _ _ => none
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option Nat) op.code
    (fun t args =>
      if t == i32 || t == i64 then Arg.casesOn args.1 some (fun _ => none) else none)
    d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun _ _ _ _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none) dExt dExt dExt
    (fun _ _ => none) dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t op.args

/-- Check whether `x : SymExt` is a `.const32`. -/
@[expose] def isConst32Sym (x : SymExt) : Bool :=
  SymExt.casesOn (motive := fun _ => Bool) x false false (fun _ => false) (fun _ => false)
    (fun _ => false) (fun _ => true) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false

/-- Check if `tf` is the true arm of a `CopyWiden`-eligible 1-IV `u32`/`u64` copy loop (`1..4`
copy streams, plus optional constant `u32` poison store to `srcAddr` when single `u32` stream)
ending in `jump 0 (loopI + 1)`. -/
@[expose] def isCopyLikeTail (is32 : Bool) (env : Array SymExt)
    (loaded : Array (Option (Bool × Arg K i64 × Option (Arg K i64))))
    (nStreams : Nat) (singleU32Src? : Option (Arg K i64 × Option (Arg K i64)))
    (hasPoison : Bool) {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      if isTotalPureOp op.code then
        let syms := (evalSymOpExt is32 env op).toArray
        let lds := Option.casesOn (copyLikeIdx op) (ts.map fun _ => none).toArray fun idx =>
          if idx < loaded.size then #[loaded[loaded.size - 1 - idx]!] else #[none]
        isCopyLikeTail is32 (env ++ syms) (loaded ++ lds) nStreams singleU32Src? hasPoison k
      else false)
    (fun _ _ => false) (fun _ _ => false)
    (fun t a k =>
      if hasPoison then false
      else if t == i32 then
        Option.casesOn (matchAddrExt is32 2 (argToSym is32 env a)) false fun addr =>
          isCopyLikeTail is32 (env.push .other) (loaded.push (some (false, addr)))
            nStreams singleU32Src? false k
      else if t == i64 then
        Option.casesOn (matchAddrExt is32 3 (argToSym is32 env a)) false fun addr =>
          isCopyLikeTail is32 (env.push .other) (loaded.push (some (true, addr)))
            nStreams singleU32Src? false k
      else false)
    (fun {t} v a k =>
      if hasPoison then false
      else let poisonOk : Bool :=
          if t == i32 && nStreams == 1 then
            Option.casesOn singleU32Src? false fun srcAddr =>
              if isConst32Sym (argToSym is32 env v) = true then
                Option.casesOn (matchAddrExt is32 2 (argToSym is32 env a)) false fun pAddr =>
                  pAddr == srcAddr
              else false
          else false
        if poisonOk then isCopyLikeTail is32 env loaded nStreams singleU32Src? true k
        else Arg.casesOn v
          (fun idx =>
            if idx < loaded.size then
              Option.casesOn loaded[loaded.size - 1 - idx]! false fun p =>
                if nStreams < 4 && t == (if p.1 then i64 else i32) &&
                    (matchAddrExt is32 (if p.1 then 3 else 2) (argToSym is32 env a)).isSome then
                  let sSrc? := if nStreams == 0 && !p.1 then some p.2 else none
                  isCopyLikeTail is32 env loaded (nStreams + 1) sSrc? false k
                else false
            else false)
          (fun _ => false))
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun {ts} j args => List.casesOn (motive := fun s => Tup (Arg K) s → Bool) ts (fun _ => false)
        (fun t rest => Ty.casesOn (motive := fun t => ∀ r, Tup (Arg K) (t :: r) → Bool) t
            (fun _ _ => false)
            (fun w rest' =>
              List.casesOn (motive := fun s => Tup (Arg K) (.bits w :: s) → Bool) rest'
                (fun xs => Nat.casesOn j
                    (nStreams ≥ 1 && w == (if is32 then 32 else 64) &&
                      matchInc1Ext is32 (argToSym is32 env xs.1))
                    (fun _ => false))
                (fun _ _ _ => false))
            (fun _ _ _ => false) (fun _ _ _ _ => false) rest)
        args)
    (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf

/-- Check if `body` is a `CopyWiden`-eligible 1-IV `u32`/`u64` copy loop body. -/
@[expose] def isCopyLikeBody (is32 : Bool) (env : Array SymExt) {rs : List Ty} (tf : TFlat rs) :
    Bool := TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun op k =>
      if isTotalPureOp op.code then
        isCopyLikeBody is32 (env ++ (evalSymOpExt is32 env op).toArray) k
      else false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun c t _ =>
      SymExt.casesOn (argToSym is32 env c) false false (fun _ => false) (fun _ => false)
        (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
        (fun _ _ =>
          if !is32 then isCopyLikeTail false env (Array.replicate env.size none) 0 none false t
          else false)
        (fun _ _ =>
          if is32 then isCopyLikeTail true env (Array.replicate env.size none) 0 none false t
          else false)
        false)
    (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf

/-- True iff single-block group `(ts0, body, k)` is a `CopyWiden`-eligible 1-IV copy (or
copy+poison) loop that `ZeroPeel.unrollCountedSingle` / `peelSingle` must leave untouched for
`CopyWiden`. -/
@[expose] def isCopyLikeSingle {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) : Bool :=
  let isJump0W (w : Nat) : Bool := TFlat.casesOn (motive_1 := fun _ => Bool) k
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
      (fun {ts} j _ => j == 0 && ts == [.bits w])
      (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
  if ts0 == [i32] && isJump0W 32 then isCopyLikeBody true #[] body
  else if ts0 == [i64] && isJump0W 64 then isCopyLikeBody false #[] body
  else false

/-- True iff operand `a` references a variable marked `true` in `tainted`. -/
@[expose] def argUsesTaint (tainted : Array Bool) {t : Ty} (a : Arg K t) : Bool :=
  Arg.casesOn a (fun idx => if idx < tainted.size then tainted[tainted.size - 1 - idx]! else false)
    (fun _ => false)

/-- Tuple companion of `argUsesTaint`. -/
@[expose] def tupUsesTaint (tainted : Array Bool) {ts : List Ty} : Tup (Arg K) ts → Bool :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Bool) ts (fun _ => false) fun _ _ xs =>
    argUsesTaint tainted xs.1 || tupUsesTaint tainted xs.2
termination_by structural ts

mutual
/-- Conservative intra-body taint check: returns `true` if any `.store` address depends
on an earlier `.load` result (directly or through `.let_`s). -/
@[expose] def hasIndirectStoreAux (tainted : Array Bool) {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      let hasT := tupUsesTaint tainted op.args
      hasIndirectStoreAux (tainted ++ (ts.map fun _ => hasT).toArray) k)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ k => hasIndirectStoreAux (tainted.push true) k)
    (fun _ a k => argUsesTaint tainted a || hasIndirectStoreAux tainted k)
    (fun _ _ bs _ k _ => hasIndirectStoreAux (tainted ++ (bs.map fun _ => false).toArray) k)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ t e => hasIndirectStoreAux tainted t || hasIndirectStoreAux tainted e)
    (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
    (fun bs k => hasIndirectStoreBAux tainted bs || hasIndirectStoreAux tainted k)
termination_by structural tf

/-- Block-list companion of `hasIndirectStoreAux`. -/
@[expose] def hasIndirectStoreBAux (tainted : Array Bool) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb false fun {ts} {_} b bs =>
    hasIndirectStoreAux (tainted ++ (ts.map fun _ => false).toArray) b ||
    hasIndirectStoreBAux tainted bs
termination_by structural tb
end

/-- True iff `tf` contains any `.store` whose address depends on a `.load` within `tf`. -/
@[expose] def hasIndirectStore {rs : List Ty} (tf : TFlat rs) : Bool := hasIndirectStoreAux #[] tf

/-- Maximum `zpSize (stripJnzTrue body)` eligible for `2×` unrolling of pure read-only
single-block counted loops (`!hasStore step`). -/
@[expose] def unrollPureMaxSize : Nat := 16

set_option backward.match.sparseCases true in
/-- Attempt order-preserving `2×`/`4×` unrolling on a single-block counted loop `(body, k)`
(straight-line non-indirect store loops up to `zpSize ≤ 64`, pure read-only inner loops up to
`zpSize ≤ unrollPureMaxSize` at `2×`). -/
@[expose]
def unrollCountedSingle (unrollN : Nat) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) :
    Option (TFlat rs) :=
  if unrollN < 2 || unrollN > 64 then none
  else let step := stripJnzTrue body
    let fls := stripJnzFalse body
    let sz := zpSize step
    let hasSt := hasStore step
    if zpLoops step > 0 || zpJnz step > 0 || zpJumps 0 fls > 0 ||
        (hasSt && hasIndirectStore step) ||
        sz > (if hasSt then 64 else unrollPureMaxSize) then none
    else let u := if hasSt && sz ≤ 36 then min unrollN 4 else min unrollN 2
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
        | _, _ => ZeroPeelUnroll2.unrollCounted2Single unrollN sz (zpLoops step) (zpJnz step)
            (zpJumps 0 fls) hasSt (hasIndirectStore step) ts0 body k

mutual
/-- Remove dead label `dl` (`zpJumps dl tf == 0`) by decrementing every label index `j > dl`. -/
@[expose] def unshiftLabelsTFlat (dl : Nat) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun op k => .let_ op (unshiftLabelsTFlat dl k))
    (fun sym k => .roAddr sym (unshiftLabelsTFlat dl k))
    (fun sym k => .fnAddr sym (unshiftLabelsTFlat dl k))
    (fun t a k => .load t a (unshiftLabelsTFlat dl k))
    (fun v a k => .store v a (unshiftLabelsTFlat dl k))
    (fun f _ bs args k h => .call f bs (hint := h) args (unshiftLabelsTFlat dl k))
    (fun tbl _ bs idx args k => .callTable tbl bs idx args (unshiftLabelsTFlat dl k))
    (fun fn _ bs args k => .callInd fn bs args (unshiftLabelsTFlat dl k))
    (fun size align ts b k => .stackalloc size align ts b (unshiftLabelsTFlat dl k))
    (fun c t e => .jnz c (unshiftLabelsTFlat dl t) (unshiftLabelsTFlat dl e))
    (fun j args => .jump (if j > dl then j - 1 else j) args)
    (fun vs => .ret vs) (fun f _ args => .exit f args) .hlt
    (fun {sig} bs k => .group (unshiftLabelsTBlocks (dl + sig.length) bs)
        (unshiftLabelsTFlat (dl + sig.length) k))
termination_by structural tf

/-- Block-list companion of `unshiftLabelsTFlat`. -/
@[expose] def unshiftLabelsTBlocks (dl : Nat) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : TBlocks rs sig :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil fun b bs =>
    .cons (unshiftLabelsTFlat dl b) (unshiftLabelsTBlocks dl bs)
termination_by structural tb
end

/-! ## Constant-trip full loop unrolling (`constUnrollSingle`) -/

/-- Compile-time constant scalar assignment aligned with local `TFlat` bindings. -/
abbrev ConstEnv := Array (Option ((t : Ty) × Val t))

/-- Look up a compile-time constant scalar value for `a` against `env`. -/
@[expose] def resolveConstVal (env : ConstEnv) {t : Ty} (a : Arg K t) : Option (Val t) :=
  Arg.casesOn a
    (fun idx =>
      if idx < env.size then
        Option.casesOn env[env.size - 1 - idx]! none fun entry =>
          if h : entry.1 = t then some (h ▸ entry.2) else none
      else none)
    some

/-- Fold a binary `i32`/`i64` constant op if both operands resolve in `env`. -/
@[expose] def evalConstBitsBin (env : ConstEnv) (t : Ty) (args : Tup (Arg K) [t, t])
    (f32 : BitVec 32 → BitVec 32 → BitVec 32) (f64 : BitVec 64 → BitVec 64 → BitVec 64) :
    Option ((t : Ty) × Val t) :=
  if h : t = i32 then
    let xy := h ▸ args
    Option.casesOn (resolveConstVal env xy.1) none fun va =>
      Option.casesOn (resolveConstVal env xy.2.1) none fun vb => some ⟨i32, f32 va vb⟩
  else if h : t = i64 then
    let xy := h ▸ args
    Option.casesOn (resolveConstVal env xy.1) none fun va =>
      Option.casesOn (resolveConstVal env xy.2.1) none fun vb => some ⟨i64, f64 va vb⟩
  else none

/-- Constant-fold single-result `i32`/`i64` `.copy`, `.add`, `.sub` instructions. -/
@[expose] def evalConstOp1 (env : ConstEnv) {ts : List Ty} (op : Op K ts) :
    Option ((t : Ty) × Val t) :=
  let R := Option ((t : Ty) × Val t)
  let d1t : ∀ t, Tup (Arg K) [t] → R := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → R := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → R := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → R := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → R := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → R := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → R := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → R := fun _ _ => none
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → R) op.code
    (fun t args => (resolveConstVal env args.1).map fun v => ⟨t, v⟩)
    (fun t args => evalConstBitsBin env t args (· + ·) (· + ·))
    (fun t args => evalConstBitsBin env t args (· - ·) (· - ·))
    d2t d1t d2t d2t d2t d1t (fun _ _ _ => none) d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n
    d1n d1n d1n (fun _ _ _ _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none) dExt dExt dExt
    (fun _ _ => none) dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n d2n d2n (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t d2t d2t d2t
    (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ => none) d1t op.args

/-- Abstractly evaluate `op` to a list of optional typed constant values aligned with `ts`. -/
@[expose] def evalConstOp (env : ConstEnv) {ts : List Ty} (op : Op K ts) :
    List (Option ((t : Ty) × Val t)) :=
  let fb := ts.map fun _ => none
  List.casesOn ts fb fun _ rest =>
    List.casesOn rest (Option.casesOn (evalConstOp1 env op) fb fun r => [some r]) fun _ _ => fb

/-- Compute exact non-wrapping constant loop trip count (`none` if 0 trips or `.ule` wrap). -/
@[expose] def constTripCount? (w : Nat) (isLt : Bool) (initVal bndVal : BitVec w) : Option Nat :=
  if isLt then
    if initVal.toNat < bndVal.toNat then some (bndVal.toNat - initVal.toNat) else none
  else if initVal.toNat ≤ bndVal.toNat && bndVal.toNat + 1 < 2 ^ w then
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
  Option.casesOn (resolveConstVal constEnv initArg) none fun initVal =>
    Arg.casesOn bnd (fun _ => none) fun bndVal =>
      Option.casesOn (constTripCount? w isLt initVal bndVal) none fun trip =>
        if 1 ≤ trip && trip ≤ cfg.constUnrollMaxTrip && trip * sz ≤ cfg.constUnrollBudget then
          let exitBody := unshiftLabelsTFlat 0 fls
          some (letBindTup (ts := [.bits w]) (.imm initVal, ()) 0
            (mkConstUnrollChain step exitBody (.bits w) trip))
        else none

set_option backward.match.sparseCases true in
/-- Attempt full constant-trip unrolling (`1 ≤ trip ≤ cfg.constUnrollMaxTrip`) of a single-block
counted loop `(body, k)` into straight-line code with no loop wrapper. -/
@[expose] def constUnrollSingle (cfg : ZeroPeelConfig) (constEnv : ConstEnv) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if cfg.unrollN == 0 || cfg.constUnrollMaxTrip == 0 ||
      cfg.constUnrollMaxBody == 0 || cfg.constUnrollBudget == 0 then none
  else let step := stripJnzTrue body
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
  CmpOp.casesOn o
    (if c < lo then some false else none) (if c < lo then some true else none)
    (Bool.casesOn ivOnLeft (if c < lo then some true else none)
      (if c ≤ lo then some false else none))
    (Bool.casesOn ivOnLeft (if c ≤ lo then some true else none)
      (if c < lo then some false else none))
    (Bool.casesOn ivOnLeft (if c ≤ lo then some false else none)
      (if c < lo then some true else none))
    (Bool.casesOn ivOnLeft (if c < lo then some false else none)
      (if c ≤ lo then some true else none))
    none none none none

/-- Specialize a bitvector comparison against an immediate when `lo ≤ loopI.toNat`. -/
@[expose] def specCmpOpBits (w lo d w' : Nat) (o : CmpOp) (a b : Arg K (.bits w')) :
    Op K [.bool] :=
  if w' == w then
    let res? : Option Bool := Arg.casesOn a
        (fun i => Arg.casesOn b (fun _ => none) fun c =>
          if i == d then evalCmpIvGe o lo c.toNat true else none)
        (fun c => Arg.casesOn b
          (fun i => if i == d then evalCmpIvGe o lo c.toNat false else none)
          (fun _ => none))
    Option.casesOn res? ⟨.cmp o (.bits w') .bool rfl, (a, b, ())⟩ fun bv =>
      ⟨.copy .bool, (.imm bv, ())⟩
  else ⟨.cmp o (.bits w') .bool rfl, (a, b, ())⟩

/-- Replace a comparison of `loopI` (at var index `d`, known `lo ≤ loopI.toNat`) against an
immediate with a constant `.copy .bool (.imm bv)` when statically determined. -/
@[expose] def specCmpOp (w lo d : Nat) {ts : List Ty} (op : Op K ts) : Op K ts :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option (Op K [t]) := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option (Op K [t]) := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option (Op K [.bits n]) := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option (Op K [.bits n]) := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option (Op K [.bits n]) :=
    fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option (Op K [t]) := fun _ _ _ => none
  let dExt : ∀ m n, Tup (Arg K) [.bits m] → Option (Op K [.bits n]) := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option (Op K [.bits n, .bool]) :=
    fun _ _ => none
  let dMulw : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option (Op K [.bits n, .bits n]) :=
    fun _ _ => none
  let r? : Option (Op K ts) :=
    OpCode.casesOn (motive := fun s r _ => Tup (Arg K) s → Option (Op K r)) op.code
      d1t d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none) d2t d2t d2t d2t d2t d3n d3n d1t
      d1n d1n d1n d1n d1n
      (fun o tc =>
        Ty.casesOn (motive := fun t => ∀ m, m = t.mask → Tup (Arg K) [t, t] → Option (Op K [m])) tc
          (fun _ _ _ => none)
          (fun w' _ hm xy => some (hm.symm ▸ specCmpOpBits w lo d w' o xy.1 xy.2.1))
          (fun _ _ _ _ => none) (fun _ _ _ _ _ => none))
      (fun _ _ => none) (fun _ _ _ _ => none) dExt dExt dExt (fun _ _ => none) dAddc dAddc
      dMulw dMulw d2n d2n d2n d2n d2n d2n d2n d2n (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t d2t d2t d2t
      (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ => none) d1t op.args
  Option.casesOn r? op fun r => r

mutual
/-- Specialize comparisons on `loopI` (at var index `d`, known `lo ≤ loopI.toNat`) to constants. -/
@[expose] def specIvGeConst (w lo : Nat) {rs : List Ty} (d : Nat) (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k => .let_ (specCmpOp w lo d op) (specIvGeConst w lo (d + ts.length) k))
    (fun sym k => .roAddr sym (specIvGeConst w lo (d + 1) k))
    (fun sym k => .fnAddr sym (specIvGeConst w lo (d + 1) k))
    (fun t a k => .load t a (specIvGeConst w lo (d + 1) k))
    (fun v a k => .store v a (specIvGeConst w lo d k))
    (fun f _ bs args k h => .call f bs (hint := h) args (specIvGeConst w lo (d + bs.length) k))
    (fun tbl _ bs idx args k =>
      .callTable tbl bs idx args (specIvGeConst w lo (d + bs.length) k))
    (fun fn _ bs args k => .callInd fn bs args (specIvGeConst w lo (d + bs.length) k))
    (fun size align ts b k => .stackalloc size align ts (specIvGeConst w lo (d + 1) b)
        (specIvGeConst w lo (d + ts.length) k))
    (fun c t e => .jnz c (specIvGeConst w lo d t) (specIvGeConst w lo d e))
    (fun j args => .jump j args) (fun vs => .ret vs) (fun f _ args => .exit f args) .hlt
    (fun bs k => .group (specIvGeConstB w lo d bs) (specIvGeConst w lo d k))
termination_by structural tf

/-- Block-list companion of `specIvGeConst`. -/
@[expose] def specIvGeConstB (w lo : Nat) {rs : List Ty} (d : Nat)
    {sig : List (List Ty)} (tb : TBlocks rs sig) : TBlocks rs sig :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil fun {ts} {_} b bs =>
    .cons (specIvGeConst w lo (d + ts.length) b) (specIvGeConstB w lo d bs)
termination_by structural tb
end

/-- Replace the loop-exit `.jnz` false arm of a matched counted loop body with
`.jump exitL (.var d, ())` targeting a shared exit join block parameterized by `loopI`. -/
@[expose] def replaceJnzFalseWithExit {rs : List Ty} (ivTy : Ty) (exitL : Nat) (d : Nat)
    (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k => .let_ op (replaceJnzFalseWithExit ivTy exitL (d + ts.length) k))
    (fun s k => .roAddr s k) (fun s k => .fnAddr s k) (fun t a k => .load t a k)
    (fun v a k => .store v a k) (fun f _ bs a k h => .call f bs (hint := h) a k)
    (fun tbl _ bs i a k => .callTable tbl bs i a k) (fun fn _ bs a k => .callInd fn bs a k)
    (fun sz al ts b k => .stackalloc sz al ts b k)
    (fun c t _ => .jnz c t (.jump (ts := [ivTy]) exitL (.var d, ())))
    (fun j a => .jump j a) (fun vs => .ret vs) (fun f _ a => .exit f a) .hlt
    (fun bs k => .group bs k)
termination_by structural tf

/-- Chain `k` peeled iterations of `bodyWithExit` (each testing the loop guard and jumping to
shared exit label `1` on exit), ending with `.jump 0 (.var 0, ())` into the specialized tail
loop. -/
@[expose] def mkPeelPrefixChain {rs : List Ty} (bodyWithExit : TFlat rs) (ivTy : Ty) :
    Nat → TFlat rs
  | 0 => .jump (ts := [ivTy]) 0 (.var 0, ())
  | k + 1 => inlineJumpTarget (mkPeelPrefixChain bodyWithExit ivTy k) ivTy 0 0 bodyWithExit

/-- Non-recursive per-op helper for `scanIvCmp` (avoids 3x recursive `OpCode.casesOn` bloat). -/
@[expose] def scanIvCmpOp (w initNat maxK d : Nat) {ts : List Ty} (op : Op K ts) : Option Nat :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option Nat := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option Nat := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option Nat := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option Nat := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option Nat := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option Nat := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → Option Nat := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option Nat := fun _ _ => none
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option Nat) op.code
    d1t d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none) d2t d2t d2t d2t d2t d3n d3n d1t
    d1n d1n d1n d1n d1n
    (fun o tc =>
      Ty.casesOn (motive := fun t => ∀ m, m = t.mask → Tup (Arg K) [t, t] → Option Nat) tc
        (fun _ _ _ => none)
        (fun w' _ _ xy =>
          if w' == w then
            let check (c : Nat) (ivLeft : Bool) : Option Nat :=
              if initNat ≤ c && c < initNat + maxK then
                CmpOp.casesOn o (some (c + 1)) (some (c + 1))
                  (if ivLeft then if initNat < c then some c else none else some (c + 1))
                  (if ivLeft then some (c + 1) else if initNat < c then some c else none)
                  (if ivLeft then some (c + 1) else if initNat < c then some c else none)
                  (if ivLeft then if initNat < c then some c else none else some (c + 1))
                  none none none none
              else none
            Arg.casesOn xy.1
              (fun i => Arg.casesOn xy.2.1 (fun _ => none) fun c =>
                if i == d then check c.toNat true else none)
              (fun c => Arg.casesOn xy.2.1
                (fun i => if i == d then check c.toNat false else none) (fun _ => none))
          else none)
        (fun _ _ _ _ => none) (fun _ _ _ _ _ => none))
    (fun _ _ => none) (fun _ _ _ _ => none) dExt dExt dExt (fun _ _ => none) dAddc dAddc
    d2n d2n d2n d2n d2n d2n d2n d2n d2n d2n (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none) (fun _ => none)
    (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t d2t d2t d2t
    (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t op.args

mutual
/-- Scan `tf` (with `loopI` of width `w` at var index `d`) for comparisons of `loopI` against
constants `c ∈ [initNat, initNat + maxK)`, returning `(hitCount, maxRequiredLo)`. -/
@[expose] def scanIvCmp (w initNat maxK : Nat) {rs : List Ty} (d : Nat) (tf : TFlat rs) :
    Nat × Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat × Nat) tf
    (fun {ts} op k =>
      let r := scanIvCmp w initNat maxK (d + ts.length) k
      Option.casesOn (scanIvCmpOp w initNat maxK d op) r fun lo => (r.1 + 1, max r.2 lo))
    (fun _ k => scanIvCmp w initNat maxK (d + 1) k) (fun _ k => scanIvCmp w initNat maxK (d + 1) k)
    (fun _ _ k => scanIvCmp w initNat maxK (d + 1) k) (fun _ _ k => scanIvCmp w initNat maxK d k)
    (fun _ _ bs _ k _ => scanIvCmp w initNat maxK (d + bs.length) k)
    (fun _ _ bs _ _ k => scanIvCmp w initNat maxK (d + bs.length) k)
    (fun _ _ bs _ k => scanIvCmp w initNat maxK (d + bs.length) k)
    (fun _ _ ts b k =>
      let r1 := scanIvCmp w initNat maxK (d + 1) b
      let r2 := scanIvCmp w initNat maxK (d + ts.length) k
      (r1.1 + r2.1, max r1.2 r2.2))
    (fun _ t e =>
      let r1 := scanIvCmp w initNat maxK d t
      let r2 := scanIvCmp w initNat maxK d e
      (r1.1 + r2.1, max r1.2 r2.2))
    (fun _ _ => (0, 0)) (fun _ => (0, 0)) (fun _ _ _ => (0, 0)) (0, 0)
    (fun bs k =>
      let r1 := scanIvCmpB w initNat maxK d bs
      let r2 := scanIvCmp w initNat maxK d k
      (r1.1 + r2.1, max r1.2 r2.2))
termination_by structural tf

/-- Block-list companion of `scanIvCmp`. -/
@[expose] def scanIvCmpB (w initNat maxK : Nat) {rs : List Ty} (d : Nat)
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Nat × Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat × Nat) tb (0, 0) fun {ts} {_} b bs =>
    let r1 := scanIvCmp w initNat maxK (d + ts.length) b
    let r2 := scanIvCmpB w initNat maxK d bs
    (r1.1 + r2.1, max r1.2 r2.2)
termination_by structural tb
end

/-- Extract `(headerDepth, trueArm)` from a matched counted loop body. -/
@[expose] def getJnzTrueWithDepth {rs : List Ty} (d : Nat) (tf : TFlat rs) :
    Option (Nat × TFlat rs) := TFlat.casesOn (motive_1 := fun _ => Option (Nat × TFlat rs)) tf
    (fun {ts} _ k => getJnzTrueWithDepth (d + ts.length) k)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ t _ => some (d, t)) (fun _ _ => none) (fun _ => none)
    (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Width-polymorphic worker for `tryPeelSwitchPrefix`. -/
@[expose] def tryPeelSwitchPrefixArm (cfg : ZeroPeelConfig) (constEnv : ConstEnv) {rs : List Ty}
    (w : Nat) (initArg : Arg K (.bits w)) (body : TFlat rs) : Option (TFlat rs) :=
  let step := stripJnzTrue body
  let sz := zpSize step
  Option.casesOn (resolveConstVal constEnv initArg) none fun initVal =>
    Option.casesOn (getJnzTrueWithDepth 0 body) none fun dt =>
      let r := scanIvCmp w initVal.toNat cfg.switchPeelMax dt.1 dt.2
      let peelK := r.2 - initVal.toNat
      if r.1 ≥ 2 && 2 ≤ peelK && peelK ≤ cfg.switchPeelMax &&
          initVal.toNat + peelK < 2 ^ w && peelK * sz ≤ 320 then
        let exitBlk := stripJnzFalse body
        let bodyExit := replaceJnzFalseWithExit (.bits w) 1 0 body
        let tailBody := specIvGeConst w r.2 0 bodyExit
        let peeledEntry := letBindTup (ts := [.bits w]) (.imm initVal, ()) 0
            (mkPeelPrefixChain bodyExit (.bits w) peelK)
        some (.group (sig := [[.bits w]]) (.cons exitBlk .nil)
          (.group (sig := [[.bits w]]) (.cons tailBody .nil) peeledEntry))
      else none

set_option backward.match.sparseCases true in
/-- Peel `K` (`2 ≤ K ≤ cfg.switchPeelMax`) head iterations of a constant-IV strict-`<u`
(`isLt = true`) counted loop containing a multi-case switch on `loopI`, sharing a single exit
join block (`stripJnzFalse body`) and specializing the tail loop (`loopI ≥ initVal + K`) via
`specIvGeConst`. -/
@[expose] def tryPeelSwitchPrefix (cfg : ZeroPeelConfig) (constEnv : ConstEnv) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if cfg.peelBudget == 0 || cfg.switchPeelMax < 2 then none
  else let step := stripJnzTrue body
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
  if d ≥ nParams && d - nParams ≤ idx && idx < d then some (nParams - 1 - (idx - (d - nParams)))
  else none

/-- Abstractly evaluate `op` for bounded-step detection (`param + imm`, `step <u imm`). -/
@[expose] def evalStepSymOp (nParams d : Nat) (env : Array StepSym) {ts : List Ty}
    (op : Op K ts) : List StepSym :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option StepSym := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option StepSym := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option StepSym := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option StepSym := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option StepSym := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option StepSym := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → Option StepSym := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option StepSym := fun _ _ => none
  let r? : Option StepSym :=
    OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option StepSym) op.code
      d1t
      (fun t args =>
        if h : t = i64 then
          let xy := h ▸ args
          some (Arg.casesOn xy.1
            (fun i => Arg.casesOn xy.2.1 (fun _ => .other) fun (c : BitVec 64) =>
              ((argToParamIdx nParams d i).map fun p => StepSym.paramAdd p c.toNat).getD .other)
            (fun (c : BitVec 64) => Arg.casesOn xy.2.1
              (fun i =>
                ((argToParamIdx nParams d i).map fun p => StepSym.paramAdd p c.toNat).getD .other)
              (fun _ => .other)))
        else none)
      d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none) d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n
      d1n d1n d1n
      (fun o t _ _ args =>
        if h : t = i64 then
          let xy := h ▸ args
          let check (i m : Nat) (isLe : Bool) : StepSym := StepSym.casesOn (lookupStepSym env i)
              (fun p c => .cmpLtBound p c m isLe) (fun _ _ _ _ => .other) .other
          let onVI (isLe : Bool) : StepSym := Arg.casesOn xy.1
              (fun i => Arg.casesOn xy.2.1 (fun _ => .other) fun (m : BitVec 64) =>
                check i m.toNat isLe)
              (fun _ => .other)
          let onIV (isLe : Bool) : StepSym :=
            Arg.casesOn xy.1 (fun _ => .other) fun (m : BitVec 64) =>
              Arg.casesOn xy.2.1 (fun i => check i m.toNat isLe) (fun _ => .other)
          some (CmpOp.casesOn o .other .other (onVI false) (onVI true) (onIV false) (onIV true)
            .other .other .other .other)
        else none)
      (fun _ _ => none) (fun _ _ _ _ => none) dExt dExt dExt (fun _ _ => none) dAddc dAddc
      d2n d2n d2n d2n d2n d2n d2n d2n d2n d2n (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t d2t d2t d2t
      (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ => none) d1t op.args
  Option.casesOn r? (ts.map fun _ => .other) fun s => [s]

/-- Extract the `n`-th operand (0-based) from an argument tuple. -/
@[expose] def getTupArgAt {ts : List Ty} : Tup (Arg K) ts → Nat → Option ((t : Ty) × Arg K t) :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Nat → Option ((t : Ty) × Arg K t)) ts
    (fun _ _ => none)
    (fun t _ xs n => Nat.casesOn n (some ⟨t, xs.1⟩) fun n' => getTupArgAt xs.2 n')
termination_by structural ts

/-- Non-recursive `.jnz` step-match helper for `findBoundedStep`. -/
@[expose] def findBoundedStepJnz {rs : List Ty} (env : Array StepSym) (c : Arg K .bool)
    (t e : TFlat rs) : Option (Nat × Nat × Nat × Bool) :=
  let R := Option (Nat × Nat × Nat × Bool)
  Arg.casesOn c
    (fun ci => StepSym.casesOn (lookupStepSym env ci) (fun _ _ => none)
      (fun pIdx stepC bndM isLe => TFlat.casesOn (motive_1 := fun _ => R) t
        (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
        (fun _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
        (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
        (fun j backArgs =>
          if j == 0 && zpJumps 0 e == 0 && stepC > 0 then
            Option.casesOn (getTupArgAt backArgs pIdx) none fun entry =>
              if h : entry.1 = i64 then Arg.casesOn (h ▸ entry.2 : Arg K i64)
                (fun bi => StepSym.casesOn (lookupStepSym env bi)
                  (fun p2 c2 =>
                    if p2 == pIdx && c2 == stepC then some (pIdx, stepC, bndM, isLe) else none)
                  (fun _ _ _ _ => none) none)
                (fun _ => none)
              else none
          else none)
        (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none))
      none)
    (fun _ => none)

/-- Heuristic scan along the unique backedge spine for `sh2 = sh + C; sh2 <u/≤u M; jnz`. -/
@[expose] def findBoundedStep {rs : List Ty} (nParams d : Nat) (env : Array StepSym)
    (tf : TFlat rs) : Option (Nat × Nat × Nat × Bool) :=
  TFlat.casesOn (motive_1 := fun _ => Option (Nat × Nat × Nat × Bool)) tf
    (fun {ts} op k =>
      findBoundedStep nParams (d + ts.length) (env ++ (evalStepSymOp nParams d env op).toArray) k)
    (fun _ _ => none) (fun _ _ => none)
    (fun _ _ k => findBoundedStep nParams (d + 1) (env.push .other) k)
    (fun _ _ k => findBoundedStep nParams d env k)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t e =>
      Option.casesOn (findBoundedStepJnz env c t e)
        (if zpJumps 0 t == 1 && zpJumps 0 e == 0 then findBoundedStep nParams d env t
         else if zpJumps 0 e == 1 && zpJumps 0 t == 0 then findBoundedStep nParams d env e
         else none)
        some)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Remap a variable at depth `extra` inside an outlined join block with loop-local span `span`
and 2 captured `i64` variables `i0, i1 < span` (`i0` -> param 0 = index `extra + 1`,
`i1` -> param 1 = index `extra`, outer vars `≥ extra + span` ->
`extra + 2 + (idx - extra - span)`). -/
@[expose] def remapArg2 (span i0 i1 extra : Nat) {t : Ty} (a : Arg K t) : Option (Arg K t) :=
  Arg.casesOn a
    (fun idx =>
      if idx < extra then some (.var idx)
      else let rel := idx - extra
        if rel < span then
          if t == i64 then
            if rel == i0 then some (.var (extra + 1))
            else if rel == i1 then some (.var extra)
            else none
          else none
        else some (.var (extra + 2 + (rel - span))))
    (fun v => some (.imm v))

set_option backward.match.sparseCases true in
/-- Tuple companion of `remapArg2`. -/
@[expose] def remapTup2 (span i0 i1 extra : Nat) {ts : List Ty} :
    Tup (Arg K) ts → Option (Tup (Arg K) ts) :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Option (Tup (Arg K) s)) ts
    (fun _ => some ())
    (fun _ _ xs =>
      match remapArg2 span i0 i1 extra xs.1, remapTup2 span i0 i1 extra xs.2 with
      | some a', some r' => some (a', r') | _, _ => none)
termination_by structural ts

set_option backward.match.sparseCases true in
mutual
/-- Remap free loop-local variables in `tf` (with `span` loop locals) into a 2-param `[i64, i64]`
outlined join block. -/
@[expose] def remapTFlat2 (span i0 i1 : Nat) {rs : List Ty} (extra : Nat) (tf : TFlat rs) :
    Option (TFlat rs) := TFlat.casesOn (motive_1 := fun _ => Option (TFlat rs)) tf
    (fun {ts} op k =>
      match remapTup2 span i0 i1 extra op.args, remapTFlat2 span i0 i1 (extra + ts.length) k with
      | some args', some k' => some (.let_ ⟨op.code, args'⟩ k') | _, _ => none)
    (fun sym k => (remapTFlat2 span i0 i1 (extra + 1) k).map (.roAddr sym))
    (fun sym k => (remapTFlat2 span i0 i1 (extra + 1) k).map (.fnAddr sym))
    (fun t a k => match remapArg2 span i0 i1 extra a, remapTFlat2 span i0 i1 (extra + 1) k with
      | some a', some k' => some (.load t a' k') | _, _ => none)
    (fun v a k => match remapArg2 span i0 i1 extra v, remapArg2 span i0 i1 extra a,
        remapTFlat2 span i0 i1 extra k with
      | some v', some a', some k' => some (.store v' a' k') | _, _, _ => none)
    (fun f _ bs args k h =>
      match remapTup2 span i0 i1 extra args, remapTFlat2 span i0 i1 (extra + bs.length) k with
      | some args', some k' => some (.call f bs (hint := h) args' k') | _, _ => none)
    (fun tbl _ bs idx args k => match remapArg2 span i0 i1 extra idx,
        remapTup2 span i0 i1 extra args, remapTFlat2 span i0 i1 (extra + bs.length) k with
      | some idx', some args', some k' => some (.callTable tbl bs idx' args' k') | _, _, _ => none)
    (fun fn _ bs args k => match remapArg2 span i0 i1 extra fn, remapTup2 span i0 i1 extra args,
        remapTFlat2 span i0 i1 (extra + bs.length) k with
      | some fn', some args', some k' => some (.callInd fn' bs args' k') | _, _, _ => none)
    (fun size align ts b k => match remapTFlat2 span i0 i1 (extra + 1) b,
        remapTFlat2 span i0 i1 (extra + ts.length) k with
      | some b', some k' => some (.stackalloc size align ts b' k') | _, _ => none)
    (fun c t e => match remapArg2 span i0 i1 extra c, remapTFlat2 span i0 i1 extra t,
        remapTFlat2 span i0 i1 extra e with
      | some c', some t', some e' => some (.jnz c' t' e') | _, _, _ => none)
    (fun j args => (remapTup2 span i0 i1 extra args).map (.jump j))
    (fun vs => (remapTup2 span i0 i1 extra vs).map .ret)
    (fun f _ args => (remapTup2 span i0 i1 extra args).map (.exit f))
    (some .hlt)
    (fun bs k => match remapTBlocks2 span i0 i1 extra bs, remapTFlat2 span i0 i1 extra k with
      | some bs', some k' => some (.group bs' k') | _, _ => none)
termination_by structural tf

/-- Block-list companion of `remapTFlat2`. -/
@[expose] def remapTBlocks2 (span i0 i1 : Nat) {rs : List Ty} (extra : Nat)
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Option (TBlocks rs sig) :=
  TBlocks.casesOn (motive_2 := fun s _ => Option (TBlocks rs s)) tb (some .nil)
    fun {ts} {_} b bs =>
      match remapTFlat2 span i0 i1 (extra + ts.length) b, remapTBlocks2 span i0 i1 extra bs with
      | some b', some bs' => some (.cons b' bs') | _, _ => none
termination_by structural tb
end

/-- Heuristic scan collecting free loop-local variable indices in `[extra, extra + span)`. -/
@[expose] def collectFreeArg (extra span : Nat) {t : Ty} (a : Arg K t)
    (acc : List (Nat × Ty)) : List (Nat × Ty) := Arg.casesOn a
    (fun idx =>
      if extra ≤ idx && idx < extra + span then
        let rel := idx - extra
        if acc.any (fun p => p.1 == rel) then acc else (rel, t) :: acc
      else acc)
    (fun _ => acc)

/-- Tuple companion of `collectFreeArg`. -/
@[expose] def collectFreeTup (extra span : Nat) {ts : List Ty} :
    Tup (Arg K) ts → List (Nat × Ty) → List (Nat × Ty) :=
  List.casesOn (motive := fun s => Tup (Arg K) s → List (Nat × Ty) → List (Nat × Ty)) ts
    (fun _ acc => acc)
    (fun _ _ xs acc => collectFreeTup extra span xs.2 (collectFreeArg extra span xs.1 acc))
termination_by structural ts

mutual
/-- Collect distinct free loop-local variables referenced by `tf` (up to `span`). -/
@[expose] def collectFreeLocal (span : Nat) {rs : List Ty} (extra : Nat) (tf : TFlat rs)
    (acc : List (Nat × Ty)) : List (Nat × Ty) :=
  TFlat.casesOn (motive_1 := fun _ => List (Nat × Ty)) tf
    (fun {ts} op k =>
      collectFreeLocal span (extra + ts.length) k (collectFreeTup extra span op.args acc))
    (fun _ k => collectFreeLocal span (extra + 1) k acc)
    (fun _ k => collectFreeLocal span (extra + 1) k acc)
    (fun _ a k => collectFreeLocal span (extra + 1) k (collectFreeArg extra span a acc))
    (fun v a k => collectFreeLocal span extra k
        (collectFreeArg extra span a (collectFreeArg extra span v acc)))
    (fun _ _ bs args k _ =>
      collectFreeLocal span (extra + bs.length) k (collectFreeTup extra span args acc))
    (fun _ _ bs idx args k => collectFreeLocal span (extra + bs.length) k
        (collectFreeArg extra span idx (collectFreeTup extra span args acc)))
    (fun fn _ bs args k => collectFreeLocal span (extra + bs.length) k
        (collectFreeArg extra span fn (collectFreeTup extra span args acc)))
    (fun _ _ ts b k =>
      collectFreeLocal span (extra + ts.length) k (collectFreeLocal span (extra + 1) b acc))
    (fun c t e => collectFreeLocal span extra e
        (collectFreeLocal span extra t (collectFreeArg extra span c acc)))
    (fun _ args => collectFreeTup extra span args acc) (fun vs => collectFreeTup extra span vs acc)
    (fun _ _ args => collectFreeTup extra span args acc)
    acc
    (fun bs k => collectFreeLocal span extra k (collectFreeLocalB span extra bs acc))
termination_by structural tf

/-- Block-list companion of `collectFreeLocal`. -/
@[expose] def collectFreeLocalB (span : Nat) {rs : List Ty} (extra : Nat)
    {sig : List (List Ty)} (tb : TBlocks rs sig) (acc : List (Nat × Ty)) : List (Nat × Ty) :=
  TBlocks.casesOn (motive_2 := fun _ _ => List (Nat × Ty)) tb acc fun {ts} {_} b bs =>
    collectFreeLocalB span extra bs (collectFreeLocal span (extra + ts.length) b acc)
termination_by structural tb
end

/-- Find the first `i64` index in `localTys` (for padding 0-free-var continuations). -/
@[expose] def firstI64Idx (i : Nat) (ts : List Ty) : Option Nat :=
  List.casesOn ts none fun t rest => if t == i64 then some i else firstI64Idx (i + 1) rest
termination_by structural ts

/-- Pick `(i0, i1)` covering the free loop-local `i64` variables of `e`. -/
@[expose] def pickTwoI64Locals {rs : List Ty} (localTys : List Ty) (e : TFlat rs) :
    Option (Nat × Nat) := List.casesOn (collectFreeLocal localTys.length 0 e [])
    ((firstI64Idx 0 localTys).map fun i => (i, i))
    fun p0 rest => List.casesOn rest
        (if p0.2 == i64 then some (p0.1, p0.1) else none)
        fun p1 rest2 => List.casesOn rest2
            (if p0.2 == i64 && p1.2 == i64 then some (p0.1, p1.1) else none)
            fun _ _ => none

/-- Walk the unique backedge spine of `body` tracking `localTys`, outlining the first large
non-backedge exit continuation (`zpSize e > 2`, `zpJumps 0 e == 0`) with `≤ 2` `i64` free locals
into a `[i64, i64]` join block (`label 1`) and shifting outer labels `≥ 1` along the skeleton. -/
@[expose] def outlineSpine {rs : List Ty} (localTys : List Ty) (tf : TFlat rs) :
    Option (TFlat rs × TFlat rs) :=
  let R := Option (TFlat rs × TFlat rs)
  TFlat.casesOn (motive_1 := fun _ => R) tf
    (fun {ts} op k => (outlineSpine (pushTypes ts localTys) k).map fun p => (p.1, .let_ op p.2))
    (fun _ _ => none) (fun _ _ => none)
    (fun t a k => (outlineSpine (t :: localTys) k).map fun p => (p.1, .load t a p.2))
    (fun v a k => (outlineSpine localTys k).map fun p => (p.1, .store v a p.2))
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t e =>
      if zpJumps 0 t == 1 && zpJumps 0 e == 0 then
        if zpSize e > 2 then
          Option.casesOn (pickTwoI64Locals localTys e) none fun ij =>
            if checkArg localTys i64 (.var ij.1) && checkArg localTys i64 (.var ij.2) then
              Option.casesOn (remapTFlat2 localTys.length ij.1 ij.2 0 e) none fun doneBlk =>
                some (doneBlk, .jnz c (shiftLabelsTFlat 1 1 t)
                  (.jump (ts := [i64, i64]) 1 (.var ij.1, .var ij.2, ())))
            else none
        else (outlineSpine localTys t).map fun p => (p.1, .jnz c p.2 (shiftLabelsTFlat 1 1 e))
      else if zpJumps 0 e == 1 && zpJumps 0 t == 0 then
        if zpSize t > 2 then
          Option.casesOn (pickTwoI64Locals localTys t) none fun ij =>
            if checkArg localTys i64 (.var ij.1) && checkArg localTys i64 (.var ij.2) then
              Option.casesOn (remapTFlat2 localTys.length ij.1 ij.2 0 t) none fun doneBlk =>
                some (doneBlk, .jnz c (.jump (ts := [i64, i64]) 1 (.var ij.1, .var ij.2, ()))
                  (shiftLabelsTFlat 1 1 e))
            else none
        else (outlineSpine localTys e).map fun p => (p.1, .jnz c (shiftLabelsTFlat 1 1 t) p.2)
      else none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Apply `inlineJump0 body ts0 0` `n` times to `k`. -/
@[expose] def inlineJump0N {rs : List Ty} (body : TFlat rs) (ts0 : List Ty) :
    Nat → TFlat rs → TFlat rs
  | 0, k => k
  | n + 1, k => inlineJump0N body ts0 n (inlineJump0 body ts0 0 k)

set_option backward.match.sparseCases true in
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
        Option.casesOn (findBoundedStep ts0.length ts0.length #[] body) none fun fp =>
          let pIdx := fp.1
          let stepC := fp.2.1
          let bndM := fp.2.2.1
          let isLe := fp.2.2.2
          match getTupArgAt initArgs pIdx with
          | some ⟨.bits 64, initA⟩ =>
            Option.casesOn (resolveConstVal constEnv initA) none fun (initV : BitVec 64) =>
              let trip? : Option Nat :=
                if isLe then
                  if initV.toNat ≤ bndM then some ((bndM - initV.toNat) / stepC + 1) else none
                else
                  if initV.toNat < bndM then some ((bndM - initV.toNat + stepC - 1) / stepC)
                  else none
              Option.casesOn trip? none fun trip =>
                if 2 ≤ trip && trip ≤ cfg.boundedStepMax then
                  let skelBudget := max cfg.peelBudget 36
                  Option.casesOn (outlineSpine (pushTypes ts0 []) body)
                    (if !hasGroup body && zpLoops body == 0 && zpSize body ≤ skelBudget then
                      some (.group (sig := [ts0]) (.cons body .nil)
                        (inlineJump0N body ts0 trip k))
                     else none)
                    fun sp =>
                      if !hasGroup sp.2 && zpLoops sp.2 == 0 && zpSize sp.2 ≤ skelBudget then
                        let k0 : TFlat rs := .jump (ts := ts0) 0 (hTs ▸ initArgs)
                        some (.group (sig := [[i64, i64]]) (.cons sp.1 .nil)
                          (.group (sig := [ts0]) (.cons sp.2 .nil)
                            (inlineJump0N sp.2 ts0 trip k0)))
                      else none
                else none
          | _ => none
      else none
    | _ => none

/-! ## Single-node rules and bottom-up `TFlat` pass -/

/-- Emit `count` constant stores of type `t` and value `v` starting at `(ptr0 + byteOff)` with
byte `stride`, then pass `(ptrDepth', nextByteOff)` to `cont`. -/
@[expose] def mkConstStoreRun {rs : List Ty} (t : Ty) (v : Val t) (stride : Nat) :
    Nat → Nat → Nat → (Nat → Nat → TFlat rs) → TFlat rs
  | 0 => fun ptrDepth byteOff cont => cont ptrDepth byteOff
  | r + 1 => fun ptrDepth byteOff cont =>
    if byteOff == 0 then .store (t := t) (.imm v) (.var ptrDepth)
        (mkConstStoreRun t v stride r ptrDepth (byteOff + stride) cont)
    else .let_ (op2 (.add i64) (.var ptrDepth) (.imm (BitVec.ofNat 64 byteOff)))
        (.store (t := t) (.imm v) (.var 0)
          (mkConstStoreRun t v stride r (ptrDepth + 1) (byteOff + stride) cont))

set_option backward.match.sparseCases true in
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
  Option.casesOn st.off?
    (.let_ (op2 (.add i64) st.base (.imm (init64 <<< st.shift))) (emitStores 1))
    fun off => .let_ (op2 (.add i64) off (.imm init64))
        (if st.shift == 0 then .let_ (op2 (.add i64) (tArgShift 1 st.base) (.var 0)) (emitStores 2)
         else .let_ (op2 (.shl i64) (.var 0) (.imm (BitVec.ofNat 64 st.shift)))
             (.let_ (op2 (.add i64) (tArgShift 2 st.base) (.var 0)) (emitStores 3)))

/-- Attempt straight-line small-fill unrolling (`1 ≤ trip`, `bytes ≤ 16 * unrollN`) for a
single-store constant-fill loop `(body, initArg, isLt, bnd, st)` against `constEnv`. -/
@[expose] def trySmallConstFill {rs : List Ty} (unrollN : Nat) (constEnv : ConstEnv)
    (w : Nat) (isLt : Bool) (initArg bnd : Arg K (.bits w))
    (st : StoreSpec) (body : TFlat rs) : Option (TFlat rs) :=
  let fls := stripJnzFalse body
  if zpJumps 0 fls > 0 then none
  else Option.casesOn (resolveConstVal constEnv initArg) none fun iv =>
      Option.casesOn (resolveConstVal constEnv bnd) none fun bv =>
        Option.casesOn (constTripCount? w isLt iv bv) none fun trip =>
          if 1 ≤ trip && trip * (1 <<< st.shift) ≤ 16 * unrollN then
            some (mkSmallFill w iv trip st fls)
          else none

set_option backward.match.sparseCases true in
/-- Standalone small constant-trip single-store fill unroller (`trySmallConstFill` on a single-block
counted `u32`/`u64` fill group), reusable post-`Canon` by `CopyWiden` for `base + constOff`. -/
@[expose] def trySmallConstFillSingle (unrollN : Nat) (constEnv : ConstEnv) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if unrollN == 0 || unrollN > 64 then none
  else match ts0, k with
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
  let d1t : ∀ t, Tup (Arg K) [t] → Option Bool := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option Bool := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option Bool := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option Bool := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option Bool := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option Bool := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → Option Bool := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option Bool := fun _ _ => none
  let r? : Option Bool :=
    OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option Bool) op.code
      (fun t args =>
        if h : t = i64 then
          some (Arg.casesOn (h ▸ args).1
            (fun idx => if idx < hasOff.size then hasOff[hasOff.size - 1 - idx]! else false)
            (fun _ => false))
        else none)
      (fun t args =>
        if h : t = i64 then
          let xy := h ▸ args
          some (Arg.casesOn xy.1
            (fun _ => Arg.casesOn xy.2.1 (fun _ => false) fun c => c != 0#64)
            (fun c => Arg.casesOn xy.2.1 (fun _ => c != 0#64) (fun _ => false)))
        else none)
      (fun t args =>
        if h : t = i64 then
          let xy := h ▸ args
          some (Arg.casesOn xy.1
            (fun _ => Arg.casesOn xy.2.1 (fun _ => false) fun c => c != 0#64)
            (fun _ => false))
        else none)
      d2t d1t d2t d2t d2t d1t (fun _ _ _ => none) d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n
      d1n d1n d1n (fun _ _ _ _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none) dExt dExt dExt
      (fun _ _ => none) dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n d2n d2n (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t d2t d2t d2t
      (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ => none) d1t op.args
  Option.casesOn r? (ts.map fun _ => false) fun b => [b]

/-- True iff `(ts0, body, k)` is a single-store small constant-trip fill (`initVal == 0`,
`off?.isNone`) whose base pointer has a non-zero constant offset in `hasOff` (deferred to
`CopyWiden` after `Canon` to prevent `str [x1]` + unaligned `stp [base, #off+8]` splitting). -/
@[expose] def isDeferredBaseOffSmallFill (unrollN : Nat) (constEnv : ConstEnv)
    (hasOff : Array Bool) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) : Bool :=
  let baseHasOff (a : Arg K i64) : Bool :=
    Arg.casesOn a (fun idx => idx < hasOff.size && hasOff[hasOff.size - 1 - idx]!) (fun _ => false)
  let checkStore {w : Nat} (isLt : Bool) (initArg bnd : Arg K (.bits w)) (st : StoreSpec) : Bool :=
    st.off?.isNone && baseHasOff st.base && zpJumps 0 (stripJnzFalse body) == 0 &&
      Option.casesOn (resolveConstVal constEnv initArg) false fun iv =>
        Option.casesOn (resolveConstVal constEnv bnd) false fun bv => iv == 0#w &&
            Option.casesOn (constTripCount? w isLt iv bv) false fun trip =>
              2 ≤ trip && trip * (1 <<< st.shift) ≤ 16 * unrollN
  if unrollN == 0 || unrollN > 64 then false
  else TFlat.casesOn (motive_1 := fun _ => Bool) k
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun {ts} j args =>
      Nat.casesOn j
        (if ts0 == [i32] then
          if ht : ts = [i32] then
            let initArg := (ht ▸ args).1
            Option.casesOn (matchMultiFillBody true #[] body) false fun p =>
              FillBound.casesOn p.1
                (fun isLt bnd => List.casesOn p.2 false fun st rest =>
                  List.casesOn rest (checkStore isLt initArg bnd st) fun _ _ => false)
                (fun _ _ => false)
          else false
         else if ts0 == [i64] then
          if ht : ts = [i64] then
            let initArg := (ht ▸ args).1
            Option.casesOn (matchFillBody #[] body) false fun spec =>
              let st : StoreSpec :=
                { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
              checkStore spec.isLt initArg spec.bound st
          else false
         else false)
        (fun _ => false))
    (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)

/-- Build the 64-bit wide-fill wrapper with bottom-tested scalar tail and hoisted `limit`. -/
@[expose] def mkWideWrapper {rs : List Ty} (spec : FillSpec) (unrollN : Nat)
    (initArg : Arg K i64) (body : TFlat rs) : TFlat rs :=
  let k64 := 8 >>> spec.shift
  let stepK := unrollN * k64
  let cmpOp : CmpOp := if spec.isLt then .ult else .ule
  let h : (Ty.bits 64).mask = Ty.bool := rfl
  let spec4 : FillSpec := { spec with
    bound := tArgShift 4 spec.bound, base := tArgShift 4 spec.base,
    off? := spec.off?.map (tArgShift 4) }
  let wb := mkWideBody spec4 unrollN
  let innerK : TFlat rs := .let_ (op2 (.cmp cmpOp (.bits 64) .bool h) initArg spec.bound)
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
  let innerK : TFlat rs := .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) initArg bound)
      (.jnz (.var 0)
        (.let_ (op2 (.sub (.bits w)) (tArgShift 1 bound) (tArgShift 1 initArg))
          (.let_ (op2 (.cmp .uge (.bits w) .bool hMw) (.var 0) (.imm (BitVec.ofNat w stepK)))
            (.jnz (.var 0)
              (.let_ (op2 (.sub (.bits w)) (tArgShift 3 bound) (.imm (BitVec.ofNat w stepK)))
                (.group (sig := [[.bits w]]) (.cons wb .nil)
                  (if stores.length ≤ 1 then .jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ())
                   else mkDisjointCheckAfterStep w (tArgShift 4 initArg) stores4)))
              (.jump (ts := [.bits w]) 0 (tArgShift 3 initArg, ())))))
        (.jump (ts := [.bits w]) 1 (tArgShift 1 initArg, ())))
  mkDoWhileTail w isLt bound body innerK

set_option backward.match.sparseCases true in
/-- Attempt `u32` single-store or `u32`/`u64` multi-store constant-fill widening (or small-fill
straight-line unroll when `constEnv` fixes a small trip count) on `(body, k)`. -/
@[expose] def widenFillExt (unrollN : Nat) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs)
    (constEnv : ConstEnv := #[]) : Option (TFlat rs) :=
  if unrollN == 0 || unrollN > 64 then none
  else match ts0, k with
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
        if 2 ≤ stores.length && stores.length ≤ 8 && zpJumps 0 (stripJnzFalse body) == 0 then
          let stepK := computeMultiStepK unrollN stores
          some (mkMultiWideWrapper 64 isLt initArg bnd stores stepK body)
        else none
      | _ => none
    | _, _ => none

set_option backward.match.sparseCases true in
/-- Attempt constant-fill loop widening (or small-fill straight-line unroll when `constEnv` fixes
a small trip count) on a single-block group `(body, k)`. -/
@[expose] def widenFillSingle (unrollN : Nat) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs)
    (constEnv : ConstEnv := #[]) : Option (TFlat rs) :=
  if unrollN == 0 || unrollN > 64 then none
  else match ts0, k with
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
  else none

mutual
/-- Constant-tracking bottom-up worker for `zpeelTF`. -/
@[expose] def zpeelTFAux (cfg : ZeroPeelConfig) (constEnv : ConstEnv)
    (hasOff : Array Bool := #[]) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun op k =>
      .let_ op (zpeelTFAux cfg (constEnv ++ (evalConstOp constEnv op).toArray)
        (hasOff ++ (evalHasConstOffOp hasOff op).toArray) k))
    (fun sym k => .roAddr sym (zpeelTFAux cfg (constEnv.push none) (hasOff.push false) k))
    (fun sym k => .fnAddr sym (zpeelTFAux cfg (constEnv.push none) (hasOff.push false) k))
    (fun t a k => .load t a (zpeelTFAux cfg (constEnv.push none) (hasOff.push false) k))
    (fun v a k => .store v a (zpeelTFAux cfg constEnv hasOff k))
    (fun f _ bs args k h =>
      .call f bs (hint := h) args (zpeelTFAux cfg (constEnv ++ (bs.map fun _ => none).toArray)
        (hasOff ++ (bs.map fun _ => false).toArray) k))
    (fun tbl _ bs idx args k =>
      .callTable tbl bs idx args (zpeelTFAux cfg (constEnv ++ (bs.map fun _ => none).toArray)
        (hasOff ++ (bs.map fun _ => false).toArray) k))
    (fun fn _ bs args k =>
      .callInd fn bs args (zpeelTFAux cfg (constEnv ++ (bs.map fun _ => none).toArray)
        (hasOff ++ (bs.map fun _ => false).toArray) k))
    (fun size align ts b k =>
      .stackalloc size align ts (zpeelTFAux cfg (constEnv.push none) (hasOff.push false) b)
        (zpeelTFAux cfg (constEnv ++ (ts.map fun _ => none).toArray)
          (hasOff ++ (ts.map fun _ => false).toArray) k))
    (fun c t e => .jnz c (zpeelTFAux cfg constEnv hasOff t) (zpeelTFAux cfg constEnv hasOff e))
    (fun j args => .jump j args) (fun vs => .ret vs) (fun f _ args => .exit f args) .hlt
    (fun bs k =>
      let bs' := zpeelBsAux cfg constEnv hasOff bs
      let k' := zpeelTFAux cfg constEnv hasOff k
      TBlocks.casesOn (motive_2 := fun _ _ => TFlat rs) bs' (.group .nil k')
        fun {ts0} {_} body bsRest => TBlocks.casesOn (motive_2 := fun _ _ => TFlat rs) bsRest
            (if isDeferredBaseOffSmallFill cfg.unrollN constEnv hasOff ts0 body k' then
               .group (sig := [ts0]) (.cons body .nil) k'
             else match constUnrollSingle cfg constEnv ts0 body k' with
               | some g => g | none => match widenFillSingle cfg.unrollN ts0 body k' constEnv with
               | some g => g | none => match widenFillExt cfg.unrollN ts0 body k' constEnv with
               | some g => g | none => match ZeroPeelAffine.widenAffine cfg.unrollN ts0 body k' with
               | some g => g | none =>
                 if isCopyLikeSingle ts0 body k' then .group (sig := [ts0]) (.cons body .nil) k'
                 else match unrollCountedSingle cfg.unrollN ts0 body k' with
                   | some g => g | none => match tryPeelSwitchPrefix cfg constEnv ts0 body k' with
                   | some g => g | none => match unrollBoundedStep cfg constEnv ts0 body k' with
                   | some g => g | none => match peelSingle cfg ts0 body k' with
                   | some g => g | none => .group (sig := [ts0]) (.cons body .nil) k')
            (fun {ts2} {sig2} b2 bs2 =>
              .group (sig := ts0 :: ts2 :: sig2) (.cons body (.cons b2 bs2)) k'))
termination_by structural tf

/-- Block-list companion of `zpeelTFAux`. -/
@[expose] def zpeelBsAux (cfg : ZeroPeelConfig) (constEnv : ConstEnv)
    (hasOff : Array Bool := #[]) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : TBlocks rs sig :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil fun {ts} {_} b bs =>
    .cons (zpeelTFAux cfg (constEnv ++ (ts.map fun _ => none).toArray)
      (hasOff ++ (ts.map fun _ => false).toArray) b)
      (zpeelBsAux cfg constEnv hasOff bs)
termination_by structural tb
end

/-- Bottom-up constant-unroll + wide-fill + counted-unroll + 1st-iter loop-peeling rewrite on
`TFlat rs`. -/
@[expose] def zpeelTF (cfg : ZeroPeelConfig) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  zpeelTFAux cfg #[] #[] tf

/-- Block-list companion of `zpeelTF`. -/
@[expose] def zpeelBs (cfg : ZeroPeelConfig) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig := zpeelBsAux cfg #[] #[]

/-- Effective per-function config: disables `constUnrollSingle` when the enclosing function exceeds
`cfg.constUnrollMaxFnSize` or `cfg.constUnrollMaxFnJnz`, preserving widening/peeling/straight-line
counted unrolling on large switch-heavy functions. -/
@[expose] def effConfig (cfg : ZeroPeelConfig) {rs : List Ty} (tf : TFlat rs) : ZeroPeelConfig :=
  if zpSize tf ≤ cfg.constUnrollMaxFnSize && zpJnz tf ≤ cfg.constUnrollMaxFnJnz then cfg
  else { cfg with constUnrollMaxTrip := 0 }

end ZeroPeel

/-- Apply wide constant-fill vectorization/unrolling and bounded 1st-iteration loop peeling
directly on a `TFlat` term. -/
@[expose] def TFlat.zeroPeelWith (cfg : ZeroPeelConfig := {}) {rs : List Ty} (tf : TFlat rs) :
    TFlat rs :=
  if ZeroPeel.zpSize tf < cfg.maxFnSize then ZeroPeel.zpeelTF (ZeroPeel.effConfig cfg tf) tf
  else tf

/-- Apply `ZeroPeel` to a closed `Func` with explicit configuration `cfg`. Reifies once; falls back
unchanged if `wfCheck` fails or `zpSize tf ≥ cfg.maxFnSize`. -/
@[expose] def Func.zeroPeelWith (cfg : ZeroPeelConfig := {}) {as rs : List Ty} (f : Func as rs) :
    Func as rs :=
  let tf := reifyFunc f
  if tf.wfCheck (pushTypes as []) [] && ZeroPeel.zpSize tf < cfg.maxFnSize then
    denoteFunc (ZeroPeel.zpeelTF (ZeroPeel.effConfig cfg tf) tf)
  else f

/-- Apply default `ZeroPeel` (`unrollN := 8`, `peelBudget := 36`, `peelImmOnly := true`,
`maxFnSize := 4000`) to a closed `Func`. -/
@[expose] def Func.zeroPeel {as rs : List Ty} (f : Func as rs) (cfg : ZeroPeelConfig := {}) :
    Func as rs := Func.zeroPeelWith cfg f

/-- Apply `ZeroPeel` to a named function `Fn`, preserving `name`, `as`, and `rs`. -/
@[expose] def Fn.zeroPeel (fn : Fn) (cfg : ZeroPeelConfig := {}) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.zeroPeel fn.body cfg⟩

end LeanQbe.T
