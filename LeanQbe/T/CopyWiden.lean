module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.TFlatShiftKit
public import LeanQbe.T.ZeroPeel

/-!
# Mid-End Multi-IV Counted Copy-Loop Widening (`CopyWiden`)

Standalone typed-IR (`TFlat`) optimization pass `TFlat.copyWidenWith` / `Func.copyWidenWith` /
`Func.copyWiden` / `Fn.copyWiden` recognizing single-block counted copy loops carrying `1` or `2`
induction parameters (`i32` or `i64`, stepping by `+1` up to a loop-invariant unsigned bound) whose
body consists exclusively of `1..4` typed `u32`/`u64` array copy streams `d_k[o + j] = s_k[i + j]`,
plus an optional constant `u32` poison store `s[i + j] = C` on single-stream `u32` loops (matching
`kissat_push_watch_slow`).

For each matched loop, `CopyWiden` checks `cmpOp initC bound` and `rem ≥ minTrip`, precomputes
`limit = bound - stride` once outside the loop (giving a single `iv ≤u limit` inner-loop latch),
verifies no-wrap and alias safety, and runs a widened loop before falling back directly to the
unmodified scalar tail loop:
* Single-stream `u32` (`stride = 8`, `32B/iter`, with optional `u32` poison) & single-stream `u64`
  (`stride = 4`, `32B/iter`):
  - Forward-safe separation guard `sHi ≤u dLo ∨ dLo + 32 ≤u sLo` (handling both disjoint copies
    and forward-overlapping memmoves such as `kissat_defrag_vectors_impl`).
  - `2 × v4i32` (`16B` vector) loads/stores when `cfg.useVec16 && (is64 || cfg.useVec16U32)`, or
    `4 × i64` (`8B` GPR, `2 × ldp`/`2 × stp` on Arm64 and `AsmV2`-safe `movq` on x64) otherwise,
    followed by `4 × i64` splatted poison stores when `poison? = some c`.
* Multi-stream (`2..4` streams, `stride = 2`):
  - Raises the wide-loop entry threshold to `rem ≥ 32` when `streams.length ≥ 3` and `rem ≥ 16`
    when `streams.length == 2` (skipping pairwise alias checks on short runs in
    `ar_merge_products`).
  - Caches shared `(AddrSpec, shift)` interval bounds and deduplicates symmetric alias check pairs.
  - Emits `1 × i64` (`u32`) and `1 × v4i32` (when `cfg.useVec16 = true`) or `2 × i64` (when
    `cfg.useVec16 = false`) per stream.

Reuses `TFlatShiftKit` (`shiftArgAbove`, `tArgShift`, `shiftTupAbove`) and `ZeroPeel`
(`isTotalPureOp`, `zpSize`, `allIdxPairs`).

Correctness (`LeanQbe/T/CopyWidenLemmas.lean`): `TFlat.wfCheck_copyWidenWith`,
`Func.copyWidenWith_wf`, `Func.copyWidenWith_spec`, `Func.copyWidenWith_callsOk`, and
`Module.copyWiden_ok`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- Configuration parameters for `Func.copyWidenWith` / `TFlat.copyWidenWith`. -/
structure CopyWidenConfig where
  /-- Emit 16-byte `v4i32` (`movups` on x64 / NEON `ldr q`/`str q` on `armNeonTarget`) loads/stores
  for `u64` copy streams when `true`, or paired `i64` (`ldp`/`stp`) when `false`. -/
  useVec16 : Bool := false
  /-- Also emit `v4i32` loads/stores for single-stream `u32` copies when `useVec16 = true`
  (defaults `true` so x64 emits verified `Amd64.AsmV2` SSE2 `movups` while `armTarget` with
  `useVec16 = false` stays scalar `ldp`/`stp`). -/
  useVec16U32 : Bool := true
  /-- Skip rewriting functions with `zpSize tf ≥ maxFnSize` to bound compile time (`4000`). -/
  maxFnSize : Nat := 4000
  deriving Repr, DecidableEq, Inhabited

namespace CopyWiden

open TFlatShiftKit (shiftArgAbove tArgShift shiftTupAbove shiftTFlat)
open ZeroPeel (isTotalPureOp zpSize zpJumps allIdxPairs letBindTup unshiftLabelsTFlat)

/-! ## 1. Loop-IV Shape & Copy-Stream Specifications -/

/-- Parameter signature of a 1-IV (`isTwo = false`) or 2-IV (`isTwo = true`) counted loop at width
`w ∈ {32, 64}`. -/
@[expose, reducible] def ivSig (w : Nat) (isTwo : Bool) : List Ty :=
  if isTwo then [.bits w, .bits w] else [.bits w]

/-- Number of induction parameters (`1` or `2`). -/
@[expose, reducible] def numIVs (isTwo : Bool) : Nat :=
  if isTwo then 2 else 1

/-- Extract IV param `idx ∈ {0, 1}` from entry arg tuple `Tup (Arg K) (ivSig w isTwo)`. -/
@[expose] def getIVArg (w : Nat) :
    (isTwo : Bool) → Tup (Arg K) (ivSig w isTwo) → Nat → Arg K (.bits w)
  | false, (a0, ()), _ => a0
  | true, (a0, a1, ()), idx => if idx == 0 then a0 else a1

/-- De Bruijn index of IV parameter `idx` after `d` local bindings inside a loop block with
signature `ivSig w isTwo` (`pushTypes [t0, t1] G = t1 :: t0 :: G`). -/
@[expose, reducible] def ivVarIdx (d : Nat) (isTwo : Bool) (idx : Nat) : Nat :=
  if isTwo then (if idx == 0 then d + 1 else d) else d

-- `@[expose]`: derived `DecidableEq` instances are evaluated by the kernel (`Eq.refl`)
-- in importing modules (e.g., `matchCopyTail` poison-store check `pAddr == st.src` and
-- `lookupGuardInterval` cache lookups).
@[expose] section

/-- Loop-indexed byte address `base + ((iv64(ivIdx) + off?) <<< shift)` in outer scope. -/
structure AddrSpec where
  base : Arg K i64
  off? : Option (Arg K i64)
  ivIdx : Nat
  deriving DecidableEq

/-- One `u32` (`is64 = false`, `shift = 2`) or `u64` (`is64 = true`, `shift = 3`) copy stream. -/
structure CopyStream where
  is64 : Bool
  src : AddrSpec
  dst : AddrSpec
  deriving DecidableEq

end

/-- Element log2 byte width (`2` for `i32`, `3` for `i64`). -/
@[expose, reducible] def CopyStream.shift (s : CopyStream) : Nat :=
  if s.is64 then 3 else 2

/-- Element IR type (`i32` or `i64`). -/
@[expose, reducible] def CopyStream.elemTy (s : CopyStream) : Ty :=
  if s.is64 then i64 else i32

/-- Recognized loop bound and counted-IV index (`ivIdx < numIVs isTwo`). -/
inductive CopyBound
  | b32 (isLt : Bool) (ivIdx : Nat) (bnd : Arg K i32)
  | b64 (isLt : Bool) (ivIdx : Nat) (bnd : Arg K i64)

/-- Elements processed per wide-loop iteration:
`8` for single-stream `u32` (`32B`), `4` for single-stream `u64` (`32B`), `2` for multi-stream. -/
@[expose] def copyStride : List CopyStream → Nat
  | [st] => if st.is64 then 4 else 8
  | _ => 2

/-- Effective wide-loop stride taking `useVec16` into account: multi-stream scalar GPR
(`!useVec16`, e.g., Arm64 `armTarget`) widens by `4` elements (`2 × i64` / `4 × i64`, fusing
cleanly into `ldp`/`stp`), while `useVec16` keeps `2` elements (`16B` vector per `u64` stream). -/
@[expose] def copyStrideFor (useVec16 : Bool) : List CopyStream → Nat
  | [st] => if st.is64 then 4 else 8
  | _ => if useVec16 then 2 else 4

/-- Minimum remaining trip count required to enter the runtime alias guard and wide loop:
`32` for `≥ 3` streams, `16` for `2` streams (skipping pairwise alias checks on short runs),
else `copyStride`. -/
@[expose] def copyMinTrip (streams : List CopyStream) : Nat :=
  if streams.length ≥ 3 then 32
  else if streams.length == 2 then 16
  else copyStride streams

/-- Duplicate a 32-bit constant into both 32-bit lanes of a 64-bit little-endian word. -/
@[expose] def splatU32To64 (c : BitVec 32) : BitVec 64 := c ++ c

/-! ## 2. Multi-IV Symbolic Evaluator & Copy-Loop Matcher -/

/-- Symbolic expression relative to a 1-IV or 2-IV counted loop (`w ∈ {32, 64}`). -/
inductive SymCopy
  | iv (k : Nat)
  | ivZext (k : Nat)
  | outer64 (idx0 : Nat)
  | outer32 (idx0 : Nat)
  | const64 (v : BitVec 64)
  | const32 (v : BitVec 32)
  | add64 (a b : SymCopy)
  | add32 (a b : SymCopy)
  | shlConst64 (a : SymCopy) (s : Nat)
  | cmpU32 (isLt : Bool) (ivIdx : Nat) (bound : Arg K i32)
  | cmpU64 (isLt : Bool) (ivIdx : Nat) (bound : Arg K i64)
  | loaded (is64 : Bool) (addr : AddrSpec)
  | other
  deriving Inhabited

/-- Resolve an operand against local symbolic stack `env` (with `nIV` IV parameters below it). -/
@[expose] def argToSym (is32 : Bool) (nIV : Nat) (env : Array SymCopy) :
    {t : Ty} → Arg K t → SymCopy
  | .bits 64, .imm v => .const64 v
  | .bits 32, .imm v => .const32 v
  | t, .var idx =>
    let d := env.size
    if idx < d then env[d - 1 - idx]!
    else if idx < d + nIV then
      if (is32 && t == i32) || (!is32 && t == i64) then
        .iv (d + nIV - 1 - idx)
      else .other
    else if t == i64 then .outer64 (idx - (d + nIV))
    else if t == i32 then .outer32 (idx - (d + nIV))
    else .other
  | _, .imm _ => .other

/-- Convert a loop-invariant symbolic value to an `Arg K i64` in `.group`-enclosing scope. -/
@[expose] def symToOuter64 : SymCopy → Option (Arg K i64)
  | .outer64 idx0 => some (.var idx0)
  | .const64 v => some (.imm v)
  | _ => none

/-- Convert a loop-invariant symbolic value to an `Arg K i32` in `.group`-enclosing scope. -/
@[expose] def symToOuter32 : SymCopy → Option (Arg K i32)
  | .outer32 idx0 => some (.var idx0)
  | .const32 v => some (.imm v)
  | _ => none

/-- Extract IV index `k` of a widened 64-bit loop index (`ivZext k` if `is32`, `iv k` else). -/
@[expose] def matchLoopIdx64 (is32 : Bool) : SymCopy → Option Nat
  | .ivZext k => if is32 then some k else none
  | .iv k => if !is32 then some k else none
  | _ => none

/-- Match `iv64(k)` or `off + iv64(k)` / `iv64(k) + off` with loop-invariant `off : Arg K i64`. -/
@[expose] def matchOffLoop (is32 : Bool) : SymCopy → Option (Nat × Option (Arg K i64))
  | .add64 a b =>
    match matchLoopIdx64 is32 a with
    | some k => (symToOuter64 b).map (k, some ·)
    | none =>
      match matchLoopIdx64 is32 b with
      | some k => (symToOuter64 a).map (k, some ·)
      | none => none
  | s => (matchLoopIdx64 is32 s).map (·, none)

/-- Match `base + (idx <<< sExpected)` (in either addition order) with `sExpected ∈ {2, 3}`. -/
@[expose] def matchAddr (is32 : Bool) (sExpected : Nat) : SymCopy → Option AddrSpec
  | .add64 x y =>
    let check (p idx : SymCopy) : Option AddrSpec :=
      match symToOuter64 p, idx with
      | some base, .shlConst64 inner s =>
        if s == sExpected then
          (matchOffLoop is32 inner).map fun (ivIdx, off?) => { base, off?, ivIdx }
        else none
      | _, _ => none
    match check x y with
    | some r => some r
    | none => check y x
  | _ => none

/-- Match `iv(k) + 1` or `1 + iv(k)` at width `32` (`is32 = true`) or `64` (`is32 = false`). -/
@[expose] def matchInc1 (is32 : Bool) (k : Nat) : SymCopy → Bool
  | .add32 (.iv j) (.const32 1#32) => is32 && j == k
  | .add32 (.const32 1#32) (.iv j) => is32 && j == k
  | .add64 (.iv j) (.const64 1#64) => !is32 && j == k
  | .add64 (.const64 1#64) (.iv j) => !is32 && j == k
  | _ => false

/-- Symbolic evaluator for single-result `copy`/`zext 32 64`/`add`/`shl`/`cmp` ops. -/
@[expose] def evalSymOp1 (is32 : Bool) (nIV : Nat) (env : Array SymCopy) {ts : List Ty}
    (op : Op K ts) : Option SymCopy :=
  let ⟨code, args⟩ := op
  match code with
  | .copy t =>
    if h : t = i64 then some (argToSym is32 nIV env (h ▸ args).1)
    else if h : t = i32 then some (argToSym is32 nIV env (h ▸ args).1)
    else none
  | .zext m n =>
    if hm : m = 32 then
      if n == 64 then
        let arg := (hm ▸ args).1
        match argToSym is32 nIV env arg with
        | .iv k => if is32 then some (.ivZext k) else none
        | _ => none
      else none
    else none
  | .add t =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      some (.add64 (argToSym is32 nIV env a) (argToSym is32 nIV env b))
    else if h : t = i32 then
      let (a, b, ()) := h ▸ args
      some (.add32 (argToSym is32 nIV env a) (argToSym is32 nIV env b))
    else none
  | .shl t =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      some (match argToSym is32 nIV env b with
        | .const64 v => .shlConst64 (argToSym is32 nIV env a) (v.toNat % 64)
        | _ => .other)
    else none
  | .cmp o t _ _ =>
    if h : t = i64 then
      if is32 then none
      else
        let (a, b, ()) := h ▸ args
        let sa := argToSym false nIV env a
        let sb := argToSym false nIV env b
        some <| (match o, sa, sb with
          | .ult, .iv k, _ => (symToOuter64 sb).map (SymCopy.cmpU64 true k)
          | .ule, .iv k, _ => (symToOuter64 sb).map (SymCopy.cmpU64 false k)
          | .ugt, _, .iv k => (symToOuter64 sa).map (SymCopy.cmpU64 true k)
          | .uge, _, .iv k => (symToOuter64 sa).map (SymCopy.cmpU64 false k)
          | _, _, _ => none).getD .other
    else if h : t = i32 then
      if !is32 then none
      else
        let (a, b, ()) := h ▸ args
        let sa := argToSym true nIV env a
        let sb := argToSym true nIV env b
        some <| (match o, sa, sb with
          | .ult, .iv k, _ => (symToOuter32 sb).map (SymCopy.cmpU32 true k)
          | .ule, .iv k, _ => (symToOuter32 sb).map (SymCopy.cmpU32 false k)
          | .ugt, _, .iv k => (symToOuter32 sa).map (SymCopy.cmpU32 true k)
          | .uge, _, .iv k => (symToOuter32 sa).map (SymCopy.cmpU32 false k)
          | _, _, _ => none).getD .other
    else none
  | _ => none

/-- Abstractly evaluate `op` to a list of `SymCopy` values of length `ts.length`. -/
@[expose] def evalSymOp (is32 : Bool) (nIV : Nat) (env : Array SymCopy) {ts : List Ty}
    (op : Op K ts) : List SymCopy :=
  match ts, evalSymOp1 is32 nIV env op with
  | [_], some s => [s]
  | _, _ => ts.map fun _ => .other

/-- Check that `jump 0 args` passes `iv(k) + 1` for every IV `k < numIVs isTwo`. -/
@[expose] def checkJump0Inc (is32 isTwo : Bool) (env : Array SymCopy) :
    {ts : List Ty} → Tup (Arg K) ts → Bool
  | [.bits w], (a0, ()) =>
    !isTwo && w == (if is32 then 32 else 64) &&
      matchInc1 is32 0 (argToSym is32 1 env a0)
  | [.bits w0, .bits w1], (a0, a1, ()) =>
    let w := if is32 then 32 else 64
    isTwo && w0 == w && w1 == w &&
      matchInc1 is32 0 (argToSym is32 2 env a0) &&
      matchInc1 is32 1 (argToSym is32 2 env a1)
  | _, _ => false

/-- Match the true arm of a counted copy loop: interleaved total-pure `.let_`s, `i32`/`i64`
indexed `.load`s, `1..4` `.store`s of loaded values, plus an optional constant `u32` poison store
to `srcAddr` on a single `u32` stream, ending in `jump 0 (iv + 1, ...)`. -/
@[expose] def matchCopyTail (is32 isTwo : Bool) (env : Array SymCopy) (acc : List CopyStream)
    (poison? : Option (BitVec 32)) {rs : List Ty} :
    TFlat rs → Option (List CopyStream × Option (BitVec 32))
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchCopyTail is32 isTwo (env ++ (evalSymOp is32 (numIVs isTwo) env op).toArray)
        acc poison? k
    else none
  | .load t a k =>
    if poison?.isSome then none
    else
      let nIV := numIVs isTwo
      if t == i32 then
        match matchAddr is32 2 (argToSym is32 nIV env a) with
        | some addr => matchCopyTail is32 isTwo (env.push (.loaded false addr)) acc none k
        | none => none
      else if t == i64 then
        match matchAddr is32 3 (argToSym is32 nIV env a) with
        | some addr => matchCopyTail is32 isTwo (env.push (.loaded true addr)) acc none k
        | none => none
      else none
  | .store (t := t) v a k =>
    if poison?.isSome then none
    else
      let nIV := numIVs isTwo
      match argToSym is32 nIV env v with
      | .loaded is64 srcAddr =>
        if acc.length ≥ 4 then none
        else if t == (if is64 then i64 else i32) then
          match matchAddr is32 (if is64 then 3 else 2) (argToSym is32 nIV env a) with
          | some dstAddr =>
            let st : CopyStream := { is64, src := srcAddr, dst := dstAddr }
            matchCopyTail is32 isTwo env (st :: acc) none k
          | none => none
        else none
      | .const32 c =>
        if t == i32 then
          match acc with
          | [st] =>
            if !st.is64 then
              match matchAddr is32 2 (argToSym is32 nIV env a) with
              | some pAddr =>
                if pAddr == st.src then matchCopyTail is32 isTwo env [st] (some c) k
                else none
              | none => none
            else none
          | _ => none
        else none
      | _ => none
  | .jump 0 args =>
    if acc.isEmpty then none
    else if checkJump0Inc is32 isTwo env args then some (acc.reverse, poison?)
    else none
  | _ => none

/-- Match a counted copy loop body: total-pure `.let_` header, `.jnz` on `iv <u bnd` or
`iv ≤u bnd`, and a `matchCopyTail` true arm. -/
@[expose] def matchCopyBody (is32 isTwo : Bool) (env : Array SymCopy) {rs : List Ty} :
    TFlat rs → Option (CopyBound × List CopyStream × Option (BitVec 32))
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchCopyBody is32 isTwo (env ++ (evalSymOp is32 (numIVs isTwo) env op).toArray) k
    else none
  | .jnz c t _ =>
    let nIV := numIVs isTwo
    match argToSym is32 nIV env c with
    | .cmpU32 isLt ivIdx bnd =>
      if is32 && ivIdx < nIV then
        (matchCopyTail true isTwo env [] none t).map fun (sts, p?) =>
          (CopyBound.b32 isLt ivIdx bnd, sts, p?)
      else none
    | .cmpU64 isLt ivIdx bnd =>
      if !is32 && ivIdx < nIV then
        (matchCopyTail false isTwo env [] none t).map fun (sts, p?) =>
          (CopyBound.b64 isLt ivIdx bnd, sts, p?)
      else none
    | _ => none
  | _ => none

/-! ## 3. Wide Copy Loop Body Builder (`mkCopyWideBody`) -/

/-- Emit `.jump 0 (iv_0 + step, ...)` at local depth `d` inside the wide loop. -/
@[expose] def mkStepJump {rs : List Ty} (w : Nat) : (isTwo : Bool) → Nat → Nat → TFlat rs
  | false, d, step =>
    .let_ (op2 (.add (.bits w)) (.var d) (.imm (BitVec.ofNat w step)))
      (.jump (ts := ivSig w false) 0 (.var 0, ()))
  | true, d, step =>
    .let_ (op2 (.add (.bits w)) (.var (d + 1)) (.imm (BitVec.ofNat w step)))
      (.let_ (op2 (.add (.bits w)) (.var (d + 1)) (.imm (BitVec.ofNat w step)))
        (.jump (ts := ivSig w true) 0 (.var 1, .var 0, ())))

/-- Emit `.jump 1 (iv_0, ...)` (scalar tail fallback) at local depth `d` inside the wide loop. -/
@[expose] def mkTailJump {rs : List Ty} (w : Nat) : (isTwo : Bool) → Nat → TFlat rs
  | false, d => .jump (ts := ivSig w false) 1 (.var d, ())
  | true, d => .jump (ts := ivSig w true) 1 (.var (d + 1), .var d, ())

/-- Reference the 64-bit value of IV `idx` at local depth `d` inside `bodyTrue`:
for `w = 32`, uses the hoisted `zext 32 64` at level `1` (`idx = 0`) or `2` (`idx = 1`);
for `w = 64`, references the `i64` block parameter directly. -/
@[expose] def bodyIv64Arg (w : Nat) (isTwo : Bool) (d : Nat) (idx : Nat) : Arg K i64 :=
  if w == 32 then
    let lvl := if isTwo && idx != 0 then 2 else 1
    .var (d - 1 - lvl)
  else
    .var (ivVarIdx d isTwo idx)

/-- Emit address calculation `base + ((iv64(ivIdx) + off?) <<< sh)` inside the wide loop body at
local depth `d` (with `outerShift` outer guard bindings above `GOuter`), passing `(ptrLvl, d')` to
`cont`. -/
@[expose] def emitBodyAddr {rs : List Ty} (w : Nat) (isTwo : Bool) (outerShift : Nat)
    (addr : AddrSpec) (sh d : Nat) (cont : Nat → Nat → TFlat rs) : TFlat rs :=
  let nIV := numIVs isTwo
  let idx0 := bodyIv64Arg w isTwo d addr.ivIdx
  let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
    .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
      (.let_ (op2 (.add i64) (tArgShift (d1 + 1 + nIV + outerShift) addr.base) (.var 0))
        (cont (d1 + 1) (d1 + 2)))
  match addr.off? with
  | none => withIdx d idx0
  | some off =>
    .let_ (op2 (.add i64) idx0 (tArgShift (d + nIV + outerShift) off))
      (withIdx (d + 1) (.var 0))

/-- Emit `4 × i64` (`32B`) splatted constant poison stores to `srcPtr + {0, 8, 16, 24}`. -/
@[expose] def emitPoison32B {rs : List Ty} (srcLvl d : Nat) (c : BitVec 32)
    (cont : Nat → TFlat rs) : TFlat rs :=
  let c64 := splatU32To64 c
  .store (t := i64) (.imm c64) (.var (d - 1 - srcLvl))
    (.let_ (op2 (.add i64) (.var (d - 1 - srcLvl)) (.imm 8#64))
      (.store (t := i64) (.imm c64) (.var 0)
        (.let_ (op2 (.add i64) (.var (d - srcLvl)) (.imm 16#64))
          (.store (t := i64) (.imm c64) (.var 0)
            (.let_ (op2 (.add i64) (.var (d + 1 - srcLvl)) (.imm 24#64))
              (.store (t := i64) (.imm c64) (.var 0)
                (cont (d + 3))))))))

/-- Emit a `32`-byte single-stream wide copy (`stride = 8` for `u32`, `stride = 4` for `u64`):
`2 × v4i32` loads/stores when `useVec = true`, else `4 × i64` loads/stores (`2 × ldp`/`2 × stp`
on Arm64, `4 × movq` on x64), followed by optional `4 × i64` poison stores and `mkStepJump`. -/
@[expose] def emitWideCopySingle32B {rs : List Ty} (w : Nat) (isTwo useVec : Bool)
    (outerShift : Nat) (st : CopyStream) (poison? : Option (BitVec 32)) (d : Nat) : TFlat rs :=
  let stride := if st.is64 then 4 else 8
  emitBodyAddr w isTwo outerShift st.src st.shift d fun srcLvl d1 =>
  emitBodyAddr w isTwo outerShift st.dst st.shift d1 fun dstLvl d2 =>
    let afterCopy (dEnd : Nat) : TFlat rs :=
      match poison? with
      | none => mkStepJump w isTwo dEnd stride
      | some c => emitPoison32B srcLvl dEnd c (fun dP => mkStepJump w isTwo dP stride)
    if useVec then
      -- 32B via 2 × v4i32 loads + 2 × v4i32 stores
      .load v4i32 (.var (d2 - 1 - srcLvl))
        (.let_ (op2 (.add i64) (.var (d2 - srcLvl)) (.imm 16#64))
          (.load v4i32 (.var 0)
            (.store (t := v4i32) (.var 2) (.var (d2 + 2 - dstLvl))
              (.let_ (op2 (.add i64) (.var (d2 + 2 - dstLvl)) (.imm 16#64))
                (.store (t := v4i32) (.var 1) (.var 0)
                  (afterCopy (d2 + 4)))))))
    else
      -- 32B via 4 × i64 loads + 4 × i64 stores (2 × ldp/stp on Arm64, 4 × movq on x64)
      .load i64 (.var (d2 - 1 - srcLvl))
        (.let_ (op2 (.add i64) (.var (d2 - srcLvl)) (.imm 8#64))
          (.load i64 (.var 0)
            (.let_ (op2 (.add i64) (.var (d2 + 2 - srcLvl)) (.imm 16#64))
              (.load i64 (.var 0)
                (.let_ (op2 (.add i64) (.var (d2 + 4 - srcLvl)) (.imm 24#64))
                  (.load i64 (.var 0)
                    (.store (t := i64) (.var 6) (.var (d2 + 6 - dstLvl))
                      (.let_ (op2 (.add i64) (.var (d2 + 6 - dstLvl)) (.imm 8#64))
                        (.store (t := i64) (.var 5) (.var 0)
                          (.let_ (op2 (.add i64) (.var (d2 + 7 - dstLvl)) (.imm 16#64))
                            (.store (t := i64) (.var 4) (.var 0)
                              (.let_ (op2 (.add i64) (.var (d2 + 8 - dstLvl)) (.imm 24#64))
                                (.store (t := i64) (.var 3) (.var 0)
                                  (afterCopy (d2 + 10)))))))))))))))

/-- Emit 2-element wide copy operations for every stream in a multi-stream loop, then jump back
to label `0` with all IVs incremented by `+2`. -/
@[expose] def emitWideCopyStreams {rs : List Ty} (w : Nat) (isTwo useVec16 : Bool)
    (outerShift : Nat) : List CopyStream → Nat → TFlat rs
  | [], d => mkStepJump w isTwo d 2
  | st :: rest, d =>
    emitBodyAddr w isTwo outerShift st.src st.shift d fun srcLvl d1 =>
    emitBodyAddr w isTwo outerShift st.dst st.shift d1 fun dstLvl d2 =>
      if !st.is64 then
        -- 2 × u32 = 8 bytes via a single i64 load/store
        .load i64 (.var (d2 - 1 - srcLvl))
          (.store (t := i64) (.var 0) (.var (d2 - dstLvl))
            (emitWideCopyStreams w isTwo useVec16 outerShift rest (d2 + 1)))
      else if useVec16 then
        -- 2 × u64 = 16 bytes via v4i32 (SSE2 movups on x64 / NEON ldr q/str q on armNeonTarget)
        .load v4i32 (.var (d2 - 1 - srcLvl))
          (.store (t := v4i32) (.var 0) (.var (d2 - dstLvl))
            (emitWideCopyStreams w isTwo useVec16 outerShift rest (d2 + 1)))
      else
        -- 2 × u64 via paired i64 loads + paired i64 stores (ldp/stp on Arm64)
        let v0Lvl := d2
        let d3 := d2 + 1
        .load i64 (.var (d2 - 1 - srcLvl))
          (.let_ (op2 (.add i64) (.var (d3 - 1 - srcLvl)) (.imm 8#64))
            (.load i64 (.var 0)
              (let v1Lvl := d3 + 1
               let d5 := d3 + 2
               .store (t := i64) (.var (d5 - 1 - v0Lvl)) (.var (d5 - 1 - dstLvl))
                 (.let_ (op2 (.add i64) (.var (d5 - 1 - dstLvl)) (.imm 8#64))
                   (.store (t := i64) (.var (d5 - v1Lvl)) (.var 0)
                     (emitWideCopyStreams w isTwo useVec16 outerShift rest (d5 + 1)))))))

/-- Emit 4-element scalar GPR wide copy operations (`2 × i64` for `u32`, `4 × i64` for `u64`,
fusing cleanly into `ldp`/`stp` on Arm64) for every stream in a multi-stream loop, then jump
back to label `0` with all IVs incremented by `+4`. -/
@[expose] def emitWideCopyStreams4 {rs : List Ty} (w : Nat) (isTwo : Bool)
    (outerShift : Nat) : List CopyStream → Nat → TFlat rs
  | [], d => mkStepJump w isTwo d 4
  | st :: rest, d =>
    emitBodyAddr w isTwo outerShift st.src st.shift d fun srcLvl d1 =>
    emitBodyAddr w isTwo outerShift st.dst st.shift d1 fun dstLvl d2 =>
      if !st.is64 then
        -- 4 × u32 = 16 bytes via 2 × i64 loads + 2 × i64 stores (ldp/stp on Arm64)
        .load i64 (.var (d2 - 1 - srcLvl))
          (.let_ (op2 (.add i64) (.var (d2 - srcLvl)) (.imm 8#64))
            (.load i64 (.var 0)
              (.store (t := i64) (.var 2) (.var (d2 + 2 - dstLvl))
                (.let_ (op2 (.add i64) (.var (d2 + 2 - dstLvl)) (.imm 8#64))
                  (.store (t := i64) (.var 1) (.var 0)
                    (emitWideCopyStreams4 w isTwo outerShift rest (d2 + 4)))))))
      else
        -- 4 × u64 = 32 bytes via 4 × i64 loads + 4 × i64 stores (2 × ldp/stp on Arm64)
        .load i64 (.var (d2 - 1 - srcLvl))
          (.let_ (op2 (.add i64) (.var (d2 - srcLvl)) (.imm 8#64))
            (.load i64 (.var 0)
              (.let_ (op2 (.add i64) (.var (d2 + 2 - srcLvl)) (.imm 16#64))
                (.load i64 (.var 0)
                  (.let_ (op2 (.add i64) (.var (d2 + 4 - srcLvl)) (.imm 24#64))
                    (.load i64 (.var 0)
                      (.store (t := i64) (.var 6) (.var (d2 + 6 - dstLvl))
                        (.let_ (op2 (.add i64) (.var (d2 + 6 - dstLvl)) (.imm 8#64))
                          (.store (t := i64) (.var 5) (.var 0)
                            (.let_ (op2 (.add i64) (.var (d2 + 7 - dstLvl)) (.imm 16#64))
                              (.store (t := i64) (.var 4) (.var 0)
                                (.let_ (op2 (.add i64) (.var (d2 + 8 - dstLvl)) (.imm 24#64))
                                  (.store (t := i64) (.var 3) (.var 0)
                                    (emitWideCopyStreams4 w isTwo outerShift rest
                                      (d2 + 10)))))))))))))))

/-- Build the wide copy loop body (`label 0` of inner `.group`, while `label 1` is the unmodified
outer scalar tail loop), using the precomputed `limit = bound - stride` bound at `.var nIV`. -/
@[expose] def mkCopyWideBody {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat) (isTwo : Bool)
    (ivIdx outerShift : Nat) (streams : List CopyStream) (poison? : Option (BitVec 32)) :
    TFlat rs :=
  let nIV := numIVs isTwo
  let hMask : (Ty.bits w).mask = Ty.bool := rfl
  let emitCore (d : Nat) : TFlat rs :=
    match streams with
    | [st] =>
      let useVec := cfg.useVec16 && (st.is64 || cfg.useVec16U32)
      emitWideCopySingle32B w isTwo useVec outerShift st poison? d
    | _ =>
      if cfg.useVec16 then emitWideCopyStreams w isTwo true outerShift streams d
      else emitWideCopyStreams4 w isTwo outerShift streams d
  let bodyTrue : TFlat rs :=
    if w == 32 then
      if isTwo then
        .let_ (op1 (.zext 32 64) (.var (ivVarIdx 1 true 0)))
          (.let_ (op1 (.zext 32 64) (.var (ivVarIdx 2 true 1)))
            (emitCore 3))
      else
        .let_ (op1 (.zext 32 64) (.var (ivVarIdx 1 false 0)))
          (emitCore 2)
    else
      emitCore 1
  .let_ (op2 (.cmp .ule (.bits w) .bool hMask) (.var (ivVarIdx 0 isTwo ivIdx)) (.var nIV))
    (.jnz (.var 0) bodyTrue (mkTailJump w isTwo 1))

/-! ## 4. Runtime Disjointness / Forward-Overlap & No-Wrap Guard -/

/-- Canonicalize an unordered pair of `(loLvl, hiLvl)` intervals for symmetric deduplication. -/
@[expose] def normPairKey (p : (Nat × Nat) × (Nat × Nat)) : (Nat × Nat) × (Nat × Nat) :=
  if p.1.1 < p.2.1 || (p.1.1 == p.2.1 && p.1.2 ≤ p.2.2) then p else (p.2, p.1)

/-- Deduplicate unordered interval pairs (`(a, b)` and `(b, a)` represent the same check). -/
@[expose] def dedupIntervalPairs :
    List ((Nat × Nat) × (Nat × Nat)) → List ((Nat × Nat) × (Nat × Nat))
  | [] => []
  | p :: rest =>
    let rest' := dedupIntervalPairs rest
    if rest'.any (fun q => normPairKey q == normPairKey p) then rest' else p :: rest'

/-- Emit the wide-loop leaf at guard depth `d`: computes `limit = bound - stride` once all alias
checks have passed (zero live-range pressure across alias checks!), then enters the inner `.group`
(`label 0` = wide loop, `label 1` = outer scalar tail loop). -/
@[expose] def mkWideEntryLeaf {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat) (isTwo : Bool)
    (ivIdx : Nat) (initArgs : Tup (Arg K) (ivSig w isTwo)) (bound : Arg K (.bits w))
    (streams : List CopyStream) (poison? : Option (BitVec 32)) (d : Nat) : TFlat rs :=
  let stride := copyStrideFor cfg.useVec16 streams
  let wb := mkCopyWideBody cfg w isTwo ivIdx (d + 1) streams poison?
  .let_ (op2 (.sub (.bits w)) (tArgShift d bound) (.imm (BitVec.ofNat w stride)))
    (.group (sig := [ivSig w isTwo]) (.cons wb .nil)
      (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 (d + 1) initArgs)))

/-- Emit runtime pairwise disjointness checks `(hiA ≤u loB) || (hiB ≤u loA)` over recorded
`(loLvl, hiLvl)` pairs; invokes `onPass d` if all pass, else jumps to `label 0` (scalar loop). -/
@[expose] def mkPairChecksTup {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (onPass : Nat → TFlat rs) :
    List ((Nat × Nat) × (Nat × Nat)) → Nat → TFlat rs
  | [], d => onPass d
  | ((loA, hiA), (loB, hiB)) :: rest, d =>
    let hM : i64.mask = Ty.bool := rfl
    .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - 1 - hiA)) (.var (d - 1 - loB)))
      (.let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - hiB)) (.var (d - loA)))
        (.let_ (op2 (.or .bool) (.var 1) (.var 0))
          (.jnz (.var 0)
            (mkPairChecksTup w isTwo initArgs onPass rest (d + 3))
            (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 (d + 3) initArgs)))))

/-- Emit single-stream forward-safe separation check `(sHi ≤u dLo) || (dLo + 32 ≤u sLo)`:
accepts both completely disjoint buffers and forward-overlapping moves (`dLo + 32 ≤ sLo`),
invoking `onPass (d + 4)` on pass or jumping to `label 0` (scalar loop) on fail. -/
@[expose] def mkForwardCheckTup {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (onPass : Nat → TFlat rs)
    (sLo sHi dLo d : Nat) : TFlat rs :=
  let hM : i64.mask = Ty.bool := rfl
  .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - 1 - sHi)) (.var (d - 1 - dLo)))
    (.let_ (op2 (.add i64) (.var (d - dLo)) (.imm 32#64))
      (.let_ (op2 (.cmp .ule i64 .bool hM) (.var 0) (.var (d + 1 - sLo)))
        (.let_ (op2 (.or .bool) (.var 2) (.var 0))
          (.jnz (.var 0)
            (onPass (d + 4))
            (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 (d + 4) initArgs))))))

/-- Compute half-open byte range `[lo, hi)` for `addr` over `rem64` elements at shift `sh` and
verify no 64-bit address wrap (`lo ≤u hi`); passes `(loLvl, hiLvl, d')` to `cont`, else jumps to
`label 0` (scalar loop). -/
@[expose] def emitGuardInterval {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (rem64Lvl init64Lvl0 init64Lvl1 : Nat)
    (addr : AddrSpec) (sh : Nat) (d : Nat) (cont : Nat → Nat → Nat → TFlat rs) : TFlat rs :=
  let hM : i64.mask = Ty.bool := rfl
  let initLvl := if isTwo && addr.ivIdx != 0 then init64Lvl1 else init64Lvl0
  let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
    .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
      (.let_ (op2 (.add i64) (tArgShift (d1 + 1) addr.base) (.var 0))
        (let loLvl := d1 + 1
         let d3 := d1 + 2
         .let_ (op2 (.shl i64) (.var (d3 - 1 - rem64Lvl)) (.imm (BitVec.ofNat 64 sh)))
           (.let_ (op2 (.add i64) (.var (d3 - loLvl)) (.var 0))
             (let hiLvl := d3 + 1
              let d5 := d3 + 2
              .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d5 - 1 - loLvl)) (.var 0))
                (.jnz (.var 0)
                  (cont loLvl hiLvl (d5 + 1))
                  (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 (d5 + 1) initArgs)))))))
  match addr.off? with
  | none => withIdx d (.var (d - 1 - initLvl))
  | some off =>
    .let_ (op2 (.add i64) (.var (d - 1 - initLvl)) (tArgShift d off))
      (withIdx (d + 1) (.var 0))

/-- Look up an already-computed `(loLvl, hiLvl)` interval for `(addr, sh)` in `seen`. -/
@[expose] def lookupGuardInterval (addr : AddrSpec) (sh : Nat) :
    List ((AddrSpec × Nat) × (Nat × Nat)) → Option (Nat × Nat)
  | [] => none
  | (k, v) :: rest => if k == (addr, sh) then some v else lookupGuardInterval addr sh rest

/-- Compute or reuse cached `[lo, hi)` bounds for `(addr, sh)`. -/
@[expose] def emitGuardIntervalCached {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (rem64Lvl init64Lvl0 init64Lvl1 : Nat)
    (addr : AddrSpec) (sh d : Nat) (seen : List ((AddrSpec × Nat) × (Nat × Nat)))
    (cont : Nat → Nat → Nat → List ((AddrSpec × Nat) × (Nat × Nat)) → TFlat rs) : TFlat rs :=
  match lookupGuardInterval addr sh seen with
  | some (loLvl, hiLvl) => cont loLvl hiLvl d seen
  | none =>
    emitGuardInterval w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 addr sh d
      fun loLvl hiLvl d' => cont loLvl hiLvl d' (((addr, sh), (loLvl, hiLvl)) :: seen)

/-- Compute cached `[sLo, sHi)` and `[dLo, dHi)` bounds for multi-stream copies, then emit
deduplicated pairwise disjointness checks over `(src_a, dst_b)` and `(dst_a, dst_b)` (`a < b`). -/
@[expose] def mkCopyBoundsMulti {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (onPass : Nat → TFlat rs)
    (rem64Lvl init64Lvl0 init64Lvl1 : Nat) :
    List CopyStream → Nat → List ((AddrSpec × Nat) × (Nat × Nat)) →
      List (Nat × Nat) → List (Nat × Nat) → TFlat rs
  | [], d, _, srcIvs, dstIvs =>
    let sdPairs := srcIvs.flatMap fun s => dstIvs.map (s, ·)
    let ddPairs := allIdxPairs dstIvs
    mkPairChecksTup w isTwo initArgs onPass (dedupIntervalPairs (sdPairs ++ ddPairs)) d
  | st :: rest, d, seen, srcIvs, dstIvs =>
    emitGuardIntervalCached w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 st.src st.shift d seen
      fun sLo sHi d1 seen1 =>
    emitGuardIntervalCached w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 st.dst st.shift d1 seen1
      fun dLo dHi d2 seen2 =>
        mkCopyBoundsMulti w isTwo initArgs onPass rem64Lvl init64Lvl0 init64Lvl1 rest d2 seen2
          ((sLo, sHi) :: srcIvs) ((dLo, dHi) :: dstIvs)

/-- Compute stream bounds and alias checks: single-stream uses forward-safe separation
`(sHi ≤u dLo) || (dLo + 32 ≤u sLo)`, multi-stream uses cached + deduplicated pairwise checks. -/
@[expose] def mkCopyBounds {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (onPass : Nat → TFlat rs)
    (rem64Lvl init64Lvl0 init64Lvl1 : Nat) (streams : List CopyStream) (d : Nat) : TFlat rs :=
  match streams with
  | [st] =>
    emitGuardInterval w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 st.src st.shift d
      fun sLo sHi d1 =>
    emitGuardInterval w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 st.dst st.shift d1
      fun dLo _dHi d2 =>
        mkForwardCheckTup w isTwo initArgs onPass sLo sHi dLo d2
  | _ =>
    mkCopyBoundsMulti w isTwo initArgs onPass rem64Lvl init64Lvl0 init64Lvl1 streams d [] [] []

/-- Build the guarded wide copy wrapper (`label 0` in enclosing scope is the scalar tail loop):
checks `cmpOp initC bound`, `rem ≥ minTrip`, `rem64` / secondary `i32` IV no-wrap, per-stream
no-wrap, and forward-overlap / pairwise disjointness before computing `limit = bound - stride`
at the single wide-entry leaf and entering the inner `.group`. -/
@[expose] def mkCopyWideWrapper {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat)
    (isTwo isLt : Bool) (ivIdx : Nat) (initArgs : Tup (Arg K) (ivSig w isTwo))
    (bound : Arg K (.bits w)) (streams : List CopyStream) (poison? : Option (BitVec 32)) :
    TFlat rs :=
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let hMw : (Ty.bits w).mask = Ty.bool := rfl
  let hM64 : i64.mask = Ty.bool := rfl
  let initC := getIVArg w isTwo initArgs ivIdx
  let minTrip := copyMinTrip streams
  let onPass := mkWideEntryLeaf cfg w isTwo ivIdx initArgs bound streams poison?
  let afterStep : TFlat rs :=
    if hw : w = 32 then
      let init0 : Arg K (.bits 32) := hw ▸ getIVArg w isTwo initArgs 0
      .let_ (op1 (.zext 32 64) (.var 1))
        (.let_ (op1 (.zext 32 64) (tArgShift 4 init0))
          (if isTwo then
            let init1 : Arg K (.bits 32) := hw ▸ getIVArg w isTwo initArgs 1
            let otherLvl := if ivIdx == 0 then 5 else 4
            .let_ (op1 (.zext 32 64) (tArgShift 5 init1))
              (.let_ (op2 (.add i64) (.var (6 - 1 - otherLvl)) (.var 2))
                (.let_ (op2 (.cmp .ule i64 .bool hM64) (.var 0) (.imm (BitVec.ofNat 64 (2 ^ 32))))
                  (.jnz (.var 0)
                    (mkCopyBounds w isTwo initArgs onPass 3 4 5 streams 8)
                    (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 8 initArgs)))))
           else
            mkCopyBounds w isTwo initArgs onPass 3 4 4 streams 5))
    else if hw : w = 64 then
      let init0 : Arg K (.bits 64) := hw ▸ getIVArg w isTwo initArgs 0
      .let_ (op2 (.cmp .ule i64 .bool hM64) (.var 1) (.imm (BitVec.ofNat 64 (2 ^ 60 - 1))))
        (.jnz (.var 0)
          (.let_ (op1 (.copy i64) (tArgShift 4 init0))
            (if isTwo then
              let init1 : Arg K (.bits 64) := hw ▸ getIVArg w isTwo initArgs 1
              .let_ (op1 (.copy i64) (tArgShift 5 init1))
                (mkCopyBounds w isTwo initArgs onPass 1 4 5 streams 6)
             else
              mkCopyBounds w isTwo initArgs onPass 1 4 4 streams 5))
          (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 4 initArgs)))
    else
      .jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 3 initArgs)
  .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) initC bound)
    (.jnz (.var 0)
      (.let_ (op2 (.sub (.bits w)) (tArgShift 1 bound) (tArgShift 1 initC))
        (.let_ (op2 (.cmp .uge (.bits w) .bool hMw) (.var 0) (.imm (BitVec.ofNat w minTrip)))
          (.jnz (.var 0) afterStep
            (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 3 initArgs)))))
      (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 1 initArgs)))

/-! ## 5. Constant-Fill `v4i32` (`movups`) Vectorization (`widenFillVec16Single`) -/

/-- Specification of a single-IV loop body performing `2 * halfN` (`halfN ≥ 2`) contiguous
`i64` constant-fill stores followed by `i' = i + step; jump 0 i'`. -/
structure FillVec16Spec where
  w : Nat
  hdrDepth : Nat
  preDepth : Nat
  ptrIdx : Nat
  fill64 : BitVec 64
  halfN : Nat
  iIdx : Nat
  step : BitVec w

/-- Match `op` as `add i64 (.var targetIdx) (.imm targetOff)` (in either operand order). -/
@[expose] def matchAddImm64 (targetIdx : Nat) (targetOff : BitVec 64) {ts : List Ty}
    (op : Op K ts) : Bool :=
  let ⟨code, args⟩ := op
  match code, args with
  | .add t, args =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      match a, b with
      | .var p, .imm off => p == targetIdx && off == targetOff
      | .imm off, .var p => p == targetIdx && off == targetOff
      | _, _ => false
    else false
  | _, _ => false

/-- Match `let i' = add (.bits w) (.var iIdx) (.imm step); jump 0 (.var 0)` (either add order). -/
@[expose] def matchStepTail (w : Nat) {rs : List Ty} : TFlat rs → Option (Nat × BitVec w)
  | .let_ (ts := [t1]) op (.jump (ts := [t3]) 0 (a3, ())) =>
    if t1 == .bits w && t3 == .bits w then
      match a3 with
      | .var 0 =>
        let ⟨code, args⟩ := op
        match code, args with
        | .add t, args =>
          if ht : t = .bits w then
            let (a, b, ()) := ht ▸ args
            match a, b with
            | .var iIdx, .imm step => some (iIdx, step)
            | .imm step, .var iIdx => some (iIdx, step)
            | _, _ => none
          else none
        | _, _ => none
      | _ => none
    else none
  | _ => none

/-- Match `2 * halfN - 1` (`2 ≤ halfN ≤ 32`) contiguous `i64` constant stores at offsets
`8, 16, ..., 8 * (2 * halfN - 1)` from `ptrIdx`, followed by `matchStepTail w`. -/
@[expose] def matchContigI64Stores (w : Nat) (fill64 : BitVec 64) (ptrIdx : Nat) (k : Nat)
    {rs : List Ty} : TFlat rs → Option (Nat × Nat × BitVec w)
  | .let_ op (.store (t := t) v a rest) =>
    if ht : t = i64 then
      match ht ▸ v, a with
      | .imm c, .var 0 =>
        if k < 64 && matchAddImm64 (ptrIdx + (k - 1)) (BitVec.ofNat 64 (8 * k)) op &&
            c == fill64 then
          matchContigI64Stores w fill64 ptrIdx (k + 1) rest
        else none
      | _, _ => none
    else none
  | tf =>
    if 4 ≤ k && k % 2 == 0 then
      (matchStepTail w tf).map fun (iIdx, step) => (k / 2, iIdx, step)
    else none

/-- Match the pure prefix + contiguous `i64` fill store chain inside the loop's true arm. -/
@[expose] def matchFillVec16Prefix (w hdrDepth preDepth : Nat) {rs : List Ty} :
    TFlat rs → Option FillVec16Spec
  | .let_ (ts := ts) op k =>
    if isTotalPureOp op.code then matchFillVec16Prefix w hdrDepth (preDepth + ts.length) k
    else none
  | .store (t := t) v a rest =>
    if ht : t = i64 then
      match ht ▸ v, a with
      | .imm fill64, .var ptrIdx =>
        if ptrIdx < 1 + hdrDepth + preDepth then
          match matchContigI64Stores w fill64 ptrIdx 1 rest with
          | some (halfN, iIdx, step) =>
            let nTemps := 2 * halfN - 1
            if nTemps ≤ iIdx && iIdx < nTemps + preDepth + hdrDepth + 1 then
              some { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step }
            else none
          | none => none
        else none
      | _, _ => none
    else none
  | _ => none

mutual
/-- True iff `tf` contains no `.call` or `.exit` nodes. -/
@[expose] def noCallsBool {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .load _ _ k | .store _ _ k => noCallsBool k
  | .jnz _ t e => noCallsBool t && noCallsBool e
  | .jump _ _ | .ret _ | .hlt => true
  | .call .. | .callTable .. | .stackalloc .. | .exit .. => false
  | .group bs k => noCallsBoolB bs && noCallsBool k

/-- Block-list companion of `noCallsBool`. -/
@[expose] def noCallsBoolB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => noCallsBool b && noCallsBoolB bs
end

/-- Match a single-IV (`w ∈ {32, 64}`) loop body consisting of pure header ops, a `.jnz` whose
false arm has `zpJumps 0 e == 0` and `noCallsBool e`, and a `matchFillVec16Prefix` true arm. -/
@[expose] def matchFillVec16Header (w hdrDepth : Nat) {rs : List Ty} :
    TFlat rs → Option FillVec16Spec
  | .let_ (ts := ts) op k =>
    if isTotalPureOp op.code then matchFillVec16Header w (hdrDepth + ts.length) k
    else none
  | .jnz _ t e =>
    if zpJumps 0 e == 0 && noCallsBool e then matchFillVec16Prefix w hdrDepth 0 t else none
  | _ => none

/-- Emit remaining `r` `v4i32` stores at offsets `16 * m, 16 * (m + 1), ...` from `ptr0`,
reading the seeded `v4i32` constant from `vfill0 + m`, then continuing with `tail`. -/
@[expose] def mkV4i32StoreChainGo {rs : List Ty} (vfill0 ptr0 : Nat) :
    Nat → Nat → TFlat rs → TFlat rs
  | _, 0, tail => tail
  | m, r + 1, tail =>
    .let_ (op2 (.add i64) (.var (ptr0 + (m - 1))) (.imm (BitVec.ofNat 64 (16 * m))))
      (.store (t := v4i32) (.var (vfill0 + m)) (.var 0)
        (mkV4i32StoreChainGo vfill0 ptr0 (m + 1) r tail))

/-- Emit `halfN` contiguous `v4i32` stores from `vfill0` to `ptr0 + {0, 16, ...}`, then `tail`. -/
@[expose] def mkV4i32StoreChain {rs : List Ty} (vfill0 ptr0 : Nat) :
    Nat → TFlat rs → TFlat rs
  | 0, _ => .hlt
  | r + 1, tail =>
    .store (t := v4i32) (.var vfill0) (.var ptr0) (mkV4i32StoreChainGo vfill0 ptr0 1 r tail)

/-- Rewrite the true-arm prefix of a matched constant-fill loop body, shifting outer variables
above `cut` by `extraDepth` and replacing the `2 * halfN` `i64` stores with `halfN` `v4i32`
stores of `vfill` (at index `cut` right before the store chain). -/
@[expose] def buildFillVec16Prefix (sp : FillVec16Spec) (extraDepth : Nat) {rs : List Ty} :
    Nat → TFlat rs → TFlat rs
  | cut, .let_ (ts := ts) op k =>
    .let_ ⟨op.code, shiftTupAbove cut extraDepth op.args⟩
      (buildFillVec16Prefix sp extraDepth (cut + ts.length) k)
  | cut, _ =>
    let tail : TFlat rs :=
      .let_ (op2 (.add (.bits sp.w)) (.var (sp.iIdx - sp.halfN)) (.imm sp.step))
        (.jump (ts := [.bits sp.w]) 0 (.var 0, ()))
    mkV4i32StoreChain cut sp.ptrIdx sp.halfN tail

/-- Rewrite a matched constant-fill loop body into its `v4i32`-store counterpart (`vfill` sits
at index `1` at block entry, i.e., top of enclosing scope after the 16B seed). -/
@[expose] def buildFillVec16Body (sp : FillVec16Spec) (extraDepth : Nat) {rs : List Ty} :
    Nat → TFlat rs → TFlat rs
  | cut, .let_ (ts := ts) op k =>
    .let_ ⟨op.code, shiftTupAbove cut extraDepth op.args⟩
      (buildFillVec16Body sp extraDepth (cut + ts.length) k)
  | cut, .jnz c t e =>
    .jnz (shiftArgAbove cut extraDepth c)
      (buildFillVec16Prefix sp extraDepth cut t)
      (shiftTFlat cut extraDepth e)
  | _, _ => .hlt

/-- Build the true arm of the 1st-iteration entry seed: runs the pure prefix, writes `fill64` to
`ptr0` and `ptr0 + 8`, loads `vfill : v4i32` from `ptr0` (SSE2 `movups`), and enters the
`v4i32` loop `.group`. -/
@[expose] def buildFillVec16EntryPrefix {rs : List Ty} (sp : FillVec16Spec)
    (initArg : Arg K (.bits sp.w)) (vecBody : TFlat rs) (extraDepth : Nat) :
    TFlat rs → TFlat rs
  | .let_ op k =>
    .let_ op (buildFillVec16EntryPrefix sp initArg vecBody extraDepth k)
  | _ =>
    .store (t := i64) (.imm sp.fill64) (.var sp.ptrIdx)
      (.let_ (op2 (.add i64) (.var sp.ptrIdx) (.imm 8#64))
        (.store (t := i64) (.imm sp.fill64) (.var 0)
          (.load v4i32 (.var (sp.ptrIdx + 1))
            (.group (sig := [[.bits sp.w]]) (.cons vecBody .nil)
              (.jump (ts := [.bits sp.w]) 0 (tArgShift extraDepth initArg, ()))))))

/-- Build the peeled entry check + 16B `v4i32` seed + `v4i32` loop `.group` for a matched
constant-fill loop. -/
@[expose] def buildFillVec16Entry {rs : List Ty} (sp : FillVec16Spec)
    (initArg : Arg K (.bits sp.w)) (vecBody : TFlat rs) (extraDepth : Nat) :
    TFlat rs → TFlat rs
  | .let_ op k => .let_ op (buildFillVec16Entry sp initArg vecBody extraDepth k)
  | .jnz c t e =>
    .jnz c (buildFillVec16EntryPrefix sp initArg vecBody extraDepth t) (unshiftLabelsTFlat 0 e)
  | _ => .hlt

/-- Upgrade a single-IV loop performing `2 * halfN` (`4 ≤ 2 * halfN ≤ 64`) contiguous `i64`
constant-fill stores into `halfN` `v4i32` (`movups`) stores seeded from the first 16 written
bytes, gated on `cfg.useVec16 = true`. -/
@[expose] def widenFillVec16Single (cfg : CopyWidenConfig) {rs : List Ty} (ts0 : List Ty)
    (body k : TFlat rs) : Option (TFlat rs) :=
  if !cfg.useVec16 then none
  else
    match ts0, k with
    | [.bits w], .jump (ts := [.bits w']) 0 (initArg, ()) =>
      if h : (w == 32 || w == 64) && w' == w then
        have hw : w' = w := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h |>.2)
        let initArg' : Arg K (.bits w) := hw ▸ initArg
        match matchFillVec16Header w 0 body with
        | some sp =>
          if hsp : sp.w = w then
            let sp' : FillVec16Spec :=
              { w := w, hdrDepth := sp.hdrDepth, preDepth := sp.preDepth, ptrIdx := sp.ptrIdx,
                fill64 := sp.fill64, halfN := sp.halfN, iIdx := sp.iIdx, step := hsp ▸ sp.step }
            let extraDepth := 1 + sp'.hdrDepth + sp'.preDepth + 2
            let vecBody := buildFillVec16Body sp' extraDepth 1 body
            some (letBindTup (ts := [.bits w]) (initArg', ()) 0
              (buildFillVec16Entry sp' initArg' vecBody extraDepth body))
          else none
        | none => none
      else none
    | _, _ => none

/-! ## 5B. Constant-Trip Statically-Disjoint Same-Base Copy Unrolling -/

/-- Canonical origin key for a 64-bit base pointer relative to enclosing bindings. -/
inductive BaseKey where
  | local (lvl : Nat)
  | param (idx : Nat)
  deriving Repr

@[expose] section
deriving instance DecidableEq for BaseKey
end

/-- Per-local-binding affine pointer provenance (`some (key, off)` means `base(key) + off`). -/
abbrev BaseOffEnv := Array (Option (BaseKey × BitVec 64))

/-- Resolve an `i64` argument to `(baseKey, constOff)` relative to `benv`. -/
@[expose] def resolveBaseOff (benv : BaseOffEnv) : Arg K i64 → Option (BaseKey × BitVec 64)
  | .imm _ => none
  | .var idx =>
    let d := benv.size
    if idx < d then
      let lvl := d - 1 - idx
      match benv[lvl]! with
      | some r => some r
      | none => some (.local lvl, 0#64)
    else some (.param (idx - d), 0#64)

/-- Abstractly evaluate a single-result `i64` op to a `BaseOffEnv` entry. -/
@[expose] def evalBaseOffOp1 (benv : BaseOffEnv) {ts : List Ty} (op : Op K ts) :
    Option (BaseKey × BitVec 64) :=
  let ⟨code, args⟩ := op
  match code with
  | .copy t =>
    if ht : t = i64 then resolveBaseOff benv (ht ▸ args.1) else none
  | .add t =>
    if ht : t = i64 then
      match ht ▸ args.1, ht ▸ args.2.1 with
      | a', .imm c => (resolveBaseOff benv a').map fun (k, off) => (k, off + c)
      | .imm c, b' => (resolveBaseOff benv b').map fun (k, off) => (k, off + c)
      | _, _ => none
    else none
  | .sub t =>
    if ht : t = i64 then
      match ht ▸ args.1, ht ▸ args.2.1 with
      | a', .imm c => (resolveBaseOff benv a').map fun (k, off) => (k, off - c)
      | _, _ => none
    else none
  | _ => none

/-- Abstractly evaluate `op` to a list of `BaseOffEnv` entries matching `ts.length`. -/
@[expose] def evalBaseOffOp (benv : BaseOffEnv) {ts : List Ty} (op : Op K ts) :
    List (Option (BaseKey × BitVec 64)) :=
  match ts with
  | [.bits 64] => [evalBaseOffOp1 benv op]
  | _ => ts.map fun _ => none

/-- Resolve a `BaseKey` back into an `Arg K i64` at outer local depth `d`. -/
@[expose] def baseKeyToArg (d : Nat) : BaseKey → Arg K i64
  | .local lvl => .var (d - 1 - lvl)
  | .param idx => .var (d + idx)

/-- Compute `ptrLvl + byteOff`, emitting `sub base (-off0)` at `byteOff == 0` when
`norm0? = some (baseLvl, off0)` with `off0 ≠ 0` so `Gvn` keeps store/load `0` on the same
canonical base as `1..n-1` for 16B-aligned `ldp`/`stp` pairing on Arm64. -/
@[expose] def mkPtrOff {rs : List Ty} (ptrLvl d byteOff : Nat)
    (cont : Arg K i64 → Nat → TFlat rs)
    (norm0? : Option (Nat × BitVec 64) := none) : TFlat rs :=
  if byteOff == 0 then
    match norm0? with
    | some (baseLvl, off0) =>
      .let_ (op2 (.sub i64) (.var (d - 1 - baseLvl)) (.imm (-off0))) (cont (.var 0) (d + 1))
    | none => cont (.var (d - 1 - ptrLvl)) d
  else
    .let_ (op2 (.add i64) (.var (d - 1 - ptrLvl)) (.imm (BitVec.ofNat 64 byteOff)))
      (cont (.var 0) (d + 1))

/-- Emit one 32-byte (`4 × i64` loads + `4 × i64` stores) straight-line copy chunk at `byteOff`. -/
@[expose] def emitCopyChunk4 {rs : List Ty} (srcLvl dstLvl byteOff d : Nat)
    (cont : Nat → TFlat rs)
    (srcNorm0? dstNorm0? : Option (Nat × BitVec 64) := none) : TFlat rs :=
  mkPtrOff srcLvl d byteOff (fun a0 d1 =>
  .load i64 a0
    (let v0Lvl := d1
     mkPtrOff srcLvl (d1 + 1) (byteOff + 8) fun a1 d2 =>
     .load i64 a1
       (let v1Lvl := d2
        mkPtrOff srcLvl (d2 + 1) (byteOff + 16) fun a2 d3 =>
        .load i64 a2
          (let v2Lvl := d3
           mkPtrOff srcLvl (d3 + 1) (byteOff + 24) fun a3 d4 =>
           .load i64 a3
             (let v3Lvl := d4
              mkPtrOff dstLvl (d4 + 1) byteOff (fun b0 d5 =>
              .store (t := i64) (.var (d5 - 1 - v0Lvl)) b0
                (mkPtrOff dstLvl d5 (byteOff + 8) fun b1 d6 =>
                 .store (t := i64) (.var (d6 - 1 - v1Lvl)) b1
                   (mkPtrOff dstLvl d6 (byteOff + 16) fun b2 d7 =>
                    .store (t := i64) (.var (d7 - 1 - v2Lvl)) b2
                      (mkPtrOff dstLvl d7 (byteOff + 24) fun b3 d8 =>
                       .store (t := i64) (.var (d8 - 1 - v3Lvl)) b3
                         (cont d8))))) dstNorm0?))))) srcNorm0?

/-- Emit `chunks4` sequential 32-byte chunks starting at `byteOff`. -/
@[expose] def emitCopyChunks4 {rs : List Ty} (srcLvl dstLvl : Nat)
    (srcNorm0? dstNorm0? : Option (Nat × BitVec 64) := none) :
    Nat → Nat → Nat → (Nat → Nat → TFlat rs) → TFlat rs
  | 0, byteOff, d, cont => cont byteOff d
  | n + 1, byteOff, d, cont =>
    emitCopyChunk4 srcLvl dstLvl byteOff d (fun d' =>
      emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n (byteOff + 32) d' cont)
      srcNorm0? dstNorm0?

/-- Emit `rem64` sequential 8-byte (`i64`) copy operations starting at `byteOff`. -/
@[expose] def emitCopyRem64 {rs : List Ty} (srcLvl dstLvl : Nat)
    (srcNorm0? dstNorm0? : Option (Nat × BitVec 64) := none) :
    Nat → Nat → Nat → (Nat → Nat → TFlat rs) → TFlat rs
  | 0, byteOff, d, cont => cont byteOff d
  | n + 1, byteOff, d, cont =>
    mkPtrOff srcLvl d byteOff (fun a d1 =>
    .load i64 a
      (let vLvl := d1
       mkPtrOff dstLvl (d1 + 1) byteOff (fun b d2 =>
       .store (t := i64) (.var (d2 - 1 - vLvl)) b
         (emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n (byteOff + 8) d2 cont)) dstNorm0?))
      srcNorm0?

/-- Emit straight-line paired `i64` (plus optional trailing `i32`) loads/stores for a statically
disjoint constant-trip single-stream copy of `trip` elements from `initVal`, normalizing
`byteOff = 0` through `baseKey` so all loads/stores share the same canonical base for 16B-aligned
`ldp`/`stp`. -/
@[expose] def mkSmallDisjointCopy {rs : List Ty} (w : Nat) (initVal : BitVec w) (trip : Nat)
    (st : CopyStream) (o1 o2 : BitVec 64) (baseArg : Arg K i64) (srcOff dstOff : BitVec 64)
    (fls : TFlat rs) : TFlat rs :=
  let sh := st.shift
  let nBytes := trip * (1 <<< sh)
  let chunks4 := nBytes / 32
  let rem64 := (nBytes % 32) / 8
  let hasRem32 := nBytes % 8 == 4
  let srcAdj := (initVal.setWidth 64 + o1) <<< sh
  let dstAdj := (initVal.setWidth 64 + o2) <<< sh
  let srcNorm0? : Option (Nat × BitVec 64) :=
    if srcOff == 0#64 then none else some (0, srcOff)
  let dstNorm0? : Option (Nat × BitVec 64) :=
    if dstOff == 0#64 then none else some (0, dstOff)
  let emitEnd (dEnd : Nat) : TFlat rs :=
    .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
      (shiftTFlat 1 dEnd (unshiftLabelsTFlat 0 fls))
  let emitTail (byteOff d : Nat) : TFlat rs :=
    if hasRem32 then
      mkPtrOff 1 d byteOff (fun a d1 =>
      .load i32 a
        (let vLvl := d1
         mkPtrOff 2 (d1 + 1) byteOff (fun b d2 =>
         .store (t := i32) (.var (d2 - 1 - vLvl)) b (emitEnd d2)) dstNorm0?)) srcNorm0?
    else emitEnd d
  let body :=
    emitCopyChunks4 1 2 srcNorm0? dstNorm0? chunks4 0 3 fun off1 d1 =>
      emitCopyRem64 1 2 srcNorm0? dstNorm0? rem64 off1 d1 emitTail
  let bindDst :=
    if dstAdj == 0#64 then .let_ (op1 (.copy i64) (tArgShift 2 st.dst.base)) body
    else .let_ (op2 (.add i64) (tArgShift 2 st.dst.base) (.imm dstAdj)) body
  let bindSrc :=
    if srcAdj == 0#64 then .let_ (op1 (.copy i64) (tArgShift 1 st.src.base)) bindDst
    else .let_ (op2 (.add i64) (tArgShift 1 st.src.base) (.imm srcAdj)) bindDst
  .let_ (op1 (.copy i64) baseArg) bindSrc

/-- Emit a straight-line small constant-trip fill where `st.base` resolves to `base + constOff`
(`constOff ≠ 0`), emitting `i = 0` via `sub base (-constOff)` so `Gvn` keeps store `0` on the same
canonical base as stores `1..n-1` for 16B-aligned `stp` pairing on Arm64. -/
@[expose] def mkNormSmallFill {rs : List Ty} (w : Nat) (initVal : BitVec w) (trip : Nat)
    (st : ZeroPeel.StoreSpec) (baseArg : Arg K i64) (constOff : BitVec 64)
    (fls : TFlat rs) : TFlat rs :=
  let k64 := 8 >>> st.shift
  let n64 := trip / k64
  let rem := trip % k64
  let emitEnd (pushed : Nat) : TFlat rs :=
    .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
      (shiftTFlat 1 pushed (unshiftLabelsTFlat 0 fls))
  let emitRem (p1 off1 baseDepth : Nat) : TFlat rs :=
    match st.shift with
    | 0 => ZeroPeel.mkConstStoreRun (.bits 8) (st.fill64.setWidth 8) 1 rem p1 off1
             fun p2 _ => emitEnd (baseDepth + p2)
    | 1 => ZeroPeel.mkConstStoreRun (.bits 16) (st.fill64.setWidth 16) 2 rem p1 off1
             fun p2 _ => emitEnd (baseDepth + p2)
    | 2 => ZeroPeel.mkConstStoreRun (.bits 32) (st.fill64.setWidth 32) 4 rem p1 off1
             fun p2 _ => emitEnd (baseDepth + p2)
    | _ => ZeroPeel.mkConstStoreRun i64 st.fill64 8 rem p1 off1
             fun p2 _ => emitEnd (baseDepth + p2)
  let emitStores : TFlat rs :=
    match n64 with
    | 0 => emitRem 0 0 2
    | r + 1 =>
      -- Depth 1: baseArg copy at .var 0, ptr0 (= st.base) at .var 0 after binding.
      .let_ (op2 (.sub i64) (.var 1) (.imm (-constOff)))
        (.store (t := i64) (.imm st.fill64) (.var 0)
          (ZeroPeel.mkConstStoreRun i64 st.fill64 8 r 1 8 fun p1 off1 =>
            emitRem p1 off1 2))
  .let_ (op1 (.copy i64) baseArg)
    (.let_ (op1 (.copy i64) (tArgShift 1 st.base)) emitStores)

/-- Post-`Canon` small constant-trip fill unroller for `base + constOff` fills deferred by
`ZeroPeel`. -/
@[expose] def tryNormSmallFillSingle (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv)
    {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  let tryOne {w : Nat} (isLt : Bool) (initArg bnd : Arg K (.bits w))
      (st : ZeroPeel.StoreSpec) : Option (TFlat rs) :=
    let fls := ZeroPeel.stripJnzFalse body
    if zpJumps 0 fls > 0 || st.off?.isSome then none
    else
      match ZeroPeel.resolveConstVal cenv initArg, ZeroPeel.resolveConstVal cenv bnd,
            resolveBaseOff benv st.base with
      | some iv, some bv, some (key, off) =>
        if iv == 0#w && off != 0#64 then
          match ZeroPeel.constTripCount? w isLt iv bv with
          | some trip =>
            if 1 ≤ trip && trip * (1 <<< st.shift) ≤ 128 then
              some (mkNormSmallFill w iv trip st (baseKeyToArg benv.size key) off fls)
            else none
          | none => none
        else none
      | _, _, _ => none
  match ts0, k with
  | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
    match ZeroPeel.matchMultiFillBody true #[] body with
    | some (.b32 isLt bnd, [st]) => tryOne isLt initArg bnd st
    | _ => none
  | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
    match ZeroPeel.matchFillBody #[] body with
    | some spec =>
      let st : ZeroPeel.StoreSpec :=
        { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
      tryOne spec.isLt initArg spec.bound st
    | none => none
  | _, _ => none

/-- Resolve optional `AddrSpec.off?` to a compile-time `BitVec 64` constant (`0` when `none`). -/
@[expose] def resolveOptConst64 (cenv : ZeroPeel.ConstEnv) : Option (Arg K i64) → Option (BitVec 64)
  | none => some 0#64
  | some a => ZeroPeel.resolveConstVal cenv a

/-- Attempt straight-line statically-disjoint same-base copy unrolling (`1 ≤ trip ≤ 16`,
`bytes ≤ 128`, `bytes ≤ (dstOff - srcOff).toNat ∧ bytes ≤ (srcOff - dstOff).toNat`). -/
@[expose] def trySmallDisjointCopy {rs : List Ty} (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv)
    (w : Nat) (isLt : Bool) (initArg bnd : Arg K (.bits w))
    (st : CopyStream) (body : TFlat rs) : Option (TFlat rs) :=
  let fls := ZeroPeel.stripJnzFalse body
  if zpJumps 0 fls > 0 then none
  else
    match ZeroPeel.resolveConstVal cenv initArg, ZeroPeel.resolveConstVal cenv bnd,
          resolveBaseOff benv st.src.base, resolveBaseOff benv st.dst.base,
          resolveOptConst64 cenv st.src.off?, resolveOptConst64 cenv st.dst.off? with
    | some iv, some bv, some (k1, c1), some (k2, c2), some o1, some o2 =>
      if k1 == k2 then
        match ZeroPeel.constTripCount? w isLt iv bv with
        | some trip =>
          let bytes := trip * (1 <<< st.shift)
          let srcOff := c1 + ((iv.setWidth 64 + o1) <<< st.shift)
          let dstOff := c2 + ((iv.setWidth 64 + o2) <<< st.shift)
          if 1 ≤ trip && trip ≤ 16 && bytes ≤ 128 &&
              bytes ≤ (dstOff - srcOff).toNat && bytes ≤ (srcOff - dstOff).toNat then
            some (mkSmallDisjointCopy w iv trip st o1 o2
              (baseKeyToArg benv.size k1) srcOff dstOff fls)
          else none
        | none => none
      else none
    | _, _, _, _, _, _ => none

/-! ## 6. Single-Node Rule & Bottom-Up `TFlat` Pass -/

/-- Attempt multi-IV counted copy-loop widening (or statically-disjoint constant-trip copy
unrolling) on a single-block group `(body, k)`. -/
@[expose] def widenCopySingle (cfg : CopyWidenConfig) {rs : List Ty} (ts0 : List Ty)
    (body k : TFlat rs) (cenv : ZeroPeel.ConstEnv := #[]) (benv : BaseOffEnv := #[]) :
    Option (TFlat rs) :=
  match ts0, k with
  | [.bits 32], .jump (ts := [.bits 32]) 0 initArgs =>
    match matchCopyBody true false #[] body with
    | some (.b32 isLt ivIdx bnd, streams, poison?) =>
      let small? := match streams, poison? with
        | [st], none => trySmallDisjointCopy cenv benv 32 isLt initArgs.1 bnd st body
        | _, _ => none
      match small? with
      | some g => some g
      | none =>
        if 1 ≤ streams.length && streams.length ≤ 4 then
          some (.group (sig := [[i32]]) (.cons body .nil)
            (mkCopyWideWrapper cfg 32 false isLt ivIdx initArgs bnd streams poison?))
        else none
    | _ => none
  | [.bits 32, .bits 32], .jump (ts := [.bits 32, .bits 32]) 0 initArgs =>
    match matchCopyBody true true #[] body with
    | some (.b32 isLt ivIdx bnd, streams, poison?) =>
      if 1 ≤ streams.length && streams.length ≤ 4 then
        some (.group (sig := [[i32, i32]]) (.cons body .nil)
          (mkCopyWideWrapper cfg 32 true isLt ivIdx initArgs bnd streams poison?))
      else none
    | _ => none
  | [.bits 64], .jump (ts := [.bits 64]) 0 initArgs =>
    match matchCopyBody false false #[] body with
    | some (.b64 isLt ivIdx bnd, streams, poison?) =>
      let small? := match streams, poison? with
        | [st], none => trySmallDisjointCopy cenv benv 64 isLt initArgs.1 bnd st body
        | _, _ => none
      match small? with
      | some g => some g
      | none =>
        if 1 ≤ streams.length && streams.length ≤ 4 then
          some (.group (sig := [[i64]]) (.cons body .nil)
            (mkCopyWideWrapper cfg 64 false isLt ivIdx initArgs bnd streams poison?))
        else none
    | _ => none
  | [.bits 64, .bits 64], .jump (ts := [.bits 64, .bits 64]) 0 initArgs =>
    match matchCopyBody false true #[] body with
    | some (.b64 isLt ivIdx bnd, streams, poison?) =>
      if 1 ≤ streams.length && streams.length ≤ 4 then
        some (.group (sig := [[i64, i64]]) (.cons body .nil)
          (mkCopyWideWrapper cfg 64 true isLt ivIdx initArgs bnd streams poison?))
      else none
    | _ => none
  | _, _ => none

mutual
/-- Constant- and base-offset-tracking bottom-up worker for `copyWidenTF`. -/
@[expose] def copyWidenTFAux (cfg : CopyWidenConfig) (cenv : ZeroPeel.ConstEnv)
    (benv : BaseOffEnv) {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ op k =>
    .let_ op (copyWidenTFAux cfg (cenv ++ (ZeroPeel.evalConstOp cenv op).toArray)
      (benv ++ (evalBaseOffOp benv op).toArray) k)
  | .roAddr sym k => .roAddr sym (copyWidenTFAux cfg (cenv.push none) (benv.push none) k)
  | .load t a k => .load t a (copyWidenTFAux cfg (cenv.push none) (benv.push none) k)
  | .store v a k => .store v a (copyWidenTFAux cfg cenv benv k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) args (copyWidenTFAux cfg (cenv ++ (bs.map fun _ => none).toArray)
      (benv ++ (bs.map fun _ => none).toArray) k)
  | .callTable tbl bs idx args k =>
    .callTable tbl bs idx args (copyWidenTFAux cfg (cenv ++ (bs.map fun _ => none).toArray)
      (benv ++ (bs.map fun _ => none).toArray) k)
  | .stackalloc size align ts body k =>
    .stackalloc size align ts (copyWidenTFAux cfg (cenv.push none) (benv.push none) body)
      (copyWidenTFAux cfg (cenv ++ (ts.map fun _ => none).toArray)
        (benv ++ (ts.map fun _ => none).toArray) k)
  | .jnz c t e => .jnz c (copyWidenTFAux cfg cenv benv t) (copyWidenTFAux cfg cenv benv e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group (sig := sig) bs k =>
    let bs' := copyWidenBsAux cfg cenv benv bs
    let k' := copyWidenTFAux cfg cenv benv k
    match sig, bs' with
    | [ts0], .cons body .nil =>
      match widenCopySingle cfg ts0 body k' cenv benv with
      | some g => g
      | none =>
        match widenFillVec16Single cfg ts0 body k' with
        | some g => g
        | none =>
          match tryNormSmallFillSingle cenv benv ts0 body k' with
          | some g => g
          | none =>
            match ZeroPeel.trySmallConstFillSingle 8 cenv ts0 body k' with
            | some g => g
            | none => .group (sig := [ts0]) (.cons body .nil) k'
    | _, _ => .group bs' k'

/-- Block-list companion of `copyWidenTFAux`. -/
@[expose] def copyWidenBsAux (cfg : CopyWidenConfig) (cenv : ZeroPeel.ConstEnv)
    (benv : BaseOffEnv) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (copyWidenTFAux cfg (cenv ++ (ts.map fun _ => none).toArray)
      (benv ++ (ts.map fun _ => none).toArray) b) (copyWidenBsAux cfg cenv benv bs)
end

/-- Bottom-up multi-IV counted copy-loop widening & `v4i32` fill-loop vectorization on `TFlat`. -/
@[expose] def copyWidenTF (cfg : CopyWidenConfig) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  copyWidenTFAux cfg #[] #[] tf

/-- Block-list companion of `copyWidenTF`. -/
@[expose] def copyWidenBs (cfg : CopyWidenConfig) {rs : List Ty}
    {sig : List (List Ty)} (bs : TBlocks rs sig) : TBlocks rs sig :=
  copyWidenBsAux cfg #[] #[] bs

end CopyWiden

/-- Apply multi-IV counted copy-loop widening directly on a `TFlat` term. -/
@[expose] def TFlat.copyWidenWith (cfg : CopyWidenConfig := {}) {rs : List Ty} (tf : TFlat rs) :
    TFlat rs :=
  if ZeroPeel.zpSize tf < cfg.maxFnSize then CopyWiden.copyWidenTF cfg tf else tf

/-- Apply `CopyWiden` to a closed `Func` with explicit configuration `cfg`. Reifies once; falls back
unchanged if `wfCheck` fails or `zpSize tf ≥ cfg.maxFnSize`. -/
@[expose] def Func.copyWidenWith (cfg : CopyWidenConfig := {}) {as rs : List Ty} (f : Func as rs) :
    Func as rs :=
  let tf := reifyFunc f
  if tf.wfCheck (pushTypes as []) [] && ZeroPeel.zpSize tf < cfg.maxFnSize then
    denoteFunc (CopyWiden.copyWidenTF cfg tf)
  else
    f

/-- Apply default `CopyWiden` to a closed `Func`. -/
@[expose] def Func.copyWiden {as rs : List Ty} (f : Func as rs) (cfg : CopyWidenConfig := {}) :
    Func as rs :=
  Func.copyWidenWith cfg f

/-- Apply `CopyWiden` to a named function `Fn`, preserving `name`, `as`, and `rs`. -/
@[expose] def Fn.copyWiden (fn : Fn) (cfg : CopyWidenConfig := {}) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.copyWiden fn.body cfg⟩

end LeanQbe.T
