module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.TFlatShiftKit
public import LeanQbe.T.ZeroPeel

/-!
# Mid-End Multi-IV Counted Copy-Loop Widening (`CopyWiden`)

Standalone typed-IR (`TFlat`) optimization pass `TFlat.copyWidenWith` / `Func.copyWidenWith` /
`Func.copyWiden` / `Fn.copyWiden` recognizing single-block counted copy loops carrying `1` or `2`
induction parameters (`i32` or `i64`, stepping by `+1` up to a loop-invariant unsigned bound) whose
body consists exclusively of `1..4` typed `u32`/`u64` array copy streams `d_k[o + j] = s_k[i + j]`.

For each matched loop, `CopyWiden` prepends a runtime pairwise-disjointness-guarded wide copy loop
processing `stride = 2` elements per iteration, then falls back directly to the unmodified original
scalar loop (at label `1`) for overlapping buffers, wrapping secondary `i32` IVs, or `0..1` tail
iterations:
* `u32` streams (`4` bytes/elem): `1 × i64` load/store (`8` bytes per iteration).
* `u64` streams (`8` bytes/elem):
  - When `cfg.useVec16 = true` (SysV x64, `lt.keepsPacked v4i32`): `1 × v4i32` (`16` bytes, SSE2
    `movups`) load/store per iteration.
  - When `cfg.useVec16 = false` (scalar-wide targets such as Arm64): `2 × i64` loads followed by
    `2 × i64` stores (`ldp`/`stp` pairing friendly).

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
  /-- Emit 16-byte `v4i32` (`movups` on x64) loads/stores for `u64` copy streams when `true`,
  or `2 × i64` scalar-wide loads/stores (`ldp`/`stp`-friendly on Arm64) when `false`. -/
  useVec16 : Bool := false
  /-- Skip rewriting functions with `zpSize tf ≥ maxFnSize` to bound compile time (`4000`). -/
  maxFnSize : Nat := 4000
  deriving Repr, DecidableEq, Inhabited

namespace CopyWiden

open TFlatShiftKit (shiftArgAbove tArgShift shiftTupAbove)
open ZeroPeel (isTotalPureOp zpSize allIdxPairs)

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
indexed `.load`s, and `1..4` `.store`s of loaded values ending in `jump 0 (iv + 1, ...)`. -/
@[expose] def matchCopyTail (is32 isTwo : Bool) (env : Array SymCopy) (acc : List CopyStream)
    {rs : List Ty} : TFlat rs → Option (List CopyStream)
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchCopyTail is32 isTwo (env ++ (evalSymOp is32 (numIVs isTwo) env op).toArray) acc k
    else none
  | .load t a k =>
    let nIV := numIVs isTwo
    if t == i32 then
      match matchAddr is32 2 (argToSym is32 nIV env a) with
      | some addr => matchCopyTail is32 isTwo (env.push (.loaded false addr)) acc k
      | none => none
    else if t == i64 then
      match matchAddr is32 3 (argToSym is32 nIV env a) with
      | some addr => matchCopyTail is32 isTwo (env.push (.loaded true addr)) acc k
      | none => none
    else none
  | .store (t := t) v a k =>
    if acc.length ≥ 4 then none
    else
      let nIV := numIVs isTwo
      match argToSym is32 nIV env v with
      | .loaded is64 srcAddr =>
        if t == (if is64 then i64 else i32) then
          match matchAddr is32 (if is64 then 3 else 2) (argToSym is32 nIV env a) with
          | some dstAddr =>
            let st : CopyStream := { is64, src := srcAddr, dst := dstAddr }
            matchCopyTail is32 isTwo env (st :: acc) k
          | none => none
        else none
      | _ => none
  | .jump 0 args =>
    if acc.isEmpty then none
    else if checkJump0Inc is32 isTwo env args then some acc.reverse
    else none
  | _ => none

/-- Match a counted copy loop body: total-pure `.let_` header, `.jnz` on `iv <u bnd` or
`iv ≤u bnd`, and a `matchCopyTail` true arm. -/
@[expose] def matchCopyBody (is32 isTwo : Bool) (env : Array SymCopy) {rs : List Ty} :
    TFlat rs → Option (CopyBound × List CopyStream)
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchCopyBody is32 isTwo (env ++ (evalSymOp is32 (numIVs isTwo) env op).toArray) k
    else none
  | .jnz c t _ =>
    let nIV := numIVs isTwo
    match argToSym is32 nIV env c with
    | .cmpU32 isLt ivIdx bnd =>
      if is32 && ivIdx < nIV then
        (matchCopyTail true isTwo env [] t).map (CopyBound.b32 isLt ivIdx bnd, ·)
      else none
    | .cmpU64 isLt ivIdx bnd =>
      if !is32 && ivIdx < nIV then
        (matchCopyTail false isTwo env [] t).map (CopyBound.b64 isLt ivIdx bnd, ·)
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
for `w = 32`, uses the hoisted `zext 32 64` at level `2` (`idx = 0`) or `3` (`idx = 1`);
for `w = 64`, references the `i64` block parameter directly. -/
@[expose] def bodyIv64Arg (w : Nat) (isTwo : Bool) (d : Nat) (idx : Nat) : Arg K i64 :=
  if w == 32 then
    let lvl := if isTwo && idx != 0 then 3 else 2
    .var (d - 1 - lvl)
  else
    .var (ivVarIdx d isTwo idx)

/-- Emit address calculation `base + ((iv64(ivIdx) + off?) <<< sh)` inside the wide loop body at
local depth `d`, passing `(ptrLvl, d')` to `cont`. -/
@[expose] def emitBodyAddr {rs : List Ty} (w : Nat) (isTwo : Bool) (addr : AddrSpec) (sh : Nat)
    (d : Nat) (cont : Nat → Nat → TFlat rs) : TFlat rs :=
  let nIV := numIVs isTwo
  let idx0 := bodyIv64Arg w isTwo d addr.ivIdx
  let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
    .let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
      (.let_ (op2 (.add i64) (tArgShift (d1 + 1 + nIV) addr.base) (.var 0))
        (cont (d1 + 1) (d1 + 2)))
  match addr.off? with
  | none => withIdx d idx0
  | some off =>
    .let_ (op2 (.add i64) idx0 (tArgShift (d + nIV) off))
      (withIdx (d + 1) (.var 0))

/-- Emit 2-element wide copy operations for every stream in `streams`, then jump back to label `0`
with all IVs incremented by `+2`. -/
@[expose] def emitWideCopyStreams {rs : List Ty} (w : Nat) (isTwo useVec16 : Bool) :
    List CopyStream → Nat → TFlat rs
  | [], d => mkStepJump w isTwo d 2
  | st :: rest, d =>
    emitBodyAddr w isTwo st.src st.shift d fun srcLvl d1 =>
    emitBodyAddr w isTwo st.dst st.shift d1 fun dstLvl d2 =>
      if !st.is64 then
        -- 2 × u32 = 8 bytes via a single i64 load/store
        .load i64 (.var (d2 - 1 - srcLvl))
          (.store (t := i64) (.var 0) (.var (d2 - dstLvl))
            (emitWideCopyStreams w isTwo useVec16 rest (d2 + 1)))
      else if useVec16 then
        -- 2 × u64 = 16 bytes via v4i32 (SSE2 movups on x64)
        .load v4i32 (.var (d2 - 1 - srcLvl))
          (.store (t := v4i32) (.var 0) (.var (d2 - dstLvl))
            (emitWideCopyStreams w isTwo useVec16 rest (d2 + 1)))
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
                     (emitWideCopyStreams w isTwo useVec16 rest (d5 + 1)))))))

/-- Build the wide copy loop body (`label 0` of inner `.group`, while `label 1` is the unmodified
outer scalar tail loop). -/
@[expose] def mkCopyWideBody {rs : List Ty} (w : Nat) (isTwo useVec16 : Bool) (ivIdx : Nat)
    (bound : Arg K (.bits w)) (streams : List CopyStream) : TFlat rs :=
  let nIV := numIVs isTwo
  let hMask : (Ty.bits w).mask = Ty.bool := rfl
  let bodyTrue : TFlat rs :=
    if w == 32 then
      if isTwo then
        .let_ (op1 (.zext 32 64) (.var (ivVarIdx 2 true 0)))
          (.let_ (op1 (.zext 32 64) (.var (ivVarIdx 3 true 1)))
            (emitWideCopyStreams 32 true useVec16 streams 4))
      else
        .let_ (op1 (.zext 32 64) (.var (ivVarIdx 2 false 0)))
          (emitWideCopyStreams 32 false useVec16 streams 3)
    else
      emitWideCopyStreams w isTwo useVec16 streams 2
  .let_ (op2 (.sub (.bits w)) (tArgShift nIV bound) (.var (ivVarIdx 0 isTwo ivIdx)))
    (.let_ (op2 (.cmp .uge (.bits w) .bool hMask) (.var 0) (.imm (BitVec.ofNat w 2)))
      (.jnz (.var 0) bodyTrue (mkTailJump w isTwo 2)))

/-! ## 4. Runtime Pairwise-Disjointness & No-Wrap Guard (`mkCopyGuard`) -/

/-- Emit runtime pairwise disjointness checks `(hiA ≤u loB) || (hiB ≤u loA)` over recorded
`(loLvl, hiLvl)` pairs; jumps to `label 0` (wide loop) if all pass, else `label 1` (scalar loop). -/
@[expose] def mkPairChecksTup {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) :
    List ((Nat × Nat) × (Nat × Nat)) → Nat → TFlat rs
  | [], d => .jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 d initArgs)
  | ((loA, hiA), (loB, hiB)) :: rest, d =>
    let hM : i64.mask = Ty.bool := rfl
    .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - 1 - hiA)) (.var (d - 1 - loB)))
      (.let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - hiB)) (.var (d - loA)))
        (.let_ (op2 (.or .bool) (.var 1) (.var 0))
          (.jnz (.var 0)
            (mkPairChecksTup w isTwo initArgs rest (d + 3))
            (.jump (ts := ivSig w isTwo) 1 (shiftTupAbove 0 (d + 3) initArgs)))))

/-- Compute half-open byte range `[lo, hi)` for `addr` over `rem64` elements at shift `sh` and
verify no 64-bit address wrap (`lo ≤u hi`); passes `(loLvl, hiLvl, d')` to `cont`. -/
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
                  (.jump (ts := ivSig w isTwo) 1 (shiftTupAbove 0 (d5 + 1) initArgs)))))))
  match addr.off? with
  | none => withIdx d (.var (d - 1 - initLvl))
  | some off =>
    .let_ (op2 (.add i64) (.var (d - 1 - initLvl)) (tArgShift d off))
      (withIdx (d + 1) (.var 0))

/-- Compute `[sLo, sHi)` and `[dLo, dHi)` bounds for every stream in `streams` (verifying no-wrap
on each), then check pairwise disjointness of `(src_a, dst_b)` and `(dst_a, dst_b)` (`a < b`). -/
@[expose] def mkCopyBounds {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (rem64Lvl init64Lvl0 init64Lvl1 : Nat) :
    List CopyStream → Nat → List (Nat × Nat) → List (Nat × Nat) → TFlat rs
  | [], d, srcIvs, dstIvs =>
    let sdPairs := srcIvs.flatMap fun s => dstIvs.map (s, ·)
    let ddPairs := allIdxPairs dstIvs
    mkPairChecksTup w isTwo initArgs (sdPairs ++ ddPairs) d
  | st :: rest, d, srcIvs, dstIvs =>
    emitGuardInterval w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 st.src st.shift d
      fun sLo sHi d1 =>
    emitGuardInterval w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 st.dst st.shift d1
      fun dLo dHi d2 =>
        mkCopyBounds w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 rest d2
          ((sLo, sHi) :: srcIvs) ((dLo, dHi) :: dstIvs)

/-- Entry guard for the wide copy wrapper: checks `cmpOp initC bound`, `rem ≥u 2`, safe `rem64`
(`< 2^60` for `w = 64`), secondary `i32` IV no-wrap (`initOther + rem ≤ 2^32`), per-stream
no-wrap, and pairwise `(src_a, dst_b)` / `(dst_a, dst_b)` disjointness. -/
@[expose] def mkCopyGuard {rs : List Ty} (w : Nat) (isTwo isLt : Bool) (ivIdx : Nat)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (bound : Arg K (.bits w))
    (streams : List CopyStream) : TFlat rs :=
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let hMw : (Ty.bits w).mask = Ty.bool := rfl
  let hM64 : i64.mask = Ty.bool := rfl
  let initC := getIVArg w isTwo initArgs ivIdx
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
                    (mkCopyBounds w isTwo initArgs 3 4 5 streams 8 [] [])
                    (.jump (ts := ivSig w isTwo) 1 (shiftTupAbove 0 8 initArgs)))))
           else
            mkCopyBounds w isTwo initArgs 3 4 4 streams 5 [] []))
    else if hw : w = 64 then
      let init0 : Arg K (.bits 64) := hw ▸ getIVArg w isTwo initArgs 0
      .let_ (op2 (.cmp .ule i64 .bool hM64) (.var 1) (.imm (BitVec.ofNat 64 (2 ^ 60 - 1))))
        (.jnz (.var 0)
          (.let_ (op1 (.copy i64) (tArgShift 4 init0))
            (if isTwo then
              let init1 : Arg K (.bits 64) := hw ▸ getIVArg w isTwo initArgs 1
              .let_ (op1 (.copy i64) (tArgShift 5 init1))
                (mkCopyBounds w isTwo initArgs 1 4 5 streams 6 [] [])
             else
              mkCopyBounds w isTwo initArgs 1 4 4 streams 5 [] []))
          (.jump (ts := ivSig w isTwo) 1 (shiftTupAbove 0 4 initArgs)))
    else
      .jump (ts := ivSig w isTwo) 1 (shiftTupAbove 0 3 initArgs)
  .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) initC bound)
    (.jnz (.var 0)
      (.let_ (op2 (.sub (.bits w)) (tArgShift 1 bound) (tArgShift 1 initC))
        (.let_ (op2 (.cmp .uge (.bits w) .bool hMw) (.var 0) (.imm (BitVec.ofNat w 2)))
          (.jnz (.var 0) afterStep
            (.jump (ts := ivSig w isTwo) 1 (shiftTupAbove 0 3 initArgs)))))
      (.jump (ts := ivSig w isTwo) 1 (shiftTupAbove 0 1 initArgs)))

/-- Build the guarded wide copy wrapper `.group` (`label 0` = wide loop, `label 1` = outer scalar
tail loop). -/
@[expose] def mkCopyWideWrapper {rs : List Ty} (w : Nat) (isTwo useVec16 isLt : Bool) (ivIdx : Nat)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (bound : Arg K (.bits w))
    (streams : List CopyStream) : TFlat rs :=
  let wb := mkCopyWideBody w isTwo useVec16 ivIdx bound streams
  let guard := mkCopyGuard w isTwo isLt ivIdx initArgs bound streams
  .group (sig := [ivSig w isTwo]) (.cons wb .nil) guard

/-! ## 5. Single-Node Rule & Bottom-Up `TFlat` Pass -/

/-- Attempt multi-IV counted copy-loop widening on a single-block group `(body, k)`. -/
@[expose] def widenCopySingle (useVec16 : Bool) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) :
    Option (TFlat rs) :=
  match ts0, k with
  | [.bits 32], .jump (ts := [.bits 32]) 0 initArgs =>
    match matchCopyBody true false #[] body with
    | some (.b32 isLt ivIdx bnd, streams) =>
      if 1 ≤ streams.length && streams.length ≤ 4 then
        some (.group (sig := [[i32]]) (.cons body .nil)
          (mkCopyWideWrapper 32 false useVec16 isLt ivIdx initArgs bnd streams))
      else none
    | _ => none
  | [.bits 32, .bits 32], .jump (ts := [.bits 32, .bits 32]) 0 initArgs =>
    match matchCopyBody true true #[] body with
    | some (.b32 isLt ivIdx bnd, streams) =>
      if 1 ≤ streams.length && streams.length ≤ 4 then
        some (.group (sig := [[i32, i32]]) (.cons body .nil)
          (mkCopyWideWrapper 32 true useVec16 isLt ivIdx initArgs bnd streams))
      else none
    | _ => none
  | [.bits 64], .jump (ts := [.bits 64]) 0 initArgs =>
    match matchCopyBody false false #[] body with
    | some (.b64 isLt ivIdx bnd, streams) =>
      if 1 ≤ streams.length && streams.length ≤ 4 then
        some (.group (sig := [[i64]]) (.cons body .nil)
          (mkCopyWideWrapper 64 false useVec16 isLt ivIdx initArgs bnd streams))
      else none
    | _ => none
  | [.bits 64, .bits 64], .jump (ts := [.bits 64, .bits 64]) 0 initArgs =>
    match matchCopyBody false true #[] body with
    | some (.b64 isLt ivIdx bnd, streams) =>
      if 1 ≤ streams.length && streams.length ≤ 4 then
        some (.group (sig := [[i64, i64]]) (.cons body .nil)
          (mkCopyWideWrapper 64 true useVec16 isLt ivIdx initArgs bnd streams))
      else none
    | _ => none
  | _, _ => none

mutual
/-- Bottom-up multi-IV counted copy-loop widening rewrite on `TFlat rs`. -/
@[expose] def copyWidenTF (cfg : CopyWidenConfig) {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ op k => .let_ op (copyWidenTF cfg k)
  | .load t a k => .load t a (copyWidenTF cfg k)
  | .store v a k => .store v a (copyWidenTF cfg k)
  | .call f bs args k => .call f bs args (copyWidenTF cfg k)
  | .jnz c t e => .jnz c (copyWidenTF cfg t) (copyWidenTF cfg e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group (sig := sig) bs k =>
    let bs' := copyWidenBs cfg bs
    let k' := copyWidenTF cfg k
    match sig, bs' with
    | [ts0], .cons body .nil =>
      match widenCopySingle cfg.useVec16 ts0 body k' with
      | some g => g
      | none => .group (sig := [ts0]) (.cons body .nil) k'
    | _, _ => .group bs' k'

/-- Block-list companion of `copyWidenTF`. -/
@[expose] def copyWidenBs (cfg : CopyWidenConfig) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (copyWidenTF cfg b) (copyWidenBs cfg bs)
end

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
