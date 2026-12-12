/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Types
public import LeanQbe.T.Ops

/-!
# Core Hare Operators, Abort Reasons, and Partial Memory (`Hare.Ops`)

Upstream-specification-faithful (`harelang.org/specification.html` §6.7) operator semantics,
explicit runtime abort reasons, and LP64 `Kraken.Mem 64` load/store definitions:

- `AbortReason`: deterministic Hare runtime aborts (`1..8`), distinct from UB and aligned
  directly with `LeanQbe.T.Expr.exit "hare_abort" [i32] (reason.code, ())`.
- `UnOp` / `BinOp` / `CastOp`:
  * Deterministic two's-complement wrapping `+`, `-`, `*`, unary `-` on all integer types
    (zero signed-overflow UB, §6.6.7.4, §6.7.35.2).
  * Exact §6.7.37 `/` and `%`: UB (`False`) on divisor `0` or signed `INT_MIN / -1`
    (`INT_MIN % -1`), truncating toward zero otherwise.
  * Exact §6.7.39 `<<` and `>>`: result has LHS type; signed negative RHS flips shift
    direction (`x << -k == x >> k`, `x >> -k == x << k`); count `≥ width` is
    implementation-defined (`∀ r, ...`).
  * Bitwise `&`, `|`, `^`, `~`; boolean `!`, strict L→R logical XOR `^^` (§6.7.42.3);
    signed/unsigned integer comparisons, `rune` comparisons, pointer equality.
  * Type casts (`:`, §6.7.36.3 — never abort) and type assertions (`as`, §6.7.36.14):
    integer sign/zero-extend & LSB-truncation (§6.7.36.8–10), unchecked `rune ↔ u32`
    (§6.6.9.1), pointer ↔ `uintptr` (`0: uintptr → *T` is UB per §6.6.12.2, never an abort),
    `nullable *T as *T` (runtime null-assertion abort), and tagged-union widening / checked
    narrowing (`as T` type-assertion abort).
- `loadHare` / `storeOkHare` / `storeMemHare`: typed LP64 byte-memory access over
  `Kraken.Mem 64`, layered directly on `LeanQbe.T.{loadVal, storeOk, storeMem}` so
  separation-logic framing lifts cleanly.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.Hare

public section

open LeanQbe.T (Member loadVal storeOk storeMem sdivDefined i32 i64)

/-! ## 1. Deterministic Runtime Abort Reasons (§6.7.21–22; `harec` `gen_fixed_abort`) -/

/-- Canonical QBE abnormal-exit symbol for Hare runtime aborts. -/
@[expose] def hareAbortSym : String := "hare_abort"

/-- Explicit deterministic runtime abort reasons in Hare (NEVER silent UB; NEVER runs `defer`).
NOTE (draft spec vs `harec` divergence): §6.7.22 states that failed `assert` / `abort`
expressions do not evaluate `defer`s, while literal §6.7.49.9 still says the active function
scope terminates before the environment aborts. Upstream `harec` (`bf2aeec`, `gen_fixed_abort`)
skips `defer`s on **all** runtime aborts (including `.indexOob` §6.7.26.6, `.sliceOob`
§6.7.27.6, `.typeAssertFail` / `.nullCastFail` §6.7.36.14, and `.errorAssertFail` §6.7.31.4);
we match `harec` across all `AbortReason`s (TODO: track upstream §6.7.49.9 spec alignment). -/
inductive AbortReason where
  | assertFail
  | abortCall
  | indexOob
  | sliceOob
  | typeAssertFail
  | nullCastFail
  | errorAssertFail
  | staticCapOverflow
  deriving DecidableEq, Inhabited, Hashable

/-- Stable 32-bit exit code passed to `.exit "hare_abort" [i32] (reason.code, ())`. -/
@[expose] def AbortReason.code : AbortReason → BitVec 32
  | .assertFail => 1#32
  | .abortCall => 2#32
  | .indexOob => 3#32
  | .sliceOob => 4#32
  | .typeAssertFail => 5#32
  | .nullCastFail => 6#32
  | .errorAssertFail => 7#32
  | .staticCapOverflow => 8#32

/-! ## 2. Exact Hare Shift & Division Helpers (§6.7.37, §6.7.39) -/

/-- Exact left shift by `k < it.width`. -/
@[expose] def evalShlExact (it : IntTy) (a : BitVec it.width) (k : Nat) : BitVec it.width :=
  a <<< k

/-- Exact right shift by `k < it.width`: arithmetic for signed `it`, logical for unsigned `it`. -/
@[expose] def evalShrExact (it : IntTy) (a : BitVec it.width) (k : Nat) : BitVec it.width :=
  if it.isSigned then a.sshiftRight k else a >>> k

/-- Relational WP for Hare left shift `a << b` (§6.7.39):
- Result has LHS type `lt`.
- Unsigned RHS `rt`: shifts left by `b.toNat`; counts `≥ lt.width` are implementation-defined.
- Signed RHS `rt`: non-negative `n = b.toInt` shifts left by `n.toNat`; negative `n < 0`
  flips direction to right shift by `(-n).toNat` (arithmetic if `lt` signed, logical if
  unsigned); magnitudes `≥ lt.width` are implementation-defined (`∀ r, Q r`). -/
@[expose] def shlWp (lt rt : IntTy) (a : BitVec lt.width) (b : BitVec rt.width)
    (Q : BitVec lt.width → Prop) : Prop :=
  if rt.isSigned then
    let n : Int := b.toInt
    if 0 ≤ n then
      let k := n.toNat
      ∀ r : BitVec lt.width, (k < lt.width → r = evalShlExact lt a k) → Q r
    else
      let k := (-n).toNat
      ∀ r : BitVec lt.width, (k < lt.width → r = evalShrExact lt a k) → Q r
  else
    let k := b.toNat
    ∀ r : BitVec lt.width, (k < lt.width → r = evalShlExact lt a k) → Q r

/-- Relational WP for Hare right shift `a >> b` (§6.7.39): symmetric to `shlWp`, flipping
negative signed RHS counts to left shift by `(-n).toNat`. -/
@[expose] def shrWp (lt rt : IntTy) (a : BitVec lt.width) (b : BitVec rt.width)
    (Q : BitVec lt.width → Prop) : Prop :=
  if rt.isSigned then
    let n : Int := b.toInt
    if 0 ≤ n then
      let k := n.toNat
      ∀ r : BitVec lt.width, (k < lt.width → r = evalShrExact lt a k) → Q r
    else
      let k := (-n).toNat
      ∀ r : BitVec lt.width, (k < lt.width → r = evalShlExact lt a k) → Q r
  else
    let k := b.toNat
    ∀ r : BitVec lt.width, (k < lt.width → r = evalShrExact lt a k) → Q r

/-- Relational WP for Hare division `a / b` (§6.7.37):
UB (`False`) on divisor `0` or signed `INT_MIN / -1`; truncating toward zero otherwise. -/
@[expose] def divWp (it : IntTy) (a b : BitVec it.width) (Q : BitVec it.width → Prop) : Prop :=
  if it.isSigned then
    sdivDefined a b = true ∧ Q (a.sdiv b)
  else
    b ≠ 0 ∧ Q (a / b)

/-- Relational WP for Hare remainder `a % b` (§6.7.37):
UB (`False`) on divisor `0` or signed `INT_MIN % -1` (matching `harec` `src/eval.c` division
overflow and QBE `rem`, though literal §6.7.37.4 words overflow in terms of result
representability); sign matches dividend otherwise. -/
@[expose] def remWp (it : IntTy) (a b : BitVec it.width) (Q : BitVec it.width → Prop) : Prop :=
  if it.isSigned then
    sdivDefined a b = true ∧ Q (a.srem b)
  else
    b ≠ 0 ∧ Q (a % b)

/-! ## 3. Unary, Binary, and Cast Operators (`UnOp`, `BinOp`, `CastOp`) -/

/-- Comparison predicates shared across integer and `rune` comparisons. -/
inductive HareCmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Inhabited, Hashable

/-- Evaluate a comparison predicate on `BitVec w` according to signedness. -/
@[expose] def HareCmp.evalBits {w : Nat} (signed : Bool) (o : HareCmp) (a b : BitVec w) : Bool :=
  match o, signed with
  | .eq, _ => a == b
  | .ne, _ => a != b
  | .lt, false => a.ult b
  | .le, false => a.ule b
  | .gt, false => b.ult a
  | .ge, false => b.ule a
  | .lt, true => a.slt b
  | .le, true => a.sle b
  | .gt, true => b.slt a
  | .ge, true => b.sle a

/-- Strongly-typed Hare unary operators. -/
inductive UnOp : HareTy → HareTy → Type where
  /-- Wrapping two's-complement negation `-a` (§6.7.35.2: allowed on any numeric `IntTy`). -/
  | intNeg (it : IntTy) : UnOp (.int it) (.int it)
  /-- Bitwise complement `~a`. -/
  | bitNot (it : IntTy) : UnOp (.int it) (.int it)
  /-- Logical negation `!b`. -/
  | boolNot : UnOp .bool .bool

/-- Pure evaluation of `UnOp`. -/
@[expose] def UnOp.eval {a b : HareTy} : UnOp a b → Val a → Val b
  | .intNeg _, x => -x
  | .bitNot _, x => ~~~x
  | .boolNot, x => !x

/-- Relational WP of `UnOp`. -/
@[expose] def UnOp.wp {a b : HareTy} (op : UnOp a b) (x : Val a) (Q : Val b → Prop) : Prop :=
  Q (op.eval x)

/-- Strongly-typed Hare binary operators (strict left-to-right; short-circuit `&&`/`||`
are encoded via `if_` in `Syntax.lean`). -/
inductive BinOp : HareTy → HareTy → HareTy → Type where
  | add (it : IntTy) : BinOp (.int it) (.int it) (.int it)
  | sub (it : IntTy) : BinOp (.int it) (.int it) (.int it)
  | mul (it : IntTy) : BinOp (.int it) (.int it) (.int it)
  | div (it : IntTy) : BinOp (.int it) (.int it) (.int it)
  | rem (it : IntTy) : BinOp (.int it) (.int it) (.int it)
  | bitAnd (it : IntTy) : BinOp (.int it) (.int it) (.int it)
  | bitOr (it : IntTy) : BinOp (.int it) (.int it) (.int it)
  | bitXor (it : IntTy) : BinOp (.int it) (.int it) (.int it)
  | shl (lt rt : IntTy) : BinOp (.int lt) (.int rt) (.int lt)
  | shr (lt rt : IntTy) : BinOp (.int lt) (.int rt) (.int lt)
  | intCmp (o : HareCmp) (it : IntTy) : BinOp (.int it) (.int it) .bool
  /-- Strict left-to-right logical XOR `a ^^ b` (§6.7.42.3). -/
  | boolXor : BinOp .bool .bool .bool
  | boolEq : BinOp .bool .bool .bool
  | boolNe : BinOp .bool .bool .bool
  | runeCmp (o : HareCmp) : BinOp .rune .rune .bool
  | ptrEq (t : HareTy) : BinOp (.ptr t) (.ptr t) .bool
  | ptrNe (t : HareTy) : BinOp (.ptr t) (.ptr t) .bool
  | nullablePtrEq (t : HareTy) : BinOp (.nullablePtr t) (.nullablePtr t) .bool
  | nullablePtrNe (t : HareTy) : BinOp (.nullablePtr t) (.nullablePtr t) .bool

/-- Relational WP of `BinOp` (`UB = False`, implementation-defined = `∀`). -/
@[expose] def BinOp.wp {a b c : HareTy} : BinOp a b c → Val a → Val b → (Val c → Prop) → Prop
  | .add _, x, y, Q => Q (x + y)
  | .sub _, x, y, Q => Q (x - y)
  | .mul _, x, y, Q => Q (x * y)
  | .div it, x, y, Q => divWp it x y Q
  | .rem it, x, y, Q => remWp it x y Q
  | .bitAnd _, x, y, Q => Q (x &&& y)
  | .bitOr _, x, y, Q => Q (x ||| y)
  | .bitXor _, x, y, Q => Q (x ^^^ y)
  | .shl lt rt, x, y, Q => shlWp lt rt x y Q
  | .shr lt rt, x, y, Q => shrWp lt rt x y Q
  | .intCmp o it, x, y, Q => Q (o.evalBits it.isSigned x y)
  | .boolXor, x, y, Q => Q (x != y)
  | .boolEq, x, y, Q => Q (x == y)
  | .boolNe, x, y, Q => Q (x != y)
  | .runeCmp o, x, y, Q => Q (o.evalBits false x y)
  | .ptrEq _, x, y, Q => Q (x.addr == y.addr)
  | .ptrNe _, x, y, Q => Q (x.addr != y.addr)
  | .nullablePtrEq _, x, y, Q => Q (nullablePtrAddr x == nullablePtrAddr y)
  | .nullablePtrNe _, x, y, Q => Q (nullablePtrAddr x != nullablePtrAddr y)

/-- Integer cast following Hare §6.7.36.8–10: sign-extends when `src` is signed, zero-extends
when `src` is unsigned, and truncates toward the least significant bit when narrowing. -/
@[expose] def evalIntCast (src dst : IntTy) (x : BitVec src.width) : BitVec dst.width :=
  if src.isSigned then x.signExtend dst.width else x.setWidth dst.width

/-- Strongly-typed Hare type-cast (`:`, §6.7.36.3 — never aborts) and checked type-assertion
(`as`, §6.7.36.14 — aborts on mismatch/null) operators. Frontends must lower `p as *T` to
`nullableToPtr`, never unchecked `p: *T`. -/
inductive CastOp : HareTy → HareTy → Type where
  | intCast (src dst : IntTy) : CastOp (.int src) (.int dst)
  | runeToU32 : CastOp .rune .u32
  /-- Unchecked `u32 → rune` cast (§6.6.9.1, §6.7.36.3: casts never fail; no surrogate UB). -/
  | u32ToRune : CastOp .u32 .rune
  | ptrToUintptr (t : HareTy) : CastOp (.ptr t) .uintptr
  | nullablePtrToUintptr (t : HareTy) : CastOp (.nullablePtr t) .uintptr
  | uintptrToNullablePtr (t : HareTy) : CastOp .uintptr (.nullablePtr t)
  /-- Casting `uintptr` to `*T` never fails at runtime (§6.7.36.3). A zero address breaks the
  `*T` non-null invariant (§6.6.12.2), so it is UB (`False`) rather than an abort. -/
  | uintptrToPtr (t : HareTy) : CastOp .uintptr (.ptr t)
  | ptrToNullable (t : HareTy) : CastOp (.ptr t) (.nullablePtr t)
  | nullToNullable (t : HareTy) : CastOp .null (.nullablePtr t)
  /-- Checked assertion `nullable *T as *T`: aborts `.nullCastFail` on `null` (§6.7.36.14). -/
  | nullableToPtr (t : HareTy) : CastOp (.nullablePtr t) (.ptr t)
  | errWrap (t : HareTy) : CastOp t (.err t)
  | errUnwrap (t : HareTy) : CastOp (.err t) t
  | aliasWrap (name : String) (t : HareTy) : CastOp t (.alias name t)
  | aliasUnwrap (name : String) (t : HareTy) : CastOp (.alias name t) t
  /-- Widening a member `T` into a tagged union `(T₁ | ... | Tₙ)`. -/
  | taggedWiden {t : HareTy} {ts : List HareTy} (m : Member t ts) : CastOp t (.tagged ts)
  /-- Checked narrowing `(T₁ | ... | Tₙ) as T`: aborts with `.typeAssertFail` on mismatch. -/
  | taggedNarrow {t : HareTy} {ts : List HareTy} (m : Member t ts) : CastOp (.tagged ts) t

/-- Relational WP of `CastOp`, routing failed checked assertions directly to abort post `A`. -/
@[expose] def CastOp.wp {a b : HareTy} :
    CastOp a b → Val a → (Val b → Prop) → (AbortReason → Prop) → Prop
  | .intCast src dst, x, Q, _ => Q (evalIntCast src dst x)
  | .runeToU32, r, Q, _ => Q r
  | .u32ToRune, x, Q, _ => Q x
  | .ptrToUintptr _, p, Q, _ => Q p.addr
  | .nullablePtrToUintptr _, p, Q, _ => Q (nullablePtrAddr p)
  | .uintptrToNullablePtr _, addr, Q, _ => Q (nullablePtrOfAddr addr)
  | .uintptrToPtr _, addr, Q, _ => ∃ h : addr ≠ 0#64, Q ⟨addr, h⟩
  | .ptrToNullable _, p, Q, _ => Q (some p)
  | .nullToNullable _, (), Q, _ => Q none
  | .nullableToPtr _, p, Q, A =>
      match p with
      | none => A .nullCastFail
      | some nn => Q nn
  | .errWrap _, x, Q, _ => Q x
  | .errUnwrap _, x, Q, _ => Q x
  | .aliasWrap _ _, x, Q, _ => Q x
  | .aliasUnwrap _ _, x, Q, _ => Q x
  | .taggedWiden m, x, Q, _ => Q (ValTagged.inj m x)
  | .taggedNarrow m, x, Q, A =>
      match ValTagged.prj m x with
      | some v => Q v
      | none => A .typeAssertFail

/-! ## 4. Typed LP64 Partial Memory Access (`loadHare`, `storeOkHare`, `storeMemHare`) -/

mutual
  /-- Load a Hare value of type `t` from address `a` in partial memory `m : Mem 64`.
  Returns `none` (UB) if any required byte is unmapped, or if an invariant is violated
  (`bool` byte `∉ {0, 1}`, `*T` zero, `null` non-zero, or unknown tagged-union `typeId`). -/
  @[expose] def loadHare (m : Mem 64) : (t : HareTy) → BitVec 64 → Option (Val t)
    | .int it, a => loadVal m it.toQbeTy a
    | .bool, a => loadVal m .bool a
    | .rune, a => loadVal m i32 a
    | .void, _ => some ()
    | .done, _ => some ()
    | .never, _ => none
    | .null, a =>
        (loadVal m i64 a).bind fun bits =>
          if bits = 0#64 then some () else none
    | .ptr _, a =>
        (loadVal m i64 a).bind fun bits =>
          if h : bits = 0#64 then none else some ⟨bits, h⟩
    | .nullablePtr _, a =>
        (loadVal m i64 a).map nullablePtrOfAddr
    | .slice _, a =>
        (loadVal m i64 a).bind fun d =>
        (loadVal m i64 (a + 8#64)).bind fun l =>
        (loadVal m i64 (a + 16#64)).map fun c =>
          ⟨nullablePtrOfAddr d, l, c⟩
    | .err t, a => loadHare m t a
    | .alias _ t, a => loadHare m t a
    | .tuple ts, a => loadTuple m a 0 ts
    | .struct _ packed fs, a => loadStruct m packed a 0 fs
    | .tagged ms, a =>
        (loadVal m i32 a).bind fun tag => loadTagged m a tag ms

  /-- Load tuple elements sequentially at LP64 aligned offsets from `base`. -/
  @[expose] def loadTuple (m : Mem 64) (base : BitVec 64) (cursor : Nat) :
      (ts : List HareTy) → Option (ValTuple ts)
    | [] => some ()
    | t :: ts =>
        let off := alignUp cursor t.align
        (loadHare m t (base + BitVec.ofNat 64 off)).bind fun v =>
        (loadTuple m base (off + t.byteSize) ts).map fun vs => (v, vs)

  /-- Load struct fields sequentially from `base` (aligned or `@packed`). -/
  @[expose] def loadStruct (m : Mem 64) (packed : Bool) (base : BitVec 64) (cursor : Nat) :
      (fs : StructFields) → Option (ValStruct fs)
    | [] => some ()
    | (_, t) :: fs =>
        let off := if packed then cursor else alignUp cursor t.align
        (loadHare m t (base + BitVec.ofNat 64 off)).bind fun v =>
        (loadStruct m packed base (off + t.byteSize) fs).map fun vs => (v, vs)

  /-- Dispatch on a loaded `u32` Type ID tag and load the active tagged-union payload. -/
  @[expose] def loadTagged (m : Mem 64) (base : BitVec 64) (tag : BitVec 32) :
      (ms : List HareTy) → Option (ValTagged ms)
    | [] => none
    | t :: ms =>
        if t.typeId == tag then
          (loadHare m t (base + BitVec.ofNat 64 (alignUp 4 t.align))).map .inl
        else
          (loadTagged m base tag ms).map .inr
end

mutual
  /-- Definedness predicate for storing `v : Val t` at address `a` in `m : Mem 64`. -/
  @[expose] def storeOkHare (m : Mem 64) : (t : HareTy) → BitVec 64 → Val t → Prop
    | .int it, a, _ => storeOk m it.toQbeTy a
    | .bool, a, _ => storeOk m .bool a
    | .rune, a, _ => storeOk m i32 a
    | .void, _, _ => True
    | .done, _, _ => True
    | .never, _, v => nomatch v
    | .null, a, _ => storeOk m i64 a
    | .ptr _, a, _ => storeOk m i64 a
    | .nullablePtr _, a, _ => storeOk m i64 a
    | .slice _, a, _ =>
        storeOk m i64 a ∧ storeOk m i64 (a + 8#64) ∧ storeOk m i64 (a + 16#64)
    | .err t, a, v => storeOkHare m t a v
    | .alias _ t, a, v => storeOkHare m t a v
    | .tuple ts, a, v => storeOkTuple m a 0 ts v
    | .struct _ packed fs, a, v => storeOkStruct m packed a 0 fs v
    | .tagged ms, a, v => storeOk m i32 a ∧ storeOkTagged m a ms v

  /-- Store definedness across tuple elements. -/
  @[expose] def storeOkTuple (m : Mem 64) (base : BitVec 64) (cursor : Nat) :
      (ts : List HareTy) → ValTuple ts → Prop
    | [], () => True
    | t :: ts, (v, vs) =>
        let off := alignUp cursor t.align
        storeOkHare m t (base + BitVec.ofNat 64 off) v ∧
          storeOkTuple m base (off + t.byteSize) ts vs

  /-- Store definedness across struct fields. -/
  @[expose] def storeOkStruct (m : Mem 64) (packed : Bool) (base : BitVec 64) (cursor : Nat) :
      (fs : StructFields) → ValStruct fs → Prop
    | [], () => True
    | (_, t) :: fs, (v, vs) =>
        let off := if packed then cursor else alignUp cursor t.align
        storeOkHare m t (base + BitVec.ofNat 64 off) v ∧
          storeOkStruct m packed base (off + t.byteSize) fs vs

  /-- Store definedness for the active payload of a tagged union. -/
  @[expose] def storeOkTagged (m : Mem 64) (base : BitVec 64) :
      (ms : List HareTy) → ValTagged ms → Prop
    | [], v => nomatch v
    | t :: _, .inl v => storeOkHare m t (base + BitVec.ofNat 64 (alignUp 4 t.align)) v
    | _ :: ms, .inr r => storeOkTagged m base ms r
end

mutual
  /-- Store a Hare value `v : Val t` at address `a` in LP64 little-endian byte order. -/
  @[expose] def storeMemHare (m : Mem 64) : (t : HareTy) → BitVec 64 → Val t → Mem 64
    | .int it, a, v => storeMem m it.toQbeTy a v
    | .bool, a, v => storeMem m .bool a v
    | .rune, a, v => storeMem m i32 a v
    | .void, _, _ => m
    | .done, _, _ => m
    | .never, _, v => nomatch v
    | .null, a, _ => storeMem m i64 a 0#64
    | .ptr _, a, p => storeMem m i64 a p.addr
    | .nullablePtr _, a, p => storeMem m i64 a (nullablePtrAddr p)
    | .slice _, a, s =>
        let m1 := storeMem m i64 a s.dataAddr
        let m2 := storeMem m1 i64 (a + 8#64) s.len
        storeMem m2 i64 (a + 16#64) s.cap
    | .err t, a, v => storeMemHare m t a v
    | .alias _ t, a, v => storeMemHare m t a v
    | .tuple ts, a, v => storeMemTuple m a 0 ts v
    | .struct _ packed fs, a, v => storeMemStruct m packed a 0 fs v
    | .tagged ms, a, v =>
        let m1 := storeMem m i32 a (ValTagged.activeTypeId v)
        storeMemTagged m1 a ms v

  /-- Store tuple elements sequentially from `base`. -/
  @[expose] def storeMemTuple (m : Mem 64) (base : BitVec 64) (cursor : Nat) :
      (ts : List HareTy) → ValTuple ts → Mem 64
    | [], () => m
    | t :: ts, (v, vs) =>
        let off := alignUp cursor t.align
        let m1 := storeMemHare m t (base + BitVec.ofNat 64 off) v
        storeMemTuple m1 base (off + t.byteSize) ts vs

  /-- Store struct fields sequentially from `base`. -/
  @[expose] def storeMemStruct (m : Mem 64) (packed : Bool) (base : BitVec 64) (cursor : Nat) :
      (fs : StructFields) → ValStruct fs → Mem 64
    | [], () => m
    | (_, t) :: fs, (v, vs) =>
        let off := if packed then cursor else alignUp cursor t.align
        let m1 := storeMemHare m t (base + BitVec.ofNat 64 off) v
        storeMemStruct m1 packed base (off + t.byteSize) fs vs

  /-- Store the active payload of a tagged union at its aligned offset. -/
  @[expose] def storeMemTagged (m : Mem 64) (base : BitVec 64) :
      (ms : List HareTy) → ValTagged ms → Mem 64
    | [], v => nomatch v
    | t :: _, .inl v => storeMemHare m t (base + BitVec.ofNat 64 (alignUp 4 t.align)) v
    | _ :: ms, .inr r => storeMemTagged m base ms r
end

end

/-! ## 5. Operator Monotonicity Lemmas -/

public section

theorem shlWp_mono {lt rt : IntTy} {a : BitVec lt.width} {b : BitVec rt.width}
    {P Q : BitVec lt.width → Prop} (h : ∀ r, P r → Q r) :
    shlWp lt rt a b P → shlWp lt rt a b Q := by
  unfold shlWp
  dsimp only
  split
  · split
    · exact fun hp r hr => h r (hp r hr)
    · exact fun hp r hr => h r (hp r hr)
  · exact fun hp r hr => h r (hp r hr)

theorem shrWp_mono {lt rt : IntTy} {a : BitVec lt.width} {b : BitVec rt.width}
    {P Q : BitVec lt.width → Prop} (h : ∀ r, P r → Q r) :
    shrWp lt rt a b P → shrWp lt rt a b Q := by
  unfold shrWp
  dsimp only
  split
  · split
    · exact fun hp r hr => h r (hp r hr)
    · exact fun hp r hr => h r (hp r hr)
  · exact fun hp r hr => h r (hp r hr)

theorem divWp_mono {it : IntTy} {a b : BitVec it.width}
    {P Q : BitVec it.width → Prop} (h : ∀ r, P r → Q r) :
    divWp it a b P → divWp it a b Q := by
  unfold divWp
  split <;> exact fun ⟨hd, hp⟩ => ⟨hd, h _ hp⟩

theorem remWp_mono {it : IntTy} {a b : BitVec it.width}
    {P Q : BitVec it.width → Prop} (h : ∀ r, P r → Q r) :
    remWp it a b P → remWp it a b Q := by
  unfold remWp
  split <;> exact fun ⟨hd, hp⟩ => ⟨hd, h _ hp⟩

theorem UnOp.wp_mono {a b : HareTy} {op : UnOp a b} {x : Val a}
    {P Q : Val b → Prop} (h : ∀ r, P r → Q r) (hp : op.wp x P) : op.wp x Q :=
  h _ hp

theorem BinOp.wp_mono {a b c : HareTy} {op : BinOp a b c} {x : Val a} {y : Val b}
    {P Q : Val c → Prop} (h : ∀ r, P r → Q r) (hp : op.wp x y P) : op.wp x y Q := by
  cases op with
  | div _ => exact divWp_mono h hp
  | rem _ => exact remWp_mono h hp
  | shl _ _ => exact shlWp_mono h hp
  | shr _ _ => exact shrWp_mono h hp
  | _ => exact h _ hp

theorem CastOp.wp_mono {a b : HareTy} {op : CastOp a b} {x : Val a}
    {P Q : Val b → Prop} {A A' : AbortReason → Prop}
    (hQ : ∀ r, P r → Q r) (hA : ∀ r, A r → A' r) (hp : op.wp x P A) : op.wp x Q A' := by
  cases op with
  | uintptrToPtr _ =>
      obtain ⟨h, hq⟩ := hp
      exact ⟨h, hQ _ hq⟩
  | nullableToPtr _ =>
      cases x with
      | none => exact hA _ hp
      | some nn => exact hQ _ hp
  | taggedNarrow m =>
      dsimp only [CastOp.wp] at hp ⊢
      cases hprj : ValTagged.prj m x with
      | none =>
          rw [hprj] at hp
          exact hA _ hp
      | some v =>
          rw [hprj] at hp
          exact hQ _ hp
  | _ => exact hQ _ hp

end

end LeanQbe.T.Frontend.Hare
