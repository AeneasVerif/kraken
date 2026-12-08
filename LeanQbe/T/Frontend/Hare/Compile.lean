/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.CompileTy
public import LeanQbe.T.Frontend.Hare.Syntax
public import LeanQbe.T.Module

/-!
# Verified PHOAS Compiler from Hare Core to `LeanQbe.T` (`Hare.Compile`)

Pure, structural, zero-lemma PHOAS-to-PHOAS compiler lowering every Hare Core type,
operator, expression, function, and acyclic `ClosedModule` into `LeanQbe.T.Module`:

- **Scalar register flattening (`Hare.CompileTy`):** every value lives strictly in
  `{.bool, i8, i16, i32, i64}` registers (compatible with `FlatInterp`, `FastInterp`,
  `PrintC`, SysV x86-64, and AAPCS64 AArch64).
- **Exact Hare operator lowering:**
  * Two's-complement wrapping `+`, `-`, `*`, unary `-`; bitwise `&`/`|`/`^`/`~`;
  * Exact §6.7.37 `/` and `%` (`sdiv`/`udiv`/`srem`/`urem`);
  * Exact §6.7.39 `<<` and `>>` with signed negative-count direction flipping;
  * All 16 `CastOp`s: zero-cost `:` type casts (`uintptrToPtr`, `u32ToRune`, etc., §6.7.36.3)
    plus checked `as` assertions (`nullableToPtr` `.exit "hare_abort" [6#32]` and
    `taggedNarrow` `.exit "hare_abort" [5#32]`, §6.7.36.14).
- **Exact LP64 `Mem 64` load/store & bounds-checked slices:**
  `deref`, `store`, `sliceIndex` (`.indexOob = 3`), `sliceStore` (`.indexOob = 3` before RHS
  evaluation, §6.7.26.6 / §6.7.47.12), and `subslice` (`.sliceOob = 4`), matching
  `loadHare`/`storeMemHare` bit-for-bit.
- **Exact control flow & lexical block-scoped LIFO `defer_`:**
  Strict left-to-right evaluation; join-point sharing (`withJoin`) preventing exponential
  code duplication across `if_`/`switch_`/`match_`/`matchNull`/`block`/`loop`; LIFO
  unwinding on normal completion, `return`, `yield`, `break`, `continue`, `?`, and calls to
  `never`-returning functions (§6.7.49.9); immediate `.exit "hare_abort" [code]` skipping
  all `defer`s on runtime aborts (`harec` `gen_fixed_abort`).
- **Acyclic module compilation (`ClosedModule.toT`):**
  Emits a `LeanQbe.T.Module` with `externs := []`, `exits := ["hare_abort"]`, and
  collision-free function names preserving distinct source names verbatim.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

@[expose] public section

open LeanQbe.T (Ty Arg Tup TRel Member Sym CmpOp OpCode op1 op2)

/-- Shorthand for `LeanQbe.T.Expr` inside the `Hare` namespace. -/
abbrev QExpr : (Ty → Type) → (List Ty → Type) → List Ty → Type := LeanQbe.T.Expr

/-! ## 1. Join-Point, Abort, and Address Helpers -/

/-- Share continuation `k` behind a single join-point block to prevent code duplication. -/
def withJoin {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (t : HareTy)
    (k : HVar V t → QExpr V L rs)
    (body : (HVar V t → QExpr V L rs) → QExpr V L rs) : QExpr V L rs :=
  .group (sig := [t.toQbeTys])
    (fun _ => .cons (fun xs => k (tupVarsToArgs xs)) .nil)
    (fun (j, ()) => body (fun v => .jump j v))

/-- Share a 0-argument continuation `next` behind a single join-point block. -/
def withJoinUnit {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : QExpr V L rs)
    (body : QExpr V L rs → QExpr V L rs) : QExpr V L rs :=
  .group (sig := [[]])
    (fun _ => .cons (fun () => next) .nil)
    (fun (j, ()) => body (.jump j ()))

/-- Share two 0-argument continuations `(onEq, onNe)` behind a 2-block group. -/
def withJoinBool2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (onEq onNe : QExpr V L rs)
    (body : QExpr V L rs → QExpr V L rs → QExpr V L rs) : QExpr V L rs :=
  .group (sig := [[], []])
    (fun _ => .cons (fun () => onEq) (.cons (fun () => onNe) .nil))
    (fun (jEq, jNe, ()) => body (.jump jEq ()) (.jump jNe ()))

/-- Emit a deterministic runtime abort `.exit "hare_abort" [reason.code]`. -/
def emitAbort {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (reason : AbortReason) : QExpr V L rs :=
  .exit hareAbortSym (as := [qi32]) (.imm reason.code, ())

/-- Add a constant byte offset `off` to a 64-bit address (eliding `+ 0`). -/
def emitAddOff {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : Arg V qi64) (off : Nat) (k : Arg V qi64 → QExpr V L rs) : QExpr V L rs :=
  if off == 0 then k base
  else .let_ (op2 (.add qi64) base (.imm (BitVec.ofNat 64 off))) fun (a, ()) => k (.var a)

/-- Convert a Hare comparison predicate plus signedness into a `LeanQbe.T.CmpOp`. -/
def HareCmp.toQbeCmp (signed : Bool) : HareCmp → CmpOp
  | .eq => .eq
  | .ne => .ne
  | .lt => if signed then .slt else .ult
  | .le => if signed then .sle else .ule
  | .gt => if signed then .sgt else .ugt
  | .ge => if signed then .sge else .uge

/-! ## 2. Operator Lowering (`UnOp`, `BinOp`, `CastOp`, `isType`, `switch_` Equality) -/

/-- Lower a Hare unary operator. -/
def emitUnOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {a b : HareTy} → UnOp a b → HVar V a → (HVar V b → QExpr V L rs) → QExpr V L rs
  | _, _, .intNeg it, (x, ()), k =>
      .let_ (op1 (.neg it.toQbeTy) x) fun (r, ()) => k (.var r, ())
  | _, _, .bitNot it, (x, ()), k =>
      .let_ (op1 (.not it.toQbeTy) x) fun (r, ()) => k (.var r, ())
  | _, _, .boolNot, (x, ()), k =>
      .let_ (op1 (.not .bool) x) fun (r, ()) => k (.var r, ())

/-- Width-convert an integer operand from `m` bits to `n` bits (`sext`/`zext`/`trunc`,
zero-instruction no-op when `m = n`). -/
def emitIntWidthCast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (signed : Bool) (m n : Nat) (x : Arg V (.bits m))
    (k : Arg V (.bits n) → QExpr V L rs) : QExpr V L rs :=
  if h : m = n then
    k (h ▸ x)
  else if m < n then
    .let_ (op1 (if signed then .sext m n else .zext m n) x) fun (r, ()) => k (.var r)
  else
    .let_ (op1 (.trunc m n) x) fun (r, ()) => k (.var r)

/-- Emit a raw same-width left or right shift (`shl`, `ashr` for signed, `lshr` for unsigned). -/
def emitShiftRaw {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (isLeft : Bool) (lt : IntTy) (a c : Arg V lt.toQbeTy)
    (k : Arg V lt.toQbeTy → QExpr V L rs) : QExpr V L rs :=
  let code : OpCode [lt.toQbeTy, lt.toQbeTy] [lt.toQbeTy] :=
    if isLeft then .shl lt.toQbeTy
    else if lt.isSigned then .ashr lt.toQbeTy
    else .lshr lt.toQbeTy
  .let_ (op2 code a c) fun (r, ()) => k (.var r)

/-- Lower Hare §6.7.39 shift (`shl` when `isLeft = true`, `shr` when `false`):
signed negative RHS counts negate and flip direction (`<<` ↔ `>>`). -/
def emitShift {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (isLeft : Bool) (lt rt : IntTy) (a : Arg V lt.toQbeTy) (b : Arg V rt.toQbeTy)
    (k : Arg V lt.toQbeTy → QExpr V L rs) : QExpr V L rs :=
  if rt.isSigned then
    withJoin (.int lt) (fun r => k r.1) fun kj =>
      .let_ (op2 (.cmp .slt rt.toQbeTy) b (.imm 0#rt.width)) fun (isNeg, ()) =>
      .jnz (.var isNeg)
        (.let_ (op1 (.neg rt.toQbeTy) b) fun (nb, ()) =>
          emitIntWidthCast false rt.width lt.width (.var nb) fun c =>
            emitShiftRaw (!isLeft) lt a c fun r => kj (r, ()))
        (emitIntWidthCast false rt.width lt.width b fun c =>
          emitShiftRaw isLeft lt a c fun r => kj (r, ()))
  else
    emitIntWidthCast false rt.width lt.width b fun c =>
      emitShiftRaw isLeft lt a c k

/-- Lower a Hare binary operator. -/
def emitBinOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {a b c : HareTy} → BinOp a b c → HVar V a → HVar V b →
    (HVar V c → QExpr V L rs) → QExpr V L rs
  | _, _, _, .add it, (x, ()), (y, ()), k =>
      .let_ (op2 (.add it.toQbeTy) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .sub it, (x, ()), (y, ()), k =>
      .let_ (op2 (.sub it.toQbeTy) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .mul it, (x, ()), (y, ()), k =>
      .let_ (op2 (.mul it.toQbeTy) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .div it, (x, ()), (y, ()), k =>
      let code : OpCode [it.toQbeTy, it.toQbeTy] [it.toQbeTy] :=
        if it.isSigned then .sdiv it.width else .udiv it.width
      .let_ (op2 code x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .rem it, (x, ()), (y, ()), k =>
      let code : OpCode [it.toQbeTy, it.toQbeTy] [it.toQbeTy] :=
        if it.isSigned then .srem it.width else .urem it.width
      .let_ (op2 code x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .bitAnd it, (x, ()), (y, ()), k =>
      .let_ (op2 (.and it.toQbeTy) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .bitOr it, (x, ()), (y, ()), k =>
      .let_ (op2 (.or it.toQbeTy) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .bitXor it, (x, ()), (y, ()), k =>
      .let_ (op2 (.xor it.toQbeTy) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .shl lt rt, (x, ()), (y, ()), k =>
      emitShift true lt rt x y fun r => k (r, ())
  | _, _, _, .shr lt rt, (x, ()), (y, ()), k =>
      emitShift false lt rt x y fun r => k (r, ())
  | _, _, _, .intCmp o it, (x, ()), (y, ()), k =>
      .let_ (op2 (.cmp (o.toQbeCmp it.isSigned) it.toQbeTy) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .boolXor, (x, ()), (y, ()), k =>
      .let_ (op2 (.xor .bool) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .boolEq, (x, ()), (y, ()), k =>
      .let_ (op2 (.xor .bool) x y) fun (d, ()) =>
      .let_ (op1 (.not .bool) (.var d)) fun (r, ()) => k (.var r, ())
  | _, _, _, .boolNe, (x, ()), (y, ()), k =>
      .let_ (op2 (.xor .bool) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .runeCmp o, (x, ()), (y, ()), k =>
      .let_ (op2 (.cmp (o.toQbeCmp false) qi32) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .ptrEq _, (x, ()), (y, ()), k =>
      .let_ (op2 (.cmp .eq qi64) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .ptrNe _, (x, ()), (y, ()), k =>
      .let_ (op2 (.cmp .ne qi64) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .nullablePtrEq _, (x, ()), (y, ()), k =>
      .let_ (op2 (.cmp .eq qi64) x y) fun (r, ()) => k (.var r, ())
  | _, _, _, .nullablePtrNe _, (x, ()), (y, ()), k =>
      .let_ (op2 (.cmp .ne qi64) x y) fun (r, ()) => k (.var r, ())

/-- Checked tagged-union narrowing (`e as T`): aborts with `.typeAssertFail` on tag mismatch. -/
def emitTaggedNarrow {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {ts : List HareTy} → {t : HareTy} → Member t ts →
    Tup (Arg V) (HareTy.toQbeTysTagged ts) →
    (HVar V t → QExpr V L rs) → QExpr V L rs
  | [_], _, .here, x, k => k x
  | [_], _, .there m, _, _ => nomatch m
  | _ :: _ :: _, _, .here, (tag, rest), k =>
      .jnz tag (k (tupSplit rest).1) (emitAbort .typeAssertFail)
  | _ :: _ :: _, _, .there m, (tag, rest), k =>
      .jnz tag (emitAbort .typeAssertFail) (emitTaggedNarrow m (tupSplit rest).2 k)

/-- Lower a Hare cast or checked type-assertion operator. -/
def emitCastOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {a b : HareTy} → CastOp a b → HVar V a → (HVar V b → QExpr V L rs) → QExpr V L rs
  | _, _, .intCast src dst, (x, ()), k =>
      emitIntWidthCast src.isSigned src.width dst.width x fun r => k (r, ())
  | _, _, .runeToU32, x, k => k x
  | _, _, .u32ToRune, x, k => k x
  | _, _, .ptrToUintptr _, x, k => k x
  | _, _, .nullablePtrToUintptr _, x, k => k x
  | _, _, .uintptrToNullablePtr _, x, k => k x
  | _, _, .uintptrToPtr _, x, k => k x
  | _, _, .ptrToNullable _, x, k => k x
  | _, _, .nullToNullable _, (), k => k (.imm 0#64, ())
  | _, _, .nullableToPtr _, (addr, ()), k =>
      .let_ (op2 (.cmp .eq qi64) addr (.imm 0#64)) fun (isNull, ()) =>
      .jnz (.var isNull) (emitAbort .nullCastFail) (k (addr, ()))
  | _, _, .errWrap _, x, k => k x
  | _, _, .errUnwrap _, x, k => k x
  | _, _, .aliasWrap _ _, x, k => k x
  | _, _, .aliasUnwrap _ _, x, k => k x
  | _, _, .taggedWiden m, x, k => k (injectTaggedArgs m x)
  | _, _, .taggedNarrow m, x, k => emitTaggedNarrow m x k

/-- Lower a tagged-union membership test (`e is T`), short-circuiting along the tag chain. -/
def emitIsType {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {ts : List HareTy} → {t : HareTy} → Member t ts →
    Tup (Arg V) (HareTy.toQbeTysTagged ts) →
    (Arg V .bool → QExpr V L rs) → QExpr V L rs
  | [_], _, .here, _, k => k (.imm true)
  | [_], _, .there m, _, _ => nomatch m
  | _ :: _ :: _, _, .here, (tag, _), k => k tag
  | _ :: _ :: _, _, .there m, (tag, rest), k =>
      withJoin .bool (fun r => k r.1) fun kj =>
        .jnz tag (kj (.imm false, ()))
          (emitIsType m (tupSplit rest).2 fun b => kj (b, ()))

mutual
  /-- Branch to `onEq` iff `x` equals compile-time pattern `pat`, else `onNe`.
  Short-circuits on the first mismatch and never inspects inactive tagged-union slots. -/
  def emitEqBranch {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      (t : HareTy) → HVar V t → Val t → QExpr V L rs → QExpr V L rs → QExpr V L rs
    | .int it, (x, ()), pat, onEq, onNe =>
        .let_ (op2 (.cmp .eq it.toQbeTy) x (.imm pat)) fun (b, ()) => .jnz (.var b) onEq onNe
    | .bool, (x, ()), pat, onEq, onNe =>
        if pat then .jnz x onEq onNe else .jnz x onNe onEq
    | .rune, (x, ()), pat, onEq, onNe =>
        .let_ (op2 (.cmp .eq qi32) x (.imm pat)) fun (b, ()) => .jnz (.var b) onEq onNe
    | .void, (), (), onEq, _ => onEq
    | .done, (), (), onEq, _ => onEq
    | .never, (), pat, _, _ => nomatch pat
    | .null, (), (), onEq, _ => onEq
    | .ptr _, (x, ()), pat, onEq, onNe =>
        .let_ (op2 (.cmp .eq qi64) x (.imm pat.addr)) fun (b, ()) => .jnz (.var b) onEq onNe
    | .nullablePtr _, (x, ()), pat, onEq, onNe =>
        .let_ (op2 (.cmp .eq qi64) x (.imm (nullablePtrAddr pat))) fun (b, ()) =>
          .jnz (.var b) onEq onNe
    | .slice _, (d, l, c, ()), pat, onEq, onNe =>
        .let_ (op2 (.cmp .eq qi64) d (.imm pat.dataAddr)) fun (b1, ()) =>
        .jnz (.var b1)
          (.let_ (op2 (.cmp .eq qi64) l (.imm pat.len)) fun (b2, ()) =>
           .jnz (.var b2)
             (.let_ (op2 (.cmp .eq qi64) c (.imm pat.cap)) fun (b3, ()) =>
              .jnz (.var b3) onEq onNe)
             onNe)
          onNe
    | .err t, x, pat, onEq, onNe => emitEqBranch t x pat onEq onNe
    | .alias _ t, x, pat, onEq, onNe => emitEqBranch t x pat onEq onNe
    | .tuple ts, x, pat, onEq, onNe => emitEqBranchTuple ts x pat onEq onNe
    | .struct _ _ fs, x, pat, onEq, onNe => emitEqBranchStruct fs x pat onEq onNe
    | .tagged ms, x, pat, onEq, onNe => emitEqBranchTagged ms x pat onEq onNe

  /-- Structural equality branch for tuples. -/
  def emitEqBranchTuple {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      (ts : List HareTy) → Tup (Arg V) (HareTy.toQbeTysList ts) → ValTuple ts →
      QExpr V L rs → QExpr V L rs → QExpr V L rs
    | [], (), (), onEq, _ => onEq
    | t :: ts, xs, (p, ps), onEq, onNe =>
        let (hd, tl) := tupSplit xs
        emitEqBranch t hd p (emitEqBranchTuple ts tl ps onEq onNe) onNe

  /-- Structural equality branch for structs. -/
  def emitEqBranchStruct {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      (fs : StructFields) → Tup (Arg V) (HareTy.toQbeTysFields fs) → ValStruct fs →
      QExpr V L rs → QExpr V L rs → QExpr V L rs
    | [], (), (), onEq, _ => onEq
    | (_, t) :: fs, xs, (p, ps), onEq, onNe =>
        let (hd, tl) := tupSplit xs
        emitEqBranch t hd p (emitEqBranchStruct fs tl ps onEq onNe) onNe

  /-- Structural equality branch for tagged unions (checks tag before inspecting payload). -/
  def emitEqBranchTagged {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      (ms : List HareTy) → Tup (Arg V) (HareTy.toQbeTysTagged ms) → ValTagged ms →
      QExpr V L rs → QExpr V L rs → QExpr V L rs
    | [], (), pat, _, _ => nomatch pat
    | [t], x, .inl p, onEq, onNe => emitEqBranch t x p onEq onNe
    | [_], _, .inr e, _, _ => nomatch e
    | t :: _ :: _, (tag, rest), .inl p, onEq, onNe =>
        .jnz tag (emitEqBranch t (tupSplit rest).1 p onEq onNe) onNe
    | _ :: u :: ms, (tag, rest), .inr r, onEq, onNe =>
        .jnz tag onNe (emitEqBranchTagged (u :: ms) (tupSplit rest).2 r onEq onNe)
end

/-! ## 3. LP64 Partial Memory Load & Store Lowering (`emitLoadHare`, `emitStoreHare`) -/

mutual
  /-- Lower `loadHare` for any `HareTy` at 64-bit address `addr` in LP64 byte layout. -/
  def emitLoadHare {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      (t : HareTy) → Arg V qi64 → (HVar V t → QExpr V L rs) → QExpr V L rs
    | .int it, addr, k => .load it.toQbeTy addr fun v => k (.var v, ())
    | .bool, addr, k => .load .bool addr fun v => k (.var v, ())
    | .rune, addr, k => .load qi32 addr fun v => k (.var v, ())
    | .void, _, k => k ()
    | .done, _, k => k ()
    | .never, _, _ => .hlt
    | .null, _, k => k ()
    | .ptr _, addr, k => .load qi64 addr fun v => k (.var v, ())
    | .nullablePtr _, addr, k => .load qi64 addr fun v => k (.var v, ())
    | .slice _, addr, k =>
        .load qi64 addr fun d =>
        .let_ (op2 (.add qi64) addr (.imm 8#64)) fun (a8, ()) =>
        .load qi64 (.var a8) fun l =>
        .let_ (op2 (.add qi64) addr (.imm 16#64)) fun (a16, ()) =>
        .load qi64 (.var a16) fun c =>
          k (.var d, .var l, .var c, ())
    | .err t, addr, k => emitLoadHare t addr k
    | .alias _ t, addr, k => emitLoadHare t addr k
    | .tuple ts, addr, k => emitLoadTuple addr 0 ts k
    | .struct _ packed fs, addr, k => emitLoadStruct packed addr 0 fs k
    | .tagged ms, addr, k =>
        withJoin (.tagged ms) k fun kj =>
          .load qi32 addr fun tag => emitLoadTagged addr (.var tag) ms kj

  /-- Load tuple elements sequentially at LP64 aligned offsets from `base`. -/
  def emitLoadTuple {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (base : Arg V qi64) (cursor : Nat) :
      (ts : List HareTy) → (Tup (Arg V) (HareTy.toQbeTysList ts) → QExpr V L rs) → QExpr V L rs
    | [], k => k ()
    | t :: ts, k =>
        let off := alignUp cursor t.align
        emitAddOff base off fun ea =>
          emitLoadHare t ea fun v =>
            emitLoadTuple base (off + t.byteSize) ts fun vs =>
              k (tupAppend v vs)

  /-- Load struct fields sequentially from `base` (aligned or `@packed`). -/
  def emitLoadStruct {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (packed : Bool) (base : Arg V qi64) (cursor : Nat) :
      (fs : StructFields) → (Tup (Arg V) (HareTy.toQbeTysFields fs) → QExpr V L rs) → QExpr V L rs
    | [], k => k ()
    | (_, t) :: fs, k =>
        let off := if packed then cursor else alignUp cursor t.align
        emitAddOff base off fun ea =>
          emitLoadHare t ea fun v =>
            emitLoadStruct packed base (off + t.byteSize) fs fun vs =>
              k (tupAppend v vs)

  /-- Dispatch on loaded `u32` FNV-1a Type ID `tag` and load the matching tagged-union payload. -/
  def emitLoadTagged {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (base : Arg V qi64) (tag : Arg V qi32) :
      (ms : List HareTy) → (Tup (Arg V) (HareTy.toQbeTysTagged ms) → QExpr V L rs) → QExpr V L rs
    | [], _ => .hlt
    | [t], k =>
        .let_ (op2 (.cmp .eq qi32) (.imm t.typeId) tag) fun (eq, ()) =>
        .jnz (.var eq)
          (emitAddOff base (alignUp 4 t.align) fun ea => emitLoadHare t ea k)
          .hlt
    | t :: u :: ms, k =>
        .let_ (op2 (.cmp .eq qi32) (.imm t.typeId) tag) fun (eq, ()) =>
        .jnz (.var eq)
          (emitAddOff base (alignUp 4 t.align) fun ea =>
            emitLoadHare t ea fun v =>
              k (.imm true, tupAppend v (defaultArgs (HareTy.toQbeTysTagged (u :: ms)))))
          (emitLoadTagged base tag (u :: ms) fun r =>
            k (.imm false, tupAppend (defaultArgs t.toQbeTys) r))
end

mutual
  /-- Lower `storeMemHare` for any `HareTy` at 64-bit address `addr` in LP64 byte layout. -/
  def emitStoreHare {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      (t : HareTy) → Arg V qi64 → HVar V t → QExpr V L rs → QExpr V L rs
    | .int it, addr, (v, ()), k => .store (t := it.toQbeTy) v addr k
    | .bool, addr, (v, ()), k => .store (t := .bool) v addr k
    | .rune, addr, (v, ()), k => .store (t := qi32) v addr k
    | .void, _, (), k => k
    | .done, _, (), k => k
    | .never, _, (), _ => .hlt
    | .null, addr, (), k => .store (t := qi64) (.imm 0#64) addr k
    | .ptr _, addr, (v, ()), k => .store (t := qi64) v addr k
    | .nullablePtr _, addr, (v, ()), k => .store (t := qi64) v addr k
    | .slice _, addr, (d, l, c, ()), k =>
        .store (t := qi64) d addr
          (.let_ (op2 (.add qi64) addr (.imm 8#64)) fun (a8, ()) =>
           .store (t := qi64) l (.var a8)
             (.let_ (op2 (.add qi64) addr (.imm 16#64)) fun (a16, ()) =>
              .store (t := qi64) c (.var a16) k))
    | .err t, addr, v, k => emitStoreHare t addr v k
    | .alias _ t, addr, v, k => emitStoreHare t addr v k
    | .tuple ts, addr, vs, k => emitStoreTuple addr 0 ts vs k
    | .struct _ packed fs, addr, vs, k => emitStoreStruct packed addr 0 fs vs k
    | .tagged ms, addr, v, k =>
        withJoinUnit k fun jDone => emitStoreTagged addr ms v jDone

  /-- Store tuple elements sequentially from `base`. -/
  def emitStoreTuple {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (base : Arg V qi64) (cursor : Nat) :
      (ts : List HareTy) → Tup (Arg V) (HareTy.toQbeTysList ts) → QExpr V L rs → QExpr V L rs
    | [], (), k => k
    | t :: ts, vs, k =>
        let off := alignUp cursor t.align
        let (hd, tl) := tupSplit vs
        emitAddOff base off fun ea =>
          emitStoreHare t ea hd (emitStoreTuple base (off + t.byteSize) ts tl k)

  /-- Store struct fields sequentially from `base`. -/
  def emitStoreStruct {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (packed : Bool) (base : Arg V qi64) (cursor : Nat) :
      (fs : StructFields) → Tup (Arg V) (HareTy.toQbeTysFields fs) → QExpr V L rs → QExpr V L rs
    | [], (), k => k
    | (_, t) :: fs, vs, k =>
        let off := if packed then cursor else alignUp cursor t.align
        let (hd, tl) := tupSplit vs
        emitAddOff base off fun ea =>
          emitStoreHare t ea hd (emitStoreStruct packed base (off + t.byteSize) fs tl k)

  /-- Store active tagged-union Type ID tag at `base` followed by its aligned payload. -/
  def emitStoreTagged {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (base : Arg V qi64) :
      (ms : List HareTy) → Tup (Arg V) (HareTy.toQbeTysTagged ms) → QExpr V L rs → QExpr V L rs
    | [], (), _ => .hlt
    | [t], v, k =>
        .store (t := qi32) (.imm t.typeId) base
          (emitAddOff base (alignUp 4 t.align) fun ea => emitStoreHare t ea v k)
    | t :: u :: ms, (tag, rest), k =>
        let (hd, tl) := tupSplit rest
        .jnz tag
          (.store (t := qi32) (.imm t.typeId) base
            (emitAddOff base (alignUp 4 t.align) fun ea => emitStoreHare t ea hd k))
          (emitStoreTagged base (u :: ms) tl k)
end

/-! ## 4. Lexical Block-Scoped LIFO `defer_` Unwinder & Expression Compiler -/

/-- Unwind the top `n` compiled `defer` cleanup transformers in LIFO order before `next`. -/
def unwindT {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → List (QExpr V L rs → QExpr V L rs) → QExpr V L rs → QExpr V L rs
  | 0, _, next => next
  | _ + 1, [], next => next
  | n + 1, d :: ds, next => d (unwindT n ds next)

/-- Unwind active `cds` before `next` iff callee return type `r` is `.never` (§6.7.49.9–10). -/
@[reducible] def unwindIfNeverT {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (r : HareTy) (cds : List (QExpr V L rs → QExpr V L rs))
    (next : QExpr V L rs) : QExpr V L rs :=
  match r with
  | .never => unwindT cds.length cds next
  | .int _ | .bool | .rune | .void | .done | .null | .ptr _ | .nullablePtr _
  | .slice _ | .err _ | .alias _ _ | .tuple _ | .struct _ _ _ | .tagged _ => next

mutual
  /-- Structural PHOAS-to-PHOAS compiler for Hare Core expressions. -/
  def compileExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      {retTy t : HareTy} →
      List (QExpr V L rs → QExpr V L rs) →
      (HVar V t → QExpr V L rs) →
      (HVar V retTy → QExpr V L rs) →
      Expr (HVar V) (HLabel L) HFn retTy t → QExpr V L rs
    | _, _, _, k, _, .var x => k x
    | _, t, _, k, _, .const v => k (constArgs t v)
    | _, _, cds, k, retK, .unop op e =>
        compileExpr cds (fun x => emitUnOp op x k) retK e
    | _, _, cds, k, retK, .binop op e₁ e₂ =>
        compileExpr cds (fun x =>
          compileExpr cds (fun y => emitBinOp op x y k) retK e₂) retK e₁
    | _, _, cds, k, retK, .cast op e =>
        compileExpr cds (fun x => emitCastOp op x k) retK e
    | _, _, cds, k, retK, .isType idx e =>
        compileExpr cds (fun x => emitIsType idx x fun b => k (b, ())) retK e
    | _, _, cds, k, retK, .isNull (t := u) e =>
        compileExpr (t := .nullablePtr u) cds (fun (addr, ()) =>
          .let_ (op2 (.cmp .eq qi64) addr (.imm 0#64)) fun (b, ()) => k (.var b, ())) retK e
    | _, _, cds, k, retK, .mkTuple elems =>
        compileExprList cds (fun vs => k (joinArgTup vs)) retK elems
    | _, _, cds, k, retK, .projTuple idx e =>
        compileExpr cds (fun xs => k (projTupleArgs idx xs)) retK e
    | _, _, cds, k, retK, .mkStruct _ _ fields =>
        compileExprFields cds k retK fields
    | _, _, cds, k, retK, .projStruct idx e =>
        compileExpr cds (fun xs => k (projStructArgs idx xs)) retK e
    | _, .slice elemTy, cds, k, retK, .mkSlice eData eLen eCap =>
        compileExpr (t := .nullablePtr elemTy) cds (fun (d, ()) =>
          compileExpr (t := .size) cds (fun (l, ()) =>
            compileExpr (t := .size) cds (fun (c, ()) => k (d, l, c, ())) retK eCap) retK eLen)
          retK eData
    | _, _, cds, k, retK, .sliceLen (t := elemTy) e =>
        compileExpr (t := .slice elemTy) cds (fun (_, l, _, ()) => k (l, ())) retK e
    | _, _, cds, k, retK, .sliceCap (t := elemTy) e =>
        compileExpr (t := .slice elemTy) cds (fun (_, _, c, ()) => k (c, ())) retK e
    | _, .nullablePtr elemTy, cds, k, retK, .sliceData e =>
        compileExpr (t := .slice elemTy) cds (fun (d, _, _, ()) => k (d, ())) retK e
    | _, elemTy, cds, k, retK, .deref p =>
        compileExpr (t := .ptr elemTy) cds (fun (addr, ()) => emitLoadHare elemTy addr k) retK p
    | _, _, cds, k, retK, .store (t := elemTy) p eVal =>
        compileExpr (t := .ptr elemTy) cds (fun (addr, ()) =>
          compileExpr cds (fun v => emitStoreHare elemTy addr v (k ())) retK eVal) retK p
    | _, elemTy, cds, k, retK, .sliceIndex eS eI =>
        compileExpr (t := .slice elemTy) cds (fun (d, l, _, ()) =>
          compileExpr (t := .size) cds (fun (idx, ()) =>
            .let_ (op2 (.cmp .ult qi64) idx l) fun (inB, ()) =>
            .jnz (.var inB)
              (.let_ (op2 (.mul qi64) idx (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
               .let_ (op2 (.add qi64) d (.var off)) fun (ea, ()) =>
                 emitLoadHare elemTy (.var ea) k)
              (emitAbort .indexOob)) retK eI) retK eS
    | _, _, cds, k, retK, .sliceStore (t := elemTy) eS eI eV =>
        compileExpr (t := .slice elemTy) cds (fun (d, l, _, ()) =>
          compileExpr (t := .size) cds (fun (idx, ()) =>
            .let_ (op2 (.cmp .ult qi64) idx l) fun (inB, ()) =>
            .jnz (.var inB)
              (compileExpr cds (fun v =>
                .let_ (op2 (.mul qi64) idx (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
                .let_ (op2 (.add qi64) d (.var off)) fun (ea, ()) =>
                  emitStoreHare elemTy (.var ea) v (k ())) retK eV)
              (emitAbort .indexOob)) retK eI) retK eS
    | _, .slice elemTy, cds, k, retK, .subslice eS eLo eHi =>
        compileExpr (t := .slice elemTy) cds (fun (d, l, c, ()) =>
          compileExpr (t := .size) cds (fun (lo, ()) =>
            compileExpr (t := .size) cds (fun (hi, ()) =>
              .let_ (op2 (.cmp .ule qi64) lo hi) fun (ok1, ()) =>
              .let_ (op2 (.cmp .ule qi64) hi l) fun (ok2, ()) =>
              .let_ (op2 (.and .bool) (.var ok1) (.var ok2)) fun (ok, ()) =>
              .jnz (.var ok)
                (.let_ (op2 (.mul qi64) lo (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
                 .let_ (op2 (.add qi64) d (.var off)) fun (d', ()) =>
                 .let_ (op2 (.sub qi64) hi lo) fun (l', ()) =>
                 .let_ (op2 (.sub qi64) c lo) fun (c', ()) =>
                   k (.var d', .var l', .var c', ()))
                (emitAbort .sliceOob)) retK eHi) retK eLo) retK eS
    | _, _, cds, k, retK, .let_ e body =>
        compileExpr cds (fun x => compileExpr cds k retK (body x)) retK e
    | _, t, cds, k, retK, .if_ c thn els =>
        withJoin t k fun kj =>
          compileExpr (t := .bool) cds (fun (b, ()) =>
            .jnz b (compileExpr cds kj retK thn) (compileExpr cds kj retK els)) retK c
    | _, t, cds, k, retK, .switch_ scrut cases =>
        withJoin t k fun kj =>
          compileExpr cds (fun v => compileSwitchCases cds kj retK v cases) retK scrut
    | _, t, cds, k, retK, .match_ scrut arms =>
        withJoin t k fun kj =>
          compileExpr cds (fun v => compileMatchArms cds kj retK v arms) retK scrut
    | _, t, cds, k, retK, .matchNull (u := u) scrut onNull onPtr =>
        withJoin t k fun kj =>
          compileExpr (t := .nullablePtr u) cds (fun (addr, ()) =>
            .let_ (op2 (.cmp .eq qi64) addr (.imm 0#64)) fun (isNull, ()) =>
            .jnz (.var isNull)
              (compileExpr cds kj retK onNull)
              (compileExpr cds kj retK (onPtr (addr, ())))) retK scrut
    | _, t, cds, k, retK, .block body =>
        .group (sig := [t.toQbeTys])
          (fun _ => .cons (fun xs => k (tupVarsToArgs xs)) .nil)
          (fun (jBlk, ()) =>
            compileExpr cds (fun v => .jump jBlk v) retK (body ⟨cds.length, jBlk⟩))
    | _, t, cds, k, retK, .loop (st := st) init body =>
        compileExpr cds (fun s0 =>
          .group (sig := [st.toQbeTys, t.toQbeTys])
            (fun (jCont, jBrk, ()) =>
              .cons
                (fun xs =>
                  compileExpr cds (fun s' => .jump jCont s') retK
                    (body ⟨cds.length, jCont⟩ ⟨cds.length, jBrk⟩ (tupVarsToArgs xs)))
                (.cons (fun ys => k (tupVarsToArgs ys)) .nil))
            (fun (jCont, _, ()) => .jump jCont s0)) retK init
    | _, _, cds, _, retK, .jump lbl e =>
        compileExpr cds (fun v => unwindT (cds.length - lbl.depth) cds (.jump lbl.lbl v)) retK e
    | _, _, cds, _, retK, .ret e =>
        compileExpr cds (fun rv => unwindT cds.length cds (retK rv)) retK e
    | _, _, _, _, _, .abort reason => emitAbort reason
    | _, _, cds, _, retK, .absurd e =>
        compileExpr cds (fun _ => .hlt) retK e
    | _, _, cds, k, retK, .defer_ cleanup body =>
        let runCleanup : QExpr V L rs → QExpr V L rs := fun next =>
          withJoinUnit next fun jAfter =>
            compileExpr [] (fun _ => jAfter) (fun _ => .hlt) cleanup
        compileExpr (runCleanup :: cds) (fun v => runCleanup (k v)) retK body
    | _, r, cds, k, retK, .call (as := as) f args =>
        compileExprList cds (fun argTup =>
          unwindIfNeverT r cds
            (.call f (as := HareTy.toQbeTysList as) (bs := r.toQbeTys) (joinArgTup argTup)
              fun res => k (tupVarsToArgs res))) retK args

  /-- Strict left-to-right compiler for ordered argument / tuple-element expression lists. -/
  def compileExprList {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      {retTy : HareTy} → {ts : List HareTy} →
      List (QExpr V L rs → QExpr V L rs) →
      (Tup (HVar V) ts → QExpr V L rs) →
      (HVar V retTy → QExpr V L rs) →
      ExprList (HVar V) (HLabel L) HFn retTy ts → QExpr V L rs
    | _, _, _, k, _, .nil => k ()
    | _, _, cds, k, retK, .cons hd tl =>
        compileExpr cds (fun v =>
          compileExprList cds (fun vs => k (v, vs)) retK tl) retK hd

  /-- Strict field-order compiler for struct initializer lists. -/
  def compileExprFields {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      {retTy : HareTy} → {fs : StructFields} →
      List (QExpr V L rs → QExpr V L rs) →
      (Tup (Arg V) (HareTy.toQbeTysFields fs) → QExpr V L rs) →
      (HVar V retTy → QExpr V L rs) →
      ExprFields (HVar V) (HLabel L) HFn retTy fs → QExpr V L rs
    | _, _, _, k, _, .nil => k ()
    | _, _, cds, k, retK, .cons hd tl =>
        compileExpr cds (fun v =>
          compileExprFields cds (fun vs => k (tupAppend v vs)) retK tl) retK hd

  /-- Exhaustive tagged-union `match` arm dispatch compiler. -/
  def compileMatchArms {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      {retTy resTy : HareTy} → {ts : List HareTy} →
      List (QExpr V L rs → QExpr V L rs) →
      (HVar V resTy → QExpr V L rs) →
      (HVar V retTy → QExpr V L rs) →
      Tup (Arg V) (HareTy.toQbeTysTagged ts) →
      MatchArms (HVar V) (HLabel L) HFn retTy resTy ts → QExpr V L rs
    | _, _, [], _, _, _, _, .nil => .hlt
    | _, _, [_], cds, k, retK, x, .cons arm .nil =>
        compileExpr cds k retK (arm x)
    | _, _, _ :: _ :: _, cds, k, retK, (tag, rest), .cons arm more =>
        let (hd, tl) := tupSplit rest
        .jnz tag
          (compileExpr cds k retK (arm hd))
          (compileMatchArms cds k retK tl more)

  /-- Exhaustive `switch` case dispatch compiler (first matching case, no fallthrough). -/
  def compileSwitchCases {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      {retTy scrutTy resTy : HareTy} →
      List (QExpr V L rs → QExpr V L rs) →
      (HVar V resTy → QExpr V L rs) →
      (HVar V retTy → QExpr V L rs) →
      HVar V scrutTy →
      SwitchCases (HVar V) (HLabel L) HFn retTy scrutTy resTy → QExpr V L rs
    | _, _, _, cds, k, retK, _, .default body =>
        compileExpr cds k retK body
    | _, scrutTy, _, cds, k, retK, v, .case pat body rest =>
        withJoinBool2
          (compileExpr cds k retK body)
          (compileSwitchCases cds k retK v rest)
          (fun onEq onNe => emitEqBranch scrutTy v pat onEq onNe)
end

/-! ## 5. Function & Acyclic Module Lowering (`Func.toFn`, `ClosedModule.toT`) -/

/-- Compile an instantiated Hare function body to a `LeanQbe.T.Expr`. -/
def compileFuncBody {V : Ty → Type} {L : List Ty → Type} {r : HareTy}
    (e : Expr (HVar V) (HLabel L) HFn r r) : QExpr V L r.toQbeTys :=
  compileExpr [] (fun v => .ret v) (fun rv => .ret rv) e

/-- Compile a closed Hare `Func as r` to a `LeanQbe.T.Func`. -/
def Func.toFunc {as : List HareTy} {r : HareTy} (f : Func as r) :
    LeanQbe.T.Func (HareTy.toQbeTysList as) r.toQbeTys :=
  fun V L xs => compileFuncBody (f (HVar V) (HLabel L) HFn (splitArgTup as (tupVarsToArgs xs)))

/-- Compile a closed Hare `Func as r` to a named `LeanQbe.T.Fn`. -/
def Func.toFn {as : List HareTy} {r : HareTy} (name : Sym) (f : Func as r) : LeanQbe.T.Fn where
  name := name
  as := HareTy.toQbeTysList as
  rs := r.toQbeTys
  body := f.toFunc

/-- Wrap a single closed Hare `Func as r` as a standalone `LeanQbe.T.Module`
(with `exits := ["hare_abort"]`). -/
def Func.toModule {as : List HareTy} {r : HareTy} (name : Sym) (f : Func as r) :
    LeanQbe.T.Module where
  fns := [f.toFn name]
  externs := []
  exits := [hareAbortSym]

/-- Allocate collision-free target symbols for every function in a `letMutRec` group. -/
def allocGroupSyms (seen : List Sym) :
    {sigs : List FnSig} → Tup (fun _ : FnSig => String) sigs →
    FnTup HFn sigs × List (Sym × List HareTy × HareTy) × List Sym
  | [], () => ((), [], seen)
  | (as, r) :: _, (nm, nms) =>
      let sym := freshSym seen nm
      let (syms, restSigs, seen') := allocGroupSyms (sym :: seen) nms
      ((sym, syms), (sym, as, r) :: restSigs, seen')

/-- Extract the compiled `LeanQbe.T.Expr` body at local index `i` inside a `FnBodies` group. -/
def FnBodies.fnBody {V : Ty → Type} {L : List Ty → Type}
    (as : List HareTy) (r : HareTy) (xs : Tup V (HareTy.toQbeTysList as))
    {sigs : List FnSig} (idx : Nat) (bs : FnBodies (HVar V) (HLabel L) HFn sigs) :
    QExpr V L r.toQbeTys :=
  match bs, idx with
  | .nil, _ => .hlt
  | .cons (as := as') (r := r') body _, 0 =>
      if h : as' = as ∧ r' = r then
        h.2 ▸ compileFuncBody (body (splitArgTup as' (tupVarsToArgs (h.1 ▸ xs))))
      else .hlt
  | .cons _ rest, k + 1 => FnBodies.fnBody as r xs k rest
termination_by structural bs

/-- Extract the ordered list of `(emittedSym, paramTys, retTy)` declarations in a Hare module. -/
def Module.fnSigs {exports : List FnSig} (seen : List Sym) :
    Module (fun _ => Unit) (fun _ => Unit) HFn exports →
    List (Sym × List HareTy × HareTy)
  | .letFn (as := as) (r := r) name _ rest =>
      let sym := freshSym seen name
      (sym, as, r) :: Module.fnSigs (sym :: seen) (rest sym)
  | .letMutRec names _ rest =>
      let (syms, grpSigs, seen') := allocGroupSyms seen names
      grpSigs ++ Module.fnSigs seen' (rest syms)
  | .export_ _ => []

/-- Extract the tuple of emitted symbol names for the module's exports. -/
def Module.exportSyms {exports : List FnSig} (seen : List Sym) :
    Module (fun _ => Unit) (fun _ => Unit) HFn exports →
    Tup (fun sig : FnSig => HFn sig.1 sig.2) exports
  | .letFn name _ rest =>
      let sym := freshSym seen name
      Module.exportSyms (sym :: seen) (rest sym)
  | .letMutRec names _ rest =>
      let (syms, _, seen') := allocGroupSyms seen names
      Module.exportSyms seen' (rest syms)
  | .export_ fns => fns

/-- Extract the compiled `LeanQbe.T.Expr` body of function number `i` in a Hare module. -/
def Module.fnBody {V : Ty → Type} {L : List Ty → Type} {exports : List FnSig}
    (as : List HareTy) (r : HareTy) (xs : Tup V (HareTy.toQbeTysList as))
    (i : Nat) : Nat → List Sym →
    Module (HVar V) (HLabel L) HFn exports → QExpr V L r.toQbeTys
  | j, seen, .letFn (as := as') (r := r') name body rest =>
      let sym := freshSym seen name
      if j = i then
        if h : as' = as ∧ r' = r then
          h.2 ▸ compileFuncBody (body (splitArgTup as' (tupVarsToArgs (h.1 ▸ xs))))
        else .hlt
      else
        Module.fnBody as r xs i (j + 1) (sym :: seen) (rest sym)
  | j, seen, .letMutRec (sigs := sigs) names bodies rest =>
      let (syms, _, seen') := allocGroupSyms seen names
      if j ≤ i ∧ i < j + sigs.length then
        FnBodies.fnBody as r xs (i - j) (bodies syms)
      else
        Module.fnBody as r xs i (j + sigs.length) seen' (rest syms)
  | _, _, .export_ _ => .hlt

/-- Emitted symbol tuple for the exported functions of a `ClosedModule`. -/
def ClosedModule.exportSyms {exports : List FnSig} (M : ClosedModule exports) :
    Tup (fun sig : FnSig => HFn sig.1 sig.2) exports :=
  Module.exportSyms [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn)

/-- Compile a closed acyclic Hare Core module into a `LeanQbe.T.Module`
(with `externs := []` and `exits := ["hare_abort"]`). -/
def ClosedModule.toT {exports : List FnSig} (M : ClosedModule exports) : LeanQbe.T.Module where
  fns :=
    (Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn)).zipIdx.map
      fun ((sym, as, r), i) =>
        ⟨sym, HareTy.toQbeTysList as, r.toQbeTys,
          fun V L xs => Module.fnBody as r xs i 0 [hareAbortSym] (M (HVar V) (HLabel L) HFn)⟩
  externs := []
  exits := [hareAbortSym]

end

end LeanQbe.T.Frontend.Hare
