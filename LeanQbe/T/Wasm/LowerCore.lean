module

public import LeanQbe.T.Wasm.BulkLowerCore
public import LeanQbe.T.LegalBase
public import LeanQbe.T.Module

/-!
# Pure WebAssembly to `LeanQbe.T` IR Emitters (`LeanQbe.T.Wasm.LowerCore`)

Target-independent structured lowering from `WModule` (`LeanQbe.T.Wasm.Ast`) into
`LeanQbe.T.Module`: scalar/control emitters (`emitPopcnt*`, `emitUnOp`, `emitBinOp`,
`emitLoadCast`, `emitStoreCast`, `emitBrTable`, `emitSelect*`, `emitEqz*`, `emitRelOp*`,
`orCmpFlag`, `emitBrIfBranch`), checked-mode bounds coalescing (`scanFutureMaxEnd`,
`emitMemAccess`), `lowerSimpleInstr`, `lowerSeq`, `lowerFuncBody`, `lowerFn`, and `lowerModule`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

public section

namespace LeanQbe.T.Wasm

/-! ## Scalar and Control Emitters -/

/-- Width-parametric SWAR population count kernel (`n = 32` or `64`). -/
@[expose] def emitPopcntCore {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (m1 m2 m4 mul sh : BitVec n) (x : Arg V (.bits n))
    (k : Arg V (.bits n) → Expr V L rs) : Expr V L rs :=
  .let_ (.mk (.lshr (.bits n)) (x, .imm 1#n, ())) fun s1 =>
  .let_ (.mk (.and (.bits n)) (.var s1.1, .imm m1, ())) fun s1m =>
  .let_ (.mk (.sub (.bits n)) (x, .var s1m.1, ())) fun t1 =>
  .let_ (.mk (.and (.bits n)) (.var t1.1, .imm m2, ())) fun t1a =>
  .let_ (.mk (.lshr (.bits n)) (.var t1.1, .imm 2#n, ())) fun t1s =>
  .let_ (.mk (.and (.bits n)) (.var t1s.1, .imm m2, ())) fun t1b =>
  .let_ (.mk (.add (.bits n)) (.var t1a.1, .var t1b.1, ())) fun t2 =>
  .let_ (.mk (.lshr (.bits n)) (.var t2.1, .imm 4#n, ())) fun t2s =>
  .let_ (.mk (.add (.bits n)) (.var t2.1, .var t2s.1, ())) fun t2a =>
  .let_ (.mk (.and (.bits n)) (.var t2a.1, .imm m4, ())) fun t3 =>
  .let_ (.mk (.mul (.bits n)) (.var t3.1, .imm mul, ())) fun prod =>
  .let_ (.mk (.lshr (.bits n)) (.var prod.1, .imm sh, ())) fun res =>
    k (.var res.1)

/-- Branchless SWAR population count for `i32` / `i64`, supported on both x64 and Arm64. -/
@[expose] def emitPopcnt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (w : WValTy) :
    Arg V w.toTy → (Arg V w.toTy → Expr V L rs) → Expr V L rs :=
  WValTy.casesOn (motive := fun w => Arg V w.toTy → (Arg V w.toTy → Expr V L rs) → Expr V L rs) w
    (emitPopcntCore 32 0x55555555#32 0x33333333#32 0x0F0F0F0F#32 0x01010101#32 24#32)
    (emitPopcntCore 64 0x5555555555555555#64 0x3333333333333333#64 0x0F0F0F0F0F0F0F0F#64
      0x0101010101010101#64 56#64)

/-- Emit unary operation `op` on `x : Arg V w.toTy`. -/
@[expose] def emitUnOp {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (fuel : Arg V T.i64) (w : WValTy) (op : WUnOp) :
    Arg V w.toTy → (Arg V w.toTy → Expr V L (wasmRetSig retTys)) → Expr V L (wasmRetSig retTys) :=
  WValTy.casesOn (motive := fun w => Arg V w.toTy →
      (Arg V w.toTy → Expr V L (wasmRetSig retTys)) → Expr V L (wasmRetSig retTys)) w
    (WUnOp.casesOn op
      (fun x k => .let_ (.mk (.clz 32) (x, ())) fun r => k (.var r.1))
      (fun x k => .let_ (.mk (.ctz 32) (x, ())) fun r => k (.var r.1))
      (emitPopcnt .i32)
      (fun x k => .let_ (.mk (.trunc 32 8) (x, ())) fun b =>
        .let_ (.mk (.sext 8 32) (.var b.1, ())) fun r => k (.var r.1))
      (fun x k => .let_ (.mk (.trunc 32 16) (x, ())) fun b =>
        .let_ (.mk (.sext 16 32) (.var b.1, ())) fun r => k (.var r.1))
      (fun _ _ => mkTrapExpr retTys 1#32 fuel))
    (WUnOp.casesOn op
      (fun x k => .let_ (.mk (.clz 64) (x, ())) fun r => k (.var r.1))
      (fun x k => .let_ (.mk (.ctz 64) (x, ())) fun r => k (.var r.1))
      (emitPopcnt .i64)
      (fun x k => .let_ (.mk (.trunc 64 8) (x, ())) fun b =>
        .let_ (.mk (.sext 8 64) (.var b.1, ())) fun r => k (.var r.1))
      (fun x k => .let_ (.mk (.trunc 64 16) (x, ())) fun b =>
        .let_ (.mk (.sext 16 64) (.var b.1, ())) fun r => k (.var r.1))
      (fun x k => .let_ (.mk (.trunc 64 32) (x, ())) fun b =>
        .let_ (.mk (.sext 32 64) (.var b.1, ())) fun r => k (.var r.1)))

/-- Guarded WebAssembly integer division/remainder emitter (`div_u`, `rem_u`, `div_s`, `rem_s`). -/
@[expose] def emitDivRemCore {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (fuel : Arg V T.i64) (n : Nat) (minC neg1C : BitVec n) (signed trapOvf : Bool)
    (code : OpCode [.bits n, .bits n] [.bits n])
    (a b : Arg V (.bits n)) (k : Arg V (.bits n) → Expr V L (wasmRetSig retTys)) :
    Expr V L (wasmRetSig retTys) :=
  .let_ (.mk (.cmp .eq (.bits n)) (b, .imm 0#n, ())) fun isZ =>
  .jnz (.var isZ.1) (mkTrapExpr retTys 1#32 fuel)
    (if signed then
      .let_ (.mk (.cmp .eq (.bits n)) (a, .imm minC, ())) fun isMin =>
      .let_ (.mk (.cmp .eq (.bits n)) (b, .imm neg1C, ())) fun isNeg1 =>
      .let_ (.mk (.and .bool) (.var isMin.1, .var isNeg1.1, ())) fun isOvf =>
      .jnz (.var isOvf.1) (if trapOvf then mkTrapExpr retTys 1#32 fuel else k (.imm 0#n))
        (.let_ (.mk code (a, b, ())) fun r => k (.var r.1))
    else
      .let_ (.mk code (a, b, ())) fun r => k (.var r.1))

/-- Emit safe WebAssembly binary operation on `a, b : Arg V w.toTy`, with explicit division/
remainder trap & `INT_MIN ÷ -1` guards. -/
@[expose] def emitBinOp {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (fuel : Arg V T.i64) (w : WValTy) (op : WBinOp) (a b : Arg V w.toTy)
    (k : Arg V w.toTy → Expr V L (wasmRetSig retTys)) : Expr V L (wasmRetSig retTys) :=
  let emitPure (mkCode : (t : Ty) → OpCode [t, t] [t]) :
      Arg V w.toTy → Arg V w.toTy → (Arg V w.toTy → Expr V L (wasmRetSig retTys)) →
      Expr V L (wasmRetSig retTys) :=
    WValTy.casesOn (motive := fun w => Arg V w.toTy → Arg V w.toTy →
        (Arg V w.toTy → Expr V L (wasmRetSig retTys)) → Expr V L (wasmRetSig retTys)) w
      (fun a b k => Expr.let_ (.mk (mkCode T.i32) (a, b, ())) fun r => k (.var r.1))
      (fun a b k => Expr.let_ (.mk (mkCode T.i64) (a, b, ())) fun r => k (.var r.1))
  let emitDiv (signed trapOvf : Bool) (mkCode : (n : Nat) → OpCode [.bits n, .bits n] [.bits n]) :
      Arg V w.toTy → Arg V w.toTy → (Arg V w.toTy → Expr V L (wasmRetSig retTys)) →
      Expr V L (wasmRetSig retTys) :=
    WValTy.casesOn (motive := fun w => Arg V w.toTy → Arg V w.toTy →
        (Arg V w.toTy → Expr V L (wasmRetSig retTys)) → Expr V L (wasmRetSig retTys)) w
      (emitDivRemCore retTys fuel 32 0x80000000#32 0xFFFFFFFF#32 signed trapOvf (mkCode 32))
      (emitDivRemCore retTys fuel 64 0x8000000000000000#64 0xFFFFFFFFFFFFFFFF#64
        signed trapOvf (mkCode 64))
  WBinOp.casesOn op
    (emitPure OpCode.add) (emitPure OpCode.sub) (emitPure OpCode.mul)
    (emitDiv false false OpCode.udiv) (emitDiv true true OpCode.sdiv)
    (emitDiv false false OpCode.urem) (emitDiv true false OpCode.srem)
    (emitPure OpCode.and) (emitPure OpCode.or) (emitPure OpCode.xor)
    (emitPure OpCode.shl) (emitPure OpCode.lshr) (emitPure OpCode.ashr)
    (emitPure OpCode.rotl) (emitPure OpCode.rotr) a b k

/-- Extend/convert raw loaded memory cell `raw` into `resTy.toTy` (returns `trap` if invalid). -/
@[expose] def emitLoadCast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (resTy : WValTy) (width : WMemWidth) (signed : Bool) :
    V width.memTy → (Arg V resTy.toTy → Expr V L rs) → Expr V L rs :=
  WValTy.casesOn (motive := fun resTy =>
      V width.memTy → (Arg V resTy.toTy → Expr V L rs) → Expr V L rs) resTy
    (WMemWidth.casesOn (motive := fun width =>
        V width.memTy → (Arg V T.i32 → Expr V L rs) → Expr V L rs) width
      (Bool.casesOn signed
        (fun raw k => .let_ (.mk (.zext 8 32) (.var raw, ())) fun r => k (.var r.1))
        (fun raw k => .let_ (.mk (.sext 8 32) (.var raw, ())) fun r => k (.var r.1)))
      (Bool.casesOn signed
        (fun raw k => .let_ (.mk (.zext 16 32) (.var raw, ())) fun r => k (.var r.1))
        (fun raw k => .let_ (.mk (.sext 16 32) (.var raw, ())) fun r => k (.var r.1)))
      (Bool.casesOn signed (fun raw k => k (.var raw)) (fun _ _ => trap))
      (fun _ _ => trap))
    (WMemWidth.casesOn (motive := fun width =>
        V width.memTy → (Arg V T.i64 → Expr V L rs) → Expr V L rs) width
      (Bool.casesOn signed
        (fun raw k => .let_ (.mk (.zext 8 64) (.var raw, ())) fun r => k (.var r.1))
        (fun raw k => .let_ (.mk (.sext 8 64) (.var raw, ())) fun r => k (.var r.1)))
      (Bool.casesOn signed
        (fun raw k => .let_ (.mk (.zext 16 64) (.var raw, ())) fun r => k (.var r.1))
        (fun raw k => .let_ (.mk (.sext 16 64) (.var raw, ())) fun r => k (.var r.1)))
      (Bool.casesOn signed
        (fun raw k => .let_ (.mk (.zext 32 64) (.var raw, ())) fun r => k (.var r.1))
        (fun raw k => .let_ (.mk (.sext 32 64) (.var raw, ())) fun r => k (.var r.1)))
      (Bool.casesOn signed (fun raw k => k (.var raw)) (fun _ _ => trap)))

/-- Narrow `val : Arg V srcTy.toTy` to `Arg V width.memTy` for memory store. -/
@[expose] def emitStoreCast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (srcTy : WValTy) (width : WMemWidth) :
    Arg V srcTy.toTy → (Arg V width.memTy → Expr V L rs) → Expr V L rs :=
  WValTy.casesOn (motive := fun srcTy =>
      Arg V srcTy.toTy → (Arg V width.memTy → Expr V L rs) → Expr V L rs) srcTy
    (WMemWidth.casesOn (motive := fun width =>
        Arg V T.i32 → (Arg V width.memTy → Expr V L rs) → Expr V L rs) width
      (fun val k => .let_ (.mk (.trunc 32 8) (val, ())) fun r => k (.var r.1))
      (fun val k => .let_ (.mk (.trunc 32 16) (val, ())) fun r => k (.var r.1))
      (fun val k => k val)
      (fun _ _ => trap))
    (WMemWidth.casesOn (motive := fun width =>
        Arg V T.i64 → (Arg V width.memTy → Expr V L rs) → Expr V L rs) width
      (fun val k => .let_ (.mk (.trunc 64 8) (val, ())) fun r => k (.var r.1))
      (fun val k => .let_ (.mk (.trunc 64 16) (val, ())) fun r => k (.var r.1))
      (fun val k => .let_ (.mk (.trunc 64 32) (val, ())) fun r => k (.var r.1))
      (fun val k => k val))

/-- Emit switch chain for `br_table` matching `targets` against `0, 1, ...` and falling back
to `defaultTarget`. -/
@[expose] def emitBrTable {V : Ty → Type} {L : List Ty → Type} (locTys retTys : List WValTy)
    (labs : List (WLabel V L locTys)) (locs : Tup (Arg V) (locTys.map WValTy.toTy))
    (fuel : Arg V T.i64) (idx32 : Arg V T.i32) (defLbl : WLabel V L locTys)
    (brArgs : Tup (Arg V) (defLbl.argTys.map WValTy.toTy)) :
    Nat → List Nat → Expr V L (wasmRetSig retTys)
  | _, [] =>
    .jump defLbl.lbl (fuel, tupAppend (tupMaskProject defLbl.modMask locTys locs) brArgs)
  | i, t :: ts =>
    Option.casesOn labs[t]? (mkTrapExpr retTys 1#32 fuel) fun lbl =>
      if h : lbl.argTys = defLbl.argTys then
        .let_ (.mk (.cmp .eq T.i32) (idx32, .imm (BitVec.ofNat 32 i), ())) fun isEq =>
        .jnz (.var isEq.1)
          (.jump (h ▸ lbl.lbl)
            (fuel, tupAppend (tupMaskProject lbl.modMask locTys locs) brArgs))
          (emitBrTable locTys retTys labs locs fuel idx32 defLbl brArgs (i + 1) ts)
      else
        mkTrapExpr retTys 1#32 fuel

/-- Select between two identically typed stack values using a precomputed `T.bool` flag. -/
@[expose, reducible] def emitSelectFlag {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (c : Arg V .bool) (v1 v2 : SVal V) (k : SVal V → Expr V L rs) :
    Expr V L rs :=
  SVal.casesOn v1
    (fun a _ => SVal.casesOn v2
      (fun b _ => .let_ (.mk (.select T.i32) (c, a, b, ())) fun res => k (.i32 (.var res.1) none))
      fun _ => trap)
    (fun a => SVal.casesOn v2 (fun _ _ => trap)
      fun b => .let_ (.mk (.select T.i64) (c, a, b, ())) fun res => k (.i64 (.var res.1)))

/-- Select between two identically typed stack values (`v1` if `c ≠ 0`, else `v2`). -/
@[expose, reducible] def emitSelect {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (c : Arg V T.i32) (v1 v2 : SVal V) (k : SVal V → Expr V L rs) :
    Expr V L rs :=
  let run := .let_ (.mk (.cmp .ne T.i32) (c, .imm 0#32, ())) fun selB =>
    emitSelectFlag trap (.var selB.1) v1 v2 k
  SVal.casesOn v1
    (fun _ _ => SVal.casesOn v2 (fun _ _ => run) fun _ => trap)
    (fun _ => SVal.casesOn v2 (fun _ _ => trap) fun _ => run)

/-- Emit zero comparison `x == 0` passing the `T.bool` flag directly to `k`. -/
@[expose, reducible] def emitEqzFlag {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w : WValTy) : Arg V w.toTy → (Arg V .bool → Expr V L rs) → Expr V L rs :=
  WValTy.casesOn (motive := fun w => Arg V w.toTy → (Arg V .bool → Expr V L rs) → Expr V L rs) w
    (fun x k => .let_ (.mk (.cmp .eq T.i32) (x, .imm 0#32, ())) fun b => k (.var b.1))
    (fun x k => .let_ (.mk (.cmp .eq T.i64) (x, .imm 0#64, ())) fun b => k (.var b.1))

/-- Emit zero comparison `x == 0` returning `Arg V T.i32` (`0` or `1`). -/
@[expose, reducible] def emitEqz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w : WValTy) (x : Arg V w.toTy) (k : Arg V T.i32 → Expr V L rs) : Expr V L rs :=
  emitEqzFlag w x fun b => .let_ (.mk (.ofBool 32) (b, ())) fun r => k (.var r.1)

/-- Emit relational comparison `a op b` passing the `T.bool` flag directly to `k`. -/
@[expose, reducible] def emitRelOpFlag {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w : WValTy) (op : WRelOp) :
    Arg V w.toTy → Arg V w.toTy → (Arg V .bool → Expr V L rs) → Expr V L rs :=
  let cmp := WRelOp.casesOn op .eq .ne .slt .ult .sgt .ugt .sle .ule .sge .uge
  WValTy.casesOn (motive := fun w =>
      Arg V w.toTy → Arg V w.toTy → (Arg V .bool → Expr V L rs) → Expr V L rs) w
    (fun a b k => .let_ (.mk (.cmp cmp T.i32) (a, b, ())) fun cb => k (.var cb.1))
    (fun a b k => .let_ (.mk (.cmp cmp T.i64) (a, b, ())) fun cb => k (.var cb.1))

/-- Emit relational comparison `a op b` returning `Arg V T.i32` (`0` or `1`). -/
@[expose, reducible] def emitRelOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w : WValTy) (op : WRelOp) (a b : Arg V w.toTy) (k : Arg V T.i32 → Expr V L rs) :
    Expr V L rs :=
  emitRelOpFlag w op a b fun cb => .let_ (.mk (.ofBool 32) (cb, ())) fun r => k (.var r.1)

/-- If `instr` is an integer comparison (`.eqz` or `.relop`), lower it directly to a `T.bool`
flag and invoke `k flag stkAfter`; otherwise invoke `fallback ()`. -/
@[expose, reducible] def orCmpFlag {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (stk : List (SVal V))
    (k : Arg V .bool → List (SVal V) → Expr V L rs) (fallback : Unit → Expr V L rs) :
    WInstr → Expr V L rs
  | .eqz w =>
    List.casesOn stk trap fun v stk1 =>
      WValTy.casesOn (motive := fun _ => SVal V → Expr V L rs) w
        (fun v => SVal.casesOn v (fun x _ => emitEqzFlag .i32 x fun b => k b stk1) fun _ => trap)
        (fun v => SVal.casesOn v (fun _ _ => trap) fun x => emitEqzFlag .i64 x fun b => k b stk1) v
  | .relop w op =>
    match popExpectS w stk with
    | none => trap
    | some p1 =>
      match popExpectS w p1.2 with
      | none => trap
      | some p2 => emitRelOpFlag w op p2.1 p1.1 fun cb => k cb p2.2
  | _ => fallback ()

/-- Lower conditional branch target checking + `.jnz` given a condition flag generator. -/
@[expose, reducible] def emitBrIfBranch {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (fuel : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk1 : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
    (depth : Nat)
    (mkCond : (Arg V .bool → Expr V L (wasmRetSig ctx.retTys)) →
      Expr V L (wasmRetSig ctx.retTys))
    (k : WCont V L ctx.locTys ctx.retTys) : Expr V L (wasmRetSig ctx.retTys) :=
  match labs[depth]? with
  | none => mkTrapExpr ctx.retTys 1#32 fuel
  | some lbl =>
    match popArgsAux lbl.argTys stk1 with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some p =>
      mkCond fun taken =>
        .jnz taken
          (.jump lbl.lbl (fuel, tupAppend (tupMaskProject lbl.modMask ctx.locTys locs) p.1))
          (k fuel locs stk1 checked)

/-! ## Strict Checked-Mode Bounds Coalescing Helpers -/

/-- Clear `BndTarget.local_ idx` entries from an abstract target stack. -/
@[expose] def clearAStkLocal (idx : Nat) (stk : List (Option BndTarget)) :
    List (Option BndTarget) :=
  stk.map fun x =>
    Option.casesOn x none fun t =>
      BndTarget.casesOn t (fun j => if j == idx then none else some (.local_ j))
        fun c => some (.const c)

@[expose] def bndUpdate (target : BndTarget) (addr : Option BndTarget) (w : WMemWidth)
    (arg : WMemArg) (curMax : Nat) : Nat :=
  Option.casesOn addr curMax fun a =>
    BndTarget.casesOn target
      (fun i => BndTarget.casesOn a
        (fun j => if i == j then max curMax (arg.offset.toNat + w.bytes) else curMax)
        fun _ => curMax)
      (fun c0 => BndTarget.casesOn a (fun _ => curMax) fun c =>
        let tot := c.toNat + arg.offset.toNat + w.bytes
        if c0.toNat ≤ tot && tot - c0.toNat ≤ 2 ^ 32 + 8 then max curMax (tot - c0.toNat)
        else curMax)

/-- Pure straight-line lookahead for ascending checked-mode bounds coalescing on a `.load`:
scans up to `budget` non-branching, non-writing instructions in `rest` (stopping at any control
flow, call, bulk op, division/remainder, overwrite of `target`, or immediately after a single
`.store`) to compute the maximum `checkEnd ≤ 2^32 + 8` unconditionally required via `target`
before any observable side effect. -/
@[expose] def scanFutureMaxEnd (locTys : List WValTy) (target : BndTarget) :
    Nat → List (Option BndTarget) → List WInstr → Nat → Nat
  | 0, _, _, curMax => curMax
  | budget + 1, astk, instrs, curMax =>
    List.casesOn instrs curMax fun instr rest =>
      let locTgt (k : Nat) :=
        Option.casesOn locTys[k]? none fun t => WValTy.casesOn t (some (.local_ k)) none
      let hitsTgt (k : Nat) : Bool :=
        BndTarget.casesOn (motive := fun _ => Bool) target (fun i => i == k) fun _ => false
      let pop1PushNone (_ : Unit) := List.casesOn astk curMax fun _ astk1 =>
        scanFutureMaxEnd locTys target budget (none :: astk1) rest curMax
      let pop2PushNone (_ : Unit) := List.casesOn astk curMax fun _ s1 =>
        List.casesOn s1 curMax fun _ astk2 =>
          scanFutureMaxEnd locTys target budget (none :: astk2) rest curMax
      match instr with
      | .nop => scanFutureMaxEnd locTys target budget astk rest curMax
      | .drop =>
        List.casesOn astk curMax fun _ astk1 =>
          scanFutureMaxEnd locTys target budget astk1 rest curMax
      | .i32_const c =>
        scanFutureMaxEnd locTys target budget (some (.const c) :: astk) rest curMax
      | .i64_const _ | .global_get _ | .memory_size =>
        scanFutureMaxEnd locTys target budget (none :: astk) rest curMax
      | .local_get k => scanFutureMaxEnd locTys target budget (locTgt k :: astk) rest curMax
      | .local_set k =>
        if hitsTgt k = true then curMax
        else List.casesOn astk curMax fun _ astk1 =>
          scanFutureMaxEnd locTys target budget (clearAStkLocal k astk1) rest curMax
      | .local_tee k =>
        if hitsTgt k = true then curMax
        else List.casesOn astk curMax fun _ astk1 =>
          scanFutureMaxEnd locTys target budget (locTgt k :: clearAStkLocal k astk1) rest curMax
      | .eqz _ | .wrap_i64 | .extend_i32_s | .extend_i32_u => pop1PushNone ()
      | .unop w op => if w == .i32 && op == .extend32_s then curMax else pop1PushNone ()
      | .binop _ op =>
        WBinOp.casesOn (motive := fun _ => Unit → Nat) op
          pop2PushNone pop2PushNone pop2PushNone
          (fun _ => curMax) (fun _ => curMax) (fun _ => curMax) (fun _ => curMax)
          pop2PushNone pop2PushNone pop2PushNone pop2PushNone pop2PushNone pop2PushNone
          pop2PushNone pop2PushNone ()
      | .relop _ _ => pop2PushNone ()
      | .select =>
        List.casesOn astk curMax fun _ s1 =>
          List.casesOn s1 curMax fun _ s2 =>
            List.casesOn s2 curMax fun _ astk3 =>
              scanFutureMaxEnd locTys target budget (none :: astk3) rest curMax
      | .load resTy w signed arg =>
        if !validateLoad resTy w signed then curMax
        else List.casesOn astk curMax fun addr astk1 =>
          scanFutureMaxEnd locTys target budget (none :: astk1) rest
            (bndUpdate target addr w arg curMax)
      | .store srcTy w arg =>
        if !validateStore srcTy w then curMax
        else List.casesOn astk curMax fun _ s1 =>
          List.casesOn s1 curMax fun addr _ => bndUpdate target addr w arg curMax
      | _ => curMax

/-- Emit a strict checked-mode linear memory address computation for `.load` (`isLoad = true`)
or `.store` (`isLoad = false`), skipping the bounds check when `checked` already dominates the
access and otherwise running `emitMemBounds` (entry-snapshot fast-path + cold reload slow-path)
and updating `checked`. -/
@[expose] def emitMemAccess {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (vmCtx memBase memLen0 fuel : Arg V T.i64) (idx32 : Arg V T.i32) (orig : Option Nat)
    (stkAfter : List (SVal V)) (checked : CheckedBnd) (rest : List WInstr)
    (arg : WMemArg) (bytes : Nat) (isLoad : Bool)
    (kOk : Arg V T.i64 → CheckedBnd → Expr V L (wasmRetSig ctx.retTys)) :
    Expr V L (wasmRetSig ctx.retTys) :=
  let baseEnd := arg.offset.toNat + bytes
  Arg.casesOn idx32
    (fun v =>
      match orig with
      | none =>
        emitMemBounds ctx.retTys vmCtx memBase memLen0 fuel (.var v) arg baseEnd fun ptr =>
          kOk ptr checked
      | some i =>
        if baseEnd ≤ checked.lookupLocal i then
          emitMemAddrUnchecked memBase (.var v) arg fun ptr => kOk ptr checked
        else
          let checkEnd :=
            if isLoad then
              scanFutureMaxEnd ctx.locTys (.local_ i) 32 (none :: stkAfter.map SVal.bndTarget)
                rest baseEnd
            else baseEnd
          emitMemBounds ctx.retTys vmCtx memBase memLen0 fuel (.var v) arg checkEnd fun ptr =>
            kOk ptr (checked.recordLocal i checkEnd))
    (fun c =>
      let needConst := c.toNat + baseEnd
      if needConst ≤ checked.constMax then
        emitMemAddrUnchecked memBase (.imm c) arg fun ptr => kOk ptr checked
      else
        let checkEnd :=
          if isLoad then
            scanFutureMaxEnd ctx.locTys (.const c) 32 (none :: stkAfter.map SVal.bndTarget) rest
              baseEnd
          else baseEnd
        emitMemBounds ctx.retTys vmCtx memBase memLen0 fuel (.imm c) arg checkEnd fun ptr =>
          kOk ptr (checked.recordConst (c.toNat + checkEnd)))

/-! ## Non-Branching Instruction Emitter & Full `lowerSeq` -/

/-- Lower any single non-nested WebAssembly instruction (all instructions except `block`/`loop`/
`if_` and unconditional terminators). -/
@[expose] def lowerSimpleInstr {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (vmCtx memBase memLen0 auxBase fuel : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
    (rest : List WInstr) (instr : WInstr)
    (k : WCont V L ctx.locTys ctx.retTys) : Expr V L (wasmRetSig ctx.retTys) :=
  let trap : Expr V L (wasmRetSig ctx.retTys) := mkTrapExpr ctx.retTys 1#32 fuel
  match instr with
  | .nop => k fuel locs stk checked
  | .br_if depth => match pop32 stk with
    | none => trap
    | some p => emitBrIfBranch ctx fuel locs p.2 labs checked depth
        (fun kf => .let_ (.mk (.cmp .ne T.i32) (p.1, .imm 0#32, ())) fun t => kf (.var t.1)) k
  | .call fnIdx => match ctx.funcs[fnIdx]? with
    | none => trap
    | some callee => match ctx.types[callee.typeIdx]? with
      | none => trap
      | some ft => match popArgsAux ft.params stk with
        | none => trap
        | some p =>
          .let_ (.mk (.cmp .eq T.i64) (fuel, .imm 0#64, ())) fun outFuel =>
          .jnz (.var outFuel.1) (mkTrapExpr ctx.retTys 2#32 fuel)
            (.let_ (.mk (.sub T.i64) (fuel, .imm 1#64, ())) fun fuel' =>
            .call callee.name (as := wasmAbiParams ft) (bs := wasmAbiResults ft)
              (vmCtx, Arg.var fuel'.1, p.1) fun res =>
              let status : Arg V T.i32 := .var res.1
              let remFuel : Arg V T.i64 := .var res.2.1
              let retArgs := varsTup res.2.2
              .let_ (.mk (.cmp .eq T.i32) (status, .imm 0#32, ())) fun isOk =>
              .jnz (.var isOk.1)
                (k remFuel locs (pushArgsAux ft.results retArgs p.2) checked)
                (mkStatusTrapExpr ctx.retTys status remFuel))
  | .drop => match stk with | [] => trap | _ :: stk1 => k fuel locs stk1 checked
  | .select => match pop32 stk with
    | none => trap
    | some p => match p.2 with
      | [] => trap
      | v2 :: s2 => match s2 with
        | [] => trap
        | v1 :: stk3 => emitSelect trap p.1 v1 v2 fun res => k fuel locs (res :: stk3) checked
  | .local_get idx => match getLocal ctx.locTys locs idx with
    | none => trap | some v => k fuel locs (v :: stk) checked
  | .local_set idx => match stk with
    | [] => trap
    | v :: stk1 => match setLocal ctx.locTys locs idx v with
      | none => trap
      | some locs' => k fuel locs' (clearStkOrigin idx stk1) (checked.copyOnSet idx v.i32Origin)
  | .local_tee idx => match stk with
    | [] => trap
    | v :: stk1 => match setLocal ctx.locTys locs idx v with
      | none => trap
      | some locs' => k fuel locs' (setSValOrigin idx v :: clearStkOrigin idx stk1)
          (checked.copyOnSet idx v.i32Origin)
  | .global_get idx => match ctx.globals[idx]? with
    | none => trap
    | some g =>
      let gv := match g.ty with
        | .i32 => SVal.i32 (.imm (BitVec.ofNat 32 g.init.toNat)) none
        | .i64 => SVal.i64 (.imm g.init)
      k fuel locs (gv :: stk) checked
  | .load resTy width signed arg =>
    if ctx.hasMem && validateLoad resTy width signed then match pop32WithOrigin stk with
      | none => trap
      | some p =>
        emitMemAccess ctx vmCtx memBase memLen0 fuel p.1 p.2.1 p.2.2 checked rest arg width.bytes
          true fun ptr checked' => .load width.memTy ptr fun raw =>
            emitLoadCast trap resTy width signed raw fun v =>
              k fuel locs (SVal.ofArg resTy v :: p.2.2) checked'
    else trap
  | .store srcTy width arg =>
    if ctx.hasMem && validateStore srcTy width then match popExpectS srcTy stk with
      | none => trap
      | some p1 => match pop32WithOrigin p1.2 with
        | none => trap
        | some p2 =>
          emitMemAccess ctx vmCtx memBase memLen0 fuel p2.1 p2.2.1 p2.2.2 checked rest arg
            width.bytes false fun ptr checked' =>
            emitStoreCast trap srcTy width p1.1 fun memVal =>
              .store memVal ptr (k fuel locs p2.2.2 checked')
    else trap
  | .aux_load resTy arg =>
    if ctx.auxBytes > 0 then match pop32 stk with
      | none => trap
      | some p => emitAuxBounds ctx.retTys auxBase fuel ctx.auxBytes p.1 arg resTy.bytes fun ptr =>
          .load resTy.toTy ptr fun raw => k fuel locs (SVal.ofArg resTy (.var raw) :: p.2) checked
    else trap
  | .aux_store srcTy arg =>
    if ctx.auxBytes > 0 then match popExpectS srcTy stk with
      | none => trap
      | some p1 => match pop32 p1.2 with
        | none => trap
        | some p2 =>
          emitAuxBounds ctx.retTys auxBase fuel ctx.auxBytes p2.1 arg srcTy.bytes fun ptr =>
            .store (t := srcTy.toTy) p1.1 ptr (k fuel locs p2.2 checked)
    else trap
  | .memory_size =>
    if ctx.hasMem then emitMemSize vmCtx fun p32 => k fuel locs (.i32 p32 none :: stk) checked
    else trap
  | .memory_grow =>
    if ctx.hasMem then match pop32 stk with
      | none => trap
      | some p => emitMemGrow ctx.retTys ctx.memMaxBytes vmCtx memBase fuel p.1 fun fuel' res =>
          k fuel' locs (.i32 res none :: p.2) checked
    else trap
  | .memory_fill =>
    if ctx.hasMem then match pop32 stk with
      | none => trap
      | some p1 => match pop32 p1.2 with
        | none => trap
        | some p2 => match pop32 p2.2 with
          | none => trap
          | some p3 => emitMemFill ctx.retTys vmCtx memBase fuel p3.1 p2.1 p1.1 fun fuel' =>
              k fuel' locs p3.2 checked
    else trap
  | .memory_copy =>
    if ctx.hasMem then match pop32 stk with
      | none => trap
      | some p1 => match pop32 p1.2 with
        | none => trap
        | some p2 => match pop32 p2.2 with
          | none => trap
          | some p3 => emitMemCopy ctx.retTys vmCtx memBase fuel p3.1 p2.1 p1.1 fun fuel' =>
              k fuel' locs p3.2 checked
    else trap
  | .i32_const v => k fuel locs (.i32 (.imm v) none :: stk) checked
  | .i64_const v => k fuel locs (.i64 (.imm v) :: stk) checked
  | .eqz w => match stk with
    | [] => trap
    | v :: stk1 => WValTy.casesOn (motive := fun _ => SVal V → Expr V L (wasmRetSig ctx.retTys)) w
        (fun v => SVal.casesOn v (fun x _ => emitEqz .i32 x fun r =>
          k fuel locs (.i32 r none :: stk1) checked) fun _ => trap)
        (fun v => SVal.casesOn v (fun _ _ => trap)
          fun x => emitEqz .i64 x fun r => k fuel locs (.i32 r none :: stk1) checked) v
  | .unop w op => match popExpectS w stk with
    | none => trap
    | some p => emitUnOp ctx.retTys fuel w op p.1 fun r =>
        k fuel locs (SVal.ofArg w r :: p.2) checked
  | .binop w op => match popExpectS w stk with
    | none => trap
    | some p1 => match popExpectS w p1.2 with
      | none => trap
      | some p2 => emitBinOp ctx.retTys fuel w op p2.1 p1.1 fun r =>
          k fuel locs (SVal.ofArg w r :: p2.2) checked
  | .relop w op => match popExpectS w stk with
    | none => trap
    | some p1 => match popExpectS w p1.2 with
      | none => trap
      | some p2 => emitRelOp w op p2.1 p1.1 fun r => k fuel locs (.i32 r none :: p2.2) checked
  | .wrap_i64 => match pop64 stk with
    | none => trap
    | some p => .let_ (.mk (.trunc 64 32) (p.1, ())) fun r =>
        k fuel locs (.i32 (.var r.1) none :: p.2) checked
  | .extend_i32_s => match pop32 stk with
    | none => trap
    | some p => .let_ (.mk (.sext 32 64) (p.1, ())) fun r =>
        k fuel locs (.i64 (.var r.1) :: p.2) checked
  | .extend_i32_u => match pop32 stk with
    | none => trap
    | some p => .let_ (.mk (.zext 32 64) (p.1, ())) fun r =>
        k fuel locs (.i64 (.var r.1) :: p.2) checked
  | _ => trap

/-- Join wrapper for `block`/`loop`/`if_` structured control flow, threading only locals in
`modMask` through the join label signature while keeping unmodified outer locals bound directly. -/
@[expose, reducible] def lowerGroupJoin {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (ft : WFuncTy) (modMask : List Bool) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stkAfter : List (SVal V)) (checked : CheckedBnd)
    (body : WLabel V L ctx.locTys → WCont V L ctx.locTys ctx.retTys →
      Expr V L (wasmRetSig ctx.retTys))
    (after : WCont V L ctx.locTys ctx.retTys) : Expr V L (wasmRetSig ctx.retTys) :=
  let modLocTys := maskedLocTys modMask ctx.locTys
  .group (sig := [labelSig modLocTys ft.results])
    (fun _ =>
      .cons (fun xs =>
        let sp := tupSplit (varsTup xs.2)
        let locs' := tupMaskMerge modMask ctx.locTys locs sp.1
        after (.var xs.1) locs'
          (pushArgsAux ft.results sp.2 (clearStkOriginMask modMask stkAfter))
          (checked.filterMask modMask)) .nil)
    (fun jLbl =>
      let lbl' : WLabel V L ctx.locTys := ⟨ft.results, modMask, jLbl.1⟩
      body lbl' fun fuelEnd locsEnd stkEnd _ =>
        match popArgsAux ft.results stkEnd with
        | none => mkTrapExpr ctx.retTys 1#32 fuelEnd
        | some p =>
          .jump jLbl.1 (fuelEnd, tupAppend (tupMaskProject modMask ctx.locTys locsEnd) p.1))

/-- Shared structured `if_` lowering after block type resolution and condition extraction. -/
@[expose, reducible] def lowerResolvedIf {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (fuel : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk1 : List (SVal V)) (checked : CheckedBnd) (ft : WFuncTy) (thenBody elseBody : List WInstr)
    (mkCond : (Arg V .bool → Expr V L (wasmRetSig ctx.retTys)) →
      Expr V L (wasmRetSig ctx.retTys))
    (brThen brElse : WLabel V L ctx.locTys → List (SVal V) → WCont V L ctx.locTys ctx.retTys →
      Expr V L (wasmRetSig ctx.retTys))
    (after : WCont V L ctx.locTys ctx.retTys) : Expr V L (wasmRetSig ctx.retTys) :=
  match popArgsAux ft.params stk1 with
  | none => mkTrapExpr ctx.retTys 1#32 fuel
  | some p =>
    let modMask :=
      writtenSeq ctx.locTys.length (writtenLocals ctx.locTys.length thenBody) elseBody
    lowerGroupJoin ctx ft modMask locs p.2 checked
      (fun lbl' fall =>
        let initStk := pushArgsAux ft.params p.1 []
        mkCond fun isTrue => .jnz isTrue (brThen lbl' initStk fall) (brElse lbl' initStk fall))
      after

theorem sizeOf_if_tail (bt : WBlockTy) (t e r : List WInstr) :
    sizeOf t < sizeOf (WInstr.if_ bt t e :: r) ∧
    sizeOf e < sizeOf (WInstr.if_ bt t e :: r) ∧
    sizeOf r < sizeOf (WInstr.if_ bt t e :: r) := by simp +arith

theorem sizeOf_cons_tail (i : WInstr) (r : List WInstr) :
    sizeOf r < sizeOf (i :: r) := by simp +arith

abbrev WSeqGo (V : Ty → Type) (L : List Ty → Type) (ctx : WLowerCtx) :=
  Arg V T.i64 → Tup (Arg V) (ctx.locTys.map WValTy.toTy) → List (SVal V) →
  List (WLabel V L ctx.locTys) → CheckedBnd → WCont V L ctx.locTys ctx.retTys →
  Expr V L (wasmRetSig ctx.retTys)

@[expose, reducible] def lowerSeqFused {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (vmCtx memBase memLen0 auxBase fuel : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
    (i : WInstr) (rest : List WInstr) (k : WCont V L ctx.locTys ctx.retTys)
    (go : (b : List WInstr) → sizeOf b ≤ sizeOf rest → WSeqGo V L ctx) :
    Expr V L (wasmRetSig ctx.retTys) :=
  let fallback : Unit → Expr V L (wasmRetSig ctx.retTys) := fun () =>
    lowerSimpleInstr ctx vmCtx memBase memLen0 auxBase fuel locs stk labs checked rest i
      fun f' l' s' c' => go rest (Nat.le_refl _) f' l' s' labs c' k
  if ctx.locTys.length ≤ 32 then
    let trap : Expr V L (wasmRetSig ctx.retTys) := mkTrapExpr ctx.retTys 1#32 fuel
    match rest with
    | .br_if depth :: rest' =>
      orCmpFlag trap stk (fun cf s1 => emitBrIfBranch ctx fuel locs s1 labs checked depth
        (fun kf => kf cf) fun f' l' s' c' =>
          go rest' (Nat.le_of_lt (sizeOf_cons_tail _ _)) f' l' s' labs c' k) fallback i
    | .select :: rest' =>
      orCmpFlag trap stk (fun cf s1 =>
        match s1 with
        | [] => trap
        | v2 :: s2 => match s2 with
          | [] => trap
          | v1 :: stk3 => emitSelectFlag trap cf v1 v2 fun r =>
              go rest' (Nat.le_of_lt (sizeOf_cons_tail _ _)) fuel locs (r :: stk3) labs checked k)
        fallback i
    | .if_ bt t e :: rest' =>
      orCmpFlag trap stk (fun cf s1 =>
        match bt.resolve ctx.types with
        | none => trap
        | some ft =>
          lowerResolvedIf ctx fuel locs s1 checked ft t e (fun kf => kf cf)
            (fun lbl' initStk fall =>
              go t (Nat.le_of_lt (sizeOf_if_tail bt t e rest').1) fuel locs initStk (lbl' :: labs)
                checked fall)
            (fun lbl' initStk fall =>
              go e (Nat.le_of_lt (sizeOf_if_tail bt t e rest').2.1) fuel locs initStk (lbl' :: labs)
                checked fall)
            (fun f' l' s' c' =>
              go rest' (Nat.le_of_lt (sizeOf_if_tail bt t e rest').2.2) f' l' s' labs c' k))
        fallback i
    | _ => fallback ()
  else fallback ()

set_option backward.match.sparseCases true in
/-- Lower a WebAssembly instruction sequence using `Expr.group` for structured control flow
(`block`, `loop`, `if_`), trapping on invalid/out-of-bounds operations without ever emitting `.hlt`.
-/
@[expose] def lowerSeq {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (vmCtx memBase memLen0 auxBase fuel : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd) :
    (instrs : List WInstr) → WCont V L ctx.locTys ctx.retTys → Expr V L (wasmRetSig ctx.retTys)
  | [], k => k fuel locs stk checked
  | .unreachable :: _, _ => mkTrapExpr ctx.retTys 1#32 fuel
  | .br depth :: _, _ => match labs[depth]? with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some lbl => match popArgsAux lbl.argTys stk with
      | none => mkTrapExpr ctx.retTys 1#32 fuel
      | some p => .jump lbl.lbl (fuel, tupAppend (tupMaskProject lbl.modMask ctx.locTys locs) p.1)
  | .br_table targets defTarget :: _, _ => match pop32 stk with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some p => match labs[defTarget]? with
      | none => mkTrapExpr ctx.retTys 1#32 fuel
      | some defLbl => match popArgsAux defLbl.argTys p.2 with
        | none => mkTrapExpr ctx.retTys 1#32 fuel
        | some pb => emitBrTable ctx.locTys ctx.retTys labs locs fuel p.1 defLbl pb.1 0 targets
  | .return_ :: _, _ => match popArgsAux ctx.retTys stk with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some p => .ret (.imm 0#32, fuel, p.1)
  | .block bt body :: rest, k => match bt.resolve ctx.types with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some ft => match popArgsAux ft.params stk with
      | none => mkTrapExpr ctx.retTys 1#32 fuel
      | some p =>
        let modMask := writtenLocals ctx.locTys.length body
        lowerGroupJoin ctx ft modMask locs p.2 checked
          (fun lbl' fall => lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs
            (pushArgsAux ft.params p.1 []) (lbl' :: labs) checked body fall)
          (fun f' l' s' c' => lowerSeq ctx vmCtx memBase memLen0 auxBase f' l' s' labs c' rest k)
  | .loop bt body :: rest, k => match bt.resolve ctx.types with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some ft => match popArgsAux ft.params stk with
      | none => mkTrapExpr ctx.retTys 1#32 fuel
      | some p =>
        let modMask := writtenLocals ctx.locTys.length body
        let modLocTys := maskedLocTys modMask ctx.locTys
        let checkedLoop := checked.filterMask modMask
        lowerGroupJoin ctx ft modMask locs p.2 checked
          (fun _ fall => .group (sig := [labelSig modLocTys ft.params])
            (fun lHdr => .cons (fun xs =>
              let fHdr : Arg V T.i64 := .var xs.1
              let sp := tupSplit (varsTup xs.2)
              let locsHdr := tupMaskMerge modMask ctx.locTys locs sp.1
              .let_ (.mk (.cmp .eq T.i64) (fHdr, .imm 0#64, ())) fun isZ =>
              .jnz (.var isZ.1) (mkTrapExpr ctx.retTys 2#32 fHdr)
                (.let_ (.mk (.sub T.i64) (fHdr, .imm 1#64, ())) fun fNext =>
                  let lbl' : WLabel V L ctx.locTys := ⟨ft.params, modMask, lHdr.1⟩
                  lowerSeq ctx vmCtx memBase memLen0 auxBase (.var fNext.1) locsHdr
                    (pushArgsAux ft.params sp.2 []) (lbl' :: labs) checkedLoop body fall)) .nil)
            (fun lHdr =>
              .jump lHdr.1 (fuel, tupAppend (tupMaskProject modMask ctx.locTys locs) p.1)))
          (fun f' l' s' c' => lowerSeq ctx vmCtx memBase memLen0 auxBase f' l' s' labs c' rest k)
  | .if_ bt thenBody elseBody :: rest, k => match bt.resolve ctx.types with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some ft => match pop32 stk with
      | none => mkTrapExpr ctx.retTys 1#32 fuel
      | some p =>
        lowerResolvedIf ctx fuel locs p.2 checked ft thenBody elseBody
          (fun kf => .let_ (.mk (.cmp .ne T.i32) (p.1, .imm 0#32, ())) fun t => kf (.var t.1))
          (fun lbl' initStk fall => lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs initStk
            (lbl' :: labs) checked thenBody fall)
          (fun lbl' initStk fall => lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs initStk
            (lbl' :: labs) checked elseBody fall)
          (fun f' l' s' c' => lowerSeq ctx vmCtx memBase memLen0 auxBase f' l' s' labs c' rest k)
  | i :: rest, k =>
    lowerSeqFused ctx vmCtx memBase memLen0 auxBase fuel locs stk labs checked i rest k
      fun b hb f' l' s' lb' c' k' =>
        have : sizeOf b < sizeOf (i :: rest) := Nat.lt_of_le_of_lt hb (sizeOf_cons_tail i rest)
        lowerSeq ctx vmCtx memBase memLen0 auxBase f' l' s' lb' c' b k'
termination_by instrs _ => sizeOf instrs
decreasing_by all_goals simp_wf; simp +arith at *; try omega

/-- Whether an instruction is handled by a dedicated control/structural arm in `lowerSeq`. -/
@[expose, reducible] def isCtrlInstr : WInstr → Bool
  | .unreachable | .br _ | .br_table _ _ | .return_ | .block _ _ | .loop _ _ | .if_ _ _ _ => true
  | _ => false

private theorem lowerSeq_nonctrl_arm {V : Ty → Type} {L : List Ty → Type} {α : Type}
    (ctx : WLowerCtx) (i : WInstr) (hi : isCtrlInstr i = false) (rest : List WInstr)
    (k : WCont V L ctx.locTys ctx.retTys) (a0 : WCont V L ctx.locTys ctx.retTys → α)
    (a1 a4 : List WInstr → WCont V L ctx.locTys ctx.retTys → α)
    (a2 : Nat → List WInstr → WCont V L ctx.locTys ctx.retTys → α)
    (a3 : List Nat → Nat → List WInstr → WCont V L ctx.locTys ctx.retTys → α)
    (a5 a6 : WBlockTy → List WInstr → List WInstr → WCont V L ctx.locTys ctx.retTys → α)
    (a7 : WBlockTy → List WInstr → List WInstr → List WInstr → WCont V L ctx.locTys ctx.retTys → α)
    (a8 : WInstr → List WInstr → WCont V L ctx.locTys ctx.retTys → α) :
    lowerSeq.match_3 ctx (fun _ _ => α) (i :: rest) k a0 a1 a2 a3 a4 a5 a6 a7 a8 = a8 i rest k := by
  cases i <;> first | contradiction | rfl

private theorem lowerSeqFused_match_eq {V : Ty → Type} {L : List Ty → Type} {α : Type}
    (ctx : WLowerCtx) (rest : List WInstr) (f : List WInstr → WSeqGo V L ctx) (fb : α)
    (fBrIf : Nat → List WInstr → WSeqGo V L ctx → α) (fSel : List WInstr → WSeqGo V L ctx → α)
    (fIf : WBlockTy → (t e r' : List WInstr) →
      WSeqGo V L ctx → WSeqGo V L ctx → WSeqGo V L ctx → α) :
    lowerSeqFused.match_1 ctx (fun _ _ => α) rest (fun b _ => f b)
      (fun d r' go => fBrIf d r' (go r' (Nat.le_of_lt (sizeOf_cons_tail _ _))))
      (fun r' go => fSel r' (go r' (Nat.le_of_lt (sizeOf_cons_tail _ _))))
      (fun bt t e r' go => fIf bt t e r' (go t (Nat.le_of_lt (sizeOf_if_tail bt t e r').1))
        (go e (Nat.le_of_lt (sizeOf_if_tail bt t e r').2.1))
        (go r' (Nat.le_of_lt (sizeOf_if_tail bt t e r').2.2))) (fun _ _ => fb) =
    match rest with
    | .br_if d :: r' => fBrIf d r' (f r') | .select :: r' => fSel r' (f r')
    | .if_ bt t e :: r' => fIf bt t e r' (f t) (f e) (f r') | _ => fb := by
  cases rest with | nil => rfl | cons n _ => cases n <;> rfl

/-- Exact one-step unfolding of `lowerSeq` on any non-control instruction `i`, avoiding
recursive unfolding of the continuation `lowerSeq ... rest`. -/
theorem lowerSeq_simple_step {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (vmCtx memBase memLen0 auxBase fuel : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
    (i : WInstr) (hi : isCtrlInstr i = false) (rest : List WInstr)
    (k : WCont V L ctx.locTys ctx.retTys) :
    lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs stk labs checked (i :: rest) k =
      let fallback : Unit → Expr V L (wasmRetSig ctx.retTys) := fun () =>
        lowerSimpleInstr ctx vmCtx memBase memLen0 auxBase fuel locs stk labs checked rest i
          fun f' l' s' c' => lowerSeq ctx vmCtx memBase memLen0 auxBase f' l' s' labs c' rest k
      if ctx.locTys.length ≤ 32 then
        let trap : Expr V L (wasmRetSig ctx.retTys) := mkTrapExpr ctx.retTys 1#32 fuel
        match rest with
        | .br_if depth :: rest' =>
          orCmpFlag trap stk (fun cf s1 => emitBrIfBranch ctx fuel locs s1 labs checked depth
            (fun kf => kf cf) fun f' l' s' c' =>
              lowerSeq ctx vmCtx memBase memLen0 auxBase f' l' s' labs c' rest' k) fallback i
        | .select :: rest' =>
          orCmpFlag trap stk (fun cf s1 => match s1 with
            | [] => trap
            | v2 :: s2 => match s2 with
              | [] => trap
              | v1 :: stk3 => emitSelectFlag trap cf v1 v2 fun res =>
                  lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs (res :: stk3) labs checked
                    rest' k) fallback i
        | .if_ bt t e :: rest' =>
          orCmpFlag trap stk (fun cf s1 => match bt.resolve ctx.types with
            | none => trap
            | some ft => lowerResolvedIf ctx fuel locs s1 checked ft t e (fun kf => kf cf)
                (fun lbl' initStk fall => lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs
                  initStk (lbl' :: labs) checked t fall)
                (fun lbl' initStk fall => lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs
                  initStk (lbl' :: labs) checked e fall)
                (fun f' l' s' c' =>
                  lowerSeq ctx vmCtx memBase memLen0 auxBase f' l' s' labs c' rest' k)) fallback i
        | _ => fallback ()
      else fallback () := by
  let trap : Expr V L (wasmRetSig ctx.retTys) := mkTrapExpr ctx.retTys 1#32 fuel
  rw [lowerSeq.eq_def]
  change lowerSeq.match_3 ctx _ (i :: rest) k _ _ _ _ _ _ _ _ _ = _
  rw [lowerSeq_nonctrl_arm ctx i hi rest k]
  dsimp only [lowerSeqFused]
  exact congrArg (fun x => if ctx.locTys.length ≤ 32 then x else _)
    (lowerSeqFused_match_eq ctx rest
      (fun b f' l' s' lb' c' k' => lowerSeq ctx vmCtx memBase memLen0 auxBase f' l' s' lb' c' b k')
      _ (fun depth _ gr => orCmpFlag trap stk (fun cf s1 =>
        emitBrIfBranch ctx fuel locs s1 labs checked depth (fun kf => kf cf)
          fun f' l' s' c' => gr f' l' s' labs c' k) _ i)
      (fun _ gr => orCmpFlag trap stk (fun cf s1 => match s1 with
        | [] => trap
        | v2 :: s2 => match s2 with
          | [] => trap
          | v1 :: stk3 => emitSelectFlag trap cf v1 v2 fun res =>
              gr fuel locs (res :: stk3) labs checked k) _ i)
      (fun bt t e _ gt ge gr => orCmpFlag trap stk (fun cf s1 => match bt.resolve ctx.types with
        | none => trap
        | some ft => lowerResolvedIf ctx fuel locs s1 checked ft t e (fun kf => kf cf)
            (fun lbl' initStk fall => gt fuel locs initStk (lbl' :: labs) checked fall)
            (fun lbl' initStk fall => ge fuel locs initStk (lbl' :: labs) checked fall)
            (fun f' l' s' c' => gr f' l' s' labs c' k)) _ i))

/-! ## Module & Function Lowering Entry Points -/

/-- Function body lowering core after `memBase`, `memLen0`, and `auxBase` have been established at
function entry. -/
@[expose, reducible] def lowerFuncBodyCore {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (vmCtx mb ml0 ab fuel : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (body : List WInstr) : Expr V L (wasmRetSig ctx.retTys) :=
  .group (sig := [labelSig [] ctx.retTys])
    (fun _ =>
      .cons (fun rxs =>
        .ret (.imm 0#32, .var rxs.1, varsTup rxs.2)) .nil)
    (fun jRet =>
      let retLbl : WLabel V L ctx.locTys := ⟨ctx.retTys, [], jRet.1⟩
      lowerSeq ctx vmCtx mb ml0 ab fuel locs [] [retLbl] CheckedBnd.empty body fun
          fuelEnd _ stkEnd _ =>
        match popArgsAux ctx.retTys stkEnd with
        | none => mkTrapExpr ctx.retTys 1#32 fuelEnd
        | some p => .ret (.imm 0#32, fuelEnd, p.1))

/-- Lower a single WebAssembly function `f` in module `m` into a closed `Func`. -/
@[expose] def lowerFuncBody (m : WModule) (f : WFunc) (ft : WFuncTy) :
    Func (wasmAbiParams ft) (wasmAbiResults ft) :=
  fun V _ xs =>
    let vmCtx : Arg V T.i64 := .var xs.1
    let fuel : Arg V T.i64 := .var xs.2.1
    let locs := appendZeroLocals ft.params f.locals (varsTup xs.2.2)
    let ctx : WLowerCtx :=
      { types := m.types, funcs := m.funcs, hasMem := m.memory.isSome,
        memMaxBytes := (m.memory.map WMemSpec.maxBytes).getD 0#64,
        globals := m.globals, locTys := ft.params ++ f.locals, retTys := ft.results,
        auxBytes := m.auxBytes }
    withAuxBase ctx vmCtx fun ab =>
      if ctx.hasMem then
        .load T.i64 vmCtx fun mb =>
          emitLoadMemLen vmCtx fun ml0 =>
            lowerFuncBodyCore ctx vmCtx (.var mb) ml0 ab fuel locs f.body
      else
        lowerFuncBodyCore ctx vmCtx (.imm 0#64) (.imm 0#64) ab fuel locs f.body

/-- Lower a `WFunc` to a named `LeanQbe.T.Fn`. -/
@[expose] def lowerFn (m : WModule) (f : WFunc) : Fn :=
  let ft := (m.types[f.typeIdx]?).getD {}
  { name := f.name
    as := wasmAbiParams ft
    rs := wasmAbiResults ft
    body := lowerFuncBody m f ft }

/-- Lower a `WModule` into a `LeanQbe.T.Module` (with zero external symbols). -/
@[expose] def lowerModule (m : WModule) : Module :=
  { fns := m.funcs.map (lowerFn m), externs := [] }

end LeanQbe.T.Wasm
