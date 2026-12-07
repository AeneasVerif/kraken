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
@[expose] def emitPopcnt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (w : WValTy)
    (x : Arg V w.toTy) (k : Arg V w.toTy → Expr V L rs) : Expr V L rs :=
  match w with
  | .i32 => emitPopcntCore 32
      0x55555555#32 0x33333333#32 0x0F0F0F0F#32 0x01010101#32 24#32 x k
  | .i64 => emitPopcntCore 64
      0x5555555555555555#64 0x3333333333333333#64 0x0F0F0F0F0F0F0F0F#64
      0x0101010101010101#64 56#64 x k

/-- Emit unary operation `op` on `x : Arg V w.toTy`. -/
@[expose] def emitUnOp {V : Ty → Type} {L : List Ty → Type} (retTys : List WValTy)
    (fuel : Arg V T.i64) (w : WValTy) (op : WUnOp) (x : Arg V w.toTy)
    (k : Arg V w.toTy → Expr V L (wasmRetSig retTys)) : Expr V L (wasmRetSig retTys) :=
  match w, op with
  | .i32, .clz => .let_ (.mk (.clz 32) (x, ())) fun r => k (.var r.1)
  | .i64, .clz => .let_ (.mk (.clz 64) (x, ())) fun r => k (.var r.1)
  | .i32, .ctz => .let_ (.mk (.ctz 32) (x, ())) fun r => k (.var r.1)
  | .i64, .ctz => .let_ (.mk (.ctz 64) (x, ())) fun r => k (.var r.1)
  | .i32, .popcnt => emitPopcnt .i32 x k
  | .i64, .popcnt => emitPopcnt .i64 x k
  | .i32, .extend8_s =>
    .let_ (.mk (.trunc 32 8) (x, ())) fun b =>
    .let_ (.mk (.sext 8 32) (.var b.1, ())) fun r => k (.var r.1)
  | .i64, .extend8_s =>
    .let_ (.mk (.trunc 64 8) (x, ())) fun b =>
    .let_ (.mk (.sext 8 64) (.var b.1, ())) fun r => k (.var r.1)
  | .i32, .extend16_s =>
    .let_ (.mk (.trunc 32 16) (x, ())) fun b =>
    .let_ (.mk (.sext 16 32) (.var b.1, ())) fun r => k (.var r.1)
  | .i64, .extend16_s =>
    .let_ (.mk (.trunc 64 16) (x, ())) fun b =>
    .let_ (.mk (.sext 16 64) (.var b.1, ())) fun r => k (.var r.1)
  | .i64, .extend32_s =>
    .let_ (.mk (.trunc 64 32) (x, ())) fun b =>
    .let_ (.mk (.sext 32 64) (.var b.1, ())) fun r => k (.var r.1)
  | .i32, .extend32_s => mkTrapExpr retTys 1#32 fuel

/-- Map WebAssembly relational operator to `LeanQbe.T.CmpOp`. -/
@[expose, reducible] def lowerRelOp : WRelOp → CmpOp
  | .eq => .eq
  | .ne => .ne
  | .lt_s => .slt
  | .lt_u => .ult
  | .gt_s => .sgt
  | .gt_u => .ugt
  | .le_s => .sle
  | .le_u => .ule
  | .ge_s => .sge
  | .ge_u => .uge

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
  let emitPure (mkCode : (t : Ty) → OpCode [t, t] [t]) : Expr V L (wasmRetSig retTys) :=
    match w with
    | .i32 => Expr.let_ (.mk (mkCode T.i32) (a, b, ())) fun r => k (.var r.1)
    | .i64 => Expr.let_ (.mk (mkCode T.i64) (a, b, ())) fun r => k (.var r.1)
  let emitDiv (signed trapOvf : Bool) (mkCode : (n : Nat) → OpCode [.bits n, .bits n] [.bits n]) :=
    match w with
    | .i32 =>
      emitDivRemCore retTys fuel 32 0x80000000#32 0xFFFFFFFF#32 signed trapOvf (mkCode 32) a b k
    | .i64 => emitDivRemCore retTys fuel 64 0x8000000000000000#64 0xFFFFFFFFFFFFFFFF#64
        signed trapOvf (mkCode 64) a b k
  match op with
  | .add => emitPure OpCode.add
  | .sub => emitPure OpCode.sub
  | .mul => emitPure OpCode.mul
  | .and => emitPure OpCode.and
  | .or => emitPure OpCode.or
  | .xor => emitPure OpCode.xor
  | .shl => emitPure OpCode.shl
  | .shr_u => emitPure OpCode.lshr
  | .shr_s => emitPure OpCode.ashr
  | .rotl => emitPure OpCode.rotl
  | .rotr => emitPure OpCode.rotr
  | .div_u => emitDiv false false OpCode.udiv
  | .rem_u => emitDiv false false OpCode.urem
  | .div_s => emitDiv true true OpCode.sdiv
  | .rem_s => emitDiv true false OpCode.srem

/-- Extend/convert raw loaded memory cell `raw` into `resTy.toTy` (returns `trap` if invalid). -/
@[expose] def emitLoadCast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (resTy : WValTy) (width : WMemWidth) (signed : Bool)
    (raw : V width.memTy) (k : Arg V resTy.toTy → Expr V L rs) : Expr V L rs :=
  match resTy, width, signed with
  | .i32, .w32, false => k (.var raw)
  | .i32, .w32, true => trap
  | .i64, .w64, false => k (.var raw)
  | .i64, .w64, true => trap
  | .i32, .w8, false => .let_ (.mk (.zext 8 32) (.var raw, ())) fun r => k (.var r.1)
  | .i32, .w8, true => .let_ (.mk (.sext 8 32) (.var raw, ())) fun r => k (.var r.1)
  | .i32, .w16, false => .let_ (.mk (.zext 16 32) (.var raw, ())) fun r => k (.var r.1)
  | .i32, .w16, true => .let_ (.mk (.sext 16 32) (.var raw, ())) fun r => k (.var r.1)
  | .i64, .w8, false => .let_ (.mk (.zext 8 64) (.var raw, ())) fun r => k (.var r.1)
  | .i64, .w8, true => .let_ (.mk (.sext 8 64) (.var raw, ())) fun r => k (.var r.1)
  | .i64, .w16, false => .let_ (.mk (.zext 16 64) (.var raw, ())) fun r => k (.var r.1)
  | .i64, .w16, true => .let_ (.mk (.sext 16 64) (.var raw, ())) fun r => k (.var r.1)
  | .i64, .w32, false => .let_ (.mk (.zext 32 64) (.var raw, ())) fun r => k (.var r.1)
  | .i64, .w32, true => .let_ (.mk (.sext 32 64) (.var raw, ())) fun r => k (.var r.1)
  | .i32, .w64, _ => trap

/-- Narrow `val : Arg V srcTy.toTy` to `Arg V width.memTy` for memory store. -/
@[expose] def emitStoreCast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (srcTy : WValTy) (width : WMemWidth) (val : Arg V srcTy.toTy)
    (k : Arg V width.memTy → Expr V L rs) : Expr V L rs :=
  match srcTy, width with
  | .i32, .w32 => k val
  | .i64, .w64 => k val
  | .i32, .w8 => .let_ (.mk (.trunc 32 8) (val, ())) fun r => k (.var r.1)
  | .i32, .w16 => .let_ (.mk (.trunc 32 16) (val, ())) fun r => k (.var r.1)
  | .i64, .w8 => .let_ (.mk (.trunc 64 8) (val, ())) fun r => k (.var r.1)
  | .i64, .w16 => .let_ (.mk (.trunc 64 16) (val, ())) fun r => k (.var r.1)
  | .i64, .w32 => .let_ (.mk (.trunc 64 32) (val, ())) fun r => k (.var r.1)
  | .i32, .w64 => trap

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
    match labs[t]? with
    | none => mkTrapExpr retTys 1#32 fuel
    | some lbl =>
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
  match v1, v2 with
  | .i32 a _, .i32 b _ =>
    .let_ (.mk (.select T.i32) (c, a, b, ())) fun res => k (.i32 (.var res.1) none)
  | .i64 a, .i64 b =>
    .let_ (.mk (.select T.i64) (c, a, b, ())) fun res => k (.i64 (.var res.1))
  | _, _ => trap

/-- Select between two identically typed stack values (`v1` if `c ≠ 0`, else `v2`). -/
@[expose, reducible] def emitSelect {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (c : Arg V T.i32) (v1 v2 : SVal V) (k : SVal V → Expr V L rs) :
    Expr V L rs :=
  match v1, v2 with
  | .i32 _ _, .i32 _ _ | .i64 _, .i64 _ =>
    .let_ (.mk (.cmp .ne T.i32) (c, .imm 0#32, ())) fun selB =>
    emitSelectFlag trap (.var selB.1) v1 v2 k
  | _, _ => trap

/-- Emit zero comparison `x == 0` passing the `T.bool` flag directly to `k`. -/
@[expose, reducible] def emitEqzFlag {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w : WValTy) (x : Arg V w.toTy) (k : Arg V .bool → Expr V L rs) : Expr V L rs :=
  match w with
  | .i32 => .let_ (.mk (.cmp .eq T.i32) (x, .imm 0#32, ())) fun b => k (.var b.1)
  | .i64 => .let_ (.mk (.cmp .eq T.i64) (x, .imm 0#64, ())) fun b => k (.var b.1)

/-- Emit zero comparison `x == 0` returning `Arg V T.i32` (`0` or `1`). -/
@[expose, reducible] def emitEqz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w : WValTy) (x : Arg V w.toTy) (k : Arg V T.i32 → Expr V L rs) : Expr V L rs :=
  emitEqzFlag w x fun b => .let_ (.mk (.ofBool 32) (b, ())) fun r => k (.var r.1)

/-- Emit relational comparison `a op b` passing the `T.bool` flag directly to `k`. -/
@[expose, reducible] def emitRelOpFlag {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w : WValTy) (op : WRelOp) (a b : Arg V w.toTy) (k : Arg V .bool → Expr V L rs) :
    Expr V L rs :=
  let cmp := lowerRelOp op
  match w with
  | .i32 => .let_ (.mk (.cmp cmp T.i32) (a, b, ())) fun cb => k (.var cb.1)
  | .i64 => .let_ (.mk (.cmp cmp T.i64) (a, b, ())) fun cb => k (.var cb.1)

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
    match w, stk with
    | .i32, .i32 x _ :: stk1 => emitEqzFlag .i32 x fun b => k b stk1
    | .i64, .i64 x :: stk1 => emitEqzFlag .i64 x fun b => k b stk1
    | _, _ => trap
  | .relop w op =>
    match popExpectS w stk with
    | some (b, stk1) =>
      match popExpectS w stk1 with
      | some (a, stk2) => emitRelOpFlag w op a b fun cb => k cb stk2
      | none => trap
    | none => trap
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
  | some lbl =>
    match popArgsAux lbl.argTys stk1 with
    | some (brArgs, _) =>
      mkCond fun taken =>
        .jnz taken
          (.jump lbl.lbl (fuel, tupAppend (tupMaskProject lbl.modMask ctx.locTys locs) brArgs))
          (k fuel locs stk1 checked)
    | none => mkTrapExpr ctx.retTys 1#32 fuel
  | none => mkTrapExpr ctx.retTys 1#32 fuel

/-! ## Strict Checked-Mode Bounds Coalescing Helpers -/

/-- Clear `BndTarget.local_ idx` entries from an abstract target stack. -/
@[expose] def clearAStkLocal (idx : Nat) : List (Option BndTarget) → List (Option BndTarget)
  | [] => []
  | some (.local_ j) :: rest =>
    (if j == idx then none else some (.local_ j)) :: clearAStkLocal idx rest
  | x :: rest => x :: clearAStkLocal idx rest

/-- Pure straight-line lookahead for ascending checked-mode bounds coalescing on a `.load`:
scans up to `budget` non-branching, non-writing instructions in `rest` (stopping at any control
flow, call, bulk op, division/remainder, overwrite of `target`, or immediately after a single
`.store`) to compute the maximum `checkEnd ≤ 2^32 + 8` unconditionally required via `target`
before any observable side effect. -/
@[expose] def scanFutureMaxEnd (locTys : List WValTy) (target : BndTarget) :
    Nat → List (Option BndTarget) → List WInstr → Nat → Nat
  | 0, _, _, curMax => curMax
  | _, _, [], curMax => curMax
  | budget + 1, astk, instr :: rest, curMax =>
    match instr with
    | .nop => scanFutureMaxEnd locTys target budget astk rest curMax
    | .drop =>
      match astk with
      | _ :: astk1 => scanFutureMaxEnd locTys target budget astk1 rest curMax
      | [] => curMax
    | .i32_const c =>
      scanFutureMaxEnd locTys target budget (some (.const c) :: astk) rest curMax
    | .i64_const _ | .global_get _ | .memory_size =>
      scanFutureMaxEnd locTys target budget (none :: astk) rest curMax
    | .local_get k =>
      let t := match locTys[k]? with | some .i32 => some (.local_ k) | _ => none
      scanFutureMaxEnd locTys target budget (t :: astk) rest curMax
    | .local_set k =>
      let stop := match target with | .local_ i => i == k | .const _ => false
      if stop then curMax
      else match astk with
        | _ :: astk1 =>
          scanFutureMaxEnd locTys target budget (clearAStkLocal k astk1) rest curMax
        | [] => curMax
    | .local_tee k =>
      let stop := match target with | .local_ i => i == k | .const _ => false
      if stop then curMax
      else match astk with
        | _ :: astk1 =>
          let t := match locTys[k]? with | some .i32 => some (.local_ k) | _ => none
          scanFutureMaxEnd locTys target budget (t :: clearAStkLocal k astk1) rest curMax
        | [] => curMax
    | .eqz _ | .wrap_i64 | .extend_i32_s | .extend_i32_u =>
      match astk with
      | _ :: astk1 => scanFutureMaxEnd locTys target budget (none :: astk1) rest curMax
      | [] => curMax
    | .unop w op =>
      if w == .i32 && op == .extend32_s then curMax
      else match astk with
        | _ :: astk1 => scanFutureMaxEnd locTys target budget (none :: astk1) rest curMax
        | [] => curMax
    | .binop _ op =>
      match op with
      | .div_s | .div_u | .rem_s | .rem_u => curMax
      | _ =>
        match astk with
        | _ :: _ :: astk2 => scanFutureMaxEnd locTys target budget (none :: astk2) rest curMax
        | _ => curMax
    | .relop _ _ =>
      match astk with
      | _ :: _ :: astk2 => scanFutureMaxEnd locTys target budget (none :: astk2) rest curMax
      | _ => curMax
    | .select =>
      match astk with
      | _ :: _ :: _ :: astk3 => scanFutureMaxEnd locTys target budget (none :: astk3) rest curMax
      | _ => curMax
    | .load resTy w signed arg =>
      if !validateLoad resTy w signed then curMax
      else match astk with
        | addr :: astk1 =>
          let curMax' := match target, addr with
            | .local_ i, some (.local_ j) =>
              if i == j then max curMax (arg.offset.toNat + w.bytes) else curMax
            | .const c0, some (.const c) =>
              let tot := c.toNat + arg.offset.toNat + w.bytes
              if c0.toNat ≤ tot && tot - c0.toNat ≤ 2 ^ 32 + 8 then
                max curMax (tot - c0.toNat)
              else curMax
            | _, _ => curMax
          scanFutureMaxEnd locTys target budget (none :: astk1) rest curMax'
        | [] => curMax
    | .store srcTy w arg =>
      if !validateStore srcTy w then curMax
      else match astk with
        | _ :: addr :: _ =>
          match target, addr with
          | .local_ i, some (.local_ j) =>
            if i == j then max curMax (arg.offset.toNat + w.bytes) else curMax
          | .const c0, some (.const c) =>
            let tot := c.toNat + arg.offset.toNat + w.bytes
            if c0.toNat ≤ tot && tot - c0.toNat ≤ 2 ^ 32 + 8 then
              max curMax (tot - c0.toNat)
            else curMax
          | _, _ => curMax
        | _ => curMax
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
  match idx32 with
  | .imm c =>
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
        kOk ptr (checked.recordConst (c.toNat + checkEnd))
  | .var v =>
    match orig with
    | some i =>
      if baseEnd ≤ checked.lookupLocal i then
        emitMemAddrUnchecked memBase (.var v) arg fun ptr => kOk ptr checked
      else
        let checkEnd :=
          if isLoad then
            scanFutureMaxEnd ctx.locTys (.local_ i) 32 (none :: stkAfter.map SVal.bndTarget) rest
              baseEnd
          else baseEnd
        emitMemBounds ctx.retTys vmCtx memBase memLen0 fuel (.var v) arg checkEnd fun ptr =>
          kOk ptr (checked.recordLocal i checkEnd)
    | none =>
      emitMemBounds ctx.retTys vmCtx memBase memLen0 fuel (.var v) arg baseEnd fun ptr =>
        kOk ptr checked

/-! ## Non-Branching Instruction Emitter & Full `lowerSeq` -/

/-- Lower any single non-nested WebAssembly instruction (all instructions except `block`/`loop`/
`if_` and unconditional terminators). -/
@[expose] def lowerSimpleInstr {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (vmCtx memBase memLen0 auxBase fuel : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
    (rest : List WInstr) (instr : WInstr)
    (k : WCont V L ctx.locTys ctx.retTys) : Expr V L (wasmRetSig ctx.retTys) :=
  let trap := mkTrapExpr ctx.retTys 1#32 fuel
  match instr with
  | .nop => k fuel locs stk checked
  | .br_if depth =>
    match pop32 stk with
    | some (cond, stk1) =>
      emitBrIfBranch ctx fuel locs stk1 labs checked depth
        (fun kf => .let_ (.mk (.cmp .ne T.i32) (cond, .imm 0#32, ())) fun taken =>
          kf (.var taken.1))
        k
    | none => trap
  | .call fnIdx =>
    match ctx.funcs[fnIdx]? with
    | none => trap
    | some callee =>
      match ctx.types[callee.typeIdx]? with
      | none => trap
      | some ft =>
        match popArgsAux ft.params stk with
        | none => trap
        | some (callArgs, stk1) =>
          .let_ (.mk (.cmp .eq T.i64) (fuel, .imm 0#64, ())) fun outFuel =>
          .jnz (.var outFuel.1) (mkTrapExpr ctx.retTys 2#32 fuel)
            (.let_ (.mk (.sub T.i64) (fuel, .imm 1#64, ())) fun fuel' =>
            .call callee.name (as := wasmAbiParams ft) (bs := wasmAbiResults ft)
              (vmCtx, Arg.var fuel'.1, callArgs) fun res =>
              let status : Arg V T.i32 := .var res.1
              let remFuel : Arg V T.i64 := .var res.2.1
              let retArgs := varsTup res.2.2
              .let_ (.mk (.cmp .eq T.i32) (status, .imm 0#32, ())) fun isOk =>
              .jnz (.var isOk.1)
                (k remFuel locs (pushArgsAux ft.results retArgs stk1) checked)
                (mkStatusTrapExpr ctx.retTys status remFuel))
  | .drop =>
    match stk with
    | _ :: stk1 => k fuel locs stk1 checked
    | [] => trap
  | .select =>
    match pop32 stk with
    | some (cond, v2 :: v1 :: stk3) =>
      emitSelect trap cond v1 v2 fun res => k fuel locs (res :: stk3) checked
    | _ => trap
  | .local_get idx =>
    match getLocal ctx.locTys locs idx with
    | some v => k fuel locs (v :: stk) checked
    | none => trap
  | .local_set idx =>
    match stk with
    | v :: stk1 =>
      match setLocal ctx.locTys locs idx v with
      | some locs' =>
        k fuel locs' (clearStkOrigin idx stk1) (checked.copyOnSet idx v.i32Origin)
      | none => trap
    | [] => trap
  | .local_tee idx =>
    match stk with
    | v :: stk1 =>
      match setLocal ctx.locTys locs idx v with
      | some locs' =>
        k fuel locs' (setSValOrigin idx v :: clearStkOrigin idx stk1)
          (checked.copyOnSet idx v.i32Origin)
      | none => trap
    | [] => trap
  | .global_get idx =>
    match ctx.globals[idx]? with
    | some g =>
      let gv := match g.ty with
        | .i32 => SVal.i32 (.imm (BitVec.ofNat 32 g.init.toNat)) none
        | .i64 => SVal.i64 (.imm g.init)
      k fuel locs (gv :: stk) checked
    | none => trap
  | .load resTy width signed arg =>
    if ctx.hasMem && validateLoad resTy width signed then
      match pop32WithOrigin stk with
      | some (idx32, orig, stk1) =>
        emitMemAccess ctx vmCtx memBase memLen0 fuel idx32 orig stk1 checked rest arg width.bytes
          true fun ptr checked' =>
          .load width.memTy ptr fun raw =>
            emitLoadCast trap resTy width signed raw fun v =>
              k fuel locs (SVal.ofArg resTy v :: stk1) checked'
      | none => trap
    else
      trap
  | .store srcTy width arg =>
    if ctx.hasMem && validateStore srcTy width then
      match popExpectS srcTy stk with
      | some (val, stk1) =>
        match pop32WithOrigin stk1 with
        | some (idx32, orig, stk2) =>
          emitMemAccess ctx vmCtx memBase memLen0 fuel idx32 orig stk2 checked rest arg width.bytes
            false fun ptr checked' =>
            emitStoreCast trap srcTy width val fun memVal =>
              .store memVal ptr (k fuel locs stk2 checked')
        | none => trap
      | none => trap
    else
      trap
  | .aux_load resTy arg =>
    if ctx.auxBytes > 0 then
      match pop32 stk with
      | some (idx32, stk1) =>
        emitAuxBounds ctx.retTys auxBase fuel ctx.auxBytes idx32 arg resTy.bytes fun ptr =>
          .load resTy.toTy ptr fun raw =>
            k fuel locs (SVal.ofArg resTy (.var raw) :: stk1) checked
      | none => trap
    else
      trap
  | .aux_store srcTy arg =>
    if ctx.auxBytes > 0 then
      match popExpectS srcTy stk with
      | some (val, stk1) =>
        match pop32 stk1 with
        | some (idx32, stk2) =>
          emitAuxBounds ctx.retTys auxBase fuel ctx.auxBytes idx32 arg srcTy.bytes fun ptr =>
            .store (t := srcTy.toTy) val ptr (k fuel locs stk2 checked)
        | none => trap
      | none => trap
    else
      trap
  | .memory_size =>
    if ctx.hasMem then
      emitMemSize vmCtx fun pages32 =>
        k fuel locs (.i32 pages32 none :: stk) checked
    else
      trap
  | .memory_grow =>
    if ctx.hasMem then
      match pop32 stk with
      | some (delta, stk1) =>
        emitMemGrow ctx.retTys ctx.memMaxBytes vmCtx memBase fuel delta fun fuel' res =>
          k fuel' locs (.i32 res none :: stk1) checked
      | none => trap
    else
      trap
  | .memory_fill =>
    if ctx.hasMem then
      match pop32 stk with
      | some (n32, stk1) =>
        match pop32 stk1 with
        | some (val32, stk2) =>
          match pop32 stk2 with
          | some (dst32, stk3) =>
            emitMemFill ctx.retTys vmCtx memBase fuel dst32 val32 n32 fun fuel' =>
              k fuel' locs stk3 checked
          | none => trap
        | none => trap
      | none => trap
    else
      trap
  | .memory_copy =>
    if ctx.hasMem then
      match pop32 stk with
      | some (n32, stk1) =>
        match pop32 stk1 with
        | some (src32, stk2) =>
          match pop32 stk2 with
          | some (dst32, stk3) =>
            emitMemCopy ctx.retTys vmCtx memBase fuel dst32 src32 n32 fun fuel' =>
              k fuel' locs stk3 checked
          | none => trap
        | none => trap
      | none => trap
    else
      trap
  | .i32_const v => k fuel locs (.i32 (.imm v) none :: stk) checked
  | .i64_const v => k fuel locs (.i64 (.imm v) :: stk) checked
  | .eqz w =>
    match w, stk with
    | .i32, .i32 x _ :: stk1 => emitEqz .i32 x fun r => k fuel locs (.i32 r none :: stk1) checked
    | .i64, .i64 x :: stk1 => emitEqz .i64 x fun r => k fuel locs (.i32 r none :: stk1) checked
    | _, _ => trap
  | .unop w op =>
    match popExpectS w stk with
    | some (x, stk1) =>
      emitUnOp ctx.retTys fuel w op x fun r =>
        k fuel locs (SVal.ofArg w r :: stk1) checked
    | none => trap
  | .binop w op =>
    match popExpectS w stk with
    | some (b, stk1) =>
      match popExpectS w stk1 with
      | some (a, stk2) =>
        emitBinOp ctx.retTys fuel w op a b fun r =>
          k fuel locs (SVal.ofArg w r :: stk2) checked
      | none => trap
    | none => trap
  | .relop w op =>
    match popExpectS w stk with
    | some (b, stk1) =>
      match popExpectS w stk1 with
      | some (a, stk2) =>
        emitRelOp w op a b fun r => k fuel locs (.i32 r none :: stk2) checked
      | none => trap
    | none => trap
  | .wrap_i64 =>
    match pop64 stk with
    | some (x, stk1) =>
      .let_ (.mk (.trunc 64 32) (x, ())) fun r =>
        k fuel locs (.i32 (.var r.1) none :: stk1) checked
    | none => trap
  | .extend_i32_s =>
    match pop32 stk with
    | some (x, stk1) =>
      .let_ (.mk (.sext 32 64) (x, ())) fun r =>
        k fuel locs (.i64 (.var r.1) :: stk1) checked
    | none => trap
  | .extend_i32_u =>
    match pop32 stk with
    | some (x, stk1) =>
      .let_ (.mk (.zext 32 64) (x, ())) fun r =>
        k fuel locs (.i64 (.var r.1) :: stk1) checked
    | none => trap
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
        let (modLocs', resArgs) := tupSplit (varsTup xs.2)
        let locs' := tupMaskMerge modMask ctx.locTys locs modLocs'
        after (.var xs.1) locs'
          (pushArgsAux ft.results resArgs (clearStkOriginMask modMask stkAfter))
          (checked.filterMask modMask)) .nil)
    (fun (jLbl, ()) =>
      let lbl' : WLabel V L ctx.locTys := ⟨ft.results, modMask, jLbl⟩
      body lbl' fun fuelEnd locsEnd stkEnd _ =>
        match popArgsAux ft.results stkEnd with
        | some (resArgs, _) =>
          .jump jLbl (fuelEnd, tupAppend (tupMaskProject modMask ctx.locTys locsEnd) resArgs)
        | none => mkTrapExpr ctx.retTys 1#32 fuelEnd)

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
  | some (initArgs, stkAfter) =>
    let modMask :=
      writtenSeq ctx.locTys.length (writtenLocals ctx.locTys.length thenBody) elseBody
    lowerGroupJoin ctx ft modMask locs stkAfter checked
      (fun lbl' fall =>
        let initStk := pushArgsAux ft.params initArgs []
        mkCond fun isTrue => .jnz isTrue (brThen lbl' initStk fall) (brElse lbl' initStk fall))
      after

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
  | .br depth :: _, _ =>
    match labs[depth]? with
    | some lbl =>
      match popArgsAux lbl.argTys stk with
      | some (brArgs, _) =>
        .jump lbl.lbl (fuel, tupAppend (tupMaskProject lbl.modMask ctx.locTys locs) brArgs)
      | none => mkTrapExpr ctx.retTys 1#32 fuel
    | none => mkTrapExpr ctx.retTys 1#32 fuel
  | .br_table targets defTarget :: _, _ =>
    match pop32 stk, labs[defTarget]? with
    | some (idx32, stk1), some defLbl =>
      match popArgsAux defLbl.argTys stk1 with
      | some (brArgs, _) =>
        emitBrTable ctx.locTys ctx.retTys labs locs fuel idx32 defLbl brArgs 0 targets
      | none => mkTrapExpr ctx.retTys 1#32 fuel
    | _, _ => mkTrapExpr ctx.retTys 1#32 fuel
  | .return_ :: _, _ =>
    match popArgsAux ctx.retTys stk with
    | some (retArgs, _) => .ret (.imm 0#32, fuel, retArgs)
    | none => mkTrapExpr ctx.retTys 1#32 fuel
  | .block bt body :: rest, k =>
    match bt.resolve ctx.types with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some ft =>
      match popArgsAux ft.params stk with
      | none => mkTrapExpr ctx.retTys 1#32 fuel
      | some (initArgs, stkAfter) =>
        let modMask := writtenLocals ctx.locTys.length body
        lowerGroupJoin ctx ft modMask locs stkAfter checked
          (fun lbl' fall =>
            lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs
              (pushArgsAux ft.params initArgs []) (lbl' :: labs) checked body fall)
          (fun fuel' locs' stk' checked' =>
            lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked' rest k)
  | .loop bt body :: rest, k =>
    match bt.resolve ctx.types with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some ft =>
      match popArgsAux ft.params stk with
      | none => mkTrapExpr ctx.retTys 1#32 fuel
      | some (initArgs, stkAfter) =>
        let modMask := writtenLocals ctx.locTys.length body
        let modLocTys := maskedLocTys modMask ctx.locTys
        let checkedLoop := checked.filterMask modMask
        lowerGroupJoin ctx ft modMask locs stkAfter checked
          (fun _ fall =>
            .group (sig := [labelSig modLocTys ft.params])
              (fun (lHdr, ()) =>
                .cons (fun xs =>
                  let fHdr : Arg V T.i64 := .var xs.1
                  let (modLocsHdr, loopArgs) := tupSplit (varsTup xs.2)
                  let locsHdr := tupMaskMerge modMask ctx.locTys locs modLocsHdr
                  .let_ (.mk (.cmp .eq T.i64) (fHdr, .imm 0#64, ())) fun isZ =>
                  .jnz (.var isZ.1) (mkTrapExpr ctx.retTys 2#32 fHdr)
                    (.let_ (.mk (.sub T.i64) (fHdr, .imm 1#64, ())) fun fNext =>
                      let lbl' : WLabel V L ctx.locTys := ⟨ft.params, modMask, lHdr⟩
                      lowerSeq ctx vmCtx memBase memLen0 auxBase (.var fNext.1) locsHdr
                        (pushArgsAux ft.params loopArgs []) (lbl' :: labs) checkedLoop body fall))
                  .nil)
              (fun (lHdr, ()) =>
                .jump lHdr (fuel, tupAppend (tupMaskProject modMask ctx.locTys locs) initArgs)))
          (fun fuel' locs' stk' checked' =>
            lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked' rest k)
  | .if_ bt thenBody elseBody :: rest, k =>
    match bt.resolve ctx.types with
    | none => mkTrapExpr ctx.retTys 1#32 fuel
    | some ft =>
      match pop32 stk with
      | none => mkTrapExpr ctx.retTys 1#32 fuel
      | some (condArg, stk1) =>
        lowerResolvedIf ctx fuel locs stk1 checked ft thenBody elseBody
          (fun kf => .let_ (.mk (.cmp .ne T.i32) (condArg, .imm 0#32, ())) fun isTrue =>
            kf (.var isTrue.1))
          (fun lbl' initStk fall =>
            lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs initStk (lbl' :: labs) checked
              thenBody fall)
          (fun lbl' initStk fall =>
            lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs initStk (lbl' :: labs) checked
              elseBody fall)
          (fun fuel' locs' stk' checked' =>
            lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked' rest k)
  | i :: rest, k =>
    let fallback : Unit → Expr V L (wasmRetSig ctx.retTys) := fun () =>
      lowerSimpleInstr ctx vmCtx memBase memLen0 auxBase fuel locs stk labs checked rest i
        fun fuel' locs' stk' checked' =>
          lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked' rest k
    if ctx.locTys.length ≤ 32 then
      let trap := mkTrapExpr ctx.retTys 1#32 fuel
      match rest with
      | .br_if depth :: rest' =>
        orCmpFlag trap stk
          (fun condFlag stk1 =>
            emitBrIfBranch ctx fuel locs stk1 labs checked depth (fun kf => kf condFlag)
              (fun fuel' locs' stk' checked' =>
                lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked' rest' k))
          fallback i
      | .select :: rest' =>
        orCmpFlag trap stk
          (fun condFlag stk1 =>
            match stk1 with
            | v2 :: v1 :: stk3 =>
              emitSelectFlag trap condFlag v1 v2 fun res =>
                lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs (res :: stk3) labs checked
                  rest' k
            | _ => trap)
          fallback i
      | .if_ bt thenBody elseBody :: rest' =>
        orCmpFlag trap stk
          (fun condFlag stk1 =>
            match bt.resolve ctx.types with
            | none => trap
            | some ft =>
              lowerResolvedIf ctx fuel locs stk1 checked ft thenBody elseBody
                (fun kf => kf condFlag)
                (fun lbl' initStk fall =>
                  lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs initStk (lbl' :: labs)
                    checked thenBody fall)
                (fun lbl' initStk fall =>
                  lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs initStk (lbl' :: labs)
                    checked elseBody fall)
                (fun fuel' locs' stk' checked' =>
                  lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked' rest'
                    k))
          fallback i
      | _ => fallback ()
    else fallback ()
termination_by instrs _ => sizeOf instrs

/-- Whether an instruction is handled by a dedicated control/structural arm in `lowerSeq`. -/
@[expose, reducible] def isCtrlInstr : WInstr → Bool
  | .unreachable | .br _ | .br_table _ _ | .return_ | .block _ _ | .loop _ _ | .if_ _ _ _ => true
  | _ => false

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
          fun fuel' locs' stk' checked' =>
            lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked' rest k
      if ctx.locTys.length ≤ 32 then
        let trap := mkTrapExpr ctx.retTys 1#32 fuel
        match rest with
        | .br_if depth :: rest' =>
          orCmpFlag trap stk
            (fun condFlag stk1 =>
              emitBrIfBranch ctx fuel locs stk1 labs checked depth (fun kf => kf condFlag)
                (fun fuel' locs' stk' checked' =>
                  lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked'
                    rest' k))
            fallback i
        | .select :: rest' =>
          orCmpFlag trap stk
            (fun condFlag stk1 =>
              match stk1 with
              | v2 :: v1 :: stk3 =>
                emitSelectFlag trap condFlag v1 v2 fun res =>
                  lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs (res :: stk3) labs checked
                    rest' k
              | _ => trap)
            fallback i
        | .if_ bt thenBody elseBody :: rest' =>
          orCmpFlag trap stk
            (fun condFlag stk1 =>
              match bt.resolve ctx.types with
              | none => trap
              | some ft =>
                lowerResolvedIf ctx fuel locs stk1 checked ft thenBody elseBody
                  (fun kf => kf condFlag)
                  (fun lbl' initStk fall =>
                    lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs initStk (lbl' :: labs)
                      checked thenBody fall)
                  (fun lbl' initStk fall =>
                    lowerSeq ctx vmCtx memBase memLen0 auxBase fuel locs initStk (lbl' :: labs)
                      checked elseBody fall)
                  (fun fuel' locs' stk' checked' =>
                    lowerSeq ctx vmCtx memBase memLen0 auxBase fuel' locs' stk' labs checked' rest'
                      k))
            fallback i
        | _ => fallback ()
      else fallback () := by
  cases i <;> first | contradiction | rw [lowerSeq.eq_def]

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
    (fun (jRet, ()) =>
      let retLbl : WLabel V L ctx.locTys := ⟨ctx.retTys, [], jRet⟩
      lowerSeq ctx vmCtx mb ml0 ab fuel locs [] [retLbl] CheckedBnd.empty body fun
          fuelEnd _ stkEnd _ =>
        match popArgsAux ctx.retTys stkEnd with
        | some (resArgs, _) => .ret (.imm 0#32, fuelEnd, resArgs)
        | none => mkTrapExpr ctx.retTys 1#32 fuelEnd)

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
