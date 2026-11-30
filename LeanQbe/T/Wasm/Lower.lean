module

public import LeanQbe.T.Wasm.BulkLower

/-!
# Verified WebAssembly to `LeanQbe.T` IR Lowering (`LeanQbe.T.Wasm.Lower`)

Direct, zero-cast, target-independent structured lowering from `WModule` (`LeanQbe.T.Wasm.Ast`)
into `LeanQbe.T.Module` using:
* VM-context SFI ABI (`LeanQbe.T.Wasm.BulkLower`): `(vmCtx, fuel, ...wasmParams)` returning
  `(status, remFuel, ...wasmResults)` with `status = 0` (ok), `1` (trap), `2` (out-of-fuel), and
  `vmCtx` pointing to `[memBase, memLen, memCap]`.
* 64-bit SFI linear memory access checking `zext32(idx) + off + width ≤ᵤ memLen` and verified
  bulk-memory / memory-growth instructions (`memory.size`, `memory.grow`, `memory.fill`,
  `memory.copy`).
* 1:1 `Expr.group` structured control (`block`, `loop`, `if_`, `br`, `br_if`, `br_table`,
  `return_`), with explicit `fuel` checks/decrements on every `loop`, `call`, `memory.grow`,
  `memory.fill`, and `memory.copy`.
* Branchless SWAR `popcnt` and explicit trap/edge-case guards on integer division/remainder
  for compatibility with both `x64Target` (`x64LegalTarget`) and `armTarget`
  (`armLegalTarget`).
* Universal `lowerModule_wf`, `lowerModule_supportsSource`, and `lowerModule_legalSig` theorems.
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
    (vmCtx memBase memLen0 fuel : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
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
    (vmCtx memBase memLen0 fuel : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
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
            lowerSeq ctx vmCtx memBase memLen0 fuel locs (pushArgsAux ft.params initArgs [])
              (lbl' :: labs) checked body fall)
          (fun fuel' locs' stk' checked' =>
            lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest k)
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
                      lowerSeq ctx vmCtx memBase memLen0 (.var fNext.1) locsHdr
                        (pushArgsAux ft.params loopArgs []) (lbl' :: labs) checkedLoop body fall))
                  .nil)
              (fun (lHdr, ()) =>
                .jump lHdr (fuel, tupAppend (tupMaskProject modMask ctx.locTys locs) initArgs)))
          (fun fuel' locs' stk' checked' =>
            lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest k)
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
            lowerSeq ctx vmCtx memBase memLen0 fuel locs initStk (lbl' :: labs) checked thenBody
              fall)
          (fun lbl' initStk fall =>
            lowerSeq ctx vmCtx memBase memLen0 fuel locs initStk (lbl' :: labs) checked elseBody
              fall)
          (fun fuel' locs' stk' checked' =>
            lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest k)
  | i :: rest, k =>
    let fallback : Unit → Expr V L (wasmRetSig ctx.retTys) := fun () =>
      lowerSimpleInstr ctx vmCtx memBase memLen0 fuel locs stk labs checked rest i
        fun fuel' locs' stk' checked' =>
          lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest k
    if ctx.locTys.length ≤ 32 then
      let trap := mkTrapExpr ctx.retTys 1#32 fuel
      match rest with
      | .br_if depth :: rest' =>
        orCmpFlag trap stk
          (fun condFlag stk1 =>
            emitBrIfBranch ctx fuel locs stk1 labs checked depth (fun kf => kf condFlag)
              (fun fuel' locs' stk' checked' =>
                lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest' k))
          fallback i
      | .select :: rest' =>
        orCmpFlag trap stk
          (fun condFlag stk1 =>
            match stk1 with
            | v2 :: v1 :: stk3 =>
              emitSelectFlag trap condFlag v1 v2 fun res =>
                lowerSeq ctx vmCtx memBase memLen0 fuel locs (res :: stk3) labs checked rest' k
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
                  lowerSeq ctx vmCtx memBase memLen0 fuel locs initStk (lbl' :: labs) checked
                    thenBody fall)
                (fun lbl' initStk fall =>
                  lowerSeq ctx vmCtx memBase memLen0 fuel locs initStk (lbl' :: labs) checked
                    elseBody fall)
                (fun fuel' locs' stk' checked' =>
                  lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest' k))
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
    (vmCtx memBase memLen0 fuel : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
    (i : WInstr) (hi : isCtrlInstr i = false) (rest : List WInstr)
    (k : WCont V L ctx.locTys ctx.retTys) :
    lowerSeq ctx vmCtx memBase memLen0 fuel locs stk labs checked (i :: rest) k =
      let fallback : Unit → Expr V L (wasmRetSig ctx.retTys) := fun () =>
        lowerSimpleInstr ctx vmCtx memBase memLen0 fuel locs stk labs checked rest i
          fun fuel' locs' stk' checked' =>
            lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest k
      if ctx.locTys.length ≤ 32 then
        let trap := mkTrapExpr ctx.retTys 1#32 fuel
        match rest with
        | .br_if depth :: rest' =>
          orCmpFlag trap stk
            (fun condFlag stk1 =>
              emitBrIfBranch ctx fuel locs stk1 labs checked depth (fun kf => kf condFlag)
                (fun fuel' locs' stk' checked' =>
                  lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest' k))
            fallback i
        | .select :: rest' =>
          orCmpFlag trap stk
            (fun condFlag stk1 =>
              match stk1 with
              | v2 :: v1 :: stk3 =>
                emitSelectFlag trap condFlag v1 v2 fun res =>
                  lowerSeq ctx vmCtx memBase memLen0 fuel locs (res :: stk3) labs checked rest' k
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
                    lowerSeq ctx vmCtx memBase memLen0 fuel locs initStk (lbl' :: labs) checked
                      thenBody fall)
                  (fun lbl' initStk fall =>
                    lowerSeq ctx vmCtx memBase memLen0 fuel locs initStk (lbl' :: labs) checked
                      elseBody fall)
                  (fun fuel' locs' stk' checked' =>
                    lowerSeq ctx vmCtx memBase memLen0 fuel' locs' stk' labs checked' rest' k))
            fallback i
        | _ => fallback ()
      else fallback () := by
  cases i <;> first | contradiction | rw [lowerSeq.eq_def]

/-! ## Module & Function Lowering Entry Points -/

/-- Function body lowering core after `memBase` and entry-snapshot `memLen0` have been
established at function entry. -/
@[expose, reducible] def lowerFuncBodyCore {V : Ty → Type} {L : List Ty → Type} (ctx : WLowerCtx)
    (vmCtx mb ml0 fuel : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (body : List WInstr) : Expr V L (wasmRetSig ctx.retTys) :=
  .group (sig := [labelSig [] ctx.retTys])
    (fun _ =>
      .cons (fun rxs =>
        .ret (.imm 0#32, .var rxs.1, varsTup rxs.2)) .nil)
    (fun (jRet, ()) =>
      let retLbl : WLabel V L ctx.locTys := ⟨ctx.retTys, [], jRet⟩
      lowerSeq ctx vmCtx mb ml0 fuel locs [] [retLbl] CheckedBnd.empty body fun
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
        globals := m.globals, locTys := ft.params ++ f.locals, retTys := ft.results }
    if ctx.hasMem then
      .load T.i64 vmCtx fun mb =>
        emitLoadMemLen vmCtx fun ml0 =>
          lowerFuncBodyCore ctx vmCtx (.var mb) ml0 fuel locs f.body
    else
      lowerFuncBodyCore ctx vmCtx (.imm 0#64) (.imm 0#64) fuel locs f.body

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

/-! ## Well-Formedness (`Wf`) Preservation -/

section WfProofs

local macro "wf_mem_if" b:term : tactic => `(tactic| (
  by_cases hm : $b; rotate_left
  · simp [hm] <;> assumption
  simp only [hm, ↓reduceIte]))

local macro "wf_pop" h:Lean.Parser.Tactic.elimTarget ","
    x:Lean.binderIdent r:Lean.binderIdent : tactic => `(tactic| (
  cases $h; · rename_i _hn; simp [_hn.1, _hn.2] <;> assumption
  rename_i _p; cases _p; rename_i _ _p; cases _p; rename_i _ _p
  cases _p; rename_i _ _p; cases _p; rename_i _ _p; cases _p; rename_i _hp1 _p
  cases _p; rename_i _hp2 _p; cases _p; rename_i $x $r; simp only [_hp1, _hp2]; (try dsimp only)))

local macro "wf_hk0" hk:ident hf:ident hlocs:ident s:term : tactic =>
  `(tactic| exact $hk (fun _ h => h) (fun _ h => h) $hf $hlocs $s)

local macro "wf_hk1" hk:ident h1:term "," hf:ident hlocs:ident s:term : tactic =>
  `(tactic| exact $hk $h1 (fun _ h => h) (ArgRel.mono $h1 $hf) (TRel_ArgRel_mono $h1 $hlocs) $s)

local macro "wasm_ret" hk:ident : tactic => `(tactic| (
  (try dsimp only [WValTy.toTy, WMemWidth.memTy, SValRel]); apply $hk
  · wasm_sub
  · wasm_arg))

theorem emitPopcntCore_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (n : Nat) (m1 m2 m4 mul sh : BitVec n)
    {x₁ : Arg V₁ (.bits n)} {x₂ : Arg V₂ (.bits n)} (hx : ArgRel G (.bits n) x₁ x₂)
    {k₁ : Arg V₁ (.bits n) → Expr V₁ L₁ rs} {k₂ : Arg V₂ (.bits n) → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂,
      ArgRel G' (.bits n) y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitPopcntCore n m1 m2 m4 mul sh x₁ k₁) (emitPopcntCore n m1 m2 m4 mul sh x₂ k₂) := by
  dsimp only [emitPopcntCore]; wasm_wf!; wasm_ret hk

theorem emitPopcnt_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (w : WValTy) {x₁ : Arg V₁ w.toTy} {x₂ : Arg V₂ w.toTy}
    (hx : ArgRel G w.toTy x₁ x₂)
    {k₁ : Arg V₁ w.toTy → Expr V₁ L₁ rs} {k₂ : Arg V₂ w.toTy → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' w.toTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitPopcnt w x₁ k₁) (emitPopcnt w x₂ k₂) := by
  cases w <;> exact emitPopcntCore_wf _ _ _ _ _ _ hx hk

theorem emitUnOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (retTys : List WValTy) {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64} (hf : ArgRel G T.i64 f₁ f₂)
    (w : WValTy) (op : WUnOp) {x₁ : Arg V₁ w.toTy} {x₂ : Arg V₂ w.toTy} (hx : ArgRel G w.toTy x₁ x₂)
    {k₁ : Arg V₁ w.toTy → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ w.toTy → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' w.toTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitUnOp retTys f₁ w op x₁ k₁) (emitUnOp retTys f₂ w op x₂ k₂) := by
  cases w <;> cases op <;> simp only [emitUnOp] <;>
    first | exact emitPopcnt_wf _ hx hk | (wasm_wf!; try wasm_ret hk)

theorem emitDivRemCore_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂) (n : Nat) (minC neg1C : BitVec n) (signed trapOvf : Bool)
    (code : OpCode [.bits n, .bits n] [.bits n]) {a₁ b₁ : Arg V₁ (.bits n)}
    {a₂ b₂ : Arg V₂ (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {k₁ : Arg V₁ (.bits n) → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ (.bits n) → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂,
      ArgRel G' (.bits n) y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitDivRemCore retTys f₁ n minC neg1C signed trapOvf code a₁ b₁ k₁)
           (emitDivRemCore retTys f₂ n minC neg1C signed trapOvf code a₂ b₂ k₂) := by
  cases signed <;> cases trapOvf <;>
    simp only [emitDivRemCore, ↓reduceIte, Bool.false_eq_true] <;> wasm_wf! <;> try wasm_ret hk

theorem emitBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (retTys : List WValTy) {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64} (hf : ArgRel G T.i64 f₁ f₂)
    (w : WValTy) (op : WBinOp) {a₁ b₁ : Arg V₁ w.toTy} {a₂ b₂ : Arg V₂ w.toTy}
    (ha : ArgRel G w.toTy a₁ a₂) (hb : ArgRel G w.toTy b₁ b₂)
    {k₁ : Arg V₁ w.toTy → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ w.toTy → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' w.toTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitBinOp retTys f₁ w op a₁ b₁ k₁) (emitBinOp retTys f₂ w op a₂ b₂ k₂) := by
  cases op <;> cases w <;> simp only [emitBinOp] <;>
    first | exact emitDivRemCore_wf retTys hf _ _ _ _ _ _ ha hb hk | (wasm_wf!; wasm_ret hk)

theorem emitLoadCast_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs} (ht : Wf G D t₁ t₂) (resTy : WValTy)
    (width : WMemWidth) (signed : Bool) (r₁ : V₁ width.memTy) (r₂ : V₂ width.memTy)
    (hr : ⟨width.memTy, r₁, r₂⟩ ∈ G) {k₁ : Arg V₁ resTy.toTy → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ resTy.toTy → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂,
      ArgRel G' resTy.toTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitLoadCast t₁ resTy width signed r₁ k₁)
           (emitLoadCast t₂ resTy width signed r₂ k₂) := by
  cases resTy <;> cases width <;> cases signed <;> simp only [emitLoadCast] <;>
    first | exact ht | (wasm_wf!; wasm_ret hk)

theorem emitStoreCast_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs} (ht : Wf G D t₁ t₂)
    (srcTy : WValTy) (width : WMemWidth) {v₁ : Arg V₁ srcTy.toTy} {v₂ : Arg V₂ srcTy.toTy}
    (hv : ArgRel G srcTy.toTy v₁ v₂) {k₁ : Arg V₁ width.memTy → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ width.memTy → Expr V₂ L₂ rs} (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') →
      ∀ y₁ y₂, ArgRel G' width.memTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitStoreCast t₁ srcTy width v₁ k₁) (emitStoreCast t₂ srcTy width v₂ k₂) := by
  cases srcTy <;> cases width <;> simp only [emitStoreCast] <;>
    first | exact ht | (wasm_wf!; wasm_ret hk)

theorem emitBrTable_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {D : Ctx L₁ L₂}
    (locTys retTys : List WValTy) {labs₁ : List (WLabel V₁ L₁ locTys)}
    {labs₂ : List (WLabel V₂ L₂ locTys)} (hlabs : LabsRel D locTys labs₁ labs₂)
    {def₁ : WLabel V₁ L₁ locTys} {def₂ : WLabel V₂ L₂ locTys} (hdef : LabRel D locTys def₁ def₂)
    (har : def₁.argTys = def₂.argTys) :
    ∀ {G : Ctx V₁ V₂} {locs₁ : Tup (Arg V₁) (locTys.map WValTy.toTy)}
      {locs₂ : Tup (Arg V₂) (locTys.map WValTy.toTy)} {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
      {idx₁ : Arg V₁ T.i32} {idx₂ : Arg V₂ T.i32}
      {ba₁ : Tup (Arg V₁) (def₁.argTys.map WValTy.toTy)}
      {ba₂ : Tup (Arg V₂) (def₂.argTys.map WValTy.toTy)},
      TRel (ArgRel G) locs₁ locs₂ → ArgRel G T.i64 f₁ f₂ → ArgRel G T.i32 idx₁ idx₂ →
      TRel (ArgRel G) ba₁ (har ▸ ba₂) → ∀ (i : Nat) (ts : List Nat),
        Wf G D (emitBrTable locTys retTys labs₁ locs₁ f₁ idx₁ def₁ ba₁ i ts)
               (emitBrTable locTys retTys labs₂ locs₂ f₂ idx₂ def₂ ba₂ i ts) := by
  obtain ⟨hdeq, hdmm, hdm⟩ := hdef
  rcases def₁ with ⟨dt, dm, dl₁⟩; rcases def₂ with ⟨dt2, dm2, dl₂⟩
  dsimp only at hdeq hdmm har hdm; subst har; subst hdmm
  intro G locs₁ locs₂ f₁ f₂ idx₁ idx₂ ba₁ ba₂ hlocs hf hidx hba i ts
  induction ts generalizing G i with
  | nil =>
    exact .jump hdm (.cons hf (tupAppend_rel (tupMaskProject_rel dm locTys hlocs) hba))
  | cons t rest ih =>
    simp only [emitBrTable]
    rcases LabsRel_getElem?_rel hlabs t with
      ⟨hn1, hn2⟩ | ⟨⟨lt₁, lm₁, ll₁⟩, ⟨lt₂, lm₂, ll₂⟩, hs1, hs2, hl⟩
    · simp [hn1, hn2, mkTrapExpr_wf _ _ hf]
    · simp only [hs1, hs2]; rcases hl with ⟨hl_eq, hl_mm, hl_m⟩
      dsimp only at hl_eq hl_mm hl_m; subst hl_eq; subst hl_mm
      by_cases hlt : lt₁ = dt
      · simp only [hlt, ↓reduceDIte]; subst hlt
        refine wf_let2 (.cmp .eq T.i32) hidx (.imm _) fun h1 _ _ heq =>
          .jnz heq (.jump hl_m (.cons (ArgRel.mono h1 hf)
            (tupAppend_rel (tupMaskProject_rel lm₁ locTys (TRel_ArgRel_mono h1 hlocs))
              (TRel_ArgRel_mono h1 hba))))
            (ih (TRel_ArgRel_mono h1 hlocs) (ArgRel.mono h1 hf) (ArgRel.mono h1 hidx)
              (TRel_ArgRel_mono h1 hba) (i + 1))
      · simp only [hlt, ↓reduceDIte]; exact mkTrapExpr_wf _ _ hf

theorem emitSelectFlag_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs}
    (ht : Wf G D t₁ t₂) {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} (hc : ArgRel G .bool c₁ c₂)
    {v₁₁ v₂₁ : SVal V₁} {v₁₂ v₂₂ : SVal V₂} (hv₁ : SValRel G v₁₁ v₁₂)
    (hv₂ : SValRel G v₂₁ v₂₂) {k₁ : SVal V₁ → Expr V₁ L₁ rs} {k₂ : SVal V₂ → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, SValRel G' y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitSelectFlag t₁ c₁ v₁₁ v₂₁ k₁) (emitSelectFlag t₂ c₂ v₁₂ v₂₂ k₂) := by
  cases v₁₁ <;> cases v₁₂ <;> cases v₂₁ <;> cases v₂₂ <;>
    simp only [SValRel, emitSelectFlag] at hv₁ hv₂ ⊢ <;>
    first
    | contradiction | exact ht
    | exact wf_let3 (.select T.i32) hc hv₁.2 hv₂.2 fun h _ _ hr => hk h _ _ ⟨rfl, hr⟩
    | exact wf_let3 (.select T.i64) hc hv₁ hv₂ fun h _ _ hr => hk h _ _ hr

theorem emitSelect_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs} (ht : Wf G D t₁ t₂)
    {c₁ : Arg V₁ T.i32} {c₂ : Arg V₂ T.i32} (hc : ArgRel G T.i32 c₁ c₂)
    {v₁₁ v₂₁ : SVal V₁} {v₁₂ v₂₂ : SVal V₂} (hv₁ : SValRel G v₁₁ v₁₂) (hv₂ : SValRel G v₂₁ v₂₂)
    {k₁ : SVal V₁ → Expr V₁ L₁ rs} {k₂ : SVal V₂ → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, SValRel G' y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitSelect t₁ c₁ v₁₁ v₂₁ k₁) (emitSelect t₂ c₂ v₁₂ v₂₂ k₂) := by
  cases v₁₁ <;> cases v₁₂ <;> cases v₂₁ <;> cases v₂₂ <;> simp only [emitSelect] <;>
    first
    | exact False.elim hv₁ | exact False.elim hv₂ | exact ht
    | exact wf_let2 (.cmp .ne T.i32) hc (.imm _) fun h _ _ hb =>
        emitSelectFlag_wf (ht.weaken_G h) hb (SValRel.mono h hv₁) (SValRel.mono h hv₂)
          fun h' _ _ y => hk (fun _ hp => h' _ (h _ hp)) _ _ y

theorem emitEqzFlag_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (w : WValTy) {x₁ : Arg V₁ w.toTy} {x₂ : Arg V₂ w.toTy}
    (hx : ArgRel G w.toTy x₁ x₂) {k₁ : Arg V₁ .bool → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ .bool → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' .bool y₁ y₂ →
      Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitEqzFlag w x₁ k₁) (emitEqzFlag w x₂ k₂) := by
  cases w <;> dsimp only [emitEqzFlag] <;> wasm_wf! <;> wasm_ret hk

theorem emitEqz_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (w : WValTy) {x₁ : Arg V₁ w.toTy} {x₂ : Arg V₂ w.toTy}
    (hx : ArgRel G w.toTy x₁ x₂) {k₁ : Arg V₁ T.i32 → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ T.i32 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' T.i32 y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitEqz w x₁ k₁) (emitEqz w x₂ k₂) := by
  cases w <;> dsimp only [emitEqz] <;> wasm_wf! <;> wasm_ret hk

theorem emitRelOpFlag_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (w : WValTy) (op : WRelOp)
    {a₁ b₁ : Arg V₁ w.toTy} {a₂ b₂ : Arg V₂ w.toTy}
    (ha : ArgRel G w.toTy a₁ a₂) (hb : ArgRel G w.toTy b₁ b₂)
    {k₁ : Arg V₁ .bool → Expr V₁ L₁ rs} {k₂ : Arg V₂ .bool → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' .bool y₁ y₂ →
      Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitRelOpFlag w op a₁ b₁ k₁) (emitRelOpFlag w op a₂ b₂ k₂) := by
  cases w <;> dsimp only [emitRelOpFlag] <;> wasm_wf! <;> wasm_ret hk

theorem emitRelOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (w : WValTy) (op : WRelOp) {a₁ b₁ : Arg V₁ w.toTy} {a₂ b₂ : Arg V₂ w.toTy}
    (ha : ArgRel G w.toTy a₁ a₂) (hb : ArgRel G w.toTy b₁ b₂)
    {k₁ : Arg V₁ T.i32 → Expr V₁ L₁ rs} {k₂ : Arg V₂ T.i32 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' T.i32 y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitRelOp w op a₁ b₁ k₁) (emitRelOp w op a₂ b₂ k₂) := by
  cases w <;> dsimp only [emitRelOp] <;> wasm_wf! <;> wasm_ret hk

theorem orCmpFlag_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs}
    (ht : Wf G D t₁ t₂) {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)}
    (hstk : StkRel G stk₁ stk₂) (instr : WInstr)
    {k₁ : Arg V₁ .bool → List (SVal V₁) → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ .bool → List (SVal V₂) → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ b₁ b₂ s₁ s₂, ArgRel G' .bool b₁ b₂ →
      StkRel G' s₁ s₂ → Wf G' D (k₁ b₁ s₁) (k₂ b₂ s₂))
    {fb₁ : Unit → Expr V₁ L₁ rs} {fb₂ : Unit → Expr V₂ L₂ rs}
    (hfb : Wf G D (fb₁ ()) (fb₂ ())) :
    Wf G D (orCmpFlag t₁ stk₁ k₁ fb₁ instr) (orCmpFlag t₂ stk₂ k₂ fb₂ instr) := by
  cases instr with
  | eqz w =>
    rcases popAny_rel hstk with ⟨rfl, rfl⟩ | ⟨x₁, x₂, _, _, rfl, rfl, hv, hrest⟩
    · cases w <;> exact ht
    · cases w <;> cases x₁ <;> cases x₂ <;> simp only [SValRel, orCmpFlag] at hv ⊢ <;> first
      | exact ht
      | exact emitEqzFlag_wf _ hv.2 fun h _ _ b => hk h _ _ _ _ b (StkRel.mono h hrest)
      | exact emitEqzFlag_wf _ hv fun h _ _ b => hk h _ _ _ _ b (StkRel.mono h hrest)
  | relop w op =>
    simp only [orCmpFlag]
    wf_pop (popExpectS_rel w hstk), hb hs; wf_pop (popExpectS_rel w hs), ha hr
    exact emitRelOpFlag_wf w op ha hb fun h _ _ b => hk h _ _ _ _ b (StkRel.mono h hr)
  | _ => exact hfb

theorem emitBrIfBranch_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂)
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)} (hlocs : TRel (ArgRel G) locs₁ locs₂)
    {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)} (hstk : StkRel G stk₁ stk₂)
    {labs₁ : List (WLabel V₁ L₁ ctx.locTys)} {labs₂ : List (WLabel V₂ L₂ ctx.locTys)}
    (hlabs : LabsRel D ctx.locTys labs₁ labs₂) (checked : CheckedBnd) (depth : Nat)
    {mc₁ : (Arg V₁ .bool → Expr V₁ L₁ (wasmRetSig ctx.retTys)) →
      Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {mc₂ : (Arg V₂ .bool → Expr V₂ L₂ (wasmRetSig ctx.retTys)) →
      Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    (hmc : ∀ {k₁ : Arg V₁ .bool → Expr V₁ L₁ (wasmRetSig ctx.retTys)}
      {k₂ : Arg V₂ .bool → Expr V₂ L₂ (wasmRetSig ctx.retTys)},
      (∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ b₁ b₂, ArgRel G' .bool b₁ b₂ →
        Wf G' D (k₁ b₁) (k₂ b₂)) →
      Wf G D (mc₁ k₁) (mc₂ k₂))
    {k₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {k₂ : WCont V₂ L₂ ctx.locTys ctx.retTys}
    (hk : ContWf ctx.locTys ctx.retTys G D k₁ k₂) :
    Wf G D (emitBrIfBranch ctx f₁ locs₁ stk₁ labs₁ checked depth mc₁ k₁)
           (emitBrIfBranch ctx f₂ locs₂ stk₂ labs₂ checked depth mc₂ k₂) := by
  have htrap := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32 hf
  simp only [emitBrIfBranch]
  rcases LabsRel_getElem?_rel hlabs depth with
    ⟨hn1, hn2⟩ | ⟨⟨lt₁, lm₁, ll₁⟩, ⟨lt₂, lm₂, ll₂⟩, hs1, hs2, hl⟩
  · simp [hn1, hn2, htrap]
  · simp only [hs1, hs2]; rcases hl with ⟨har, hmm, hm⟩
    dsimp only at har hmm hm; subst har; subst hmm
    wf_pop (popArgsAux_rel lt₁ hstk), hb s_
    exact hmc fun hGG' _ _ htk =>
      .jnz htk (.jump hm (.cons (ArgRel.mono hGG' hf)
        (tupAppend_rel (tupMaskProject_rel lm₁ ctx.locTys (TRel_ArgRel_mono hGG' hlocs))
          (TRel_ArgRel_mono hGG' hb))))
        (by wf_hk1 hk hGG', hf hlocs (StkRel.mono hGG' hstk))

theorem emitMemAccess_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ mb₁ ml₁ f₁ : Arg V₁ T.i64}
    {vc₂ mb₂ ml₂ f₂ : Arg V₂ T.i64} (hvc : ArgRel G T.i64 vc₁ vc₂)
    (hmb : ArgRel G T.i64 mb₁ mb₂) (hml : ArgRel G T.i64 ml₁ ml₂) (hf : ArgRel G T.i64 f₁ f₂)
    {i₁ : Arg V₁ T.i32} {i₂ : Arg V₂ T.i32} (hi : ArgRel G T.i32 i₁ i₂) (orig : Option Nat)
    {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) (checked : CheckedBnd)
    (rest : List WInstr) (arg : WMemArg) (bytes : Nat) (isLoad : Bool)
    {k₁ : Arg V₁ T.i64 → CheckedBnd → Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {k₂ : Arg V₂ T.i64 → CheckedBnd → Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ p₁ p₂ cb,
      ArgRel G' T.i64 p₁ p₂ → Wf G' D' (k₁ p₁ cb) (k₂ p₂ cb)) :
    Wf G D (emitMemAccess ctx vc₁ mb₁ ml₁ f₁ i₁ orig s₁ checked rest arg bytes isLoad k₁)
           (emitMemAccess ctx vc₂ mb₂ ml₂ f₂ i₂ orig s₂ checked rest arg bytes isLoad k₂) := by
  have hmap := hs.map_bndTarget_eq
  cases hi with
  | imm c =>
    simp only [emitMemAccess, hmap]
    split
    · exact emitMemAddrUnchecked_wf hmb (.imm c) arg fun h1 _ _ hp => hk h1 (fun _ h => h) _ _ _ hp
    · exact emitMemBounds_wf ctx.retTys hvc hmb hml hf (.imm c) arg _ fun h1 hD1 _ _ hp =>
        hk h1 hD1 _ _ _ hp
  | var hv =>
    cases orig with
    | none =>
      simp only [emitMemAccess]
      exact emitMemBounds_wf ctx.retTys hvc hmb hml hf (.var hv) arg _ fun h1 hD1 _ _ hp =>
        hk h1 hD1 _ _ _ hp
    | some idx =>
      simp only [emitMemAccess, hmap]
      split
      · exact emitMemAddrUnchecked_wf hmb (.var hv) arg fun h1 _ _ hp =>
          hk h1 (fun _ h => h) _ _ _ hp
      · exact emitMemBounds_wf ctx.retTys hvc hmb hml hf (.var hv) arg _ fun h1 hD1 _ _ hp =>
          hk h1 hD1 _ _ _ hp

local macro "wf_ofArg" hk:ident h:ident "," w:term "," y:ident "," r:ident "," hf:ident
    hlocs:ident : tactic =>
  `(tactic| wf_hk1 $hk $h, $hf $hlocs (.cons (SValRel.ofArg $w $y) (StkRel.mono $h $r)))

theorem lowerSimpleInstr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ mb₁ ml₁ f₁ : Arg V₁ T.i64}
    {vc₂ mb₂ ml₂ f₂ : Arg V₂ T.i64}
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)}
    {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)}
    {labs₁ : List (WLabel V₁ L₁ ctx.locTys)} {labs₂ : List (WLabel V₂ L₂ ctx.locTys)}
    (checked : CheckedBnd) (rest : List WInstr) (instr : WInstr)
    {k₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {k₂ : WCont V₂ L₂ ctx.locTys ctx.retTys}
    (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂) (hml : ArgRel G T.i64 ml₁ ml₂)
    (hf : ArgRel G T.i64 f₁ f₂) (hlocs : TRel (ArgRel G) locs₁ locs₂) (hstk : StkRel G stk₁ stk₂)
    (hlabs : LabsRel D ctx.locTys labs₁ labs₂) (hk : ContWf ctx.locTys ctx.retTys G D k₁ k₂) :
    Wf G D (lowerSimpleInstr ctx vc₁ mb₁ ml₁ f₁ locs₁ stk₁ labs₁ checked rest instr k₁)
           (lowerSimpleInstr ctx vc₂ mb₂ ml₂ f₂ locs₂ stk₂ labs₂ checked rest instr k₂) := by
  have htrap : Wf G D (mkTrapExpr (L := L₁) ctx.retTys 1#32 f₁)
      (mkTrapExpr (L := L₂) ctx.retTys 1#32 f₂) := mkTrapExpr_wf ctx.retTys 1#32 hf
  cases instr <;> simp only [lowerSimpleInstr] <;> try exact htrap
  case nop => wf_hk0 hk hf hlocs hstk
  case br_if depth =>
    wf_pop (pop32_rel hstk), hc hr
    exact emitBrIfBranch_wf ctx hf hlocs hr hlabs checked depth
      (fun hkf => wf_let2 (.cmp .ne T.i32) hc (.imm _) fun h1 _ _ htk => hkf h1 _ _ htk) hk
  case call fnIdx =>
    cases hcal : ctx.funcs[fnIdx]? with | none => exact htrap | some callee =>
    dsimp only; cases hft : ctx.types[callee.typeIdx]? with | none => exact htrap | some ft =>
    dsimp only; wf_pop (popArgsAux_rel ft.params hstk), ha hs; wasm_wf!
    refine .call callee.name (.cons (by wasm_arg) (.cons (by wasm_arg)
      (TRel_ArgRel_mono (by wasm_sub) ha))) fun ⟨st₁, rf₁, rets₁⟩ ⟨st₂, rf₂, rets₂⟩ => ?_
    wasm_wf!
    · exact hk (by wasm_sub) (fun _ h => h) (by wasm_arg) (TRel_ArgRel_mono (by wasm_sub) hlocs)
        (pushArgsAux_rel ft.results (TRel_ArgRel_mono (fun _ hp => by
          try dsimp only [wasmAbiResults, Tup.zip] at hp ⊢
          wasm_mem) varsTup_rel_nil) (StkRel.mono (by wasm_sub) hs))
    · exact .ret (.cons (by wasm_arg) (.cons (by wasm_arg) (zeroArgs_rel _ ctx.retTys)))
  case drop => cases hstk with | nil => exact htrap | cons _ hr => wf_hk0 hk hf hlocs hr
  case select =>
    rcases pop32_rel hstk with ⟨hn1, hn2⟩ | ⟨c₁, c₂, r₁, r₂, hp1, hp2, hc, hr⟩
    · simp [hn1, hn2, htrap]
    · simp only [hp1, hp2]
      rcases popAny_rel hr with ⟨rfl, rfl⟩ | ⟨v₂₁, v₂₂, _, _, rfl, rfl, hv₂, hr₂⟩
      · exact htrap
      · rcases popAny_rel hr₂ with ⟨rfl, rfl⟩ | ⟨v₁₁, v₁₂, _, _, rfl, rfl, hv₁, hr₃⟩
        · cases v₂₁ <;> cases v₂₂ <;> exact htrap
        · exact emitSelect_wf htrap hc hv₁ hv₂ fun h _ _ y => by
            wf_hk1 hk h, hf hlocs (.cons y (StkRel.mono h hr₃))
  case local_get idx =>
    rcases getLocal_rel ctx.locTys idx hlocs with ⟨hn1, hn2⟩ | ⟨_, _, hs1, hs2, hv⟩
    · simp [hn1, hn2, htrap]
    · simp only [hs1, hs2]; wf_hk0 hk hf hlocs (.cons hv hstk)
  case local_set idx =>
    cases hstk with | nil => exact htrap | cons hv hrest =>
    rcases setLocal_rel ctx.locTys idx hlocs hv with ⟨hn1, hn2⟩ | ⟨_, _, hs1, hs2, hl'⟩
    · simp [hn1, hn2, htrap]
    · simp only [hs1, hs2]; rw [hv.i32Origin_eq]
      wf_hk0 hk hf hl' (clearStkOrigin_rel idx hrest)
  case local_tee idx =>
    cases hstk with | nil => exact htrap | cons hv hrest =>
    rcases setLocal_rel ctx.locTys idx hlocs hv with ⟨hn1, hn2⟩ | ⟨_, _, hs1, hs2, hl'⟩
    · simp [hn1, hn2, htrap]
    · simp only [hs1, hs2]; rw [hv.i32Origin_eq]
      wf_hk0 hk hf hl' (.cons (SValRel.setOrigin idx hv) (clearStkOrigin_rel idx hrest))
  case global_get idx =>
    cases ctx.globals[idx]? with | none => exact htrap | some g =>
      rcases g with ⟨gty, _, _⟩; cases gty
      · wf_hk0 hk hf hlocs (.cons ⟨rfl, .imm _⟩ hstk)
      · wf_hk0 hk hf hlocs (.cons (.imm _) hstk)
  case load resTy width signed arg =>
    wf_mem_if (ctx.hasMem && validateLoad resTy width signed) = true
    rcases pop32WithOrigin_rel hstk with ⟨hn1, hn2⟩ | ⟨_, _, orig, _, _, hp1, hp2, hi, hr⟩
    · simp [hn1, hn2, htrap]
    · simp only [hp1, hp2]
      refine emitMemAccess_wf ctx hvc hmb hml hf hi orig hr checked rest arg width.bytes true
        fun h1 hD1 _ _ _ hp =>
        .load width.memTy hp fun raw₁ raw₂ =>
          emitLoadCast_wf (mkTrapExpr_wf _ 1#32 (ArgRel.mono (fun _ h => .tail _ (h1 _ h)) hf))
            resTy width signed raw₁ raw₂ List.mem_cons_self fun h2 _ _ hy => by
            have h12 := fun q hq => h2 q (.tail _ (h1 q hq))
            exact hk h12 hD1 (ArgRel.mono h12 hf) (TRel_ArgRel_mono h12 hlocs)
              (.cons (SValRel.ofArg resTy hy) (StkRel.mono h12 hr))
  case store srcTy width arg =>
    wf_mem_if (ctx.hasMem && validateStore srcTy width) = true
    wf_pop (popExpectS_rel srcTy hstk), hv hs
    rcases pop32WithOrigin_rel hs with ⟨hn1, hn2⟩ | ⟨_, _, orig, _, _, hp1, hp2, hi, hr⟩
    · simp [hn1, hn2, htrap]
    · simp only [hp1, hp2]
      refine emitMemAccess_wf ctx hvc hmb hml hf hi orig hr checked rest arg width.bytes false
        fun h1 hD1 _ _ _ hp =>
        emitStoreCast_wf (mkTrapExpr_wf _ 1#32 (ArgRel.mono h1 hf)) srcTy width (ArgRel.mono h1 hv)
          fun h2 _ _ hmv =>
            have h12 := fun q hq => h2 q (h1 q hq)
            .store hmv (ArgRel.mono h2 hp)
              (hk h12 hD1 (ArgRel.mono h12 hf) (TRel_ArgRel_mono h12 hlocs) (StkRel.mono h12 hr))
  case memory_size =>
    wf_mem_if ctx.hasMem = true
    exact emitMemSize_wf hvc fun h _ _ y => by wf_ofArg hk h, .i32, y, hstk, hf hlocs
  case memory_grow =>
    wf_mem_if ctx.hasMem = true; wf_pop (pop32_rel hstk), hd hr
    exact emitMemGrow_wf ctx.retTys ctx.memMaxBytes hvc hmb hf hd fun h1 hD1 _ _ _ _ hf' hrs =>
      hk h1 hD1 hf' (TRel_ArgRel_mono h1 hlocs) (.cons (SValRel.ofArg .i32 hrs) (StkRel.mono h1 hr))
  case memory_fill =>
    wf_mem_if ctx.hasMem = true
    wf_pop (pop32_rel hstk), hn hs1; wf_pop (pop32_rel hs1), hv hs2; wf_pop (pop32_rel hs2), hd hr
    exact emitMemFill_wf ctx.retTys hvc hmb hf hd hv hn fun h1 hD1 _ _ hf' =>
      hk h1 hD1 hf' (TRel_ArgRel_mono h1 hlocs) (StkRel.mono h1 hr)
  case memory_copy =>
    wf_mem_if ctx.hasMem = true
    wf_pop (pop32_rel hstk), hn hs1; wf_pop (pop32_rel hs1), hs hs2; wf_pop (pop32_rel hs2), hd hr
    exact emitMemCopy_wf ctx.retTys hvc hmb hf hd hs hn fun h1 hD1 _ _ hf' =>
      hk h1 hD1 hf' (TRel_ArgRel_mono h1 hlocs) (StkRel.mono h1 hr)
  case i32_const _ => wf_hk0 hk hf hlocs (.cons ⟨rfl, .imm _⟩ hstk)
  case i64_const _ => wf_hk0 hk hf hlocs (.cons (.imm _) hstk)
  case eqz w =>
    rcases popAny_rel hstk with ⟨rfl, rfl⟩ | ⟨x₁, x₂, _, _, rfl, rfl, hv, hrest⟩
    · cases w <;> exact htrap
    · cases w <;> cases x₁ <;> cases x₂ <;> simp only [SValRel] at hv <;> first
      | exact htrap
      | exact emitEqz_wf _ hv.2 fun h _ _ y => by wf_ofArg hk h, .i32, y, hrest, hf hlocs
      | exact emitEqz_wf _ hv fun h _ _ y => by wf_ofArg hk h, .i32, y, hrest, hf hlocs
  case unop w op =>
    wf_pop (popExpectS_rel w hstk), hx hr
    exact emitUnOp_wf ctx.retTys hf w op hx fun h _ _ y => by wf_ofArg hk h, w, y, hr, hf hlocs
  case binop w op =>
    wf_pop (popExpectS_rel w hstk), hb hs; wf_pop (popExpectS_rel w hs), ha hr
    exact emitBinOp_wf ctx.retTys hf w op ha hb fun h _ _ y => by wf_ofArg hk h, w, y, hr, hf hlocs
  case relop w op =>
    wf_pop (popExpectS_rel w hstk), hb hs; wf_pop (popExpectS_rel w hs), ha hr
    exact emitRelOp_wf w op ha hb fun h _ _ y => by wf_ofArg hk h, .i32, y, hr, hf hlocs
  case wrap_i64 =>
    wf_pop (pop64_rel hstk), hx hr
    exact wf_let1 (.trunc 64 32) hx fun h _ _ y => by wf_ofArg hk h, .i32, y, hr, hf hlocs
  case extend_i32_s | extend_i32_u =>
    wf_pop (pop32_rel hstk), hx hr
    exact wf_let1 _ hx fun h _ _ y => by wf_ofArg hk h, .i64, y, hr, hf hlocs

theorem lowerGroupJoin_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (ft : WFuncTy) (modMask : List Bool)
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)} (hlocs : TRel (ArgRel G) locs₁ locs₂)
    {sa₁ : List (SVal V₁)} {sa₂ : List (SVal V₂)} (hsa : StkRel G sa₁ sa₂) (checked : CheckedBnd)
    {body₁ : WLabel V₁ L₁ ctx.locTys → WCont V₁ L₁ ctx.locTys ctx.retTys →
      Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {body₂ : WLabel V₂ L₂ ctx.locTys → WCont V₂ L₂ ctx.locTys ctx.retTys →
      Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    {after₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {after₂ : WCont V₂ L₂ ctx.locTys ctx.retTys}
    (hafter : ContWf ctx.locTys ctx.retTys G D after₁ after₂)
    (hbody : ∀ (j₁ : L₁ (labelSig (maskedLocTys modMask ctx.locTys) ft.results))
      (j₂ : L₂ (labelSig (maskedLocTys modMask ctx.locTys) ft.results))
      (fall₁ : WCont V₁ L₁ ctx.locTys ctx.retTys) (fall₂ : WCont V₂ L₂ ctx.locTys ctx.retTys),
      let sig0 := labelSig (maskedLocTys modMask ctx.locTys) ft.results
      let D' := Tup.zip (as := [sig0]) (j₁, ()) (j₂, ()) ++ D
      (∀ p ∈ D, p ∈ D') → (⟨sig0, j₁, j₂⟩ ∈ D') →
      ContWf ctx.locTys ctx.retTys G D' fall₁ fall₂ →
      Wf G D' (body₁ ⟨ft.results, modMask, j₁⟩ fall₁) (body₂ ⟨ft.results, modMask, j₂⟩ fall₂)) :
    Wf G D (lowerGroupJoin ctx ft modMask locs₁ sa₁ checked body₁ after₁)
           (lowerGroupJoin ctx ft modMask locs₂ sa₂ checked body₂ after₂) :=
  let modLocTys := maskedLocTys modMask ctx.locTys
  .group (sig := [labelSig modLocTys ft.results])
    (fun ⟨j₁, ()⟩ ⟨j₂, ()⟩ => .cons (fun ⟨fx₁, xlocs₁⟩ ⟨fx₂, xlocs₂⟩ => by
      let Gb := Tup.zip (as := labelSig modLocTys ft.results) (fx₁, xlocs₁) (fx₂, xlocs₂) ++ G
      have hsp := tupSplit_rel (G := Gb) (TRel_ArgRel_mono (by wasm_sub) varsTup_rel_nil)
      exact hafter (by wasm_sub) (by wasm_sub) (.var (by wasm_mem))
        (tupMaskMerge_rel modMask ctx.locTys (TRel_ArgRel_mono (by wasm_sub) hlocs) hsp.1)
        (pushArgsAux_rel ft.results hsp.2
          (clearStkOriginMask_rel modMask (StkRel.mono (by wasm_sub) hsa)))) .nil)
    fun ⟨j₁, ()⟩ ⟨j₂, ()⟩ => hbody j₁ j₂ _ _ (by wasm_sub) (by wasm_mem)
      fun {_ D''} _ hDD'' {_ _ _ _ _ _ _} hfe hle hse => by
        have htrap := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D'') ctx.retTys 1#32 hfe
        wf_pop (popArgsAux_rel ft.results hse), hra s_
        exact .jump (hDD'' _ (by wasm_mem))
          (.cons hfe (tupAppend_rel (tupMaskProject_rel modMask ctx.locTys hle) hra))

theorem lowerResolvedIf_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂)
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)} (hlocs : TRel (ArgRel G) locs₁ locs₂)
    {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)} (hstk : StkRel G stk₁ stk₂)
    (checked : CheckedBnd) (ft : WFuncTy) (thenBody elseBody : List WInstr)
    {mc₁ : (Arg V₁ .bool → Expr V₁ L₁ (wasmRetSig ctx.retTys)) →
      Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {mc₂ : (Arg V₂ .bool → Expr V₂ L₂ (wasmRetSig ctx.retTys)) →
      Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    (hmc : ∀ {G' D'} {k₁ : Arg V₁ .bool → Expr V₁ L₁ (wasmRetSig ctx.retTys)}
      {k₂ : Arg V₂ .bool → Expr V₂ L₂ (wasmRetSig ctx.retTys)},
      (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
      (∀ {G''}, (∀ p ∈ G', p ∈ G'') → ∀ b₁ b₂, ArgRel G'' .bool b₁ b₂ →
        Wf G'' D' (k₁ b₁) (k₂ b₂)) →
      Wf G' D' (mc₁ k₁) (mc₂ k₂))
    {bt₁ be₁ : WLabel V₁ L₁ ctx.locTys → List (SVal V₁) → WCont V₁ L₁ ctx.locTys ctx.retTys →
      Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {bt₂ be₂ : WLabel V₂ L₂ ctx.locTys → List (SVal V₂) → WCont V₂ L₂ ctx.locTys ctx.retTys →
      Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    (hbt : ∀ {G' D'} (j₁ : L₁ (labelSig (maskedLocTys (writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody) ctx.locTys) ft.results))
      (j₂ : L₂ (labelSig (maskedLocTys (writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody) ctx.locTys) ft.results)),
      (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
      ⟨_, j₁, j₂⟩ ∈ D' →
      ∀ init₁ init₂ fall₁ fall₂, StkRel G' init₁ init₂ →
      ContWf ctx.locTys ctx.retTys G' D' fall₁ fall₂ →
      let modMask := writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody
      Wf G' D' (bt₁ ⟨ft.results, modMask, j₁⟩ init₁ fall₁)
               (bt₂ ⟨ft.results, modMask, j₂⟩ init₂ fall₂))
    (hbe : ∀ {G' D'} (j₁ : L₁ (labelSig (maskedLocTys (writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody) ctx.locTys) ft.results))
      (j₂ : L₂ (labelSig (maskedLocTys (writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody) ctx.locTys) ft.results)),
      (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
      ⟨_, j₁, j₂⟩ ∈ D' →
      ∀ init₁ init₂ fall₁ fall₂, StkRel G' init₁ init₂ →
      ContWf ctx.locTys ctx.retTys G' D' fall₁ fall₂ →
      let modMask := writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody
      Wf G' D' (be₁ ⟨ft.results, modMask, j₁⟩ init₁ fall₁)
               (be₂ ⟨ft.results, modMask, j₂⟩ init₂ fall₂))
    {after₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {after₂ : WCont V₂ L₂ ctx.locTys ctx.retTys}
    (hafter : ContWf ctx.locTys ctx.retTys G D after₁ after₂) :
    Wf G D (lowerResolvedIf ctx f₁ locs₁ stk₁ checked ft thenBody elseBody mc₁ bt₁ be₁ after₁)
           (lowerResolvedIf ctx f₂ locs₂ stk₂ checked ft thenBody elseBody mc₂ bt₂ be₂ after₂) := by
  have htrap := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32 hf
  simp only [lowerResolvedIf]; wf_pop (popArgsAux_rel ft.params hstk), hia hsa
  let modMask :=
    writtenSeq ctx.locTys.length (writtenLocals ctx.locTys.length thenBody) elseBody
  refine lowerGroupJoin_wf ctx ft modMask hlocs hsa checked hafter fun j₁ j₂ _ _ hDD' hj hfall => by
    refine hmc (fun _ h => h) hDD' fun hGG' _ _ hflag => .jnz hflag ?_ ?_
    · exact hbt j₁ j₂ hGG' hDD' hj _ _ _ _
        (pushArgsAux_rel ft.params (TRel_ArgRel_mono hGG' hia) .nil)
        (hfall.mono hGG' fun _ hp => hp)
    · exact hbe j₁ j₂ hGG' hDD' hj _ _ _ _
        (pushArgsAux_rel ft.params (TRel_ArgRel_mono hGG' hia) .nil)
        (hfall.mono hGG' fun _ hp => hp)

theorem lowerSeq_wf_aux (ctx : WLowerCtx) :
    ∀ (sz : Nat) {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {vc₁ mb₁ ml₁ f₁ : Arg V₁ T.i64} {vc₂ mb₂ ml₂ f₂ : Arg V₂ T.i64}
      {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
      {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)}
      {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)}
      {labs₁ : List (WLabel V₁ L₁ ctx.locTys)} {labs₂ : List (WLabel V₂ L₂ ctx.locTys)}
      (checked : CheckedBnd) (instrs : List WInstr) (_hsz : sizeOf instrs ≤ sz)
      {k₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {k₂ : WCont V₂ L₂ ctx.locTys ctx.retTys},
      ArgRel G T.i64 vc₁ vc₂ → ArgRel G T.i64 mb₁ mb₂ → ArgRel G T.i64 ml₁ ml₂ →
      ArgRel G T.i64 f₁ f₂ → TRel (ArgRel G) locs₁ locs₂ → StkRel G stk₁ stk₂ →
      LabsRel D ctx.locTys labs₁ labs₂ → ContWf ctx.locTys ctx.retTys G D k₁ k₂ →
      Wf G D (lowerSeq ctx vc₁ mb₁ ml₁ f₁ locs₁ stk₁ labs₁ checked instrs k₁)
             (lowerSeq ctx vc₂ mb₂ ml₂ f₂ locs₂ stk₂ labs₂ checked instrs k₂) := by
  intro sz; induction sz using Nat.strongRecOn with | _ sz ih =>
  intro V₁ V₂ L₁ L₂ G D vc₁ mb₁ ml₁ f₁ vc₂ mb₂ ml₂ f₂ locs₁ locs₂ stk₁ stk₂ labs₁ labs₂
    checked instrs hsz k₁ k₂ hvc hmb hml hf hlocs hstk hlabs hk
  cases instrs with
  | nil => simp only [lowerSeq]; wf_hk0 hk hf hlocs hstk
  | cons i rest =>
    have hlt {b : List WInstr} (h : sizeOf b < sizeOf (i :: rest)) : sizeOf b < sz :=
      Nat.lt_of_lt_of_le h hsz
    have htrap := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32 hf
    let hafter : ContWf ctx.locTys ctx.retTys G D
        (fun f' l' s' c' => lowerSeq ctx vc₁ mb₁ ml₁ f' l' s' labs₁ c' rest k₁)
        (fun f' l' s' c' => lowerSeq ctx vc₂ mb₂ ml₂ f' l' s' labs₂ c' rest k₂) :=
      fun {_ _} hGG' hDD' {_ _ _ _ _ _ cb'} hf' hl' hs' =>
        ih _ (hlt (by simp +arith)) cb' rest (Nat.le_refl _) (ArgRel.mono hGG' hvc)
          (ArgRel.mono hGG' hmb) (ArgRel.mono hGG' hml) hf' hl' hs'
          (LabsRel.mono hDD' hlabs) (hk.mono hGG' hDD')
    cases i with
    | unreachable => simp only [lowerSeq]; exact htrap
    | br depth =>
      simp only [lowerSeq]
      rcases LabsRel_getElem?_rel hlabs depth with
        ⟨hn1, hn2⟩ | ⟨⟨lt₁, lm₁, ll₁⟩, ⟨lt₂, lm₂, ll₂⟩, hs1, hs2, hl⟩
      · simp [hn1, hn2, htrap]
      · simp only [hs1, hs2]; rcases hl with ⟨har, hmm, hm⟩
        dsimp only at har hmm hm; subst har; subst hmm
        wf_pop (popArgsAux_rel lt₁ hstk), hb s_
        exact .jump hm (.cons hf (tupAppend_rel (tupMaskProject_rel lm₁ ctx.locTys hlocs) hb))
    | br_table targets defTarget =>
      simp only [lowerSeq]; wf_pop (pop32_rel hstk), hi hr
      rcases LabsRel_getElem?_rel hlabs defTarget with
        ⟨hn1, hn2⟩ | ⟨⟨dt₁, dm₁, dl₁⟩, ⟨dt₂, dm₂, dl₂⟩, hs1, hs2, hdef⟩
      · simp [hn1, hn2, htrap]
      · simp only [hs1, hs2]; have hdeq : dt₁ = dt₂ := hdef.1; subst hdeq
        wf_pop (popArgsAux_rel dt₁ hr), hb s_
        exact emitBrTable_wf ctx.locTys ctx.retTys hlabs hdef rfl hlocs hf hi hb 0 targets
    | return_ =>
      simp only [lowerSeq]; wf_pop (popArgsAux_rel ctx.retTys hstk), hr s_
      exact .ret (.cons (.imm _) (.cons hf hr))
    | block bt body =>
      simp only [lowerSeq]; cases bt.resolve ctx.types with | none => exact htrap | some ft =>
      dsimp only; wf_pop (popArgsAux_rel ft.params hstk), hia hsa
      exact lowerGroupJoin_wf ctx ft (writtenLocals ctx.locTys.length body) hlocs hsa checked hafter
        fun j₁ j₂ _ _ hDD' hj hfall =>
          ih _ (hlt (by simp +arith)) checked body (Nat.le_refl _) hvc hmb hml hf hlocs
            (pushArgsAux_rel ft.params hia .nil) (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs))
            hfall
    | loop bt body =>
      simp only [lowerSeq]; cases bt.resolve ctx.types with | none => exact htrap | some ft =>
      dsimp only; wf_pop (popArgsAux_rel ft.params hstk), hia hsa
      let modMask := writtenLocals ctx.locTys.length body
      let modLocTys := maskedLocTys modMask ctx.locTys
      refine lowerGroupJoin_wf ctx ft modMask hlocs hsa checked hafter fun j₁ j₂ _ _ hDD₁ _ hfall =>
        .group (sig := [labelSig modLocTys ft.params])
          (fun ⟨lh₁, ()⟩ ⟨lh₂, ()⟩ => .cons (fun ⟨fh₁, xlocs₁⟩ ⟨fh₂, xlocs₂⟩ => by
            let G₁ :=
              Tup.zip (as := labelSig modLocTys ft.params) (fh₁, xlocs₁) (fh₂, xlocs₂) ++ G
            have hsp := tupSplit_rel (G := G₁) (TRel_ArgRel_mono (by wasm_sub) varsTup_rel_nil)
            wasm_wf!
            exact ih _ (hlt (by simp +arith)) (checked.filterMask modMask) body (Nat.le_refl _)
              (by wasm_arg) (by wasm_arg) (by wasm_arg) (by wasm_arg)
              (tupMaskMerge_rel modMask ctx.locTys (TRel_ArgRel_mono (by wasm_sub) hlocs)
                (TRel_ArgRel_mono (by wasm_sub) hsp.1))
              (pushArgsAux_rel ft.params (TRel_ArgRel_mono (by wasm_sub) hsp.2) .nil)
              (.cons ⟨rfl, rfl, List.mem_append_left _ List.mem_cons_self⟩
                (LabsRel.mono (fun _ hp => List.mem_append_right _ (hDD₁ _ hp)) hlabs))
              (hfall.mono (by wasm_sub) (by wasm_sub))) .nil)
          fun _ _ =>
            .jump (by wasm_mem)
              (.cons hf (tupAppend_rel (tupMaskProject_rel modMask ctx.locTys hlocs) hia))
    | if_ bt thenBody elseBody =>
      simp only [lowerSeq]; cases bt.resolve ctx.types with | none => exact htrap | some ft =>
      dsimp only; wf_pop (pop32_rel hstk), hc hr
      exact lowerResolvedIf_wf ctx hf hlocs hr checked ft thenBody elseBody
        (fun hGG' _ hkf => wf_let2 (.cmp .ne T.i32) (ArgRel.mono hGG' hc) (.imm _)
          fun h1 _ _ hb => hkf h1 _ _ hb)
        (fun j₁ j₂ hGG' hDD' hj _ _ _ _ hi hfall =>
          ih _ (hlt (by simp +arith)) checked thenBody (Nat.le_refl _) (ArgRel.mono hGG' hvc)
            (ArgRel.mono hGG' hmb) (ArgRel.mono hGG' hml) (ArgRel.mono hGG' hf)
            (TRel_ArgRel_mono hGG' hlocs) hi (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs)) hfall)
        (fun j₁ j₂ hGG' hDD' hj _ _ _ _ hi hfall =>
          ih _ (hlt (by simp +arith)) checked elseBody (Nat.le_refl _) (ArgRel.mono hGG' hvc)
            (ArgRel.mono hGG' hmb) (ArgRel.mono hGG' hml) (ArgRel.mono hGG' hf)
            (TRel_ArgRel_mono hGG' hlocs) hi (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs)) hfall)
        hafter
    | _ =>
      rw [lowerSeq_simple_step (hi := rfl), lowerSeq_simple_step (hi := rfl)]
      dsimp only
      have hfb (j : WInstr) : Wf G D
          (lowerSimpleInstr ctx vc₁ mb₁ ml₁ f₁ locs₁ stk₁ labs₁ checked rest j fun f' l' s' c' =>
            lowerSeq ctx vc₁ mb₁ ml₁ f' l' s' labs₁ c' rest k₁)
          (lowerSimpleInstr ctx vc₂ mb₂ ml₂ f₂ locs₂ stk₂ labs₂ checked rest j fun f' l' s' c' =>
            lowerSeq ctx vc₂ mb₂ ml₂ f' l' s' labs₂ c' rest k₂) :=
        lowerSimpleInstr_wf ctx checked rest j hvc hmb hml hf hlocs hstk hlabs hafter
      split
      · cases rest with
        | nil => exact hfb _
        | cons next rest' =>
          let hafter' : ContWf ctx.locTys ctx.retTys G D
              (fun f' l' s' c' => lowerSeq ctx vc₁ mb₁ ml₁ f' l' s' labs₁ c' rest' k₁)
              (fun f' l' s' c' => lowerSeq ctx vc₂ mb₂ ml₂ f' l' s' labs₂ c' rest' k₂) :=
            fun {_ _} hGG' hDD' {_ _ _ _ _ _ cb'} hf' hl' hs' =>
              ih _ (hlt (by simp +arith)) cb' rest' (Nat.le_refl _) (ArgRel.mono hGG' hvc)
                (ArgRel.mono hGG' hmb) (ArgRel.mono hGG' hml) hf' hl' hs'
                (LabsRel.mono hDD' hlabs) (hk.mono hGG' hDD')
          cases next with
          | br_if depth =>
            dsimp only
            refine orCmpFlag_wf htrap hstk _ (fun hGG' _ _ _ _ hcf hs' =>
              emitBrIfBranch_wf ctx (ArgRel.mono hGG' hf) (TRel_ArgRel_mono hGG' hlocs) hs'
                (LabsRel.mono (fun _ h => h) hlabs) checked depth
                (fun hkf => hkf (fun _ h => h) _ _ hcf)
                (hafter'.mono hGG' fun _ h => h)) (hfb _)
          | select =>
            dsimp only
            refine orCmpFlag_wf htrap hstk _ (fun hGG' _ _ _ _ hcf hs' => ?_) (hfb _)
            have htrap' := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32
              (ArgRel.mono hGG' hf)
            rcases popAny_rel hs' with ⟨rfl, rfl⟩ | ⟨v₂₁, v₂₂, _, _, rfl, rfl, hv₂, hs₂⟩
            · exact htrap'
            · rcases popAny_rel hs₂ with ⟨rfl, rfl⟩ | ⟨v₁₁, v₁₂, _, _, rfl, rfl, hv₁, hs₃⟩
              · exact htrap'
              · exact emitSelectFlag_wf htrap' hcf hv₁ hv₂ fun h' _ _ y =>
                  hafter' (fun _ h => h' _ (hGG' _ h)) (fun _ h => h)
                    (ArgRel.mono (fun _ h => h' _ (hGG' _ h)) hf)
                    (TRel_ArgRel_mono (fun _ h => h' _ (hGG' _ h)) hlocs)
                    (.cons y (StkRel.mono h' hs₃))
          | if_ bt thenBody elseBody =>
            dsimp only
            refine orCmpFlag_wf htrap hstk _ (fun hGG' _ _ _ _ hcf hs' => ?_) (hfb _)
            have htrap' := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32
              (ArgRel.mono hGG' hf)
            cases bt.resolve ctx.types with | none => exact htrap' | some ft =>
            exact lowerResolvedIf_wf ctx (ArgRel.mono hGG' hf) (TRel_ArgRel_mono hGG' hlocs) hs'
              checked ft thenBody elseBody
              (fun hG'' _ hkf => hkf (fun _ h => h) _ _ (ArgRel.mono hG'' hcf))
              (fun j₁ j₂ hG'' hDD' hj _ _ _ _ hi hfall =>
                ih _ (hlt (by simp +arith)) checked thenBody (Nat.le_refl _)
                  (ArgRel.mono hG'' (ArgRel.mono hGG' hvc))
                  (ArgRel.mono hG'' (ArgRel.mono hGG' hmb))
                  (ArgRel.mono hG'' (ArgRel.mono hGG' hml))
                  (ArgRel.mono hG'' (ArgRel.mono hGG' hf))
                  (TRel_ArgRel_mono hG'' (TRel_ArgRel_mono hGG' hlocs)) hi
                  (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs)) hfall)
              (fun j₁ j₂ hG'' hDD' hj _ _ _ _ hi hfall =>
                ih _ (hlt (by simp +arith)) checked elseBody (Nat.le_refl _)
                  (ArgRel.mono hG'' (ArgRel.mono hGG' hvc))
                  (ArgRel.mono hG'' (ArgRel.mono hGG' hmb))
                  (ArgRel.mono hG'' (ArgRel.mono hGG' hml))
                  (ArgRel.mono hG'' (ArgRel.mono hGG' hf))
                  (TRel_ArgRel_mono hG'' (TRel_ArgRel_mono hGG' hlocs)) hi
                  (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs)) hfall)
              (hafter'.mono hGG' fun _ h => h)
          | _ => exact hfb _
      · exact hfb _

private theorem lowerFuncBodyCore_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {vc₁ mb₁ ml₁ f₁ : Arg V₁ T.i64} {vc₂ mb₂ ml₂ f₂ : Arg V₂ T.i64}
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)} (body : List WInstr)
    (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂) (hml : ArgRel G T.i64 ml₁ ml₂)
    (hf : ArgRel G T.i64 f₁ f₂) (hlocs : TRel (ArgRel G) locs₁ locs₂) :
    Wf G [] (lowerFuncBodyCore (L := L₁) ctx vc₁ mb₁ ml₁ f₁ locs₁ body)
            (lowerFuncBodyCore (L := L₂) ctx vc₂ mb₂ ml₂ f₂ locs₂ body) :=
  .group (sig := [labelSig [] ctx.retTys])
    (fun ⟨j₁, ()⟩ ⟨j₂, ()⟩ => .cons (fun ⟨rf₁, rlocs₁⟩ ⟨rf₂, rlocs₂⟩ => by
      have hrets := TRel_ArgRel_mono (G := Tup.zip rlocs₁ rlocs₂)
        (G' := Tup.zip (as := labelSig [] ctx.retTys) (rf₁, rlocs₁) (rf₂, rlocs₂) ++ G)
        (fun _ hp => List.mem_append_left _ (List.mem_cons_of_mem _ hp))
        (varsTup_rel_nil (xs₁ := rlocs₁) (xs₂ := rlocs₂))
      exact .ret (.cons (.imm _) (.cons (.var (by wasm_mem)) hrets))) .nil)
    fun ⟨j₁, ()⟩ ⟨j₂, ()⟩ => lowerSeq_wf_aux ctx (sizeOf body) CheckedBnd.empty body (Nat.le_refl _)
      hvc hmb hml hf hlocs .nil (.cons ⟨rfl, rfl, List.mem_cons_self⟩ .nil)
      fun {_ D'} _ _ {_ _ _ _ _ _ _} hfe _ hse => by
        have htrap := mkTrapExpr_wf (L₁ := _) (L₂ := _) (D := D') ctx.retTys 1#32 hfe
        wf_pop (popArgsAux_rel ctx.retTys hse), hra s_; exact .ret (.cons (.imm _) (.cons hfe hra))

theorem lowerFuncBody_wf (m : WModule) (f : WFunc) (ft : WFuncTy) :
    (lowerFuncBody m f ft).Wf := fun _ _ _ _ ⟨vc₁, f₁, ps₁⟩ ⟨vc₂, f₂, ps₂⟩ => by
  simp only [lowerFuncBody]
  have hlocs : TRel (ArgRel (Tup.zip (as := wasmAbiParams ft) (vc₁, f₁, ps₁) (vc₂, f₂, ps₂)))
      (appendZeroLocals ft.params f.locals (varsTup ps₁))
      (appendZeroLocals ft.params f.locals (varsTup ps₂)) :=
    appendZeroLocals_rel ft.params f.locals
      (TRel_ArgRel_mono (by wasm_sub) (varsTup_rel_nil (xs₁ := ps₁) (xs₂ := ps₂)))
  split
  · refine wf_load T.i64 (ArgRel.var (by wasm_mem)) fun h1 _ _ hmb =>
      emitLoadMemLen_wf (ArgRel.mono h1 (ArgRel.var (by wasm_mem))) fun h2 _ _ hml =>
        have h12 := fun q hq => h2 q (h1 q hq)
        lowerFuncBodyCore_wf _ f.body (ArgRel.mono h12 (ArgRel.var (by wasm_mem)))
          (ArgRel.mono h2 hmb) hml (ArgRel.mono h12 (ArgRel.var (by wasm_mem)))
          (TRel_ArgRel_mono h12 hlocs)
  · exact lowerFuncBodyCore_wf _ f.body (ArgRel.var (by wasm_mem)) (.imm _) (.imm _)
      (ArgRel.var (by wasm_mem)) hlocs

/-- Universal well-formedness: every lowered function in `lowerModule m` satisfies `Fn.Wf`. -/
theorem lowerModule_wf (m : WModule) : ∀ fn ∈ (lowerModule m).fns, fn.Wf := fun _ hmem => by
  rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩; exact lowerFuncBody_wf m f _

/-- Lowered function names are pairwise distinct whenever `validateModule m = true`. -/
theorem lowerModule_namesNodup {m : WModule} (hv : validateModule m = true) :
    (lowerModule m).namesNodup := by
  simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using
    (validateModule_elim hv).1

end WfProofs

/-! ## Target-Independent Supportability (`supportsSource`) & Signature Legality -/

section SupportsSourceProofs

local macro "ss_mem_if" b:term : tactic => `(tactic| (
  by_cases hm : $b
  rotate_left
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    exact mkTrapExpr_ss (by assumption) _ _ _ _ _
  simp only [hm, ↓reduceIte]))

local macro "ss_pop" e:Lean.Parser.Tactic.elimTarget ","
    x:Lean.binderIdent r:Lean.binderIdent : tactic => `(tactic| (
  cases $e
  · exact mkTrapExpr_ss (by assumption) _ _ _ _ _
  rename_i _p; cases _p; rename_i $x $r; try dsimp only))

theorem emitPopcntCore_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (n : Nat)
    (hn : n ≤ 64) (m1 m2 m4 mul sh : BitVec n) (x : Arg K (.bits n))
    (k : Arg K (.bits n) → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitPopcntCore n m1 m2 m4 mul sh x k) nv nl).supportsSource lt = true := by
  simp only [emitPopcntCore]; tflat_builder_ss! hv

theorem emitPopcnt_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (x : Arg K w.toTy) (k : Arg K w.toTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitPopcnt w x k) nv nl).supportsSource lt = true := by
  cases w <;> exact emitPopcntCore_ss hv _ (by omega) _ _ _ _ _ x k hk

theorem emitUnOp_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (f : Arg K T.i64) (w : WValTy) (op : WUnOp) (x : Arg K w.toTy)
    (k : Arg K w.toTy → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitUnOp retTys f w op x k) nv nl).supportsSource lt = true := by
  cases w <;> cases op <;> simp only [emitUnOp] <;>
    first | exact emitPopcnt_ss hv _ x k hk nv nl | tflat_builder_ss! hv

theorem emitDivRemCore_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (f : Arg K T.i64) (n : Nat) (hn : n ≤ 64) (minC neg1C : BitVec n) (signed trapOvf : Bool)
    (code : OpCode [.bits n, .bits n] [.bits n]) (hop : lt.supportsOpCode code = true)
    (a b : Arg K (.bits n)) (k : Arg K (.bits n) → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitDivRemCore retTys f n minC neg1C signed trapOvf code a b k)
      nv nl).supportsSource lt = true := by
  cases signed <;> cases trapOvf <;> simp only [emitDivRemCore, ↓reduceIte, Bool.false_eq_true] <;>
    repeat (first
      | exact hk _ _ _ | exact mkTrapExpr_ss hv retTys 1#32 f _ _
      | refine tflat_let2_ss lt _ _ _ (by first | exact hop | tflat_op_ss hv) ?_
      | refine tflat_jnz_ss lt _ ?_ ?_)

theorem emitBinOp_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (f : Arg K T.i64) (w : WValTy) (op : WBinOp) (a b : Arg K w.toTy)
    (k : Arg K w.toTy → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitBinOp retTys f w op a b k) nv nl).supportsSource lt = true := by
  cases op <;> cases w <;> simp only [emitBinOp] <;> first
  | (refine emitDivRemCore_ss hv retTys f _ (by omega) _ _ _ _ _ ?_ a b k hk nv nl; tflat_op_ss hv)
  | tflat_builder_ss! hv

theorem emitLoadCast_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (resTy : WValTy) (width : WMemWidth) (signed : Bool) (raw : K width.memTy)
    (k : Arg K resTy.toTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitLoadCast trap resTy width signed raw k) nv nl).supportsSource lt = true := by
  cases resTy <;> cases width <;> cases signed <;>
    first | exact htrap nv nl | exact hk _ nv nl | tflat_builder_ss! hv

theorem emitStoreCast_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (srcTy : WValTy) (width : WMemWidth) (v : Arg K srcTy.toTy)
    (k : Arg K width.memTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitStoreCast trap srcTy width v k) nv nl).supportsSource lt = true := by
  cases srcTy <;> cases width <;>
    first | exact htrap nv nl | exact hk _ nv nl | tflat_builder_ss! hv

theorem emitBrTable_ss {lt : LegalTarget} (hv : lt.valid = true) (locTys retTys : List WValTy)
    (labs : List (WLabel K KL locTys)) (locs : Tup (Arg K) (locTys.map WValTy.toTy))
    (f : Arg K T.i64) (idx : Arg K T.i32) (defLbl : WLabel K KL locTys)
    (ba : Tup (Arg K) (defLbl.argTys.map WValTy.toTy)) (i : Nat) (ts : List Nat) (nv nl : Nat) :
    (toTFlat (emitBrTable locTys retTys labs locs f idx defLbl ba i ts) nv nl).supportsSource lt =
      true := by
  induction ts generalizing i nv nl with
  | nil =>
    simpa [emitBrTable, toTFlat, TFlat.supportsSource] using
      labelSig_supportsTy hv (maskedLocTys defLbl.modMask locTys) defLbl.argTys
  | cons t _ ih =>
    simp only [emitBrTable]
    cases labs[t]? with | none => exact mkTrapExpr_ss hv retTys 1#32 f nv nl | some l =>
    by_cases hlt : l.argTys = defLbl.argTys
    · simp only [hlt, ↓reduceDIte]
      tflat_builder_ss! hv <;>
        first
          | simpa [hlt] using
              labelSig_supportsTy hv (maskedLocTys l.modMask locTys) defLbl.argTys
          | exact ih (i + 1) _ _
    · simp only [hlt, ↓reduceDIte]; exact mkTrapExpr_ss hv retTys 1#32 f nv nl

theorem emitSelectFlag_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (c : Arg K .bool) (v1 v2 : SVal K) (k : SVal K → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitSelectFlag trap c v1 v2 k) nv nl).supportsSource lt = true := by
  cases v1 <;> cases v2 <;> simp only [emitSelectFlag] <;>
    first | exact htrap nv nl | tflat_builder_ss! hv

theorem emitSelect_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (c : Arg K T.i32) (v1 v2 : SVal K) (k : SVal K → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitSelect trap c v1 v2 k) nv nl).supportsSource lt = true := by
  cases v1 <;> cases v2 <;> simp only [emitSelect] <;>
    first | exact htrap nv nl | tflat_builder_ss! hv

theorem emitEqzFlag_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (x : Arg K w.toTy) (k : Arg K .bool → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitEqzFlag w x k) nv nl).supportsSource lt = true := by
  cases w <;> simp only [emitEqzFlag] <;> tflat_builder_ss! hv

theorem emitEqz_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (x : Arg K w.toTy) (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitEqz w x k) nv nl).supportsSource lt = true := by
  cases w <;> simp only [emitEqz] <;> tflat_builder_ss! hv

theorem emitRelOpFlag_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (op : WRelOp) (a b : Arg K w.toTy) (k : Arg K .bool → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitRelOpFlag w op a b k) nv nl).supportsSource lt = true := by
  cases w <;> simp only [emitRelOpFlag] <;> tflat_builder_ss! hv

theorem emitRelOp_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (op : WRelOp) (a b : Arg K w.toTy) (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitRelOp w op a b k) nv nl).supportsSource lt = true := by
  cases w <;> simp only [emitRelOp] <;> tflat_builder_ss! hv

theorem orCmpFlag_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (stk : List (SVal K)) (instr : WInstr)
    {k : Arg K .bool → List (SVal K) → Expr K KL rs}
    (hk : ∀ b s nv' nl', (toTFlat (k b s) nv' nl').supportsSource lt = true)
    {fb : Unit → Expr K KL rs} (hfb : ∀ nv nl, (toTFlat (fb ()) nv nl).supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (orCmpFlag trap stk k fb instr) nv nl).supportsSource lt = true := by
  cases instr with
  | eqz w =>
    cases w <;> cases stk with | nil => exact htrap nv nl | cons x s1 =>
    cases x <;> simp only [orCmpFlag] <;>
      first | exact htrap nv nl | exact emitEqzFlag_ss hv _ _ _ (fun b => hk b s1) nv nl
  | relop w op =>
    simp only [orCmpFlag]
    cases popExpectS w stk with
    | none => exact htrap nv nl
    | some p1 =>
      dsimp only
      cases popExpectS w p1.2 with
      | none => exact htrap nv nl
      | some p2 => exact emitRelOpFlag_ss hv w op p2.1 p1.1 _ (fun cb => hk cb p2.2) nv nl
  | _ => exact hfb nv nl

theorem emitBrIfBranch_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal K))
    (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd) (depth : Nat)
    {mc : (Arg K .bool → Expr K KL (wasmRetSig ctx.retTys)) → Expr K KL (wasmRetSig ctx.retTys)}
    (hmc : ∀ k : Arg K .bool → Expr K KL (wasmRetSig ctx.retTys),
      (∀ b nv' nl', (toTFlat (k b) nv' nl').supportsSource lt = true) →
      ∀ nv nl, (toTFlat (mc k) nv nl).supportsSource lt = true)
    {k : WCont K KL ctx.locTys ctx.retTys}
    (hk : ∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (emitBrIfBranch ctx f locs stk1 labs checked depth mc k) nv nl).supportsSource lt =
      true := by
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').supportsSource lt = true :=
    fun nv' nl' => mkTrapExpr_ss hv ctx.retTys 1#32 f nv' nl'
  simp only [emitBrIfBranch]; cases labs[depth]? with | none => exact htrap nv nl | some l =>
  dsimp only; ss_pop (popArgsAux l.argTys stk1), ba s2
  refine hmc _ (fun _ nv' nl' => ?_) nv nl
  tflat_builder_ss! hv <;> exact hk f locs stk1 checked _ _

theorem emitMemAccess_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (vc mb ml0 f : Arg K T.i64) (idx : Arg K T.i32) (orig : Option Nat) (stkAfter : List (SVal K))
    (checked : CheckedBnd) (rest : List WInstr) (arg : WMemArg) (bytes : Nat) (isLoad : Bool)
    (k : Arg K T.i64 → CheckedBnd → Expr K KL (wasmRetSig ctx.retTys))
    (hk : ∀ p c' nv' nl', (toTFlat (k p c') nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitMemAccess ctx vc mb ml0 f idx orig stkAfter checked rest arg bytes isLoad k)
      nv nl).supportsSource lt = true := by
  cases idx with
  | imm c =>
    simp only [emitMemAccess]
    split
    · exact emitMemAddrUnchecked_ss hv mb (.imm c) arg _ (fun p => hk p _) nv nl
    · exact emitMemBounds_ss hv ctx.retTys vc mb ml0 f (.imm c) arg _ _ (fun p => hk p _) nv nl
  | var v =>
    cases orig with
    | none =>
      simp only [emitMemAccess]
      exact emitMemBounds_ss hv ctx.retTys vc mb ml0 f (.var v) arg _ _ (fun p => hk p _) nv nl
    | some idx =>
      simp only [emitMemAccess]
      split
      · exact emitMemAddrUnchecked_ss hv mb (.var v) arg _ (fun p => hk p _) nv nl
      · exact emitMemBounds_ss hv ctx.retTys vc mb ml0 f (.var v) arg _ _ (fun p => hk p _) nv nl

theorem lowerSimpleInstr_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (vc mb ml0 f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal K)) (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd)
    (rest : List WInstr) (instr : WInstr) (k : WCont K KL ctx.locTys ctx.retTys)
    (hk : ∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (lowerSimpleInstr ctx vc mb ml0 f locs stk labs checked rest instr k) nv
      nl).supportsSource lt = true := by
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').supportsSource lt = true :=
    fun nv' nl' => mkTrapExpr_ss hv ctx.retTys 1#32 f nv' nl'
  cases instr <;> simp only [lowerSimpleInstr] <;> try exact htrap nv nl
  case nop => exact hk f locs stk checked nv nl
  case br_if depth =>
    ss_pop (pop32 stk), c s1
    refine emitBrIfBranch_ss hv ctx f locs s1 labs checked depth (fun k' h' nv' nl' => ?_) hk nv nl
    tflat_builder_ss! hv
  case call fnIdx =>
    cases ctx.funcs[fnIdx]? with | none => exact htrap nv nl | some callee =>
    dsimp only; cases ctx.types[callee.typeIdx]? with | none => exact htrap nv nl | some ft =>
    dsimp only; ss_pop (popArgsAux ft.params stk), ca s1; tflat_builder_ss! hv <;> first
      | apply hk | simpa [mkStatusTrapExpr, toTFlat, TFlat.supportsSource] using
        wasmRetSig_supportsTy hv ctx.retTys
  case drop =>
    cases stk with | nil => exact htrap nv nl | cons _ r => exact hk f locs r checked nv nl
  case select =>
    ss_pop (pop32 stk), cond s1
    cases s1 with | nil => exact htrap nv nl | cons v₂ r2 =>
    cases r2 with | nil => exact htrap nv nl | cons v₁ r3 =>
    exact emitSelect_ss hv htrap cond v₁ v₂ _ (fun _ => hk f locs _ checked) nv nl
  case local_get idx =>
    cases getLocal ctx.locTys locs idx with
    | none => exact htrap nv nl | some v => exact hk f locs _ checked nv nl
  case local_set idx | local_tee idx =>
    cases stk with | nil => exact htrap nv nl | cons v r =>
    dsimp only; cases setLocal ctx.locTys locs idx v with
    | none => exact htrap nv nl | some locs' => exact hk f locs' _ _ nv nl
  case global_get idx =>
    cases ctx.globals[idx]? with
    | none => exact htrap nv nl | some _ => exact hk f locs _ checked nv nl
  case load resTy width signed arg =>
    ss_mem_if (ctx.hasMem && validateLoad resTy width signed)
    cases pop32WithOrigin stk with
    | none => exact htrap nv nl
    | some p =>
      rcases p with ⟨i, orig, r⟩; dsimp only
      refine emitMemAccess_ss hv ctx vc mb ml0 f i orig r checked rest arg width.bytes true _
        (fun _ c' _ _ =>
          tflat_load_ss lt width.memTy _ (by cases width <;> exact supportsTy_le64 hv (by omega))
            (by cases width <;> decide)
            (emitLoadCast_ss hv htrap resTy width signed _ _ (fun _ => hk f locs _ c') _ _)) nv nl
  case store srcTy width arg =>
    ss_mem_if (ctx.hasMem && validateStore srcTy width)
    ss_pop (popExpectS srcTy stk), v r
    cases pop32WithOrigin r with
    | none => exact htrap nv nl
    | some p =>
      rcases p with ⟨i, orig, r2⟩; dsimp only
      refine emitMemAccess_ss hv ctx vc mb ml0 f i orig r2 checked rest arg width.bytes false _
        (fun _ c' nv' nl' =>
          emitStoreCast_ss hv htrap srcTy width v _ (fun _ _ _ =>
            tflat_store_ss lt (t := width.memTy) _ _
              (by cases width <;> exact supportsTy_le64 hv (by omega))
              (by cases width <;> decide) (hk f locs r2 c' _ _)) nv' nl') nv nl
  case memory_size =>
    ss_mem_if ctx.hasMem; exact emitMemSize_ss hv vc _ (fun _ => hk f locs _ checked) nv nl
  case memory_grow =>
    ss_mem_if ctx.hasMem; ss_pop (pop32 stk), d r
    exact emitMemGrow_ss hv ctx.retTys ctx.memMaxBytes vc mb f d _
      (fun f' _ => hk f' locs _ checked) nv nl
  case memory_fill =>
    ss_mem_if ctx.hasMem; ss_pop (pop32 stk), n r1; ss_pop (pop32 r1), v r2; ss_pop (pop32 r2), d r3
    exact emitMemFill_ss hv ctx.retTys vc mb f d v n _ (fun f' => hk f' locs r3 checked) nv nl
  case memory_copy =>
    ss_mem_if ctx.hasMem; ss_pop (pop32 stk), n r1; ss_pop (pop32 r1), s r2; ss_pop (pop32 r2), d r3
    exact emitMemCopy_ss hv ctx.retTys vc mb f d s n _ (fun f' => hk f' locs r3 checked) nv nl
  case i32_const _ | i64_const _ => exact hk f locs _ checked nv nl
  case eqz w =>
    cases w <;> cases stk with | nil => exact htrap nv nl | cons x _ =>
    cases x <;>
      first | exact htrap nv nl | exact emitEqz_ss hv _ _ _ (fun _ => hk f locs _ checked) nv nl
  case unop w op =>
    ss_pop (popExpectS w stk), x r
    exact emitUnOp_ss hv ctx.retTys f w op x _ (fun _ => hk f locs _ checked) nv nl
  case binop w op =>
    ss_pop (popExpectS w stk), b r1; ss_pop (popExpectS w r1), a r2
    exact emitBinOp_ss hv ctx.retTys f w op a b _ (fun _ => hk f locs _ checked) nv nl
  case relop w op =>
    ss_pop (popExpectS w stk), b r1; ss_pop (popExpectS w r1), a r2
    exact emitRelOp_ss hv w op a b _ (fun _ => hk f locs _ checked) nv nl
  case wrap_i64 => ss_pop (pop64 stk), x r; tflat_builder_ss! hv <;> exact hk f locs _ checked _ _
  case extend_i32_s | extend_i32_u =>
    ss_pop (pop32 stk), x r; tflat_builder_ss! hv <;> exact hk f locs _ checked _ _

theorem lowerGroupJoin_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (ft : WFuncTy) (modMask : List Bool) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
    (sa : List (SVal K)) (checked : CheckedBnd) (body : WLabel K KL ctx.locTys →
      WCont K KL ctx.locTys ctx.retTys → Expr K KL (wasmRetSig ctx.retTys))
    (after : WCont K KL ctx.locTys ctx.retTys) (hbody : ∀ lbl fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').supportsSource lt = true) →
      ∀ nv' nl', (toTFlat (body lbl fall) nv' nl').supportsSource lt = true)
    (hafter : ∀ f' l' s' c' nv' nl', (toTFlat (after f' l' s' c') nv' nl').supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (lowerGroupJoin ctx ft modMask locs sa checked body after) nv nl).supportsSource lt =
      true := by
  let modLocTys := maskedLocTys modMask ctx.locTys
  refine tflat_group1_ss lt (labelSig modLocTys ft.results) _ _
    (labelSig_supportsTy hv modLocTys ft.results) (by dsimp only; exact hafter _ _ _ _ _ _) ?_
  refine hbody _ _ (fun _ _ s' _ _ _ => ?_) _ _
  ss_pop (popArgsAux ft.results s'), ra s1
  exact tflat_jump_ss lt _ _ (labelSig_supportsTy hv modLocTys ft.results)

theorem lowerResolvedIf_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal K))
    (checked : CheckedBnd) (ft : WFuncTy) (thenBody elseBody : List WInstr)
    {mc : (Arg K .bool → Expr K KL (wasmRetSig ctx.retTys)) → Expr K KL (wasmRetSig ctx.retTys)}
    (hmc : ∀ k : Arg K .bool → Expr K KL (wasmRetSig ctx.retTys),
      (∀ b nv' nl', (toTFlat (k b) nv' nl').supportsSource lt = true) →
      ∀ nv nl, (toTFlat (mc k) nv nl).supportsSource lt = true)
    {bt be : WLabel K KL ctx.locTys → List (SVal K) → WCont K KL ctx.locTys ctx.retTys →
      Expr K KL (wasmRetSig ctx.retTys)}
    (hbt : ∀ lbl initStk fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').supportsSource lt = true) →
      ∀ nv nl, (toTFlat (bt lbl initStk fall) nv nl).supportsSource lt = true)
    (hbe : ∀ lbl initStk fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').supportsSource lt = true) →
      ∀ nv nl, (toTFlat (be lbl initStk fall) nv nl).supportsSource lt = true)
    {after : WCont K KL ctx.locTys ctx.retTys}
    (hafter : ∀ f' l' s' c' nv' nl', (toTFlat (after f' l' s' c') nv' nl').supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (lowerResolvedIf ctx f locs stk1 checked ft thenBody elseBody mc bt be after) nv
      nl).supportsSource lt = true := by
  simp only [lowerResolvedIf]
  ss_pop (popArgsAux ft.params stk1), ia sa
  refine lowerGroupJoin_ss hv ctx ft _ locs sa checked _ _ (fun _ _ hfall nv' nl' =>
    hmc _ (fun _ nv'' nl'' => by
      tflat_builder_ss! hv
      · exact hbt _ _ _ hfall _ _
      · exact hbe _ _ _ hfall _ _) _ _) hafter nv nl

theorem lowerSeq_ss_aux {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx) :
    ∀ (sz : Nat) (vc mb ml0 f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
      (stk : List (SVal K)) (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd)
      (instrs : List WInstr) (_hsz : sizeOf instrs ≤ sz) (k : WCont K KL ctx.locTys ctx.retTys),
      (∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').supportsSource lt = true) →
      ∀ nv nl,
        (toTFlat (lowerSeq ctx vc mb ml0 f locs stk labs checked instrs k)
          nv nl).supportsSource lt =
          true := by
  intro sz; induction sz using Nat.strongRecOn with | _ sz ih =>
  intro vc mb ml0 f locs stk labs checked instrs hsz k hk nv nl
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').supportsSource lt = true :=
    fun nv' nl' => mkTrapExpr_ss hv ctx.retTys 1#32 f nv' nl'
  cases instrs with
  | nil => simp only [lowerSeq]; exact hk f locs stk checked nv nl
  | cons i rest =>
    have hlt {b : List WInstr} (h : sizeOf b < sizeOf (i :: rest)) : sizeOf b < sz :=
      Nat.lt_of_lt_of_le h hsz
    let hafter := fun (f' : Arg K T.i64) l' s' c' nv' nl' =>
      ih _ (hlt (by simp +arith)) vc mb ml0 f' l' s' labs c' rest (Nat.le_refl _) k hk nv' nl'
    cases i with
    | unreachable => simp only [lowerSeq]; exact htrap nv nl
    | br depth =>
      simp only [lowerSeq]; cases labs[depth]? with | none => exact htrap nv nl | some lbl =>
      dsimp only; ss_pop (popArgsAux lbl.argTys stk), ba s1
      simpa [toTFlat, TFlat.supportsSource, labelSig, List.all_cons] using
        labelSig_supportsTy_pair hv (maskedLocTys lbl.modMask ctx.locTys) lbl.argTys
    | br_table targets defTarget =>
      simp only [lowerSeq]; ss_pop (pop32 stk), idx32 stk1
      cases labs[defTarget]? with | none => exact htrap nv nl | some defLbl =>
      dsimp only; ss_pop (popArgsAux defLbl.argTys stk1), ba s2
      exact emitBrTable_ss hv ctx.locTys ctx.retTys labs locs f idx32 defLbl ba 0 targets nv nl
    | return_ =>
      simp only [lowerSeq]; ss_pop (popArgsAux ctx.retTys stk), ra s1
      simpa [toTFlat, TFlat.supportsSource] using wasmRetSig_supportsTy hv ctx.retTys
    | block bt body =>
      simp only [lowerSeq]; cases bt.resolve ctx.types with | none => exact htrap nv nl | some ft =>
      dsimp only; ss_pop (popArgsAux ft.params stk), ia sa
      exact lowerGroupJoin_ss hv ctx ft (writtenLocals ctx.locTys.length body) locs sa checked _ _
        (fun _ _ hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 f locs _ _ checked body (Nat.le_refl _) _ hfall)
        hafter nv nl
    | loop bt body =>
      simp only [lowerSeq]; cases bt.resolve ctx.types with | none => exact htrap nv nl | some ft =>
      dsimp only; ss_pop (popArgsAux ft.params stk), ia sa
      let modMask := writtenLocals ctx.locTys.length body
      let modLocTys := maskedLocTys modMask ctx.locTys
      refine lowerGroupJoin_ss hv ctx ft modMask locs sa checked _ _
        (fun _ _ hfall _ _ => ?_) hafter nv nl
      refine tflat_group1_ss lt (labelSig modLocTys ft.params) _ _
        (labelSig_supportsTy hv modLocTys ft.params) ?_
        (tflat_jump_ss lt _ _ (labelSig_supportsTy hv modLocTys ft.params))
      tflat_builder_ss! hv
      exact ih _ (hlt (by simp +arith)) vc mb ml0 _ _ _ _ (checked.filterMask modMask) body
        (Nat.le_refl _) _ hfall _ _
    | if_ bt thenBody elseBody =>
      simp only [lowerSeq]; cases bt.resolve ctx.types with | none => exact htrap nv nl | some ft =>
      dsimp only; ss_pop (pop32 stk), cond stk1
      refine lowerResolvedIf_ss hv ctx f locs stk1 checked ft thenBody elseBody
        (fun _ hk' nv' nl' => by tflat_builder_ss! hv)
        (fun _ _ _ hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 f locs _ _ checked thenBody (Nat.le_refl _) _ hfall)
        (fun _ _ _ hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 f locs _ _ checked elseBody (Nat.le_refl _) _ hfall)
        hafter nv nl
    | _ =>
      rw [lowerSeq_simple_step (hi := rfl)]
      dsimp only
      have hfb (j : WInstr) (nv' nl' : Nat) :
          (toTFlat (lowerSimpleInstr ctx vc mb ml0 f locs stk labs checked rest j
            fun f' l' s' c' => lowerSeq ctx vc mb ml0 f' l' s' labs c' rest k) nv'
            nl').supportsSource lt = true :=
        lowerSimpleInstr_ss hv ctx vc mb ml0 f locs stk labs checked rest j _
          (fun _ l' s' c' nv'' nl'' => hafter _ l' s' c' nv'' nl'') nv' nl'
      split
      · cases rest with
        | nil => exact hfb _ nv nl
        | cons next rest' =>
          let hafter' := fun (f' : Arg K T.i64) l' s' c' nv' nl' =>
            ih _ (hlt (by simp +arith)) vc mb ml0 f' l' s' labs c' rest' (Nat.le_refl _) k hk
              nv' nl'
          cases next with
          | br_if depth =>
            dsimp only
            exact orCmpFlag_ss hv htrap stk _ (fun b s1 =>
              emitBrIfBranch_ss hv ctx f locs s1 labs checked depth (fun k' h' => h' b) hafter')
              (hfb _) nv nl
          | select =>
            dsimp only
            refine orCmpFlag_ss hv htrap stk _ (fun b s1 nv' nl' => ?_) (hfb _) nv nl
            cases s1 with | nil => exact htrap nv' nl' | cons v₂ r2 =>
            cases r2 with | nil => exact htrap nv' nl' | cons v₁ r3 =>
            exact emitSelectFlag_ss hv htrap b v₁ v₂ _ (fun _ => hafter' f locs _ checked) nv' nl'
          | if_ bt thenBody elseBody =>
            dsimp only
            refine orCmpFlag_ss hv htrap stk _ (fun b s1 nv' nl' => ?_) (hfb _) nv nl
            cases bt.resolve ctx.types with | none => exact htrap nv' nl' | some ft =>
            exact lowerResolvedIf_ss hv ctx f locs s1 checked ft thenBody elseBody
              (fun k' h' => h' b)
              (fun _ _ _ hfall =>
                ih _ (hlt (by simp +arith)) vc mb ml0 f locs _ _ checked thenBody (Nat.le_refl _) _
                  hfall)
              (fun _ _ _ hfall =>
                ih _ (hlt (by simp +arith)) vc mb ml0 f locs _ _ checked elseBody (Nat.le_refl _) _
                  hfall)
              hafter' nv' nl'
          | _ => exact hfb _ nv nl
      · exact hfb _ nv nl

private theorem lowerFuncBodyCore_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (vc mb ml0 f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
    (body : List WInstr) (nv nl : Nat) :
    (toTFlat (lowerFuncBodyCore (L := KL) ctx vc mb ml0 f locs body) nv nl).supportsSource lt =
      true := by
  have hsig := labelSig_supportsTy_pair hv [] ctx.retTys
  have hret := wasmRetSig_supportsTy hv ctx.retTys
  simp only [toTFlat, toTBlocks, TFlat.supportsSource, TBlocks.supportsSource,
    labelSig, List.map_nil, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hsig ⊢
  refine ⟨⟨hsig, hsig, by simpa [toTFlat, TFlat.supportsSource] using hret⟩, ?_⟩
  refine lowerSeq_ss_aux hv ctx (sizeOf body) vc mb ml0 f locs [] _ CheckedBnd.empty body
    (Nat.le_refl _) _ (fun _ _ s' _ _ _ => ?_) _ _
  ss_pop (popArgsAux ctx.retTys s'), ra s1; simpa [toTFlat, TFlat.supportsSource] using hret

theorem lowerFuncBody_supportsSource (m : WModule) (f : WFunc) (ft : WFuncTy)
    {lt : LegalTarget} (hv : lt.valid = true) :
    (lowerFuncBody m f ft).supportsSource lt = true := by
  simp only [Func.supportsSource, Bool.and_eq_true, lowerFuncBody]
  refine ⟨⟨⟨hv, wasmAbiParams_supportsTy hv ft⟩, wasmRetSig_supportsTy hv ft.results⟩, ?_⟩
  split
  · exact tflat_load_ss lt T.i64 _ (supportsTy_le64 hv (by omega)) (by decide)
      (emitLoadMemLen_ss hv _ _ (fun _ => lowerFuncBodyCore_ss hv _ _ _ _ _ _ f.body) _ _)
  · exact lowerFuncBodyCore_ss hv _ _ _ _ _ _ f.body _ _

/-- Universal supportability: every lowered function in `lowerModule m` satisfies
`fn.body.supportsSource lt` for every valid `LegalTarget` (including both `x64LegalTarget`
and `armLegalTarget`). -/
theorem lowerModule_supportsSource (m : WModule) {lt : LegalTarget} (hv : lt.valid = true) :
    ∀ fn ∈ (lowerModule m).fns, fn.body.supportsSource lt = true := fun _ hmem => by
  rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩; exact lowerFuncBody_supportsSource m f _ hv

theorem legalSig_map_toTy {lt : LegalTarget}
    (h32 : lt.legalTys T.i32 = [T.i32]) (h64 : lt.legalTys T.i64 = [T.i64]) :
    ∀ ts : List WValTy, lt.legalSig (ts.map WValTy.toTy) = ts.map WValTy.toTy
  | [] => rfl
  | .i32 :: ts => by
    simp only [List.map_cons, WValTy.toTy, LegalTarget.legalSig, h32, List.singleton_append]
    exact congrArg (T.i32 :: ·) (legalSig_map_toTy h32 h64 ts)
  | .i64 :: ts => by
    simp only [List.map_cons, WValTy.toTy, LegalTarget.legalSig, h64, List.singleton_append]
    exact congrArg (T.i64 :: ·) (legalSig_map_toTy h32 h64 ts)

/-- Every lowered function's parameter and result signatures are already legal on any target whose
`legalTys` preserves scalar `i32` and `i64` (including both `x64LegalTarget` and
`armLegalTarget`). -/
theorem lowerModule_legalSig (m : WModule) {lt : LegalTarget}
    (h32 : lt.legalTys T.i32 = [T.i32]) (h64 : lt.legalTys T.i64 = [T.i64]) :
    ∀ fn ∈ (lowerModule m).fns, lt.legalSig fn.as = fn.as ∧ lt.legalSig fn.rs = fn.rs :=
  fun _ hmem => by
    rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩
    simp only [lowerFn, wasmAbiResults, wasmRetSig, LegalTarget.legalSig, h32, h64,
      List.cons_append, List.nil_append]
    exact ⟨congrArg (T.i64 :: T.i64 :: ·) (legalSig_map_toTy h32 h64 _),
      congrArg (T.i32 :: T.i64 :: ·) (legalSig_map_toTy h32 h64 _)⟩

end SupportsSourceProofs

end LeanQbe.T.Wasm
