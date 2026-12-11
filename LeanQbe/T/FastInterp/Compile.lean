module

public import LeanQbe.T.FastInterp.FrontendCommon

/-!
# FastInterp Pure Bytecode Compiler

Pure, single-pass compiler from `LeanQbe.T.Module` (`TFlat`) to flat `FastInterp.Prog` with NO
label back-patching:
* `Module.fiSupported : Bool` and `compile : Module → Except CompileError Prog` validate the
  supported scalar fragment (`.bool` and `.bits n` with `n ≤ 64`, `mem` byte widths `1/2/4/8`,
  no floats, pairs/SIMD, `ternlog`, `fshl/fshr`, `cls`, `rbit`, `blend`, or externs; `.exit`
  lowers to `.trap`).
* `size (dctx : DepthCtx) : TFlat rs → Nat` and `emit (base : Nat) (ctx : Ctx) : TFlat rs →
  List Instr` lay out `group` blocks as `[k][body₁][body₂]…` so `(emit base ctx tf).length =
  size ctx.toDepth tf` holds unconditionally without label back-patching.
* Clean parallel-move lowering for `jump j args`: drops self-moves (`dst == src`), uses direct
  sequential moves when no argument reads a slot overwritten by an earlier move (syntactically
  checked via `noOverwrite`), and otherwise stages moves through scratch slots `≥ max depth
  (savedDepth + arity)`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Parallel-Move Lowering -/

/-- Emit one single-move instruction (`mov` or `movI`). -/
def emitSrcMove (dst : Slot) : JumpSrc → Instr
  | .slot s => .mov dst s
  | .imm v => .movI dst v

/-- Emit parallel moves + `jmp` for `jump`. -/
def emitJumpMoves (depth dstBase tgtPc : Nat) {ts : List Ty}
    (args : Tup (Arg K) ts) : List Instr :=
  let moves := collectJumpMoves depth dstBase args
  if noOverwrite [] moves then
    moves.map (fun (d, src) => emitSrcMove d src) ++ [.jmp (UInt32.ofNat tgtPc)]
  else
    let scratchBase := max depth (dstBase + ts.length)
    let phase1 := moves.mapIdx fun i (_, src) =>
      emitSrcMove (UInt16.ofNat (scratchBase + i)) src
    let phase2 := moves.mapIdx fun i (d, _) =>
      .mov d (UInt16.ofNat (scratchBase + i))
    phase1 ++ phase2 ++ [.jmp (UInt32.ofNat tgtPc)]

/-! ## Operand Materialization and Instruction Lowering -/

/-- Ensure `a` resides in a `Slot`: returns `(preInstrs, slot, nextScratch)`. -/
def materializeArg (depth scratch : Nat) {t : Ty} :
    Arg K t → List Instr × Slot × Nat
  | .var i => ([], slotOf depth i, scratch)
  | .imm c =>
    let s := UInt16.ofNat scratch
    ([.movI s (encVal c)], s, scratch + 1)

/-- Copy a tuple of `Arg K`s sequentially into `[dstBase, dstBase + ts.length)`. -/
def emitArgsTo (depth dstBase : Nat) : {ts : List Ty} → Tup (Arg K) ts → List Instr
  | [], () => []
  | _ :: _, (a, as) =>
    emitSrcMove (UInt16.ofNat dstBase) (jumpSrcOfArg depth a) ::
      emitArgsTo depth (dstBase + 1) as

/-- Emit a unary instruction on `a`, writing to `depth`. -/
def emitUnary (depth : Nat) {t : Ty} (a : Arg K t) (mk : Slot → Slot → Instr) : List Instr :=
  let d := UInt16.ofNat depth
  let (pre, sa, _) := materializeArg depth depth a
  pre ++ [mk d sa]

/-- Emit a 1-instruction move (`mov` or `movI`) of `a` into `depth`. -/
def emitMoveArg (depth : Nat) {t : Ty} (a : Arg K t) : List Instr :=
  [emitSrcMove (UInt16.ofNat depth) (jumpSrcOfArg depth a)]

/-- Emit a commutative binary instruction with immediate RHS specialization. -/
def emitBinComm (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → Instr)
    (mkRI : Slot → Slot → UInt64 → Instr) : List Instr :=
  let d := UInt16.ofNat depth
  match a, b with
  | .var i, .imm c => [mkRI d (slotOf depth i) (encVal c)]
  | .imm c, .var i => [mkRI d (slotOf depth i) (encVal c)]
  | .imm c1, .imm c2 => [.movI d (encVal c1), mkRI d d (encVal c2)]
  | .var i, .var j => [mkRR d (slotOf depth i) (slotOf depth j)]

/-- Emit a non-commutative binary instruction with immediate RHS specialization. -/
def emitBinNonComm (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → Instr)
    (mkRI : Slot → Slot → UInt64 → Instr) : List Instr :=
  let d := UInt16.ofNat depth
  match a, b with
  | .var i, .imm c => [mkRI d (slotOf depth i) (encVal c)]
  | .imm c1, .imm c2 => [.movI d (encVal c1), mkRI d d (encVal c2)]
  | .imm c, .var j => [.movI d (encVal c), mkRR d d (slotOf depth j)]
  | .var i, .var j => [mkRR d (slotOf depth i) (slotOf depth j)]

/-- Emit a shift/rotate instruction of bit-width `n` with immediate count specialization. -/
def emitShift (depth n : Nat) (a b : Arg K (.bits n))
    (mkRR : Slot → Slot → Slot → Instr)
    (mkRI : Slot → Slot → UInt8 → Instr) : List Instr :=
  let d := UInt16.ofNat depth
  if n == 0 then [.movI d 0]
  else
    match a, b with
    | .var i, .imm c => [mkRI d (slotOf depth i) (UInt8.ofNat (c.toNat % n))]
    | .imm c1, .imm c2 => [.movI d (encVal c1), mkRI d d (UInt8.ofNat (c2.toNat % n))]
    | .imm c, .var j => [.movI d (encVal c), mkRR d d (slotOf depth j)]
    | .var i, .var j => [mkRR d (slotOf depth i) (slotOf depth j)]

/-- Emit an integer comparison with immediate RHS / swapped-LHS specialization. -/
def emitCmp (depth : Nat) (o : CmpOp) {t : Ty} (sh : UInt8) (a b : Arg K t) : List Instr :=
  let d := UInt16.ofNat depth
  match a, b with
  | .var i, .imm c => [.cmpI (cmpCode o) d (slotOf depth i) (encVal c) sh]
  | .imm c, .var j => [.cmpI (cmpCode o.swap) d (slotOf depth j) (encVal c) sh]
  | .imm c1, .imm c2 => [.movI d (encVal c1), .cmpI (cmpCode o) d d (encVal c2) sh]
  | .var i, .var j => [.cmp (cmpCode o) d (slotOf depth i) (slotOf depth j) sh]

/-- Emit a binary instruction without immediate specialization. -/
def emitBinNoImm (depth : Nat) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2)
    (mkRR : Slot → Slot → Slot → Instr) : List Instr :=
  let d := UInt16.ofNat depth
  let (pre1, sa, sc1) := materializeArg depth depth a
  let (pre2, sb, _) := materializeArg depth sc1 b
  pre1 ++ pre2 ++ [mkRR d sa sb]

/-- Emit a 2-result binary instruction writing `(d0, d1) := (depth, depth + 1)`. -/
def emitBin2 (depth : Nat) {t : Ty} (a b : Arg K t)
    (mk : Slot → Slot → Slot → Slot → Instr) : List Instr :=
  let d0 := UInt16.ofNat depth
  let d1 := UInt16.ofNat (depth + 1)
  let (pre1, sa, sc1) := materializeArg depth depth a
  let (pre2, sb, _) := materializeArg depth sc1 b
  pre1 ++ pre2 ++ [mk d0 d1 sa sb]

/-- Emit a 3-input, 1-result instruction writing `depth`. -/
def emitTern (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → Instr) : List Instr :=
  let d := UInt16.ofNat depth
  let (pre0, s0, sc1) := materializeArg depth depth a0
  let (pre1, s1, sc2) := materializeArg depth sc1 a1
  let (pre2, s2, _) := materializeArg depth sc2 a2
  pre0 ++ pre1 ++ pre2 ++ [mk d s0 s1 s2]

/-- Emit a 3-input, 2-result instruction writing `(depth, depth + 1)`. -/
def emitTern2 (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → Slot → Instr) : List Instr :=
  let d0 := UInt16.ofNat depth
  let d1 := UInt16.ofNat (depth + 1)
  let (pre0, s0, sc1) := materializeArg depth depth a0
  let (pre1, s1, sc2) := materializeArg depth sc1 a1
  let (pre2, s2, _) := materializeArg depth sc2 a2
  pre0 ++ pre1 ++ pre2 ++ [mk d0 d1 s0 s1 s2]

/-- Lower one supported `Op K ts` at value depth `depth`. -/
def emitOp (depth : Nat) : {ts : List Ty} → Op K ts → List Instr
  | _, ⟨.copy _, (a, ())⟩ | _, ⟨.declassify _, (a, ())⟩ => emitMoveArg depth a
  | _, ⟨.add .bool, (a, b, ())⟩ => emitBinComm depth a b .xor .xorI
  | _, ⟨.add (.bits n), (a, b, ())⟩ =>
    let m := widthMask n
    emitBinComm depth a b (fun d sa sb => .addM d sa sb m) (fun d sa imm => .addI d sa imm m)
  | _, ⟨.sub .bool, (a, b, ())⟩ => emitBinComm depth a b .xor .xorI
  | _, ⟨.sub (.bits n), (a, b, ())⟩ =>
    let m := widthMask n
    emitBinNonComm depth a b (fun d sa sb => .subM d sa sb m) (fun d sa imm => .subI d sa imm m)
  | _, ⟨.mul .bool, (a, b, ())⟩ => emitBinComm depth a b .and .andI
  | _, ⟨.mul (.bits n), (a, b, ())⟩ =>
    let m := widthMask n
    emitBinComm depth a b (fun d sa sb => .mulM d sa sb m) (fun d sa imm => .mulI d sa imm m)
  | _, ⟨.neg .bool, (a, ())⟩ => emitMoveArg depth a
  | _, ⟨.neg (.bits n), (a, ())⟩ => emitUnary depth a (fun d sa => .negM d sa (widthMask n))
  | _, ⟨.and .bool, (a, b, ())⟩ | _, ⟨.and (.bits _), (a, b, ())⟩ =>
    emitBinComm depth a b .and .andI
  | _, ⟨.or .bool, (a, b, ())⟩ | _, ⟨.or (.bits _), (a, b, ())⟩ =>
    emitBinComm depth a b .or .orI
  | _, ⟨.xor .bool, (a, b, ())⟩ | _, ⟨.xor (.bits _), (a, b, ())⟩ =>
    emitBinComm depth a b .xor .xorI
  | _, ⟨.not .bool, (a, ())⟩ => emitUnary depth a (fun d sa => .notM d sa 1)
  | _, ⟨.not (.bits n), (a, ())⟩ => emitUnary depth a (fun d sa => .notM d sa (widthMask n))
  | _, ⟨.shl .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.shl (.bits n), (a, b, ())⟩ =>
    let nw := UInt8.ofNat n
    let m := widthMask n
    emitShift depth n a b (fun d sa sb => .shlM d sa sb nw m) (fun d sa amt => .shlI d sa amt m)
  | _, ⟨.lshr .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.lshr (.bits n), (a, b, ())⟩ =>
    let nw := UInt8.ofNat n
    emitShift depth n a b (fun d sa sb => .lshr d sa sb nw) .lshrI
  | _, ⟨.ashr .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.ashr (.bits n), (a, b, ())⟩ =>
    let nw := UInt8.ofNat n
    let sh := UInt8.ofNat (64 - n)
    let m := widthMask n
    emitShift depth n a b
      (fun d sa sb => .ashr d sa sb nw m) (fun d sa amt => .ashrI d sa amt sh m)
  | _, ⟨.rotl .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.rotl (.bits n), (a, b, ())⟩ =>
    let nw := UInt8.ofNat n
    let m := widthMask n
    emitShift depth n a b
      (fun d sa sb => .rotl d sa sb nw m) (fun d sa amt => .rotlI d sa amt nw m)
  | _, ⟨.rotr .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.rotr (.bits n), (a, b, ())⟩ =>
    let nw := UInt8.ofNat n
    let m := widthMask n
    emitShift depth n a b
      (fun d sa sb => .rotr d sa sb nw m) (fun d sa amt => .rotrI d sa amt nw m)
  | _, ⟨.bswap .bool, (a, ())⟩ => emitMoveArg depth a
  | _, ⟨.bswap (.bits n), (a, ())⟩ =>
    let nb := 8 * (n / 8)
    if nb == 0 then [.movI (UInt16.ofNat depth) 0]
    else emitUnary depth a (fun d sa => .bswap d sa (UInt8.ofNat (64 - nb)))
  | _, ⟨.bswap _, _⟩ => [.trap]
  | _, ⟨.clz n, (a, ())⟩ =>
    if n == 0 then [.movI (UInt16.ofNat depth) 0]
    else emitUnary depth a (fun d sa => .clz d sa (UInt8.ofNat (64 - n)))
  | _, ⟨.ctz n, (a, ())⟩ =>
    if n == 0 then [.movI (UInt16.ofNat depth) 0]
    else emitUnary depth a (fun d sa => .ctz d sa (UInt8.ofNat n))
  | _, ⟨.popcnt n, (a, ())⟩ =>
    if n == 0 then [.movI (UInt16.ofNat depth) 0]
    else emitUnary depth a .popcnt
  | _, ⟨.cmp o .bool _ _, (a, b, ())⟩ => emitCmp depth o 63 a b
  | _, ⟨.cmp o (.bits n) _ _, (a, b, ())⟩ =>
    let sh := if n == 0 then 0 else UInt8.ofNat (64 - n)
    emitCmp depth o sh a b
  | _, ⟨.select _, (c, a, b, ())⟩ => emitTern depth c a b .select
  | _, ⟨.zext m n, (a, ())⟩ =>
    if m ≤ n then emitUnary depth a .zext
    else emitUnary depth a (fun d sa => .trunc d sa (widthMask n))
  | _, ⟨.sext m n, (a, ())⟩ =>
    if !(m ≤ n) then emitUnary depth a (fun d sa => .trunc d sa (widthMask n))
    else if m == 0 then [.movI (UInt16.ofNat depth) 0]
    else emitUnary depth a (fun d sa => .sext d sa (UInt8.ofNat (64 - m)) (widthMask n))
  | _, ⟨.trunc m n, (a, ())⟩ =>
    if n ≤ m then emitUnary depth a (fun d sa => .trunc d sa (widthMask n))
    else emitUnary depth a .zext
  | _, ⟨.ofBool n, (c, ())⟩ =>
    emitUnary depth c (fun d sa => .trunc d sa (widthMask n))
  | _, ⟨.addc n, (a, b, c, ())⟩ =>
    let nw := UInt8.ofNat n
    let m := widthMask n
    emitTern2 depth a b c (fun d0 d1 sa sb sc => .addc d0 d1 sa sb sc nw m)
  | _, ⟨.subb n, (a, b, c, ())⟩ =>
    let m := widthMask n
    emitTern2 depth a b c (fun d0 d1 sa sb sc => .subb d0 d1 sa sb sc m)
  | _, ⟨.umulw n, (a, b, ())⟩ =>
    if n == 0 then [.movI (UInt16.ofNat depth) 0, .movI (UInt16.ofNat (depth + 1)) 0]
    else
      let nw := UInt8.ofNat n
      let m := widthMask n
      emitBin2 depth a b (fun d0 d1 sa sb => .umulw d0 d1 sa sb nw m)
  | _, ⟨.smulw n, (a, b, ())⟩ =>
    if n == 0 then [.movI (UInt16.ofNat depth) 0, .movI (UInt16.ofNat (depth + 1)) 0]
    else
      let nw := UInt8.ofNat n
      let sh := UInt8.ofNat (64 - n)
      let m := widthMask n
      emitBin2 depth a b (fun d0 d1 sa sb => .smulw d0 d1 sa sb nw sh m)
  | _, ⟨.udiv n, (a, b, ())⟩ =>
    if n == 0 then [.trap] else emitBinNoImm depth a b .udiv
  | _, ⟨.sdiv n, (a, b, ())⟩ =>
    if n == 0 then [.trap]
    else
      let sh := UInt8.ofNat (64 - n)
      let m := widthMask n
      emitBinNoImm depth a b (fun d sa sb => .sdiv d sa sb sh m)
  | _, ⟨.urem n, (a, b, ())⟩ =>
    if n == 0 then [.trap] else emitBinNoImm depth a b .urem
  | _, ⟨.srem n, (a, b, ())⟩ =>
    if n == 0 then [.trap]
    else
      let sh := UInt8.ofNat (64 - n)
      let m := widthMask n
      emitBinNoImm depth a b (fun d sa sb => .srem d sa sb sh m)
  | _, ⟨.udiv0 n, (a, b, ())⟩ =>
    if n == 0 then [.movI (UInt16.ofNat depth) 0] else emitBinNoImm depth a b .udiv0
  | _, ⟨.sdiv0 n, (a, b, ())⟩ =>
    if n == 0 then [.movI (UInt16.ofNat depth) 0]
    else
      let sh := UInt8.ofNat (64 - n)
      let m := widthMask n
      emitBinNoImm depth a b (fun d sa sb => .sdiv0 d sa sb sh m)
  | _, ⟨.bitcast _ _ _, (a, ())⟩ => emitMoveArg depth a
  | _, ⟨.prefetch _, _⟩ => []
  | _, _ => [.trap]

/-- Number of instructions emitted by `emitOp depth op` (independent of `depth`). -/
def sizeOp {ts : List Ty} (op : Op K ts) : Nat :=
  (emitOp 0 op).length

/-- Lower `load t a` at `depth`. -/
def emitLoad (depth : Nat) (t : Ty) (a : Arg K i64) : List Instr :=
  let d := UInt16.ofNat depth
  let (pre, sa, _) := materializeArg depth depth a
  let ins := match t with
    | .bool => .ldBool d sa
    | .bits n =>
      let m := widthMask n
      match (n + 7) / 8 with
      | 1 => .ld1 d sa m
      | 2 => .ld2 d sa m
      | 4 => .ld4 d sa m
      | 8 => .ld8 d sa m
      | _ => .trap
    | _ => .trap
  pre ++ [ins]

/-- Lower `store v a` at `depth`. -/
def emitStore (depth : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64) : List Instr :=
  let (pre1, sv, sc1) := materializeArg depth depth v
  let (pre2, sa, _) := materializeArg depth sc1 a
  let ins := match t with
    | .bool => .st1 sv sa
    | .bits n =>
      match (n + 7) / 8 with
      | 1 => .st1 sv sa
      | 2 => .st2 sv sa
      | 4 => .st4 sv sa
      | 8 => .st8 sv sa
      | _ => .trap
    | _ => .trap
  pre1 ++ pre2 ++ [ins]

/-- Lower `ret vs` at `depth`. -/
def emitRet (depth : Nat) : {rs : List Ty} → Tup (Arg K) rs → List Instr
  | [], () => [.ret 0]
  | [_], (.var i, ()) => [.ret (slotOf depth i)]
  | _ :: _, vs => emitArgsTo depth depth vs ++ [.ret (UInt16.ofNat depth)]

/-! ## Instruction Size Calculation (`size`) and Pure Code Emission (`emit`) -/

mutual
/-- Exact emitted bytecode length for `TFlat rs` under depth context `dctx`, independent of PCs. -/
def size (dctx : DepthCtx) {rs : List Ty} : TFlat rs → Nat
  | .let_ (ts := ts) op k => sizeOp op + size (dctx.pushDepth ts.length) k
  | .roAddr _ _ => 1
  | .load _ a k => argImmCost a + 1 + size (dctx.pushDepth 1) k
  | .store v a k => argImmCost v + argImmCost a + 1 + size dctx k
  | .call _ (as := as) bs _ k _ => as.length + 1 + size (dctx.pushDepth bs.length) k
  | .callTable _ (as := as) bs idx _ k =>
    as.length + argImmCost idx + 1 + size (dctx.pushDepth bs.length) k
  | .stackalloc _ _ _ _ _ => 1
  | .jnz (.imm true) t _ => size dctx t
  | .jnz (.imm false) _ e => size dctx e
  | .jnz (.var _) t e => 1 + size dctx e + size dctx t
  | .jump j args =>
    match listNatGet? dctx.lbls j with
    | none => 1
    | some savedDepth => sizeJumpMoves dctx.depth savedDepth args
  | .ret vs => sizeRet vs
  | .exit _ _ => 1
  | .hlt => 1
  | .group (sig := sig) bodies k =>
    let dctx' : DepthCtx :=
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls }
    size dctx' k + sizeBlocks dctx' bodies

/-- Exact emitted bytecode length for `TBlocks rs sig` laid out sequentially. -/
def sizeBlocks (dctx : DepthCtx) {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons (ts := ts) b bs => size (dctx.pushDepth ts.length) b + sizeBlocks dctx bs
end

/-- Build `LblInfo` entries for each block of a `group` starting at `pc`, prepending in
newest-first order matching `pushTBlocks`. -/
def collectGroupLbls {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → List LblInfo → List LblInfo
  | _, .nil, _, acc => acc
  | _, .cons (ts := ts) b bs, pc, acc =>
    let sz := size (dctx'.pushDepth ts.length) b
    let info : LblInfo := ⟨pc, savedDepth, ts.length⟩
    collectGroupLbls dctx' savedDepth bs (pc + sz) (info :: acc)

mutual
/-- Emit flat bytecode for `TFlat rs` placed starting at `base` under `ctx`. -/
def emit (base : Nat) (ctx : Ctx) {rs : List Ty} : TFlat rs → List Instr
  | .let_ (ts := ts) op k =>
    let codeOp := emitOp ctx.depth op
    codeOp ++ emit (base + codeOp.length) (ctx.pushDepth ts.length) k
  | .roAddr _ _ => [.trap]
  | .load t a k =>
    let codeLd := emitLoad ctx.depth t a
    codeLd ++ emit (base + codeLd.length) (ctx.pushDepth 1) k
  | .store v a k =>
    let codeSt := emitStore ctx.depth v a
    codeSt ++ emit (base + codeSt.length) ctx k
  | .call f (as := as) bs args k _ =>
    let pre := emitArgsTo ctx.depth ctx.depth args
    let callIns := match lookupFnIdx ctx.fnTable f as bs with
      | some idx => .call (UInt32.ofNat idx) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
      | none => .trap
    pre ++ [callIns] ++ emit (base + pre.length + 1) (ctx.pushDepth bs.length) k
  | .callTable tbl (as := as) bs idx args k =>
    let preArgs := emitArgsTo ctx.depth ctx.depth args
    let (preIdx, idxSlot, _) := materializeArg ctx.depth (ctx.depth + as.length) idx
    let callIns := match lookupCallTableIdx ctx.ctTable tbl as bs with
      | some tblIdx =>
        .callTable (UInt32.ofNat tblIdx) idxSlot
          (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
      | none => .trap
    preArgs ++ preIdx ++ [callIns] ++
      emit (base + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) k
  | .stackalloc _ _ _ _ _ => [.trap]
  | .jnz (.imm true) t _ => emit base ctx t
  | .jnz (.imm false) _ e => emit base ctx e
  | .jnz (.var i) t e =>
    let szE := size ctx.toDepth e
    let brIns := Instr.jnz (slotOf ctx.depth i) (UInt32.ofNat (base + 1 + szE))
    [brIns] ++ emit (base + 1) ctx e ++ emit (base + 1 + szE) ctx t
  | .jump j args =>
    match listLblGet? ctx.lbls j with
    | none => [.trap]
    | some info => emitJumpMoves ctx.depth info.savedDepth info.pc args
  | .ret vs => emitRet ctx.depth vs
  | .exit _ _ => [.trap]
  | .hlt => [.trap]
  | .group (sig := sig) bodies k =>
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let kSize := size dctx' k
    let lbls' := collectGroupLbls dctx' ctx.depth bodies (base + kSize) ctx.lbls
    let ctx' := { ctx with lbls := lbls' }
    emit base ctx' k ++ emitBlocks (base + kSize) ctx' bodies

/-- Emit flat bytecode for `TBlocks rs sig` starting at `base`. -/
def emitBlocks (base : Nat) (ctx : Ctx) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List Instr
  | _, .nil => []
  | _, .cons (ts := ts) b bs =>
    let bodyCtx := ctx.pushDepth ts.length
    let codeB := emit base bodyCtx b
    codeB ++ emitBlocks (base + codeB.length) ctx bs
end

/-! ## Slot Accounting and Whole-Module Compilation -/

/-- Minimum `numSlots` required by a single instruction given function `retCount` and
`fnMeta` (`(arity, retCount)` per function index). -/
def instrReqSlots (fnMeta : Array (Nat × Nat)) (retCount : Nat) : Instr → Nat
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .shlM d a b _ _ | .lshr d a b _ | .ashr d a b _ _
  | .rotl d a b _ _ | .rotr d a b _ _
  | .cmp _ d a b _ | .udiv d a b | .sdiv d a b _ _
  | .urem d a b | .srem d a b _ _ | .udiv0 d a b | .sdiv0 d a b _ _ =>
    max (d.toNat + 1) (max (a.toNat + 1) (b.toNat + 1))
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .shlI d a _ _ | .lshrI d a _ | .ashrI d a _ _ _
  | .rotlI d a _ _ _ | .rotrI d a _ _ _
  | .mov d a | .cmpI _ d a _ _ | .zext d a | .sext d a _ _ | .trunc d a _
  | .clz d a _ | .ctz d a _ | .popcnt d a | .bswap d a _
  | .ld1 d a _ | .ld2 d a _ | .ld4 d a _ | .ld8 d a _ | .ldBool d a
  | .st1 d a | .st2 d a | .st4 d a | .st8 d a =>
    max (d.toNat + 1) (a.toNat + 1)
  | .movI d _ | .stackAddr d _ | .jnz d _ => d.toNat + 1
  | .select d c a b | .umulw d c a b _ _ | .smulw d c a b _ _ _ =>
    max (max (d.toNat + 1) (c.toNat + 1)) (max (a.toNat + 1) (b.toNat + 1))
  | .addc d0 d1 a b c _ _ | .subb d0 d1 a b c _ =>
    max (max (d0.toNat + 1) (d1.toNat + 1))
      (max (a.toNat + 1) (max (b.toNat + 1) (c.toNat + 1)))
  | .jmp _ | .trap => 0
  | .call fnIdx argBase retBase =>
    match fnMeta[fnIdx.toNat]? with
    | none => 0
    | some (arity, rCnt) => max (argBase.toNat + arity) (retBase.toNat + rCnt)
  | .callTable _ idxSlot argBase retBase arity retCount =>
    max (idxSlot.toNat + 1)
      (max (argBase.toNat + arity.toNat) (retBase.toNat + retCount.toNat))
  | .ret resBase => resBase.toNat + retCount
  | .ld4x d b i _ _ | .st4x d b i _ | .ld1x d b i _ _ | .st1x d b i _
  | .ld8x d b i _ _ | .st8x d b i _ =>
    max (d.toNat + 1) (max (b.toNat + 1) (i.toNat + 1))
  | .ld8d d b _ _ | .st8d d b _ | .ld4d d b _ _ | .st4d d b _
  | .ld1d d b _ _ | .st1d d b _
  | .jeq d b _ | .jne d b _ | .jult d b _ | .juge d b _
  | .jvgt d b _ | .jvge d b _ | .incjlt d b _ =>
    max (d.toNat + 1) (b.toNat + 1)
  | .jeqI d _ _ | .jneI d _ _ | .jtst d _ _ | .jntst d _ _
  | .jsgt8 d _ | .jslt8 d _ =>
    d.toNat + 1

/-- Compute minimum `numSlots` needed for `code` given `arity` and `retCount`. -/
def computeNumSlots (fnMeta : Array (Nat × Nat)) (arity retCount : Nat)
    (code : List Instr) : Nat :=
  code.foldl (fun acc ins => max acc (instrReqSlots fnMeta retCount ins)) arity

/-- Emit instructions and construct `FnInfo` for a single `TFlatFn` at code offset `entry`. -/
def compileTFlatStep (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (entry : Nat) (fn : TFlatFn) (ctTable : List CallTableKey := []) :
    Except CompileError (Array Instr × FnInfo × String) :=
  let ctx : Ctx := { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable }
  let fnCode := emit entry ctx fn.body
  let numSlots := computeNumSlots fnMeta fn.as.length fn.rs.length fnCode
  if !(numSlots < 65536) then
    .error (.slotOverflow fn.name)
  else if !(entry + fnCode.length < 2 ^ 32) then
    .error .codeOverflow
  else
    let info : FnInfo := {
      entry := UInt32.ofNat entry
      codeLen := UInt32.ofNat fnCode.length
      arity := UInt16.ofNat fn.as.length
      retCount := UInt16.ofNat fn.rs.length
      numSlots := UInt16.ofNat numSlots
    }
    .ok (fnCode.toArray, info, fn.name)

/-- Compile all `TFlatFn`s in `fns` sequentially without running `reifyFunc`. -/
def compileTFlatFnsLoop (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (ctTable : List CallTableKey := []) (callTables : Array (Array UInt32) := #[]) :
    List TFlatFn → Array Instr → Array FnInfo → Array String → Except CompileError Prog
  | [], codeAcc, infoAcc, nameAcc =>
    if !(codeAcc.size < 2 ^ 32 && infoAcc.size < 2 ^ 32 && callTables.size < 2 ^ 32) then
      .error .codeOverflow
    else
      .ok { code := codeAcc, fns := infoAcc, fnNames := nameAcc, callTables := callTables }
  | fn :: rest, codeAcc, infoAcc, nameAcc =>
    match compileTFlatStep fnTable fnMeta codeAcc.size fn ctTable with
    | .error e => .error e
    | .ok (codeArr, info, nm) =>
      compileTFlatFnsLoop fnTable fnMeta ctTable callTables rest
        (codeAcc ++ codeArr) (infoAcc.push info) (nameAcc.push nm)

/-- Compile pre-reified `TFlatFn` functions to flat FastInterp bytecode (`0` `reifyFunc` calls). -/
def compileFlat (externs : List Extern) (fns : List TFlatFn) : Except CompileError Prog :=
  if !externs.isEmpty then
    .error (.hasExterns (externs.map (·.name)))
  else if !checkTFlatNamesNodup externs fns then
    .error .duplicateFnNames
  else
    let sigs := fns.map tflatFnSig
    match checkTFlatFns sigs fns with
    | .error e => .error e
    | .ok () =>
      let fnTable := fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
      let fnMeta := (fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
      let ctKeys := collectFnsCallTables fns
      let callTables := resolveCallTables fnTable ctKeys
      compileTFlatFnsLoop fnTable fnMeta ctKeys callTables fns #[] #[] #[]

/-- Compile a `LeanQbe.T.Module` to flat FastInterp bytecode `Prog` (`1x reifyFunc` per fn). -/
def compile (M : Module) : Except CompileError Prog :=
  if !M.externs.isEmpty then
    .error (.hasExterns (M.externs.map (·.name)))
  else if !M.checkNamesNodup then
    .error .duplicateFnNames
  else
    let sigs := M.fns.map Fn.sig
    match reifyCheckFns sigs M.fns with
    | .error e => .error e
    | .ok flatFns =>
      let fnTable := flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
      let fnMeta := (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray
      let ctKeys := collectFnsCallTables flatFns
      let callTables := resolveCallTables fnTable ctKeys
      compileTFlatFnsLoop fnTable fnMeta ctKeys callTables flatFns #[] #[] #[]

end LeanQbe.T.FastInterp
