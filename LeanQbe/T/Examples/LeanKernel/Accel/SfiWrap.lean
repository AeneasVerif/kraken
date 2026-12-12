/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec

/-!
# Unconditional SFI Wrapper (`sfiWrap`), `ModuleOk`, & Unchecked Machine Model (`Accel/SfiWrap`)

Unifies Mode S (unconditional total SFI — safe even under inconsistent local contexts `(h : False)`
or `sorry`) and Mode V (statically safe modules) via a single IR predicate
`ModuleOk : FlatMod0 → Prop` and total pass `sfiWrap : FlatMod0 → FlatMod0`:

1. **`ModuleOk m` (`moduleOkBool m = true`)**:
   - Valid header & 6-register ABI (`headerOk m`), non-empty function code ending in a terminator,
     all register/jump/call operands in range.
   - **Inline SFI guard discipline**:
     - Every `load{8,32,64}` / `store{8,32,64}` at `pc` is immediately preceded by
       `sfiCheckMem ins.src1 (memOpWidth ins.op)` at `pc - 1`.
     - Every `call` at `pc` is immediately preceded by `sfiCheckDepth` at `pc - 1`.
     - No `jmp`/`jnz` target lands directly on a guarded `load`/`store`/`call`.
2. **`sfiWrap : FlatMod0 → FlatMod0`**:
   - Idempotent on `ModuleOk` modules; maps malformed headers (`¬ headerOk p`) to `trapMod0`;
     otherwise rewrites every function by turning invalid instructions into `trap`, guarding
     every valid `load`/`store` with `sfiCheckMem`, guarding every valid `call` with
     `sfiCheckDepth`, remapping all jump targets via `pcMap`, and appending a trailing `trap`.
3. **Unchecked Native-Machine Model (`stepUnchecked`, `runUnchecked`, `GuardInv`)**:
   - Models raw native execution where `load`/`store` and `call` omit internal bounds/depth checks;
     under `ModuleOk m`, `GuardInv m` guarantees every memory access is strictly in
     `[0, inLen + outLen + scrLen)` and every `call` has `0 < remDepth`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Opcode Classifiers & Structural Instruction Validation -/

def isLoadOp (op : Nat) : Bool :=
  match opKind op with | .load => true | _ => false

def isStoreOp (op : Nat) : Bool :=
  match opKind op with | .store => true | _ => false

def isMemOp (op : Nat) : Bool :=
  match opKind op with | .load | .store => true | _ => false

def isGuardedOp (op : Nat) : Bool :=
  match opKind op with | .load | .store | .call => true | _ => false

def isTerminatorOp (op : Nat) : Bool :=
  match opKind op with | .jmp | .ret | .trap => true | _ => false

/-- Exact static operand validity of one instruction `ins` inside `fn` of `fns`,
matching the dynamic operand checks in `stepInstr`. -/
def instrValidRaw (fns : List FlatFn0) (fn : FlatFn0) (ins : Instr0) : Bool :=
  let nr := fn.numRegs
  match opKind ins.op with
  | .constLo | .constHi => Nat.ble (ins.dst + 1) nr
  | .mov => Nat.ble (ins.dst + 1) nr && Nat.ble (ins.src1 + 1) nr
  | .binOp =>
    Nat.ble (ins.dst + 1) nr && Nat.ble (ins.src1 + 1) nr && Nat.ble (ins.src2 + 1) nr
  | .load => Nat.ble (ins.dst + 1) nr && Nat.ble (ins.src1 + 1) nr
  | .store => Nat.ble (ins.src1 + 1) nr && Nat.ble (ins.src2 + 1) nr
  | .jmp => Nat.ble (ins.imm + 1) fn.code.length
  | .jnz => Nat.ble (ins.src1 + 1) nr && Nat.ble (ins.imm + 1) fn.code.length
  | .call =>
    if Nat.ble (ins.dst + 1) nr then
      match getFn? fns ins.imm with
      | none => false
      | some callee => Nat.beq ins.src2 callee.numArgs && Nat.ble (ins.src1 + ins.src2) nr
    else false
  | .ret | .checkMem => Nat.ble (ins.src1 + 1) nr
  | .checkDepth | .trap => true
  | .bad => false

/-! ## 2. Decidable `ModuleOk` Static SFI & CFG Safety Checker -/

/-- Check that a guarded `load`/`store`/`call` at `pc` is immediately preceded by its exact
inline SFI guard instruction. -/
def guardAtOk (code : List Instr0) (pc : Nat) (ins : Instr0) : Bool :=
  match opKind ins.op with
  | .load | .store =>
    match pc with
    | 0 => false
    | prev + 1 =>
      match getInstr? code prev with
      | some prevIns => decide (prevIns = mkSfiCheckMem ins.src1 (memOpWidth ins.op))
      | none => false
  | .call =>
    match pc with
    | 0 => false
    | prev + 1 =>
      match getInstr? code prev with
      | some prevIns => decide (prevIns = mkSfiCheckDepth)
      | none => false
  | _ => true

/-- Check that `jmp`/`jnz` targets do not land directly on a guarded `load`/`store`/`call`. -/
def jumpTargetOk (code : List Instr0) (ins : Instr0) : Bool :=
  match opKind ins.op with
  | .jmp | .jnz =>
    match getInstr? code ins.imm with
    | some tgt => !isGuardedOp tgt.op
    | none => false
  | _ => true

def codeOkAux (fns : List FlatFn0) (fn : FlatFn0) : Nat → List Instr0 → Bool
  | _, [] => true
  | pc, ins :: rest =>
    instrValidRaw fns fn ins &&
    guardAtOk fn.code pc ins &&
    jumpTargetOk fn.code ins &&
    codeOkAux fns fn (pc + 1) rest

def fnOkBool (fns : List FlatFn0) (fn : FlatFn0) : Bool :=
  Nat.ble 1 fn.code.length &&
  (match getInstr? fn.code (fn.code.length - 1) with
   | some last => isTerminatorOp last.op
   | none => false) &&
  codeOkAux fns fn 0 fn.code

def fnsOkBool (allFns : List FlatFn0) : List FlatFn0 → Bool
  | [] => true
  | fn :: rest => fnOkBool allFns fn && fnsOkBool allFns rest

/-- Decidable total safety predicate for a `FlatMod0`. -/
def moduleOkBool (m : FlatMod0) : Bool :=
  headerOk m && fnsOkBool m.fns m.fns

/-- Propositional static & inline-SFI safety predicate (`ModuleOk m`). -/
def ModuleOk (m : FlatMod0) : Prop :=
  moduleOkBool m = true

/-! ## 3. Unconditional `sfiWrap : FlatMod0 → FlatMod0` Pass -/

/-- Canonical safe trapping module returned by `sfiWrap` on malformed headers. -/
def trapMod0 : FlatMod0 :=
  { outLen := 0
    maxDepth := 0
    fns := [{ numArgs := abiNumArgs, numRegs := abiNumArgs, code := [mkTrap] }] }

/-- Number of emitted instructions (`2` for valid guarded ops, `1` otherwise). -/
def emitLen (fns : List FlatFn0) (fn : FlatFn0) (ins : Instr0) : Nat :=
  if instrValidRaw fns fn ins && isGuardedOp ins.op then 2 else 1

/-- Prefix-sum PC map of length `code.length + 1` mapping each original PC (and end-of-code)
to its starting PC in the wrapped instruction stream. -/
def buildPcMapAux (fns : List FlatFn0) (fn : FlatFn0) (acc : Nat) : List Instr0 → List Nat
  | [] => [acc]
  | ins :: rest => acc :: buildPcMapAux fns fn (acc + emitLen fns fn ins) rest

def pcMap (fns : List FlatFn0) (fn : FlatFn0) : List Nat :=
  buildPcMapAux fns fn 0 fn.code

/-- Emit the wrapped instruction chunk for one original instruction `ins`. -/
def emitInstr (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) (ins : Instr0) : List Instr0 :=
  if !instrValidRaw fns fn ins then
    [mkTrap]
  else
    match opKind ins.op with
    | .load | .store => [mkSfiCheckMem ins.src1 (memOpWidth ins.op), ins]
    | .call => [mkSfiCheckDepth, ins]
    | .jmp | .jnz => [{ ins with imm := nthNat pm ins.imm }]
    | _ => [ins]

def wrapCodeAux (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) :
    List Instr0 → List Instr0
  | [] => [mkTrap]
  | ins :: rest => emitInstr fns fn pm ins ++ wrapCodeAux fns fn pm rest

def wrapFn (fns : List FlatFn0) (fn : FlatFn0) : FlatFn0 :=
  { fn with code := wrapCodeAux fns fn (pcMap fns fn) fn.code }

def wrapMod0 (p : FlatMod0) : FlatMod0 :=
  { p with fns := p.fns.map (wrapFn p.fns) }

/-- **Unconditional SFI Wrapper (`sfiWrap`)**: wraps every memory load/store and call with inline
bounds/depth checks and sanitizes all malformed headers/instructions so `∀ p, ModuleOk (sfiWrap p)`
holds unconditionally (even under inconsistent local contexts or `sorry`). -/
def sfiWrap (p : FlatMod0) : FlatMod0 :=
  if moduleOkBool p then p
  else if headerOk p then wrapMod0 p
  else trapMod0

/-! ## 4. Unchecked Native-Machine Model (`stepUnchecked`, `runUnchecked`, `GuardInv`) -/

/-- Execute one instruction on an unchecked machine where `load`/`store` omit `inBounds` and
`call` omits `remDepth` / callee checks (modeling raw JIT-compiled native instructions). -/
def stepUncheckedInstr (m : FlatMod0) (st : ExecState) (ins : Instr0) : StepRes :=
  match opKind ins.op with
  | .constLo =>
    .cont { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (ins.imm % u32Mod) }
  | .constHi =>
    let lo := nthNat st.regs ins.dst % u32Mod
    let v := lo + (ins.imm % u32Mod) * u32Mod
    .cont { st with pc := st.pc + 1, regs := setNat st.regs ins.dst v }
  | .mov =>
    .cont { st with pc := st.pc + 1,
                    regs := setNat st.regs ins.dst (nthNat st.regs ins.src1 % u64Mod) }
  | .binOp =>
    let a := nthNat st.regs ins.src1 % u64Mod
    let b := nthNat st.regs ins.src2 % u64Mod
    .cont { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (evalBinOp ins.op a b) }
  | .load =>
    let w := memOpWidth ins.op
    let addr := nthNat st.regs ins.src1 % u64Mod
    .cont { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (loadLE st.mem addr w) }
  | .store =>
    let w := memOpWidth ins.op
    let addr := nthNat st.regs ins.src1 % u64Mod
    let val := nthNat st.regs ins.src2 % u64Mod
    .cont { st with pc := st.pc + 1, mem := storeLE st.mem addr val w }
  | .jmp => .cont { st with pc := ins.imm }
  | .jnz =>
    let cond := nthNat st.regs ins.src1 % u64Mod
    .cont { st with pc := if Nat.beq cond 0 then st.pc + 1 else ins.imm }
  | .call =>
    match getFn? m.fns ins.imm with
    | none => .stuck
    | some callee =>
      let args := sliceRegs st.regs ins.src1 ins.src2
      let cRegs := args ++ List.replicate (callee.numRegs - callee.numArgs) 0
      let fr : Frame := { fnIdx := st.fnIdx, pc := st.pc + 1,
                          dstReg := ins.dst, regs := st.regs }
      .cont { fnIdx := ins.imm, pc := 0, regs := cRegs,
              mem := st.mem, frames := fr :: st.frames,
              remDepth := st.remDepth - 1 }
  | .ret =>
    let rv := nthNat st.regs ins.src1 % u64Mod
    match st.frames with
    | [] => .halt rv st.mem
    | fr :: rest =>
      .cont { fnIdx := fr.fnIdx, pc := fr.pc,
              regs := setNat fr.regs fr.dstReg rv,
              mem := st.mem, frames := rest,
              remDepth := st.remDepth + 1 }
  | .checkMem =>
    if inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm then
      .cont { st with pc := st.pc + 1 }
    else .stuck
  | .checkDepth =>
    if Nat.ble 1 st.remDepth then
      .cont { st with pc := st.pc + 1 }
    else .stuck
  | .trap | .bad => .stuck

def stepUnchecked (m : FlatMod0) (st : ExecState) : StepRes :=
  match getFn? m.fns st.fnIdx with
  | none => .stuck
  | some fn =>
    match getInstr? fn.code st.pc with
    | none => .stuck
    | some ins => stepUncheckedInstr m st ins

def runStepsUnchecked (m : FlatMod0) : Nat → ExecState → Res (Nat × List Nat)
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
    match stepUnchecked m st with
    | .cont st' => runStepsUnchecked m fuel st'
    | .halt rc mem' => .ok (rc, mem')
    | .stuck => .stuck

def runUnchecked (m : FlatMod0) (inBuf scrLen fuel : Nat) : Res (Nat × Nat) :=
  match initState m inBuf scrLen with
  | none => .stuck
  | some (st0, inLen) =>
    match runStepsUnchecked m fuel st0 with
    | .ok (rc, mem') => .ok (rc, encodeBytesNat ((mem'.drop inLen).take m.outLen))
    | .stuck => .stuck
    | .outOfFuel => .outOfFuel

/-- Saved call-frame invariant for `GuardInv`. -/
def FrameOk (m : FlatMod0) (fr : Frame) : Prop :=
  ∃ fn ins,
    getFn? m.fns fr.fnIdx = some fn ∧
    getInstr? fn.code fr.pc = some ins ∧
    isGuardedOp ins.op = false ∧
    fr.dstReg < fn.numRegs ∧
    fr.regs.length = fn.numRegs

/-- Runtime SFI guard invariant: whenever `GuardInv m st` holds, any `load`/`store` at `st.pc`
is strictly in-bounds `[0, st.mem.length)` and any `call` at `st.pc` has `0 < st.remDepth`. -/
def GuardInv (m : FlatMod0) (st : ExecState) : Prop :=
  ∃ fn ins,
    getFn? m.fns st.fnIdx = some fn ∧
    getInstr? fn.code st.pc = some ins ∧
    st.regs.length = fn.numRegs ∧
    (∀ fr, fr ∈ st.frames → FrameOk m fr) ∧
    (isMemOp ins.op = true →
      inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) = true) ∧
    (opKind ins.op = .call → 0 < st.remDepth)

/-- Explicit per-step memory & call-depth safety predicate for raw native execution. -/
def StepMemDepthSafe (m : FlatMod0) (st : ExecState) : Prop :=
  ∃ fn ins,
    getFn? m.fns st.fnIdx = some fn ∧
    getInstr? fn.code st.pc = some ins ∧
    (isMemOp ins.op = true →
      nthNat st.regs ins.src1 % u64Mod + memOpWidth ins.op ≤ st.mem.length) ∧
    (opKind ins.op = .call → 0 < st.remDepth)

end

end LeanQbe.T.Examples.LeanKernel.Accel
