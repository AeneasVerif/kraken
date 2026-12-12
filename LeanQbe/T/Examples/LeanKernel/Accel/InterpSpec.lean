/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0

/-!
# Minimal Pure-`Nat` Reference Interpreter Specification (`Examples/LeanKernel/Accel/InterpSpec`)

Pure `Nat`/`List`/`Bool` reference operational semantics for `LQB0` (`EnvPinned` closure core):
- Fixed **6-register ABI** on entry function `0`:
  `(r0=inPtr=0, r1=inLen, r2=outPtr=inLen, r3=outLen, r4=scrPtr=inLen+outLen, r5=scrLen) -> rc`
- Contiguous linear memory `[0, inLen + outLen + scrLen)` represented as `List Nat`
  (bytes `0..255`).
- Overflow-free SFI bounds check `inBounds memLen addr w := w ≤ memLen ∧ addr ≤ memLen - w`.
- Explicit call frame stack (`Frame`) with bounded `remDepth` (zero mutual recursion).
- Single fuel-indexed driver `runSteps`, module runner `runSafeMod0`, and `SizedBytes` entry
  `runSafeLqb0 (prog inBuf scrLen fuel : Nat) : Res (Nat × Nat)` returning `(rc, outBuf)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Pure-`Nat` / Pure-`List` Helpers (Zero Typeclass Bloat in `EnvPinned`) -/

def mask64 (x : Nat) : Nat := x % u64Mod

def sub64 (a b : Nat) : Nat := (a + (u64Mod - b % u64Mod)) % u64Mod

def cslt64 (a b : Nat) : Nat :=
  let sa := Nat.xor (a % u64Mod) u64SignBit
  let sb := Nat.xor (b % u64Mod) u64SignBit
  if Nat.ble (sa + 1) sb then 1 else 0

def ashr64 (a b : Nat) : Nat :=
  let v := a % u64Mod
  let sh := b % 64
  let lo := Nat.shiftRight v sh
  if Nat.beq sh 0 || Nat.ble (v + 1) u64SignBit then
    lo
  else
    Nat.lor lo (u64Mod - Nat.shiftLeft 1 (64 - sh))

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthNat xs i

def setNat : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setNat xs i v

def getFn? : List FlatFn0 → Nat → Option FlatFn0
  | [], _ => none
  | f :: _, 0 => some f
  | _ :: fs, i + 1 => getFn? fs i

def getInstr? : List Instr0 → Nat → Option Instr0
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => getInstr? xs i

def sliceRegs (regs : List Nat) (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => nthNat regs start :: sliceRegs regs (start + 1) k

def inBounds (memLen addr width : Nat) : Bool :=
  Nat.ble width memLen && Nat.ble addr (memLen - width)

def loadLE (mem : List Nat) (addr : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (nthNat mem addr % 256) + 256 * loadLE mem (addr + 1) k

def storeLE (mem : List Nat) (addr val : Nat) : Nat → List Nat
  | 0 => mem
  | k + 1 => storeLE (setNat mem addr (val % 256)) (addr + 1) (val / 256) k

/-! ## 2. Flat CEK Machine State & Single-Step Semantics (`stepInstr`, `stepMod0`) -/

structure Frame where
  fnIdx : Nat
  pc : Nat
  dstReg : Nat
  regs : List Nat
  deriving DecidableEq

structure ExecState where
  fnIdx : Nat
  pc : Nat
  regs : List Nat
  mem : List Nat
  frames : List Frame
  remDepth : Nat
  deriving DecidableEq

inductive StepRes where
  | cont (st : ExecState)
  | halt (rc : Nat) (mem : List Nat)
  | stuck
  deriving DecidableEq

/-- Evaluate one pure 64-bit binary ALU/bitop/shift/cmp instruction (opcodes `3..16`). -/
def evalBinOp (op a b : Nat) : Nat :=
  match op with
  | 3 => (a + b) % u64Mod
  | 4 => sub64 a b
  | 5 => (a * b) % u64Mod
  | 6 => if Nat.beq b 0 then 0 else a / b
  | 7 => if Nat.beq b 0 then a % u64Mod else a % b
  | 8 => Nat.land a b % u64Mod
  | 9 => Nat.lor a b % u64Mod
  | 10 => Nat.xor a b % u64Mod
  | 11 => (Nat.shiftLeft a (b % 64)) % u64Mod
  | 12 => Nat.shiftRight (a % u64Mod) (b % 64)
  | 13 => ashr64 a b
  | 14 => if Nat.beq (a % u64Mod) (b % u64Mod) then 1 else 0
  | 15 => if Nat.ble (a % u64Mod + 1) (b % u64Mod) then 1 else 0
  | 16 => cslt64 a b
  | _ => 0

/-- Width in bytes (`1`, `4`, or `8`) of memory opcodes `17..22`, else `0`. -/
def memOpWidth (op : Nat) : Nat :=
  match op with
  | 17 | 20 => 1
  | 18 | 21 => 4
  | 19 | 22 => 8
  | _ => 0

/-- Execute one fetched instruction `ins` in function `fn` with full register, CFG, bounds,
and call-depth checks. -/
def stepInstr (m : FlatMod0) (fn : FlatFn0) (st : ExecState) (ins : Instr0) : StepRes :=
  let nr := fn.numRegs
  match opKind ins.op with
  | .constLo =>
    if Nat.ble (ins.dst + 1) nr then
      .cont { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (ins.imm % u32Mod) }
    else .stuck
  | .constHi =>
    if Nat.ble (ins.dst + 1) nr then
      let lo := nthNat st.regs ins.dst % u32Mod
      let v := lo + (ins.imm % u32Mod) * u32Mod
      .cont { st with pc := st.pc + 1, regs := setNat st.regs ins.dst v }
    else .stuck
  | .mov =>
    if Nat.ble (ins.dst + 1) nr && Nat.ble (ins.src1 + 1) nr then
      .cont { st with pc := st.pc + 1,
                      regs := setNat st.regs ins.dst (nthNat st.regs ins.src1 % u64Mod) }
    else .stuck
  | .binOp =>
    if Nat.ble (ins.dst + 1) nr && Nat.ble (ins.src1 + 1) nr && Nat.ble (ins.src2 + 1) nr then
      let a := nthNat st.regs ins.src1 % u64Mod
      let b := nthNat st.regs ins.src2 % u64Mod
      .cont { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (evalBinOp ins.op a b) }
    else .stuck
  | .load =>
    let w := memOpWidth ins.op
    if Nat.ble (ins.dst + 1) nr && Nat.ble (ins.src1 + 1) nr then
      let addr := nthNat st.regs ins.src1 % u64Mod
      if inBounds st.mem.length addr w then
        .cont { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (loadLE st.mem addr w) }
      else .stuck
    else .stuck
  | .store =>
    let w := memOpWidth ins.op
    if Nat.ble (ins.src1 + 1) nr && Nat.ble (ins.src2 + 1) nr then
      let addr := nthNat st.regs ins.src1 % u64Mod
      let val := nthNat st.regs ins.src2 % u64Mod
      if inBounds st.mem.length addr w then
        .cont { st with pc := st.pc + 1, mem := storeLE st.mem addr val w }
      else .stuck
    else .stuck
  | .jmp =>
    if Nat.ble (ins.imm + 1) fn.code.length then
      .cont { st with pc := ins.imm }
    else .stuck
  | .jnz =>
    if Nat.ble (ins.src1 + 1) nr && Nat.ble (ins.imm + 1) fn.code.length then
      let cond := nthNat st.regs ins.src1 % u64Mod
      .cont { st with pc := if Nat.beq cond 0 then st.pc + 1 else ins.imm }
    else .stuck
  | .call =>
    if Nat.ble (ins.dst + 1) nr then
      match getFn? m.fns ins.imm with
      | none => .stuck
      | some callee =>
        if Nat.beq ins.src2 callee.numArgs && Nat.ble (ins.src1 + ins.src2) nr then
          if Nat.ble 1 st.remDepth then
            let args := sliceRegs st.regs ins.src1 ins.src2
            let cRegs := args ++ List.replicate (callee.numRegs - callee.numArgs) 0
            let fr : Frame := { fnIdx := st.fnIdx, pc := st.pc + 1,
                                dstReg := ins.dst, regs := st.regs }
            .cont { fnIdx := ins.imm, pc := 0, regs := cRegs,
                    mem := st.mem, frames := fr :: st.frames,
                    remDepth := st.remDepth - 1 }
          else .stuck
        else .stuck
    else .stuck
  | .ret =>
    if Nat.ble (ins.src1 + 1) nr then
      let rv := nthNat st.regs ins.src1 % u64Mod
      match st.frames with
      | [] => .halt rv st.mem
      | fr :: rest =>
        .cont { fnIdx := fr.fnIdx, pc := fr.pc,
                regs := setNat fr.regs fr.dstReg rv,
                mem := st.mem, frames := rest,
                remDepth := st.remDepth + 1 }
    else .stuck
  | .checkMem =>
    if Nat.ble (ins.src1 + 1) nr &&
       inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm then
      .cont { st with pc := st.pc + 1 }
    else .stuck
  | .checkDepth =>
    if Nat.ble 1 st.remDepth then
      .cont { st with pc := st.pc + 1 }
    else .stuck
  | .trap | .bad => .stuck

/-- Single deterministic step of `FlatMod0`. -/
def stepMod0 (m : FlatMod0) (st : ExecState) : StepRes :=
  match getFn? m.fns st.fnIdx with
  | none => .stuck
  | some fn =>
    match getInstr? fn.code st.pc with
    | none => .stuck
    | some ins => stepInstr m fn st ins

/-! ## 3. Fuel-Indexed Driver (`runSteps`, `runSafeMod0`, `runSafeLqb0`) -/

def runSteps (m : FlatMod0) : Nat → ExecState → Res (Nat × List Nat)
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
    match stepMod0 m st with
    | .cont st' => runSteps m fuel st'
    | .halt rc mem' => .ok (rc, mem')
    | .stuck => .stuck

def fnsRegsOk : List FlatFn0 → Bool
  | [] => true
  | fn :: rest => Nat.ble fn.numArgs fn.numRegs && Nat.ble fn.numRegs maxRegs && fnsRegsOk rest

/-- Minimal module header & 6-register ABI sanity check shared by `runSafeMod0` and `sfiWrap`. -/
def headerOk (m : FlatMod0) : Bool :=
  match m.fns with
  | [] => false
  | fn0 :: _ =>
    Nat.ble m.outLen maxBufLen &&
    Nat.ble m.maxDepth maxAllowedDepth &&
    Nat.beq fn0.numArgs abiNumArgs &&
    Nat.ble abiNumArgs fn0.numRegs &&
    fnsRegsOk m.fns

/-- Construct the initial 6-register ABI state and contiguous `[in | out | scr]` arena. -/
def initState (m : FlatMod0) (inBuf scrLen : Nat) : Option (ExecState × Nat) :=
  if headerOk m then
    match m.fns, sizedBytesLen? inBuf with
    | fn0 :: _, some inLen =>
      if Nat.ble inLen maxBufLen && Nat.ble (inLen + m.outLen + scrLen) maxArenaLen then
        let inBytes := decodeBytesNatAux inBuf inLen
        let mem := inBytes ++ List.replicate (m.outLen + scrLen) 0
        let initRegs :=
          [0, inLen, inLen, m.outLen, inLen + m.outLen, scrLen] ++
          List.replicate (fn0.numRegs - abiNumArgs) 0
        some ({ fnIdx := 0, pc := 0, regs := initRegs, mem := mem,
                frames := [], remDepth := m.maxDepth }, inLen)
      else none
    | _, _ => none
  else none

/-- Fuel-indexed safe reference interpreter on a decoded `FlatMod0`, returning `(rc, outBuf)`. -/
def runSafeMod0 (m : FlatMod0) (inBuf scrLen fuel : Nat) : Res (Nat × Nat) :=
  match initState m inBuf scrLen with
  | none => .stuck
  | some (st0, inLen) =>
    match runSteps m fuel st0 with
    | .ok (rc, mem') => .ok (rc, encodeBytesNat ((mem'.drop inLen).take m.outLen))
    | .stuck => .stuck
    | .outOfFuel => .outOfFuel

/-- Top-level fuel-indexed safe reference interpreter over `SizedBytes` `Nat` literals. -/
def runSafeLqb0 (prog inBuf scrLen fuel : Nat) : Res (Nat × Nat) :=
  match decodeMod0 prog with
  | none => .stuck
  | some m => runSafeMod0 m inBuf scrLen fuel

end

end LeanQbe.T.Examples.LeanKernel.Accel
