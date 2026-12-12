module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Core.WordOps
public import LeanQbe.T.FastInterp.Core.AVMState
public import LeanQbe.T.Ops

/-!
# Proof-Level Semantic Descriptors and Abstract Bytecode Machine (`AVM`)

Defines:
* `Descr` (~14 instruction shapes) and `Instr.sem : Instr → Descr`.
* `encVal` / `encTup` / `decVal` / `decTup` bridging `LeanQbe.T.Val` (`.bool` and `.bits n`,
  `n ≤ 64`) to 64-bit zero-extended slot values.
* `AVM`: the specification abstract bytecode machine over a functional `List UInt64` frame,
  call stack, PC, and `Kraken.Mem 64` memory (`AVM.State`, `AVM.dstep`, `AVM.step`, `AVM.init`,
  `AVM.run`), used by `compile_sound` (PR-FI4) and `vm_refines` (PR-FI5).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Proof-Level Semantic Descriptor (`Descr`) -/

/-- Proof-level instruction shapes factoring `Instr` into semantic forms. -/
inductive Descr where
  | const (d : Slot) (v : UInt64)
  | un (f : UInt64 → UInt64) (d a : Slot)
  | bin (f : UInt64 → UInt64 → UInt64) (d a b : Slot)
  | binI (f : UInt64 → UInt64 → UInt64) (d a : Slot) (imm : UInt64)
  | binTrap (f : UInt64 → UInt64 → Option UInt64) (d a b : Slot)
  | tern (f : UInt64 → UInt64 → UInt64 → UInt64) (d a b c : Slot)
  | bin2 (f : UInt64 → UInt64 → UInt64 × UInt64) (d0 d1 a b : Slot)
  | tern2 (f : UInt64 → UInt64 → UInt64 → UInt64 × UInt64) (d0 d1 a b c : Slot)
  | ld (bytes : Nat) (isBool : Bool) (d a : Slot) (m : UInt64)
  | st (bytes : Nat) (v a : Slot)
  | br (cond : Option Slot) (tgt : UInt32)
  | call (fn : UInt32) (argBase retBase : Slot)
  | callTable (tblIdx : UInt32) (idxSlot argBase retBase : Slot) (arity retCount : UInt16)
  | callInd (ptrSlot argBase retBase : Slot) (arity retCount : UInt16)
  | ret (resBase : Slot)
  | trap
  | ldx (bytes : Nat) (scale : UInt64) (d b i : Slot) (disp mask : UInt64)
  | stx (bytes : Nat) (scale : UInt64) (v b i : Slot) (disp : UInt64)
  | ldd (bytes : Nat) (d b : Slot) (disp mask : UInt64)
  | std (bytes : Nat) (v b : Slot) (disp : UInt64)
  | brc (p : UInt64 → UInt64 → Bool) (a b : Slot) (tgt : UInt32)
  | brcI (p : UInt64 → UInt64 → Bool) (a : Slot) (imm : UInt64) (tgt : UInt32)
  | brv (p : UInt64 → Bool) (b i : Slot) (tgt : UInt32)
  | incbr (i lim : Slot) (tgt : UInt32)
  | stackAddr (d : Slot) (off : UInt32)
  | roAddr (d : Slot) (off : UInt32)

/-- Map every `Instr` constructor to its proof-level `Descr`. -/
def Instr.sem : Instr → Descr
  | .addM d a b m => .bin (fun x y => (x + y) &&& m) d a b
  | .subM d a b m => .bin (fun x y => (x - y) &&& m) d a b
  | .mulM d a b m => .bin (fun x y => (x * y) &&& m) d a b
  | .negM d a m => .un (fun x => (0 - x) &&& m) d a
  | .and d a b => .bin (· &&& ·) d a b
  | .or d a b => .bin (· ||| ·) d a b
  | .xor d a b => .bin (· ^^^ ·) d a b
  | .notM d a m => .un (fun x => (~~~x) &&& m) d a
  | .shlM d a b n m => .bin (fun x y => (x <<< (y % n.toUInt64)) &&& m) d a b
  | .lshr d a b n => .bin (fun x y => x >>> (y % n.toUInt64)) d a b
  | .ashr d a b n m => .bin (evalAshr n m) d a b
  | .rotl d a b n m => .bin (evalRotl n m) d a b
  | .rotr d a b n m => .bin (evalRotr n m) d a b
  | .addI d a imm m => .binI (fun x y => (x + y) &&& m) d a imm
  | .subI d a imm m => .binI (fun x y => (x - y) &&& m) d a imm
  | .mulI d a imm m => .binI (fun x y => (x * y) &&& m) d a imm
  | .andI d a imm => .binI (· &&& ·) d a imm
  | .orI d a imm => .binI (· ||| ·) d a imm
  | .xorI d a imm => .binI (· ^^^ ·) d a imm
  | .shlI d a amt m => .un (fun x => (x <<< amt.toUInt64) &&& m) d a
  | .lshrI d a amt => .un (fun x => x >>> amt.toUInt64) d a
  | .ashrI d a amt sh m => .un (evalAshrI amt sh m) d a
  | .rotlI d a amt n m => .un (evalRotlI amt n m) d a
  | .rotrI d a amt n m => .un (evalRotrI amt n m) d a
  | .mov d a => .un id d a
  | .movI d imm => .const d imm
  | .cmp o d a b sh => .bin (evalCmp o sh) d a b
  | .cmpI o d a imm sh => .binI (evalCmp o sh) d a imm
  | .select d c a b => .tern (fun cv av bv => if cv != 0 then av else bv) d c a b
  | .zext d a => .un id d a
  | .sext d a sh m => .un (evalSext sh m) d a
  | .trunc d a m => .un (· &&& m) d a
  | .addc d0 d1 a b c n m => .tern2 (evalAddc n m) d0 d1 a b c
  | .subb d0 d1 a b c m => .tern2 (evalSubb m) d0 d1 a b c
  | .umulw d0 d1 a b n m => .bin2 (evalUmulw n m) d0 d1 a b
  | .smulw d0 d1 a b n sh m => .bin2 (evalSmulw n sh m) d0 d1 a b
  | .udiv d a b => .binTrap (fun x y => if y == 0 then none else some (x / y)) d a b
  | .sdiv d a b sh m => .binTrap (evalSdiv sh m) d a b
  | .urem d a b => .binTrap (fun x y => if y == 0 then none else some (x % y)) d a b
  | .srem d a b sh m => .binTrap (evalSrem sh m) d a b
  | .udiv0 d a b => .bin (fun x y => if y == 0 then 0 else x / y) d a b
  | .sdiv0 d a b sh m => .bin (evalSdiv0 sh m) d a b
  | .clz d a sh => .un (fun x => clz64 x - sh.toUInt64) d a
  | .ctz d a n => .un (evalCtz n) d a
  | .popcnt d a => .un popcnt64 d a
  | .bswap d a sh => .un (fun x => bswap64 x >>> sh.toUInt64) d a
  | .ld1 d a m => .ld 1 false d a m
  | .ld2 d a m => .ld 2 false d a m
  | .ld4 d a m => .ld 4 false d a m
  | .ld8 d a m => .ld 8 false d a m
  | .ldBool d a => .ld 1 true d a 1
  | .st1 v a => .st 1 v a
  | .st2 v a => .st 2 v a
  | .st4 v a => .st 4 v a
  | .st8 v a => .st 8 v a
  | .jmp tgt => .br none tgt
  | .jnz c tgt => .br (some c) tgt
  | .call fn argBase retBase => .call fn argBase retBase
  | .callTable tblIdx idxSlot argBase retBase arity retCount =>
    .callTable tblIdx idxSlot argBase retBase arity retCount
  | .callInd ptrSlot argBase retBase arity retCount =>
    .callInd ptrSlot argBase retBase arity retCount
  | .ret resBase => .ret resBase
  | .trap => .trap
  | .ld4x d b i disp m => .ldx 4 2 d b i disp m
  | .st4x v b i disp => .stx 4 2 v b i disp
  | .ld1x d b i disp m => .ldx 1 0 d b i disp m
  | .st1x v b i disp => .stx 1 0 v b i disp
  | .ld8d d b disp m => .ldd 8 d b disp m
  | .st8d v b disp => .std 8 v b disp
  | .ld8x d b i disp m => .ldx 8 3 d b i disp m
  | .st8x v b i disp => .stx 8 3 v b i disp
  | .ld4d d b disp m => .ldd 4 d b disp m
  | .st4d v b disp => .std 4 v b disp
  | .ld1d d b disp m => .ldd 1 d b disp m
  | .st1d v b disp => .std 1 v b disp
  | .jeq a b tgt => .brc (· == ·) a b tgt
  | .jne a b tgt => .brc (· != ·) a b tgt
  | .jult a b tgt => .brc (· < ·) a b tgt
  | .juge a b tgt => .brc (· ≥ ·) a b tgt
  | .jeqI a imm tgt => .brcI (· == ·) a imm tgt
  | .jneI a imm tgt => .brcI (· != ·) a imm tgt
  | .jtst a imm tgt => .brcI (fun x m => (x &&& m) != 0) a imm tgt
  | .jntst a imm tgt => .brcI (fun x m => (x &&& m) == 0) a imm tgt
  | .jvgt b i tgt => .brv isSgt8 b i tgt
  | .jvge b i tgt => .brv isSge8 b i tgt
  | .jsgt8 a tgt => .brcI (fun x _ => isSgt8 x) a 0 tgt
  | .jslt8 a tgt => .brcI (fun x _ => isSlt8 x) a 0 tgt
  | .incjlt i lim tgt => .incbr i lim tgt
  | .stackAddr d off => .stackAddr d off
  | .roAddr d off => .roAddr d off

/-! ## IR Value Encoding / Decoding -/

/-- Encode a typed IR value (`.bool` or `.bits n` with `n ≤ 64`) as a 64-bit slot word. -/
def encVal : {t : Ty} → Val t → UInt64
  | .bool, b => if b then 1 else 0
  | .bits _, x => UInt64.ofNat x.toNat
  | .float _, _ => 0
  | .pair _ _, _ => 0

/-- Encode a tuple of typed IR values into a list of 64-bit slot words. -/
def encTup : {ts : List Ty} → Tup Val ts → List UInt64
  | [], () => []
  | _ :: _, (x, xs) => encVal x :: encTup xs

/-- Decode a 64-bit slot word back into a typed IR value (`.bool` or `.bits n`). -/
def decVal : (t : Ty) → UInt64 → Option (Val t)
  | .bool, u => if u == 0 then some false else if u == 1 then some true else none
  | .bits n, u => some (BitVec.ofNat n u.toNat)
  | .float _, _ => none
  | .pair _ _, _ => none

/-- Decode a list of 64-bit slot words into a typed IR tuple. -/
def decTup : (ts : List Ty) → List UInt64 → Option (Tup Val ts)
  | [], [] => some ()
  | t :: ts, u :: us => do
    let v ← decVal t u
    let vs ← decTup ts us
    some (v, vs)
  | _, _ => none

/-! ## Abstract Bytecode Machine (`AVM`) -/

namespace AVM

/-- Execute one semantic descriptor `d` in `P` from state `s`. -/
def dstep (P : Prog) (d : Descr) (s : State) : StepResult :=
  match d with
  | .const dst v =>
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .un f dst a =>
    let av := frameGet s.frame a
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (f av) }
  | .bin f dst a b =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (f av bv) }
  | .binI f dst a imm =>
    let av := frameGet s.frame a
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (f av imm) }
  | .binTrap f dst a b =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    match f av bv with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .tern f dst a b c =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    let cv := frameGet s.frame c
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (f av bv cv) }
  | .bin2 f d0 d1 a b =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    let (r0, r1) := f av bv
    let f1 := frameSet s.frame d0 r0
    let f2 := frameSet f1 d1 r1
    .next { s with pc := s.pc + 1, frame := f2 }
  | .tern2 f d0 d1 a b c =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    let cv := frameGet s.frame c
    let (r0, r1) := f av bv cv
    let f1 := frameSet s.frame d0 r0
    let f2 := frameSet f1 d1 r1
    .next { s with pc := s.pc + 1, frame := f2 }
  | .ld bytes isBool dst a mask =>
    let addr := frameGet s.frame a
    match memLoad s.mem bytes isBool addr mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .st bytes v a =>
    let vv := frameGet s.frame v
    let addr := frameGet s.frame a
    match memStore s.mem bytes addr vv with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .br none tgt =>
    .next { s with pc := tgt.toNat }
  | .br (some c) tgt =>
    let cv := frameGet s.frame c
    .next { s with pc := if cv != 0 then tgt.toNat else s.pc + 1 }
  | .call fnIdx argBase retBase =>
    match P.fns[fnIdx.toNat]? with
    | none => .trap
    | some callee =>
      let args := readSlice s.frame argBase.toNat callee.arity.toNat
      let saved : SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
      .next {
        pc := callee.entry.toNat
        frame := initFrame callee.numSlots.toNat args
        retCount := callee.retCount.toNat
        mem := s.mem
        stk := saved :: s.stk
      }
  | .callTable tblIdx idxSlot argBase retBase arity retCount =>
    let idx := frameGet s.frame idxSlot
    if idx.toNat < 2 ^ 32 then
      match P.callTables[tblIdx.toNat]? with
      | none => .trap
      | some tbl =>
        match tbl[idx.toNat]? with
        | none => .trap
        | some fnIdx =>
          match P.fns[fnIdx.toNat]? with
          | none => .trap
          | some callee =>
            if callee.arity == arity && callee.retCount == retCount then
              let args := readSlice s.frame argBase.toNat callee.arity.toNat
              let saved : SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
              .next {
                pc := callee.entry.toNat
                frame := initFrame callee.numSlots.toNat args
                retCount := callee.retCount.toNat
                mem := s.mem
                stk := saved :: s.stk
              }
            else .trap
    else .trap
  | .callInd ptrSlot argBase retBase arity retCount =>
    match decodeFnHandle? (frameGet s.frame ptrSlot) with
    | none => .trap
    | some fnIdx =>
      match P.fns[fnIdx.toNat]? with
      | none => .trap
      | some callee =>
        if callee.arity == arity && callee.retCount == retCount then
          let args := readSlice s.frame argBase.toNat callee.arity.toNat
          let saved : SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
          .next {
            pc := callee.entry.toNat
            frame := initFrame callee.numSlots.toNat args
            retCount := callee.retCount.toNat
            mem := s.mem
            stk := saved :: s.stk
          }
        else .trap
  | .ret resBase =>
    let res := readSlice s.frame resBase.toNat s.retCount
    match s.stk with
    | [] => .done res s.mem
    | saved :: rest =>
      let frame' := writeSlice saved.frame saved.retBase.toNat res
      .next {
        pc := saved.pc
        frame := frame'
        retCount := saved.retCount
        mem := s.mem
        stk := rest
      }
  | .trap => .trap
  | .ldx bytes scale dst b i disp mask =>
    let addr := frameGet s.frame b + (frameGet s.frame i <<< scale) + disp
    match memLoad s.mem bytes false addr mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .stx bytes scale v b i disp =>
    let vv := frameGet s.frame v
    let addr := frameGet s.frame b + (frameGet s.frame i <<< scale) + disp
    match memStore s.mem bytes addr vv with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .ldd bytes dst b disp mask =>
    let addr := frameGet s.frame b + disp
    match memLoad s.mem bytes false addr mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .std bytes v b disp =>
    let vv := frameGet s.frame v
    let addr := frameGet s.frame b + disp
    match memStore s.mem bytes addr vv with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .brc p a b tgt =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    .next { s with pc := if p av bv then tgt.toNat else s.pc + 1 }
  | .brcI p a imm tgt =>
    let av := frameGet s.frame a
    .next { s with pc := if p av imm then tgt.toNat else s.pc + 1 }
  | .brv p b i tgt =>
    let addr := frameGet s.frame b + frameGet s.frame i
    match memLoad s.mem 1 false addr 0xff with
    | none => .trap
    | some v => .next { s with pc := if p v then tgt.toNat else s.pc + 1 }
  | .incbr i lim tgt =>
    let vi := frameGet s.frame i + 1
    let f' := frameSet s.frame i vi
    let vlim := frameGet f' lim
    .next { s with pc := if vi < vlim then tgt.toNat else s.pc + 1, frame := f' }
  | .stackAddr dst off =>
    let v := P.evalSp s.pc (s.stk.map (·.pc)) + off.toUInt64
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .roAddr dst off =>
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (P.roBase + off.toUInt64) }

/-- Single-step execution of `AVM` via `Instr.sem`. -/
def step (P : Prog) (s : State) : StepResult :=
  match P.code[s.pc]? with
  | none => .trap
  | some ins => dstep P ins.sem s

/-- Initialize `AVM` at entry symbol `entry` with encoded arguments `args` and memory `m`.
Returns a trapping state if `entry` is not found in `P`. -/
def init (P : Prog) (entry : String) (args : List UInt64) (m : Mem 64) : State :=
  match P.findFn entry with
  | none => { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] }
  | some idx =>
    match P.fns[idx]? with
    | none => { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] }
    | some fn =>
      {
        pc := fn.entry.toNat
        frame := initFrame fn.numSlots.toNat args
        retCount := fn.retCount.toNat
        mem := m
        stk := []
      }

/-- Fuel-indexed execution of `AVM`. -/
def run (P : Prog) : Nat → State → RunResult
  | 0, _ => .outOfFuel
  | fuel + 1, s =>
    match step P s with
    | .next s' => run P fuel s'
    | .done res m => .done res m
    | .trap => .trap

end AVM

end LeanQbe.T.FastInterp
