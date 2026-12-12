/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.Core.WordOps
public import LeanQbe.T.FastInterp.Core.AVMState

/-!
# Unified 4-Family RB64 Reference Operational Semantics (`LeanQbe.T.FastInterp.RB64.Sem`)

Defines the standalone RB64 reference virtual machine (`execCore`, `execOpt`, `execAmode`,
`execFbr`, `execIns`, `step`, `init`, `run`) reusing `Core.WordOps` and `Core.AVMState` directly
(100% M1-clean, zero imports of `FastInterp.Instr` or `FastInterp.Descr`), plus proof-level
relations (`CodeSliceAt`, `ReachIn`).

Every dispatch on `RB64.Instr` uses strict 2-level 4-arm dispatch (`core | opt | amode | fbr`) to
avoid `.olean` matcher bloat (`A8`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## Word Evaluation Helpers -/

/-- Low 32-bit mask `2^32 - 1`. -/
def mask32 : UInt64 := 0xffffffff

/-- Full 64-bit mask `2^64 - 1`. -/
def mask64 : UInt64 := 0xffffffffffffffff

/-- Zero-extend low 32 bits of `x`. -/
@[inline] def zext32 (x : UInt64) : UInt64 :=
  x &&& mask32

/-- Sign-extend low 8 bits of `x` to 64 bits. -/
@[inline] def sext8U (x : UInt64) : UInt64 :=
  (((x <<< 56).toInt64) >>> 56).toUInt64

/-- Sign-extend low 16 bits of `x` to 64 bits. -/
@[inline] def sext16U (x : UInt64) : UInt64 :=
  (((x <<< 48).toInt64) >>> 48).toUInt64

/-- Sign-extend low 32 bits of `x` to 64 bits. -/
@[inline] def sext32U (x : UInt64) : UInt64 :=
  (((x <<< 32).toInt64) >>> 32).toUInt64

/-- 64-bit arithmetic right shift by `b &&& 63`. -/
@[inline] def evalSra64 (a b : UInt64) : UInt64 :=
  (a.toInt64 >>> (b &&& 63).toInt64).toUInt64

/-- Zero-extended 32-bit arithmetic right shift by `b &&& 31`. -/
@[inline] def evalSrazw (a b : UInt64) : UInt64 :=
  ((((a <<< 32).toInt64) >>> (32 + (b &&& 31)).toInt64).toUInt64) &&& mask32

/-- 64-bit immediate arithmetic right shift by `amt &&& 63`. -/
@[inline] def evalSrai64 (amt : UInt8) (a : UInt64) : UInt64 :=
  (a.toInt64 >>> (amt &&& 63).toUInt64.toInt64).toUInt64

/-- RV64 32-bit sign-extending immediate arithmetic right shift by `amt &&& 31`. -/
@[inline] def evalSraiw (amt : UInt8) (a : UInt64) : UInt64 :=
  (((a <<< 32).toInt64) >>> (32 + (amt &&& 31).toUInt64).toInt64).toUInt64

/-- 64-bit rotate left by `b &&& 63`. -/
@[inline] def evalRol64 (a b : UInt64) : UInt64 :=
  let sh := b &&& 63
  (a <<< sh) ||| (a >>> ((64 - sh) &&& 63))

/-- 64-bit rotate right by `b &&& 63`. -/
@[inline] def evalRor64 (a b : UInt64) : UInt64 :=
  let sh := b &&& 63
  (a >>> sh) ||| (a <<< ((64 - sh) &&& 63))

/-- 64-bit immediate rotate right by `amt &&& 63`. -/
@[inline] def evalRori64 (amt : UInt8) (a : UInt64) : UInt64 :=
  let sh := (amt &&& 63).toUInt64
  (a >>> sh) ||| (a <<< ((64 - sh) &&& 63))

/-! ## Strict 2-Level Per-Family Execution (`execCore`, `execOpt`, `execAmode`, `execFbr`) -/

/-- Execute one `CoreOp` instruction against `(fns, callTables, sp, roBase)` from `AVM.State`. -/
def execCore (fns : Array FnInfo) (ins : CoreOp) (s : AVM.State)
    (callTables : Array (Array UInt32) := #[]) (sp : UInt64 := 0)
    (roBase : UInt64 := 0) : AVM.StepResult :=
  let get (r : Slot) : UInt64 := AVM.frameGet s.frame r
  let set1 (d : Slot) (v : UInt64) : AVM.StepResult :=
    .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64) : AVM.StepResult :=
    let f1 := AVM.frameSet s.frame d0 v0
    .next { s with pc := s.pc + 1, frame := AVM.frameSet f1 d1 v1 }
  let ldMem (bytes : Nat) (d b : Slot) (disp mask : UInt64) : AVM.StepResult :=
    match AVM.memLoad s.mem bytes false (get b + disp) mask with
    | none => .trap
    | some v => set1 d v
  let stMem (bytes : Nat) (v b : Slot) (disp : UInt64) : AVM.StepResult :=
    match AVM.memStore s.mem bytes (get b + disp) (get v) with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  let br (cond : Bool) (tgt : UInt32) : AVM.StepResult :=
    .next { s with pc := if cond then tgt.toNat else s.pc + 1 }
  match ins with
  | .add d a b => set1 d (get a + get b)
  | .sub d a b => set1 d (get a - get b)
  | .and d a b => set1 d (get a &&& get b)
  | .or d a b => set1 d (get a ||| get b)
  | .xor d a b => set1 d (get a ^^^ get b)
  | .sll d a b => set1 d (get a <<< (get b &&& 63))
  | .srl d a b => set1 d (get a >>> (get b &&& 63))
  | .sra d a b => set1 d (evalSra64 (get a) (get b))
  | .mul d a b => set1 d (get a * get b)
  | .rol d a b => set1 d (evalRol64 (get a) (get b))
  | .ror d a b => set1 d (evalRor64 (get a) (get b))
  | .addzw d a b => set1 d ((get a + get b) &&& mask32)
  | .subzw d a b => set1 d ((get a - get b) &&& mask32)
  | .mulzw d a b => set1 d ((get a * get b) &&& mask32)
  | .sllzw d a b => set1 d ((get a <<< (get b &&& 31)) &&& mask32)
  | .srazw d a b => set1 d (evalSrazw (get a) (get b))
  | .srlzw d a b => set1 d (get a >>> (get b &&& 31))
  | .addi d a imm => set1 d (get a + imm)
  | .andi d a imm => set1 d (get a &&& imm)
  | .ori d a imm => set1 d (get a ||| imm)
  | .xori d a imm => set1 d (get a ^^^ imm)
  | .addizw d a imm => set1 d ((get a + imm) &&& mask32)
  | .sllizw d a amt => set1 d ((get a <<< (amt &&& 31).toUInt64) &&& mask32)
  | .sraiw d a amt => set1 d (evalSraiw amt (get a))
  | .slli d a amt => set1 d (get a <<< (amt &&& 63).toUInt64)
  | .srli d a amt => set1 d (get a >>> (amt &&& 63).toUInt64)
  | .srai d a amt => set1 d (evalSrai64 amt (get a))
  | .rori d a amt => set1 d (evalRori64 amt (get a))
  | .mov d a => set1 d (get a)
  | .movi d imm => set1 d imm
  | .neg d a => set1 d (0 - get a)
  | .not d a => set1 d (~~~ get a)
  | .sextb d a => set1 d (sext8U (get a))
  | .sexth d a => set1 d (sext16U (get a))
  | .sextw d a => set1 d (sext32U (get a))
  | .zextw d a => set1 d (zext32 (get a))
  | .clz d a => set1 d (clz64 (get a))
  | .ctz d a => set1 d (ctz64 (get a))
  | .cpop d a => set1 d (popcnt64 (get a))
  | .rev8 d a => set1 d (bswap64 (get a))
  | .udivt d a b =>
    let bv := get b
    if bv == 0 then .trap else set1 d (get a / bv)
  | .uremt d a b =>
    let bv := get b
    if bv == 0 then .trap else set1 d (get a % bv)
  | .sdivt d a b w =>
    match evalSdiv w.shift w.mask (get a) (get b) with
    | none => .trap
    | some v => set1 d v
  | .sremt d a b w =>
    match evalSrem w.shift w.mask (get a) (get b) with
    | none => .trap
    | some v => set1 d v
  | .udivz d a b =>
    let bv := get b
    set1 d (if bv == 0 then 0 else get a / bv)
  | .sdivz d a b w =>
    set1 d (evalSdiv0 w.shift w.mask (get a) (get b))
  | .lbu d b disp => ldMem 1 d b disp 0xff
  | .lhu d b disp => ldMem 2 d b disp 0xffff
  | .lwu d b disp => ldMem 4 d b disp mask32
  | .ld d b disp => ldMem 8 d b disp mask64
  | .sb v b disp => stMem 1 v b disp
  | .sh v b disp => stMem 2 v b disp
  | .sw v b disp => stMem 4 v b disp
  | .sd v b disp => stMem 8 v b disp
  | .jmp tgt => .next { s with pc := tgt.toNat }
  | .beqz c tgt => br (get c == 0) tgt
  | .bnez c tgt => br (get c != 0) tgt
  | .beq a b tgt => br (get a == get b) tgt
  | .bne a b tgt => br (get a != get b) tgt
  | .bltu a b tgt => br (get a < get b) tgt
  | .bgeu a b tgt => br (get a ≥ get b) tgt
  | .select d c a b => set1 d (if get c != 0 then get a else get b)
  | .addc d0 d1 a b c =>
    let (r0, r1) := evalAddc 64 mask64 (get a) (get b) (get c)
    set2 d0 d1 r0 r1
  | .subb d0 d1 a b c =>
    let (r0, r1) := evalSubb mask64 (get a) (get b) (get c)
    set2 d0 d1 r0 r1
  | .umulw d0 d1 a b =>
    let (r0, r1) := umul64 (get a) (get b)
    set2 d0 d1 r0 r1
  | .bcall fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => .trap
    | some callee =>
      let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
      let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
      .next {
        pc := callee.entry.toNat
        frame := AVM.initFrame callee.numSlots.toNat args
        retCount := callee.retCount.toNat
        mem := s.mem
        stk := saved :: s.stk
      }
  | .bcallt tblIdx idxSlot argBase retBase arity retCount =>
    let idx := get idxSlot
    if idx.toNat < 2 ^ 32 then
      match callTables[tblIdx.toNat]? with
      | none => .trap
      | some tbl =>
        match tbl[idx.toNat]? with
        | none => .trap
        | some fnIdx =>
          match fns[fnIdx.toNat]? with
          | none => .trap
          | some callee =>
            if callee.arity == arity && callee.retCount == retCount then
              let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
              let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
              .next {
                pc := callee.entry.toNat
                frame := AVM.initFrame callee.numSlots.toNat args
                retCount := callee.retCount.toNat
                mem := s.mem
                stk := saved :: s.stk
              }
            else .trap
    else .trap
  | .bcalli ptrSlot argBase retBase arity retCount =>
    match decodeFnHandle? (get ptrSlot) with
    | none => .trap
    | some fnIdx =>
      match fns[fnIdx.toNat]? with
      | none => .trap
      | some callee =>
        if callee.arity == arity && callee.retCount == retCount then
          let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
          let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
          .next {
            pc := callee.entry.toNat
            frame := AVM.initFrame callee.numSlots.toNat args
            retCount := callee.retCount.toNat
            mem := s.mem
            stk := saved :: s.stk
          }
        else .trap
  | .stackAddr d off => set1 d (sp + off.toUInt64)
  | .roAddr d off => set1 d (roBase + off.toUInt64)
  | .bret resBase =>
    let res := AVM.readSlice s.frame resBase.toNat s.retCount
    match s.stk with
    | [] => .done res s.mem
    | saved :: rest =>
      .next {
        pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat res
        retCount := saved.retCount
        mem := s.mem
        stk := rest
      }
  | .trap => .trap

/-- Execute one `OptOp` instruction from `AVM.State` `s`. -/
def execOpt (ins : OptOp) (s : AVM.State) : AVM.StepResult :=
  let get (r : Slot) : UInt64 := AVM.frameGet s.frame r
  let set1 (d : Slot) (v : UInt64) : AVM.StepResult :=
    .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }
  match ins with
  | .cmp o d a b w => set1 d (evalCmp o w.shift (get a) (get b))
  | .cmpi o d a imm w => set1 d (evalCmp o w.shift (get a) imm)
  | .muli d a imm => set1 d (get a * imm)
  | .mulizw d a imm => set1 d ((get a * imm) &&& mask32)
  | .subi d a imm => set1 d (get a - imm)
  | .subizw d a imm => set1 d ((get a - imm) &&& mask32)
  | .negzw d a => set1 d ((0 - get a) &&& mask32)
  | .clzw d a sh => set1 d (clz64 (get a) - sh.toUInt64)
  | .ctzw d a n => set1 d (evalCtz n (get a))
  | .bswapw d a sh => set1 d (bswap64 (get a) >>> sh.toUInt64)

/-- Execute one `AmodeOp` instruction from `AVM.State` `s`. -/
def execAmode (ins : AmodeOp) (s : AVM.State) : AVM.StepResult :=
  let get (r : Slot) : UInt64 := AVM.frameGet s.frame r
  let ldX (bytes : Nat) (scale : UInt64) (d b i : Slot) (disp mask : UInt64) : AVM.StepResult :=
    let addr := get b + (get i <<< scale) + disp
    match AVM.memLoad s.mem bytes false addr mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }
  let stX (bytes : Nat) (scale : UInt64) (v b i : Slot) (disp : UInt64) : AVM.StepResult :=
    let addr := get b + (get i <<< scale) + disp
    match AVM.memStore s.mem bytes addr (get v) with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  match ins with
  | .ld1x d b i disp => ldX 1 0 d b i disp 0xff
  | .st1x v b i disp => stX 1 0 v b i disp
  | .ld4x d b i disp => ldX 4 2 d b i disp mask32
  | .st4x v b i disp => stX 4 2 v b i disp
  | .ld8x d b i disp => ldX 8 3 d b i disp mask64
  | .st8x v b i disp => stX 8 3 v b i disp

/-- Execute one `FbrOp` instruction from `AVM.State` `s`. -/
def execFbr (ins : FbrOp) (s : AVM.State) : AVM.StepResult :=
  let get (r : Slot) : UInt64 := AVM.frameGet s.frame r
  let br (cond : Bool) (tgt : UInt32) : AVM.StepResult :=
    .next { s with pc := if cond then tgt.toNat else s.pc + 1 }
  match ins with
  | .jeqi a imm tgt => br (get a == imm) tgt
  | .jnei a imm tgt => br (get a != imm) tgt
  | .jtst a imm tgt => br ((get a &&& imm) != 0) tgt
  | .jntst a imm tgt => br ((get a &&& imm) == 0) tgt
  | .jvgt b i tgt =>
    match AVM.memLoad s.mem 1 false (get b + get i) 0xff with
    | none => .trap
    | some v => br (isSgt8 v) tgt
  | .jvge b i tgt =>
    match AVM.memLoad s.mem 1 false (get b + get i) 0xff with
    | none => .trap
    | some v => br (isSge8 v) tgt
  | .jsgt8 a tgt => br (isSgt8 (get a)) tgt
  | .jslt8 a tgt => br (isSlt8 (get a)) tgt
  | .incjlt i lim tgt =>
    let vi := get i + 1
    let f' := AVM.frameSet s.frame i vi
    let vlim := AVM.frameGet f' lim
    .next { s with pc := if vi < vlim then tgt.toNat else s.pc + 1, frame := f' }

/-- Execute one unified 4-family `RB64.Instr` against `(fns, callTables, sp, roBase)` from
`AVM.State` `s` (strict 4-arm outer dispatch). -/
def execIns (fns : Array FnInfo) (ins : Instr) (s : AVM.State)
    (callTables : Array (Array UInt32) := #[]) (sp : UInt64 := 0)
    (roBase : UInt64 := 0) : AVM.StepResult :=
  match ins with
  | .core i => execCore fns i s callTables sp roBase
  | .opt i => execOpt i s
  | .amode i => execAmode i s
  | .fbr i => execFbr i s

/-- Execute one instruction of `P` from `AVM.State` `s`. -/
def step (P : Prog) (s : AVM.State) : AVM.StepResult :=
  match P.code[s.pc]? with
  | none => .trap
  | some ins => execIns P.fns ins s P.callTables (P.evalSp s.pc (s.stk.map (·.pc))) P.roBase

/-- `step` is definitionally equal (`rfl`) to dispatching `execIns` on `P.code[s.pc]?`. -/
theorem step_eq_execIns (P : Prog) (s : AVM.State) :
    step P s =
      match P.code[s.pc]? with
      | none => .trap
      | some i =>
        execIns P.fns i s P.callTables (P.evalSp s.pc (s.stk.map (·.pc))) P.roBase := rfl

/-- Initialize RB64 execution at entry symbol `entry` with encoded arguments `args` and memory `m`.
Returns a trapping state if `entry` is not found in `P`. -/
def init (P : Prog) (entry : String) (args : List UInt64) (m : Mem 64) : AVM.State :=
  match P.findFn entry with
  | none => { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] }
  | some idx =>
    match P.fns[idx]? with
    | none => { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] }
    | some fn =>
      { pc := fn.entry.toNat
        frame := AVM.initFrame fn.numSlots.toNat args
        retCount := fn.retCount.toNat
        mem := m
        stk := [] }

/-- Fuel-indexed execution of RB64 reference semantics. -/
def run (P : Prog) : Nat → AVM.State → AVM.RunResult
  | 0, _ => .outOfFuel
  | fuel + 1, s =>
    match step P s with
    | .next s' => run P fuel s'
    | .done res m => .done res m
    | .trap => .trap

/-! ## Proof-Level Relations (`CodeSliceAt`, `ReachIn`) -/

/-- `code` contains the instruction list `insns` contiguously starting at `base`. -/
def CodeSliceAt (code : Array Instr) (base : Nat) (insns : List Instr) : Prop :=
  ∀ k, k < insns.length → code[base + k]? = insns[k]?

/-- `s1` reaches `s2` in exactly `k` deterministic `RB64.step` transitions. -/
def ReachIn (P : Prog) (k : Nat) (s1 s2 : AVM.State) : Prop :=
  ∀ n, run P (k + n) s1 = run P n s2

end LeanQbe.T.FastInterp.RB64
