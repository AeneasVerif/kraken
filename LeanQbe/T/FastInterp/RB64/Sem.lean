/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.Core.WordOps
public import LeanQbe.T.FastInterp.Core.AVMState

/-!
# RB64 Reference Operational Semantics (`LeanQbe.T.FastInterp.RB64.Sem`)

Defines the standalone RB64 reference virtual machine (`RB64.step`, `RB64.init`, `RB64.run`)
reusing `FastInterp.AVM.{State, StepResult, RunResult, SavedFrame, frameGet, frameSet, memLoad,
memStore, initFrame, readSlice, writeSlice}` directly, along with proof-level relations
(`CodeSliceAt`, `ReachIn`, `FrameAgreeBelow`).

Semantics highlights:
* All RV64I/Zbb shared mnemonics have exact RV64 semantics.
* `*zw` operations zero-extend 32-bit results; `srlzw` and `srlizw` trap unless `a ≤ mask32`
  (canonical-operand contract).
* Division/remainder VM intrinsics (`udivt`, `uremt`, `sdivt`, `sremt`, `udivz`, `sdivz`) match
  `FastInterp.Descr` 1:1.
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

/-- Zero-extend low 16 bits of `x`. -/
@[inline] def zext16 (x : UInt64) : UInt64 :=
  x &&& 0xffff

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

/-- Zero-extended 32-bit immediate arithmetic right shift by `amt &&& 31`. -/
@[inline] def evalSraizw (amt : UInt8) (a : UInt64) : UInt64 :=
  ((((a <<< 32).toInt64) >>> (32 + (amt &&& 31).toUInt64).toInt64).toUInt64) &&& mask32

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

/-! ## Reference Virtual Machine (`execIns`, `step`, `init`, `run`) -/

/-- Shared single-instruction step body elaborated into both `execIns` and `step` so `step`
retains its direct `match` equational unfolding while remaining definitionally equal (`rfl`)
to `match P.code[s.pc]? with | none => .trap | some i => execIns P.fns i s`. -/
local macro "rb64ExecInsBody(" fns:term "," ins:ident "," s:ident ")" : term => `(
  let get (r : Slot) : UInt64 := AVM.frameGet ($s).frame r
  let set1 (d : Slot) (v : UInt64) : AVM.StepResult :=
    .next { $s:ident with pc := ($s).pc + 1, frame := AVM.frameSet ($s).frame d v }
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64) : AVM.StepResult :=
    let f1 := AVM.frameSet ($s).frame d0 v0
    .next { $s:ident with pc := ($s).pc + 1, frame := AVM.frameSet f1 d1 v1 }
  let ldMem (bytes : Nat) (d b : Slot) (disp mask : UInt64) (ext : UInt64 → UInt64) :
      AVM.StepResult :=
    match AVM.memLoad ($s).mem bytes false (get b + disp) mask with
    | none => .trap
    | some v => set1 d (ext v)
  let stMem (bytes : Nat) (v b : Slot) (disp : UInt64) : AVM.StepResult :=
    match AVM.memStore ($s).mem bytes (get b + disp) (get v) with
    | none => .trap
    | some m' => .next { $s:ident with pc := ($s).pc + 1, mem := m' }
  let br (cond : Bool) (tgt : UInt32) : AVM.StepResult :=
    .next { $s:ident with pc := if cond then tgt.toNat else ($s).pc + 1 }
  match ($ins) with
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
  | .slt d a b => set1 d (if (get a).toInt64 < (get b).toInt64 then 1 else 0)
  | .sltu d a b => set1 d (if get a < get b then 1 else 0)
  | .seq d a b => set1 d (if get a == get b then 1 else 0)
  | .sne d a b => set1 d (if get a != get b then 1 else 0)
  | .addzw d a b => set1 d ((get a + get b) &&& mask32)
  | .subzw d a b => set1 d ((get a - get b) &&& mask32)
  | .mulzw d a b => set1 d ((get a * get b) &&& mask32)
  | .sllzw d a b => set1 d ((get a <<< (get b &&& 31)) &&& mask32)
  | .srazw d a b => set1 d (evalSrazw (get a) (get b))
  | .srlzw d a b =>
    let av := get a
    if av ≤ mask32 then set1 d (av >>> (get b &&& 31)) else .trap
  | .addi d a imm => set1 d (get a + imm)
  | .andi d a imm => set1 d (get a &&& imm)
  | .ori d a imm => set1 d (get a ||| imm)
  | .xori d a imm => set1 d (get a ^^^ imm)
  | .slti d a imm => set1 d (if (get a).toInt64 < imm.toInt64 then 1 else 0)
  | .sltiu d a imm => set1 d (if get a < imm then 1 else 0)
  | .addizw d a imm => set1 d ((get a + imm) &&& mask32)
  | .sllizw d a amt => set1 d ((get a <<< (amt &&& 31).toUInt64) &&& mask32)
  | .sraizw d a amt => set1 d (evalSraizw amt (get a))
  | .srlizw d a amt =>
    let av := get a
    if av ≤ mask32 then set1 d (av >>> (amt &&& 31).toUInt64) else .trap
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
  | .zexth d a => set1 d (zext16 (get a))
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
  | .sdivt d a b sh m =>
    match evalSdiv sh m (get a) (get b) with
    | none => .trap
    | some v => set1 d v
  | .sremt d a b sh m =>
    match evalSrem sh m (get a) (get b) with
    | none => .trap
    | some v => set1 d v
  | .udivz d a b =>
    let bv := get b
    set1 d (if bv == 0 then 0 else get a / bv)
  | .sdivz d a b sh m =>
    set1 d (evalSdiv0 sh m (get a) (get b))
  | .lb d b disp => ldMem 1 d b disp 0xff sext8U
  | .lh d b disp => ldMem 2 d b disp 0xffff sext16U
  | .lw d b disp => ldMem 4 d b disp mask32 sext32U
  | .lbu d b disp => ldMem 1 d b disp 0xff id
  | .lhu d b disp => ldMem 2 d b disp 0xffff id
  | .lwu d b disp => ldMem 4 d b disp mask32 id
  | .ld d b disp => ldMem 8 d b disp mask64 id
  | .sb v b disp => stMem 1 v b disp
  | .sh v b disp => stMem 2 v b disp
  | .sw v b disp => stMem 4 v b disp
  | .sd v b disp => stMem 8 v b disp
  | .jmp tgt => .next { $s:ident with pc := tgt.toNat }
  | .beqz c tgt => br (get c == 0) tgt
  | .bnez c tgt => br (get c != 0) tgt
  | .beq a b tgt => br (get a == get b) tgt
  | .bne a b tgt => br (get a != get b) tgt
  | .blt a b tgt => br ((get a).toInt64 < (get b).toInt64) tgt
  | .bge a b tgt => br ((get a).toInt64 ≥ (get b).toInt64) tgt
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
    match ($fns)[fnIdx.toNat]? with
    | none => .trap
    | some callee =>
      let args := AVM.readSlice ($s).frame argBase.toNat callee.arity.toNat
      let saved : AVM.SavedFrame := ⟨($s).pc + 1, ($s).frame, ($s).retCount, retBase⟩
      .next {
        pc := callee.entry.toNat
        frame := AVM.initFrame callee.numSlots.toNat args
        retCount := callee.retCount.toNat
        mem := ($s).mem
        stk := saved :: ($s).stk
      }
  | .bret resBase =>
    let res := AVM.readSlice ($s).frame resBase.toNat ($s).retCount
    match ($s).stk with
    | [] => .done res ($s).mem
    | saved :: rest =>
      .next {
        pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat res
        retCount := saved.retCount
        mem := ($s).mem
        stk := rest
      }
  | .trap => .trap)

/-- Execute one RB64 instruction `ins` against function table `fns` from `AVM.State` `s`. -/
def execIns (fns : Array FnInfo) (ins : Instr) (s : AVM.State) : AVM.StepResult :=
  rb64ExecInsBody(fns, ins, s)

/-- Execute one instruction of `P` from `AVM.State` `s`. -/
def step (P : Prog) (s : AVM.State) : AVM.StepResult :=
  match P.code[s.pc]? with
  | none => .trap
  | some ins => rb64ExecInsBody(P.fns, ins, s)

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

/-! ## Proof-Level Relations (`CodeSliceAt`, `ReachIn`, `FrameAgreeBelow`) -/

/-- `code` contains the instruction list `insns` contiguously starting at `base`. -/
def CodeSliceAt (code : Array Instr) (base : Nat) (insns : List Instr) : Prop :=
  ∀ k, k < insns.length → code[base + k]? = insns[k]?

/-- `s1` reaches `s2` in exactly `k` deterministic `RB64.step` transitions. -/
def ReachIn (P : Prog) (k : Nat) (s1 s2 : AVM.State) : Prop :=
  ∀ n, run P (k + n) s1 = run P n s2

/-- Two frames have length at least `bound` and agree pointwise on `[0, bound)`. -/
def FrameAgreeBelow (bound : Nat) (f1 f2 : List UInt64) : Prop :=
  bound ≤ f1.length ∧ bound ≤ f2.length ∧ ∀ i, i < bound → f1[i]? = f2[i]?

end LeanQbe.T.FastInterp.RB64
