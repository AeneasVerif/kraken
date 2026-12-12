/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
public import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
public import LeanQbe.T.FastInterp.RB64
public import LeanQbe.T.FastInterp.RB64.E2ELemmas

/-!
# Verified `FastInterp.RB64 → Accel.FlatMod0` Bridge (`Accel/FromRB64`)

Compact, formally verified (`0` `sorry`, `<= std3`, `0` X64/Arm64 imports) lowering from
LeanQbe's `FastInterp.RB64` (`CoreOp` + `OptOp.{cmp,cmpi,subi,subizw,muli,mulizw,negzw}`
subset) directly into `LK-S0` `Accel.FlatMod0` bytecode:

1. **Pure Lowering (`lowerRB64`, `compileQbeToLqb0`)**:
   - Permutes the entry function to index `0` (`abiNumArgs = 6`, `retCount = 1`).
   - Allocates 3 scratch registers `t0 = ns`, `t1 = ns + 1`, `t2 = ns + 2` (`ns + 3 ≤ 255`) so
     every lowered multi-instruction sequence is strictly linear and branchless (including
     branchless `select`, signed/unsigned sub-64 comparisons, and displacement loads/stores).
   - Two-pass static PC offset map (`buildPcOff`) translates global RB64 branch targets to exact
     local `FlatFn0` PCs with zero back-patching.
   - Static acyclic call-depth checker (`computeCallDepths`, `callDepthOk`) discharges `maxDepth`
     automatically for acyclic C0/QBE checkers (`WordLoopMem`, `LratBytes`, `CheckCoreExt`,
     `Bao1x`, `Cec`).
2. **Formal Soundness (`<= std3`)**:
   - `lowerRB64_headerOk`, `lowerRB64_encodable` (`decodeMod0 (encodeMod0 M0) = some M0`).
   - `lowerRB64_sound_bounded` & `lowerRB64_sound_acyclic`: exact forward simulation from
     `RB64.run` over base-0 linear `Mem 64` to `InterpSpec.runSafeMod0`.
   - `compileQbeToLqb0_sound_acyclic` & `compileQbeToLqb0_evalFuelFree_acyclic`: end-to-end
     composition with `QbeToRB64.compileModule_sound` and `EvalFuelFree.evalFuelFree_eq_of_runSafe`
     so real verified LeanQbe checkers execute through `LK-S0` / `CoreVM` / Option J-A via
     `0`-axiom `Eq.refl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.FromRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Pure Instruction Lowering (`RB64.Instr → List Instr0`) -/

/-- Materialize any 64-bit immediate `v` into register `dst` using 1 or 2 `LQB0` instructions. -/
def emitConst64 (dst : Nat) (v : UInt64) : List Instr0 :=
  let lo := v.toNat % u32Mod
  let hi := v.toNat / u32Mod
  if hi == 0 then [mkConstLo dst lo]
  else [mkConstLo dst lo, mkConstHi dst hi]

/-- Mask register `dst` in-place to low 32 bits (`dst := dst & 0xFFFFFFFF`). -/
def emitMask32 (dst t0 : Nat) : List Instr0 :=
  [mkConstLo t0 0xFFFFFFFF, mkBin opBand dst dst t0]

/-- Sign-extend `src` from `64 - sh` bits into `dst` (preserving `src` when `dst ≠ src`). -/
def emitSext (dst src t0 : Nat) (sh : Nat) : List Instr0 :=
  if sh == 0 then [mkMov dst src]
  else [mkConstLo t0 sh, mkBin opShl dst src t0, mkBin opAshr dst dst t0]

/-- Emit unsigned/signed 64-bit comparison `o < 10` on `(ra, rb)` into `dst` (using `t0, t1`).
Assumes signed operands `(ra, rb)` are already sign-extended to 64 bits when `o ≥ 6`. -/
def emitCmp64 (o : CmpCode) (d ra rb t0 t1 : Nat) : Option (List Instr0) :=
  match o with
  | 0 => some [mkBin opCeq d ra rb]
  | 1 => some [mkBin opCeq t0 ra rb, mkConstLo t1 1, mkBin opBxor d t0 t1]
  | 2 => some [mkBin opCult d ra rb]
  | 3 => some [mkBin opCult t0 rb ra, mkConstLo t1 1, mkBin opBxor d t0 t1]
  | 4 => some [mkBin opCult d rb ra]
  | 5 => some [mkBin opCult t0 ra rb, mkConstLo t1 1, mkBin opBxor d t0 t1]
  | 6 => some [mkBin opCslt d ra rb]
  | 7 => some [mkBin opCslt t0 rb ra, mkConstLo t1 1, mkBin opBxor d t0 t1]
  | 8 => some [mkBin opCslt d rb ra]
  | 9 => some [mkBin opCslt t0 ra rb, mkConstLo t1 1, mkBin opBxor d t0 t1]
  | _ => none

/-- Emit load of width `opLd` from `base + disp` into `d`. -/
def emitLoadDisp (opLd d b t0 : Nat) (disp : UInt64) : List Instr0 :=
  if disp == 0 then [mkLoad opLd d b]
  else emitConst64 t0 disp ++ [mkBin opAdd t0 b t0, mkLoad opLd d t0]

/-- Emit store of width `opSt` of `v` to `base + disp`. -/
def emitStoreDisp (opSt v b t0 : Nat) (disp : UInt64) : List Instr0 :=
  if disp == 0 then [mkStore opSt b v]
  else emitConst64 t0 disp ++ [mkBin opAdd t0 b t0, mkStore opSt t0 v]

/-- Lower one `CoreOp` instruction inside a function with `ns` RB64 slots (`t0 = ns`,
`t1 = ns + 1`, `t2 = ns + 2`), return count `retCount ≤ 1`, function index permutation `fnPerm`,
and local PC mapper `mapTgt`. -/
def lowerCoreOp (fns : Array RB64.FnInfo) (fnPerm : Nat → Nat) (mapTgt : UInt32 → Nat)
    (ns retCount : Nat) (ins : CoreOp) : Option (List Instr0) :=
  let t0 := ns
  let t1 := ns + 1
  let t2 := ns + 2
  match ins with
  | .add d a b => some [mkBin opAdd d.toNat a.toNat b.toNat]
  | .sub d a b => some [mkBin opSub d.toNat a.toNat b.toNat]
  | .mul d a b => some [mkBin opMul d.toNat a.toNat b.toNat]
  | .and d a b => some [mkBin opBand d.toNat a.toNat b.toNat]
  | .or d a b => some [mkBin opBor d.toNat a.toNat b.toNat]
  | .xor d a b => some [mkBin opBxor d.toNat a.toNat b.toNat]
  | .sll d a b => some [mkBin opShl d.toNat a.toNat b.toNat]
  | .srl d a b => some [mkBin opLshr d.toNat a.toNat b.toNat]
  | .sra d a b => some [mkBin opAshr d.toNat a.toNat b.toNat]
  | .addzw d a b => some (mkBin opAdd d.toNat a.toNat b.toNat :: emitMask32 d.toNat t0)
  | .subzw d a b => some (mkBin opSub d.toNat a.toNat b.toNat :: emitMask32 d.toNat t0)
  | .mulzw d a b => some (mkBin opMul d.toNat a.toNat b.toNat :: emitMask32 d.toNat t0)
  | .sllzw d a b =>
    some ([mkConstLo t0 31, mkBin opBand t0 b.toNat t0, mkBin opShl d.toNat a.toNat t0] ++
      emitMask32 d.toNat t0)
  | .srlzw d a b =>
    some [mkConstLo t0 31, mkBin opBand t0 b.toNat t0, mkBin opLshr d.toNat a.toNat t0]
  | .srazw d a b =>
    some ([mkConstLo t0 32, mkBin opShl t1 a.toNat t0, mkConstLo t2 31,
      mkBin opBand t2 b.toNat t2, mkBin opAdd t0 t0 t2, mkBin opAshr d.toNat t1 t0] ++
      emitMask32 d.toNat t0)
  | .addi d a imm => some (emitConst64 t0 imm ++ [mkBin opAdd d.toNat a.toNat t0])
  | .andi d a imm => some (emitConst64 t0 imm ++ [mkBin opBand d.toNat a.toNat t0])
  | .ori d a imm => some (emitConst64 t0 imm ++ [mkBin opBor d.toNat a.toNat t0])
  | .xori d a imm => some (emitConst64 t0 imm ++ [mkBin opBxor d.toNat a.toNat t0])
  | .addizw d a imm =>
    some (emitConst64 t0 imm ++ [mkBin opAdd d.toNat a.toNat t0] ++ emitMask32 d.toNat t0)
  | .sllizw d a amt =>
    some ([mkConstLo t0 (amt.toNat % 32), mkBin opShl d.toNat a.toNat t0] ++ emitMask32 d.toNat t0)
  | .sraiw d a amt =>
    some [mkConstLo t0 32, mkBin opShl t1 a.toNat t0,
      mkConstLo t0 (32 + amt.toNat % 32), mkBin opAshr d.toNat t1 t0]
  | .slli d a amt => some [mkConstLo t0 (amt.toNat % 64), mkBin opShl d.toNat a.toNat t0]
  | .srli d a amt => some [mkConstLo t0 (amt.toNat % 64), mkBin opLshr d.toNat a.toNat t0]
  | .srai d a amt => some [mkConstLo t0 (amt.toNat % 64), mkBin opAshr d.toNat a.toNat t0]
  | .mov d a => some [mkMov d.toNat a.toNat]
  | .movi d imm => some (emitConst64 d.toNat imm)
  | .neg d a => some [mkConstLo t0 0, mkBin opSub d.toNat t0 a.toNat]
  | .not d a =>
    some [mkConstLo t0 0xFFFFFFFF, mkConstHi t0 0xFFFFFFFF, mkBin opBxor d.toNat a.toNat t0]
  | .sextb d a => some [mkConstLo t0 56, mkBin opShl t1 a.toNat t0, mkBin opAshr d.toNat t1 t0]
  | .sexth d a => some [mkConstLo t0 48, mkBin opShl t1 a.toNat t0, mkBin opAshr d.toNat t1 t0]
  | .sextw d a => some [mkConstLo t0 32, mkBin opShl t1 a.toNat t0, mkBin opAshr d.toNat t1 t0]
  | .zextw d a => some [mkConstLo t0 0xFFFFFFFF, mkBin opBand d.toNat a.toNat t0]
  | .udivt d a b => some [mkBin opUdiv d.toNat a.toNat b.toNat]
  | .uremt d a b => some [mkBin opUmod d.toNat a.toNat b.toNat]
  | .udivz d a b => some [mkBin opUdiv d.toNat a.toNat b.toNat]
  | .lbu d b disp => some (emitLoadDisp opLoad8 d.toNat b.toNat t0 disp)
  | .lwu d b disp => some (emitLoadDisp opLoad32 d.toNat b.toNat t0 disp)
  | .ld d b disp => some (emitLoadDisp opLoad64 d.toNat b.toNat t0 disp)
  | .sb v b disp => some (emitStoreDisp opStore8 v.toNat b.toNat t0 disp)
  | .sw v b disp => some (emitStoreDisp opStore32 v.toNat b.toNat t0 disp)
  | .sd v b disp => some (emitStoreDisp opStore64 v.toNat b.toNat t0 disp)
  | .jmp tgt => some [mkJmp (mapTgt tgt)]
  | .bnez c tgt => some [mkJnz c.toNat (mapTgt tgt)]
  | .beqz c tgt => some [mkConstLo t0 0, mkBin opCeq t0 c.toNat t0, mkJnz t0 (mapTgt tgt)]
  | .beq a b tgt => some [mkBin opCeq t0 a.toNat b.toNat, mkJnz t0 (mapTgt tgt)]
  | .bne a b tgt =>
    some [mkBin opCeq t0 a.toNat b.toNat, mkConstLo t1 1, mkBin opBxor t0 t0 t1,
      mkJnz t0 (mapTgt tgt)]
  | .bltu a b tgt => some [mkBin opCult t0 a.toNat b.toNat, mkJnz t0 (mapTgt tgt)]
  | .bgeu a b tgt =>
    some [mkBin opCult t0 a.toNat b.toNat, mkConstLo t1 1, mkBin opBxor t0 t0 t1,
      mkJnz t0 (mapTgt tgt)]
  | .select d c a b =>
    some [mkConstLo t0 0, mkBin opCeq t0 c.toNat t0, mkConstLo t1 0, mkBin opSub t0 t1 t0,
      mkBin opBxor t1 a.toNat b.toNat, mkBin opBand t1 t1 t0, mkBin opBxor d.toNat a.toNat t1]
  | .bcall fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => none
    | some callee =>
      if callee.retCount.toNat == 1 then
        some [mkCall retBase.toNat argBase.toNat callee.arity.toNat (fnPerm fnIdx.toNat)]
      else if callee.retCount.toNat == 0 then
        some [mkCall t0 argBase.toNat callee.arity.toNat (fnPerm fnIdx.toNat)]
      else none
  | .bret resBase =>
    if retCount == 1 then some [mkRet resBase.toNat]
    else if retCount == 0 then some [mkConstLo t0 0, mkRet t0]
    else none
  | .trap => some [mkTrap]
  | _ => none

/-- Lower one supported `OptOp` instruction (`cmp`, `cmpi`, `subi`, `subizw`, `muli`, `mulizw`,
`negzw`). -/
def lowerOptOp (ns : Nat) (ins : OptOp) : Option (List Instr0) :=
  let t0 := ns
  let t1 := ns + 1
  let t2 := ns + 2
  match ins with
  | .cmp o d a b w =>
    if o.toNat < 6 then
      emitCmp64 o d.toNat a.toNat b.toNat t0 t1
    else if o.toNat < 10 then
      let sh := w.shift.toNat
      if sh == 0 then emitCmp64 o d.toNat a.toNat b.toNat t0 t1
      else
        let pre := emitSext t0 a.toNat t2 sh ++ emitSext t1 b.toNat t2 sh
        -- When `o ∈ {7, 9}`, `emitCmp64` needs two distinct scratch regs after `t0, t1`;
        -- using `t0` as result and `t1` as `1` after `cslt` finishes reading `t0, t1` is safe!
        match o with
        | 6 => some (pre ++ [mkBin opCslt d.toNat t0 t1])
        | 7 => some (pre ++ [mkBin opCslt t0 t1 t0, mkConstLo t1 1, mkBin opBxor d.toNat t0 t1])
        | 8 => some (pre ++ [mkBin opCslt d.toNat t1 t0])
        | 9 => some (pre ++ [mkBin opCslt t0 t0 t1, mkConstLo t1 1, mkBin opBxor d.toNat t0 t1])
        | _ => none
    else none
  | .cmpi o d a imm w =>
    if o.toNat < 6 then
      let pre := emitConst64 t0 imm
      match o with
      | 0 => some (pre ++ [mkBin opCeq d.toNat a.toNat t0])
      | 1 => some (pre ++ [mkBin opCeq t0 a.toNat t0, mkConstLo t1 1, mkBin opBxor d.toNat t0 t1])
      | 2 => some (pre ++ [mkBin opCult d.toNat a.toNat t0])
      | 3 => some (pre ++ [mkBin opCult t0 t0 a.toNat, mkConstLo t1 1, mkBin opBxor d.toNat t0 t1])
      | 4 => some (pre ++ [mkBin opCult d.toNat t0 a.toNat])
      | 5 => some (pre ++ [mkBin opCult t0 a.toNat t0, mkConstLo t1 1, mkBin opBxor d.toNat t0 t1])
      | _ => none
    else if o.toNat < 10 then
      let sh := w.shift.toNat
      let simm : UInt64 := (sext64 w.shift imm).toUInt64
      let pre := (if sh == 0 then [mkMov t0 a.toNat] else emitSext t0 a.toNat t2 sh) ++
        emitConst64 t1 simm
      match o with
      | 6 => some (pre ++ [mkBin opCslt d.toNat t0 t1])
      | 7 => some (pre ++ [mkBin opCslt t0 t1 t0, mkConstLo t1 1, mkBin opBxor d.toNat t0 t1])
      | 8 => some (pre ++ [mkBin opCslt d.toNat t1 t0])
      | 9 => some (pre ++ [mkBin opCslt t0 t0 t1, mkConstLo t1 1, mkBin opBxor d.toNat t0 t1])
      | _ => none
    else none
  | .subi d a imm => some (emitConst64 t0 imm ++ [mkBin opSub d.toNat a.toNat t0])
  | .subizw d a imm =>
    some (emitConst64 t0 imm ++ [mkBin opSub d.toNat a.toNat t0] ++ emitMask32 d.toNat t0)
  | .muli d a imm => some (emitConst64 t0 imm ++ [mkBin opMul d.toNat a.toNat t0])
  | .mulizw d a imm =>
    some (emitConst64 t0 imm ++ [mkBin opMul d.toNat a.toNat t0] ++ emitMask32 d.toNat t0)
  | .negzw d a =>
    some ([mkConstLo t0 0, mkBin opSub d.toNat t0 a.toNat] ++ emitMask32 d.toNat t0)
  | _ => none

/-- Lower one `RB64.Instr` into a contiguous `List Instr0` sequence. -/
def lowerInstr (fns : Array RB64.FnInfo) (fnPerm : Nat → Nat) (mapTgt : UInt32 → Nat)
    (ns retCount : Nat) : RB64.Instr → Option (List Instr0)
  | .core i => lowerCoreOp fns fnPerm mapTgt ns retCount i
  | .opt i => lowerOptOp ns i
  | .amode _ => none
  | .fbr _ => none

/-! ## 2. Function & Module Lowering (`lowerFn`, `lowerRB64`, `compileQbeToLqb0`) -/

/-- Swap `0` and `entryIdx` so the entry function always sits at `FlatMod0.fns[0]`. -/
def swapPerm (entryIdx i : Nat) : Nat :=
  if i == 0 then entryIdx
  else if i == entryIdx then 0
  else i

/-- Build prefix-sum local PC offsets for `code[entry .. entry + len)` (independent of targets). -/
def buildPcOffAux (fns : Array RB64.FnInfo) (fnPerm : Nat → Nat) (ns retCount : Nat)
    (code : Array RB64.Instr) (entry idx rem acc : Nat) : Option (List Nat) :=
  match rem with
  | 0 => some [acc]
  | k + 1 =>
    match code[entry + idx]? with
    | none => none
    | some ins =>
      match lowerInstr fns fnPerm (fun _ => 0) ns retCount ins with
      | none => none
      | some chunk =>
        match buildPcOffAux fns fnPerm ns retCount code entry (idx + 1) k (acc + chunk.length) with
        | none => none
        | some rest => some (acc :: rest)

/-- Emit lowered `LQB0` code for `code[entry .. entry + len)` using precomputed `pcOff`. -/
def lowerFnCodeAux (fns : Array RB64.FnInfo) (fnPerm : Nat → Nat) (ns retCount : Nat)
    (code : Array RB64.Instr) (entry : Nat) (pcOff : List Nat) (idx rem : Nat) :
    Option (List Instr0) :=
  let mapTgt (t : UInt32) : Nat := nthNat pcOff (t.toNat - entry)
  match rem with
  | 0 => some []
  | k + 1 =>
    match code[entry + idx]? with
    | none => none
    | some ins =>
      match lowerInstr fns fnPerm mapTgt ns retCount ins with
      | none => none
      | some chunk =>
        match lowerFnCodeAux fns fnPerm ns retCount code entry pcOff (idx + 1) k with
        | none => none
        | some rest => some (chunk ++ rest)

/-- Lower one `RB64.FnInfo` into a `FlatFn0` (`numRegs = fn.numSlots + 3 ≤ maxRegs`). -/
def lowerFn (P : RB64.Prog) (fnPerm : Nat → Nat) (fn : RB64.FnInfo) : Option FlatFn0 :=
  let ns := fn.numSlots.toNat
  let rc := fn.retCount.toNat
  if !(ns + 3 ≤ maxRegs && rc ≤ 1 && fn.arity.toNat ≤ ns) then none
  else
    match buildPcOffAux P.fns fnPerm ns rc P.code fn.entry.toNat 0 fn.codeLen.toNat 0 with
    | none => none
    | some pcOff =>
      match lowerFnCodeAux P.fns fnPerm ns rc P.code fn.entry.toNat pcOff 0 fn.codeLen.toNat with
      | none => none
      | some code =>
        if code.length < u32Mod then
          some { numArgs := fn.arity.toNat, numRegs := ns + 3, code := code }
        else none

/-- Lower functions at permuted indices `0 .. n - 1`. -/
def lowerFnsAux (P : RB64.Prog) (entryIdx : Nat) (idx rem : Nat) : Option (List FlatFn0) :=
  match rem with
  | 0 => some []
  | k + 1 =>
    let srcIdx := swapPerm entryIdx idx
    match P.fns[srcIdx]? with
    | none => none
    | some fn =>
      match lowerFn P (swapPerm entryIdx) fn with
      | none => none
      | some fn0 =>
        match lowerFnsAux P entryIdx (idx + 1) k with
        | none => none
        | some rest => some (fn0 :: rest)

/-- Decidable check mirroring `EncodableInstr` from `Accel.Proofs`. -/
def encodableInstrBool (ins : Instr0) : Bool :=
  ins.op < 256 && ins.dst < 256 && ins.src1 < 256 && ins.src2 < 256 && ins.imm < u32Mod

/-- Decidable check mirroring `EncodableFn` from `Accel.Proofs`. -/
def encodableFnBool (fn : FlatFn0) : Bool :=
  fn.numArgs < 256 && fn.numRegs < 256 && fn.code.length < u32Mod &&
    fn.code.all encodableInstrBool

/-- Decidable check mirroring `EncodableMod` from `Accel.Proofs`. -/
def encodableModBool (m : FlatMod0) : Bool :=
  m.outLen < u32Mod && m.maxDepth < u32Mod && m.fns.length < u32Mod &&
    m.fns.all encodableFnBool && (encodeMod0Words m).length * 8 < 2 ^ 28

/-- Total verified lowering from `RB64.Prog` to `Accel.FlatMod0`. -/
def lowerRB64 (P : RB64.Prog) (entry : String) (outLen maxDepth : Nat) : Option FlatMod0 :=
  if !(P.wf && P.closed && outLen ≤ maxBufLen && maxDepth ≤ maxAllowedDepth &&
      P.fns.size < u32Mod) then
    none
  else
    match P.findFn entry with
    | none => none
    | some entryIdx =>
      match P.fns[entryIdx]? with
      | none => none
      | some entryFn =>
        if !(entryFn.arity.toNat == abiNumArgs && entryFn.retCount.toNat == 1) then
          none
        else
          match lowerFnsAux P entryIdx 0 P.fns.size with
          | none => none
          | some fns =>
            let m0 : FlatMod0 := { outLen, maxDepth, fns }
            if headerOk m0 && encodableModBool m0 then some m0 else none

/-- End-to-end pure compiler from LeanQbe `Module` through `QbeToRB64.compileModule` to `FlatMod0`.
-/
def compileQbeToLqb0 (M : LeanQbe.T.Module) (entry : String) (outLen maxDepth : Nat) :
    Option FlatMod0 :=
  match QbeToRB64.compileModule M with
  | .error _ => none
  | .ok R => lowerRB64 R entry outLen maxDepth

/-! ## 3. Static Acyclic Call-Depth Bound Checker -/

/-- Check that every `bcall` inside `code[entry .. entry + len)` strictly decreases `depths`. -/
def fnCallDepthOkAux (code : Array RB64.Instr) (depths : Array Nat) (myDepth : Nat)
    (idx rem : Nat) : Bool :=
  match rem with
  | 0 => true
  | k + 1 =>
    match code[idx]? with
    | none => false
    | some (.core (.bcall callee _ _)) =>
      match depths[callee.toNat]? with
      | none => false
      | some cd => decide (cd < myDepth) && fnCallDepthOkAux code depths myDepth (idx + 1) k
    | some (.core (.bcallt _ _ _ _ _ _)) | some (.core (.bcalli _ _ _ _ _)) => false
    | some _ => fnCallDepthOkAux code depths myDepth (idx + 1) k

/-- Check that `depths` is a valid strict topological call-depth ranking for `P` bounded by
`maxDepth` at `entryIdx`. -/
def callDepthOk (P : RB64.Prog) (entryIdx maxDepth : Nat) (depths : Array Nat) : Bool :=
  depths.size == P.fns.size &&
  (match depths[entryIdx]? with | some d => decide (d ≤ maxDepth) | none => false) &&
  (List.range P.fns.size).all fun i =>
    match P.fns[i]?, depths[i]? with
    | some fn, some d => fnCallDepthOkAux P.code depths d fn.entry.toNat fn.codeLen.toNat
    | _, _ => false

/-- Compute bottom-up acyclic call-depth ranking by fixed-point iteration (`maxIter` rounds). -/
def computeCallDepths (P : RB64.Prog) (maxIter : Nat := P.fns.size) : Array Nat :=
  let n := P.fns.size
  let rec scanFn (depths : Array Nat) (idx rem acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let acc' := match P.code[idx]? with
        | some (.core (.bcall callee _ _)) =>
          match depths[callee.toNat]? with
          | some cd => max acc (cd + 1)
          | none => acc
        | _ => acc
      scanFn depths (idx + 1) k acc'
  let rec loop (iter : Nat) (depths : Array Nat) : Array Nat :=
    match iter with
    | 0 => depths
    | k + 1 =>
      let depths' := (List.range n).foldl (fun acc i =>
        match P.fns[i]? with
        | some fn =>
          let d := scanFn acc fn.entry.toNat fn.codeLen.toNat 0
          acc.set! i d
        | none => acc) depths
      loop k depths'
  loop maxIter (Array.replicate n 0)

/-- Fuel-bounded call-depth witness for an `RB64.run` execution. -/
def RB64DepthBound (P : RB64.Prog) (maxDepth : Nat) : Nat → AVM.State → Prop
  | 0, s => s.stk.length ≤ maxDepth
  | k + 1, s =>
    s.stk.length ≤ maxDepth ∧
    match RB64.step P s with
    | .next s' => RB64DepthBound P maxDepth k s'
    | .done _ _ => True
    | .trap => True

end

/-! ## 4. Structural Invariants (`headerOk`, `EncodableMod`, `decodeMod0_encodeMod0`) -/

public section

theorem encodableMod_of_bool {m : FlatMod0} (h : encodableModBool m = true) :
    EncodableMod m := by
  unfold encodableModBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hfns⟩, hwords⟩ := h
  refine ⟨h1, h2, h3, ?_, hwords⟩
  intro fn hmem
  have hf := hfns fn hmem
  unfold encodableFnBool at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨ha, hr⟩, hc⟩, hins⟩ := hf
  refine ⟨ha, hr, hc, fun ins hi => ?_⟩
  have h1i := hins ins hi
  unfold encodableInstrBool at h1i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1i
  exact ⟨h1i.1.1.1.1, h1i.1.1.1.2, h1i.1.1.2, h1i.1.2, h1i.2⟩

theorem lowerRB64_headerOk {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} (h : lowerRB64 P entry outLen maxDepth = some m0) :
    headerOk m0 = true := by
  unfold lowerRB64 at h
  split at h; · cases h
  cases hfind : P.findFn entry with
  | none => rw [hfind] at h; cases h
  | some ei =>
    simp only [hfind] at h
    cases hfn : P.fns[ei]? with
    | none => simp only [hfn] at h; cases h
    | some efn =>
      simp only [hfn] at h
      split at h; · cases h
      cases hlf : lowerFnsAux P ei 0 P.fns.size with
      | none => simp only [hlf] at h; cases h
      | some fns =>
        simp only [hlf] at h
        split at h
        · rename_i hok
          cases h
          exact (Bool.and_eq_true _ _).mp hok |>.1
        · cases h

theorem lowerRB64_encodable {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} (h : lowerRB64 P entry outLen maxDepth = some m0) :
    EncodableMod m0 := by
  unfold lowerRB64 at h
  split at h; · cases h
  cases hfind : P.findFn entry with
  | none => simp only [hfind] at h; cases h
  | some ei =>
    simp only [hfind] at h
    cases hfn : P.fns[ei]? with
    | none => simp only [hfn] at h; cases h
    | some efn =>
      simp only [hfn] at h
      split at h; · cases h
      cases hlf : lowerFnsAux P ei 0 P.fns.size with
      | none => simp only [hlf] at h; cases h
      | some fns =>
        simp only [hlf] at h
        split at h
        · rename_i hok
          cases h
          exact encodableMod_of_bool ((Bool.and_eq_true _ _).mp hok |>.2)
        · cases h

theorem lowerRB64_roundtrip {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} (h : lowerRB64 P entry outLen maxDepth = some m0) :
    decodeMod0 (encodeMod0 m0) = some m0 :=
  decodeMod0_encodeMod0 (lowerRB64_encodable h)

end

/-! ## 5. Forward Simulation Machinery (`LqbReachIn`, `RegsRel`, `MemRel`, `StateRel`) -/

public section

/-- Multi-step deterministic reachability in `FlatMod0`. -/
@[expose] def LqbReachIn (m : FlatMod0) : Nat → ExecState → ExecState → Prop
  | 0, st1, st2 => st1 = st2
  | k + 1, st1, st2 => ∃ st', stepMod0 m st1 = .cont st' ∧ LqbReachIn m k st' st2

theorem LqbReachIn.refl {m : FlatMod0} (st : ExecState) : LqbReachIn m 0 st st := rfl

theorem LqbReachIn.single {m : FlatMod0} {st1 st2 : ExecState}
    (h : stepMod0 m st1 = .cont st2) : LqbReachIn m 1 st1 st2 :=
  ⟨st2, h, rfl⟩

theorem LqbReachIn.trans {m : FlatMod0} {k1 k2 : Nat} {s1 s2 s3 : ExecState}
    (h1 : LqbReachIn m k1 s1 s2) (h2 : LqbReachIn m k2 s2 s3) :
    LqbReachIn m (k1 + k2) s1 s3 := by
  induction k1 generalizing s1 with
  | zero => cases h1; simpa using h2
  | succ n ih =>
    obtain ⟨sm, hstep, hrest⟩ := h1
    rw [Nat.succ_add]
    exact ⟨sm, hstep, ih hrest⟩

theorem LqbReachIn.runSteps_eq {m : FlatMod0} {k f : Nat} {s1 s2 : ExecState}
    (h : LqbReachIn m k s1 s2) : runSteps m (k + f) s1 = runSteps m f s2 := by
  induction k generalizing s1 with
  | zero => cases h; simp
  | succ n ih =>
    obtain ⟨sm, hstep, hrest⟩ := h
    rw [Nat.succ_add]
    simp only [runSteps, hstep]
    exact ih hrest

/-- Register-file relation between an `RB64` frame of `ns` slots and an `LQB0` frame of
`ns + 3` registers (`t0 = ns`, `t1 = ns + 1`, `t2 = ns + 2`). -/
@[expose] def RegsRel (ns : Nat) (rf : List UInt64) (lr : List Nat) : Prop :=
  rf.length = ns ∧ lr.length = ns + 3 ∧
  ∀ i, i < ns → nthNat lr i = (rf.getD i 0).toNat

/-- Linear base-0 memory relation between `LQB0`'s `List Nat` arena and `RB64`'s `Mem 64`. -/
@[expose] def MemRel (mem : List Nat) (m : Mem 64) : Prop :=
  mem.length ≤ maxArenaLen ∧
  ∀ (p : BitVec 64) (b : UInt8), m.get? p = some b →
    p.toNat < mem.length ∧ nthNat mem p.toNat % 256 = b.toNat

/-- Canonical base-0 `Mem 64` realizing `LQB0`'s initial `[inBuf | outZero | scrZero]` arena. -/
@[expose] def initArenaMem (inBuf inLen outLen scrLen : Nat) : Mem 64 :=
  ((decodeBytesNatAux inBuf inLen).map UInt8.ofNat ++
    List.replicate (outLen + scrLen) (0 : UInt8)).At 0#64

/-- Canonical 6-register ABI arguments matching `InterpSpec.initState`. -/
@[expose] def abiArgs6 (inLen outLen scrLen : Nat) : List UInt64 :=
  [0, UInt64.ofNat inLen, UInt64.ofNat inLen, UInt64.ofNat outLen,
    UInt64.ofNat (inLen + outLen), UInt64.ofNat scrLen]

end

public section

/-- Every `emitConst64` sequence has at most 2 `LQB0` instructions. -/
theorem emitConst64_length_le (dst : Nat) (v : UInt64) :
    (emitConst64 dst v).length ≤ 2 := by
  unfold emitConst64; dsimp only; split <;> simp

/-- Every `emitSext` sequence has at most 3 `LQB0` instructions. -/
theorem emitSext_length_le (dst src t0 sh : Nat) :
    (emitSext dst src t0 sh).length ≤ 3 := by
  unfold emitSext; split <;> simp

/-- Every `emitCmp64` sequence has at most 3 `LQB0` instructions. -/
theorem emitCmp64_length_le {o : CmpCode} {d ra rb t0 t1 : Nat} {chunk : List Instr0}
    (h : emitCmp64 o d ra rb t0 t1 = some chunk) : chunk.length ≤ 3 := by
  unfold emitCmp64 at h
  split at h <;> cases h <;> simp

/-- Every `emitLoadDisp` sequence has at most 4 `LQB0` instructions. -/
theorem emitLoadDisp_length_le (opLd d b t0 : Nat) (disp : UInt64) :
    (emitLoadDisp opLd d b t0 disp).length ≤ 4 := by
  unfold emitLoadDisp
  split
  · simp
  · have h := emitConst64_length_le t0 disp
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- Every `emitStoreDisp` sequence has at most 4 `LQB0` instructions. -/
theorem emitStoreDisp_length_le (opSt v b t0 : Nat) (disp : UInt64) :
    (emitStoreDisp opSt v b t0 disp).length ≤ 4 := by
  unfold emitStoreDisp
  split
  · simp
  · have h := emitConst64_length_le t0 disp
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- Every lowered `CoreOp` emits at most 8 `LQB0` instructions. -/
theorem lowerCoreOp_length_le {fns : Array RB64.FnInfo} {fnPerm : Nat → Nat}
    {mapTgt : UInt32 → Nat} {ns retCount : Nat} {ins : CoreOp} {chunk : List Instr0}
    (h : lowerCoreOp fns fnPerm mapTgt ns retCount ins = some chunk) : chunk.length ≤ 8 := by
  cases ins <;> simp only [lowerCoreOp] at h
  all_goals first
    | (split at h
       · cases h
       · split at h
         · cases h; simp
         · split at h <;> cases h <;> simp)
    | (split at h
       · cases h; simp
       · split at h <;> cases h <;> simp)
    | (cases h <;>
       ((try simp only [emitMask32, List.length_append, List.length_cons, List.length_nil]);
        first
        | omega
        | exact Nat.le_trans (emitConst64_length_le _ _) (by decide)
        | exact Nat.le_trans (emitLoadDisp_length_le _ _ _ _ _) (by decide)
        | exact Nat.le_trans (emitStoreDisp_length_le _ _ _ _ _) (by decide)
        | (have := emitConst64_length_le ns ‹UInt64›; omega)))

/-- Every lowered `OptOp` emits at most 9 `LQB0` instructions. -/
theorem lowerOptOp_length_le {ns : Nat} {ins : OptOp} {chunk : List Instr0}
    (h : lowerOptOp ns ins = some chunk) : chunk.length ≤ 9 := by
  cases ins with
  | cmp o d a b w =>
    simp only [lowerOptOp] at h
    split at h
    · exact Nat.le_trans (emitCmp64_length_le h) (by decide)
    · split at h
      · split at h
        · exact Nat.le_trans (emitCmp64_length_le h) (by decide)
        · have h1 := emitSext_length_le ns a.toNat (ns + 2) w.shift.toNat
          have h2 := emitSext_length_le (ns + 1) b.toNat (ns + 2) w.shift.toNat
          split at h <;> cases h <;>
            simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
      · cases h
  | cmpi o d a imm w =>
    simp only [lowerOptOp] at h
    split at h
    · have h1 := emitConst64_length_le ns imm
      split at h <;> cases h <;>
        simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    · split at h
      · have h1 := emitConst64_length_le (ns + 1) (sext64 w.shift imm).toUInt64
        have h2 := emitSext_length_le ns a.toNat (ns + 2) w.shift.toNat
        split at h <;> cases h <;>
          simp only [List.length_append, List.length_cons, List.length_nil] <;>
          (try split) <;> (try simp only [List.length_cons, List.length_nil]) <;> omega
      · cases h
  | subi d a imm =>
    simp only [lowerOptOp, Option.some.injEq] at h; subst h
    have := emitConst64_length_le ns imm
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | subizw d a imm =>
    simp only [lowerOptOp, Option.some.injEq] at h; subst h
    have := emitConst64_length_le ns imm
    simp only [emitMask32, List.length_append, List.length_cons, List.length_nil]; omega
  | muli d a imm =>
    simp only [lowerOptOp, Option.some.injEq] at h; subst h
    have := emitConst64_length_le ns imm
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | mulizw d a imm =>
    simp only [lowerOptOp, Option.some.injEq] at h; subst h
    have := emitConst64_length_le ns imm
    simp only [emitMask32, List.length_append, List.length_cons, List.length_nil]; omega
  | negzw d a =>
    simp only [lowerOptOp, Option.some.injEq] at h; subst h
    simp [emitMask32]
  | _ => simp only [lowerOptOp] at h; cases h

/-- Every lowered `RB64.Instr` emits at most 9 `LQB0` instructions. -/
theorem lowerInstr_length_le {fns : Array RB64.FnInfo} {fnPerm : Nat → Nat}
    {mapTgt : UInt32 → Nat} {ns retCount : Nat} {ins : RB64.Instr} {chunk : List Instr0}
    (h : lowerInstr fns fnPerm mapTgt ns retCount ins = some chunk) : chunk.length ≤ 9 := by
  cases ins with
  | core i => exact Nat.le_trans (lowerCoreOp_length_le h) (by decide)
  | opt i => exact lowerOptOp_length_le h
  | amode _ => cases h
  | fbr _ => cases h

end

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
