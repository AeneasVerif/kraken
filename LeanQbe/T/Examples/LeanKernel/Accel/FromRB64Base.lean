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
# Verified Pre-`OptPasses` `FastInterp.RB64 → Accel.FlatMod0` Bridge (`Accel/FromRB64Base`)

Compact, formally verified (`0` `sorry`, `<= std3`, `0` X64/Arm64 imports) lowering from
pre-`OptPasses` `QbeToRB64` (`CoreOp` + direct `Emit` `cmp`@`.w64`/`cmpi`/`subi`, rejecting
post-`OptPasses` `CopyProp`/`AmodeOp`/`FbrOp` fusion instructions fail-closed) into `FlatMod0`.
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
  if hi == 0 then [mkConstLo dst lo] else [mkConstLo dst lo, mkConstHi dst hi]

/-- Mask register `dst` in-place to low 32 bits (`dst := dst & 0xFFFFFFFF`). -/
def emitMask32 (dst t0 : Nat) : List Instr0 :=
  [mkConstLo t0 0xFFFFFFFF, mkBin opBand dst dst t0]

/-- Sign-extend `src` from `64 - sh` bits into `dst` (preserving `src` when `dst ≠ src`). -/
def emitSext (dst src t0 sh : Nat) : List Instr0 :=
  if sh == 0 then [mkMov dst src]
  else [mkConstLo t0 sh, mkBin opShl dst src t0, mkBin opAshr dst dst t0]

/-- Emit 1- or 3-instruction 64-bit comparison (`neg = true` XORs with `1`). -/
def emitCmpBin (opC : Nat) (neg : Bool) (d ra rb t0 t1 : Nat) : List Instr0 :=
  if neg then [mkBin opC t0 ra rb, mkConstLo t1 1, mkBin opBxor d t0 t1]
  else [mkBin opC d ra rb]

/-- Decode pre-`OptPasses` `QbeToRB64.Emit` comparison codes `{0, 1, 2, 5, 6, 9}` to `(opC, neg)`.
-/
def cmpOpNeg? : CmpCode → Option (Nat × Bool)
  | 0 => some (opCeq, false)
  | 1 => some (opCeq, true)
  | 2 => some (opCult, false)
  | 5 => some (opCult, true)
  | 6 => some (opCslt, false)
  | 9 => some (opCslt, true)
  | _ => none

/-- Emit load of width `opLd` from `base + disp` into `d`. -/
def emitLoadDisp (opLd d b t0 : Nat) (disp : UInt64) : List Instr0 :=
  if disp == 0 then [mkLoad opLd d b]
  else emitConst64 t0 disp ++ [mkBin opAdd t0 b t0, mkLoad opLd d t0]

/-- Emit store of width `opSt` of `v` to `base + disp`. -/
def emitStoreDisp (opSt v b t0 : Nat) (disp : UInt64) : List Instr0 :=
  if disp == 0 then [mkStore opSt b v]
  else emitConst64 t0 disp ++ [mkBin opAdd t0 b t0, mkStore opSt t0 v]

/-- Lower one `CoreOp` instruction (`t0 = ns`, `t1 = ns + 1`, `t2 = ns + 2`, `retCount ≤ 1`). -/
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
  | .udivt d a b | .udivz d a b => some [mkBin opUdiv d.toNat a.toNat b.toNat]
  | .uremt d a b => some [mkBin opUmod d.toNat a.toNat b.toNat]
  | .lbu d b disp => some (emitLoadDisp opLoad8 d.toNat b.toNat t0 disp)
  | .lwu d b disp => some (emitLoadDisp opLoad32 d.toNat b.toNat t0 disp)
  | .ld d b disp => some (emitLoadDisp opLoad64 d.toNat b.toNat t0 disp)
  | .sb v b disp => some (emitStoreDisp opStore8 v.toNat b.toNat t0 disp)
  | .sw v b disp => some (emitStoreDisp opStore32 v.toNat b.toNat t0 disp)
  | .sd v b disp => some (emitStoreDisp opStore64 v.toNat b.toNat t0 disp)
  | .jmp tgt => some [mkJmp (mapTgt tgt)]
  | .bnez c tgt => some [mkJnz c.toNat (mapTgt tgt)]
  | .beqz c tgt => some [mkConstLo t0 0, mkBin opCeq t0 c.toNat t0, mkJnz t0 (mapTgt tgt)]
  | .beq a b tgt =>
    some (emitCmpBin opCeq false t0 a.toNat b.toNat t0 t1 ++ [mkJnz t0 (mapTgt tgt)])
  | .bne a b tgt => some (emitCmpBin opCeq true t0 a.toNat b.toNat t0 t1 ++ [mkJnz t0 (mapTgt tgt)])
  | .bltu a b tgt =>
    some (emitCmpBin opCult false t0 a.toNat b.toNat t0 t1 ++ [mkJnz t0 (mapTgt tgt)])
  | .bgeu a b tgt =>
    some (emitCmpBin opCult true t0 a.toNat b.toNat t0 t1 ++ [mkJnz t0 (mapTgt tgt)])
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

/-- Lower pre-`OptPasses` `QbeToRB64.Emit` direct instructions (`cmp` at `.w64`, `cmpi`, `subi`);
all post-`OptPasses` / `CopyProp` fusion ops fail closed (`none`). -/
def lowerPreOpt (ns : Nat) : OptOp → Option (List Instr0)
  | .cmp o d a b w =>
    if w.shift == 0 then
      match cmpOpNeg? o with
      | none => none
      | some (opC, neg) => some (emitCmpBin opC neg d.toNat a.toNat b.toNat ns (ns + 1))
    else none
  | .cmpi o d a imm w =>
    match cmpOpNeg? o with
    | none => none
    | some (opC, neg) =>
      if o.toNat < 6 then
        some (emitConst64 ns imm ++ emitCmpBin opC neg d.toNat a.toNat ns ns (ns + 1))
      else
        let simm : UInt64 := (sext64 w.shift imm).toUInt64
        some (emitSext ns a.toNat (ns + 2) w.shift.toNat ++ emitConst64 (ns + 1) simm ++
          emitCmpBin opC neg d.toNat ns (ns + 1) ns (ns + 1))
  | .subi d a imm => some (emitConst64 ns imm ++ [mkBin opSub d.toNat a.toNat ns])
  | _ => none

/-- Lower one pre-`OptPasses` `RB64.Instr` into a contiguous `List Instr0` sequence. -/
def lowerInstr (fns : Array RB64.FnInfo) (fnPerm : Nat → Nat) (mapTgt : UInt32 → Nat)
    (ns retCount : Nat) : RB64.Instr → Option (List Instr0)
  | .core i => lowerCoreOp fns fnPerm mapTgt ns retCount i
  | .opt i => lowerPreOpt ns i
  | .amode _ | .fbr _ => none

/-! ## 2. Function & Module Lowering (`lowerFn`, `lowerRB64`, `compileQbeToLqb0`) -/

/-- Swap `0` and `entryIdx` so the entry function always sits at `FlatMod0.fns[0]`. -/
def swapPerm (entryIdx i : Nat) : Nat :=
  if i == 0 then entryIdx else if i == entryIdx then 0 else i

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
      | some ch =>
        (buildPcOffAux fns fnPerm ns retCount code entry (idx + 1) k (acc + ch.length)).map
          (acc :: ·)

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
      | some ch =>
        (lowerFnCodeAux fns fnPerm ns retCount code entry pcOff (idx + 1) k).map (ch ++ ·)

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
def lowerFnsAux (P : RB64.Prog) (entryIdx idx rem : Nat) : Option (List FlatFn0) :=
  match rem with
  | 0 => some []
  | k + 1 =>
    match P.fns[swapPerm entryIdx idx]? with
    | none => none
    | some fn =>
      match lowerFn P (swapPerm entryIdx) fn with
      | none => none
      | some fn0 => (lowerFnsAux P entryIdx (idx + 1) k).map (fn0 :: ·)

def encodableInstrBool (ins : Instr0) : Bool :=
  ins.op < 256 && ins.dst < 256 && ins.src1 < 256 && ins.src2 < 256 && ins.imm < u32Mod

def encodableFnBool (fn : FlatFn0) : Bool :=
  fn.numArgs < 256 && fn.numRegs < 256 && fn.code.length < u32Mod &&
    fn.code.all encodableInstrBool

/-- Decidable check mirroring `EncodableMod` with 2x `sfiWrap` headroom (`* 16 < 2 ^ 28`). -/
def encodableModBool (m : FlatMod0) : Bool :=
  m.outLen < u32Mod && m.maxDepth < u32Mod && m.fns.length < u32Mod &&
    m.fns.all encodableFnBool && (encodeMod0Words m).length * 16 < 2 ^ 28

/-- Total verified lowering from pre-`OptPasses` `RB64.Prog` to `Accel.FlatMod0`. -/
def lowerRB64 (P : RB64.Prog) (entry : String) (outLen maxDepth : Nat) : Option FlatMod0 :=
  if !(P.wf && P.closed && outLen ≤ maxBufLen && maxDepth ≤ maxAllowedDepth &&
      P.fns.size < u32Mod) then none
  else
    match P.findFn entry with
    | none => none
    | some entryIdx =>
      match P.fns[entryIdx]? with
      | none => none
      | some entryFn =>
        if !(entryFn.arity.toNat == abiNumArgs && entryFn.retCount.toNat == 1) then none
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

def fnCallDepthOkAux (code : Array RB64.Instr) (depths : Array Nat) (myDepth idx rem : Nat) :
    Bool :=
  match rem with
  | 0 => true
  | k + 1 =>
    match code[idx]? with
    | none => false
    | some (.core (.bcall callee _ _)) =>
      match depths[callee.toNat]? with
      | none => false
      | some cd => decide (cd < myDepth) && fnCallDepthOkAux code depths myDepth (idx + 1) k
    | some (.core (.bcallt ..)) | some (.core (.bcalli ..)) => false
    | some _ => fnCallDepthOkAux code depths myDepth (idx + 1) k

def callDepthOk (P : RB64.Prog) (entryIdx maxDepth : Nat) (depths : Array Nat) : Bool :=
  depths.size == P.fns.size &&
  (match depths[entryIdx]? with | some d => decide (d ≤ maxDepth) | none => false) &&
  (List.range P.fns.size).all fun i =>
    match P.fns[i]?, depths[i]? with
    | some fn, some d => fnCallDepthOkAux P.code depths d fn.entry.toNat fn.codeLen.toNat
    | _, _ => false

def computeCallDepths (P : RB64.Prog) (maxIter : Nat := P.fns.size) : Array Nat :=
  let n := P.fns.size
  let rec scanFn (depths : Array Nat) (idx rem acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let acc' := match P.code[idx]? with
        | some (.core (.bcall callee _ _)) =>
          match depths[callee.toNat]? with | some cd => max acc (cd + 1) | none => acc
        | _ => acc
      scanFn depths (idx + 1) k acc'
  let rec loop (iter : Nat) (depths : Array Nat) : Array Nat :=
    match iter with
    | 0 => depths
    | k + 1 =>
      loop k ((List.range n).foldl (fun acc i =>
        match P.fns[i]? with
        | some fn => acc.set! i (scanFn acc fn.entry.toNat fn.codeLen.toNat 0)
        | none => acc) depths)
  loop maxIter (Array.replicate n 0)

def RB64DepthBound (P : RB64.Prog) (maxDepth : Nat) : Nat → AVM.State → Prop
  | 0, s => s.stk.length ≤ maxDepth
  | k + 1, s =>
    s.stk.length ≤ maxDepth ∧
    match RB64.step P s with
    | .next s' => RB64DepthBound P maxDepth k s'
    | .done _ _ | .trap => True

/-! ## 4. Forward Simulation Relations (`LqbReachIn`, `RegsRel`, `MemRel`) -/

def LqbReachIn (m : FlatMod0) : Nat → ExecState → ExecState → Prop
  | 0, st1, st2 => st1 = st2
  | k + 1, st1, st2 => ∃ st', stepMod0 m st1 = .cont st' ∧ LqbReachIn m k st' st2

def RegsRel (ns : Nat) (rf : List UInt64) (lr : List Nat) : Prop :=
  rf.length = ns ∧ lr.length = ns + 3 ∧
  ∀ i, i < ns → nthNat lr i = (rf.getD i 0).toNat

def MemRel (mem : List Nat) (m : Mem 64) : Prop :=
  mem.length ≤ maxArenaLen ∧
  ∀ (p : BitVec 64) (b : UInt8), m.get? p = some b →
    p.toNat < mem.length ∧ nthNat mem p.toNat % 256 = b.toNat

def initArenaMem (inBuf inLen outLen scrLen : Nat) : Mem 64 :=
  ((decodeBytesNatAux inBuf inLen).map UInt8.ofNat ++
    List.replicate (outLen + scrLen) (0 : UInt8)).At 0#64

def abiArgs6 (inLen outLen scrLen : Nat) : List UInt64 :=
  [0, UInt64.ofNat inLen, UInt64.ofNat inLen, UInt64.ofNat outLen,
    UInt64.ofNat (inLen + outLen), UInt64.ofNat scrLen]

end

/-! ## 5. Structural Inversion, Wire Encodability & Instruction Length Bounds -/

private theorem encodableMod_of_bool {m : FlatMod0} (h : encodableModBool m = true) :
    EncodableMod m ∧ (encodeMod0Words m).length * 16 < 2 ^ 28 := by
  unfold encodableModBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hfns⟩, hwords⟩ := h
  refine ⟨⟨h1, h2, h3, fun fn hmem => ?_, by omega⟩, hwords⟩
  have hf := hfns fn hmem; unfold encodableFnBool at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  refine ⟨hf.1.1.1, hf.1.1.2, hf.1.2, fun ins hi => ?_⟩
  have h1i := hf.2 ins hi; unfold encodableInstrBool at h1i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1i
  exact ⟨h1i.1.1.1.1, h1i.1.1.1.2, h1i.1.1.2, h1i.1.2, h1i.2⟩

public theorem lowerRB64_inv {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} (h : lowerRB64 P entry outLen maxDepth = some m0) :
    ∃ ei efn fns,
      P.wf = true ∧ P.closed = true ∧
      P.findFn entry = some ei ∧ P.fns[ei]? = some efn ∧
      efn.arity.toNat = abiNumArgs ∧ efn.retCount.toNat = 1 ∧
      lowerFnsAux P ei 0 P.fns.size = some fns ∧
      m0 = { outLen, maxDepth, fns } ∧
      headerOk m0 = true ∧ encodableModBool m0 = true := by
  unfold lowerRB64 at h
  split at h; · cases h
  rename_i hpre
  have hpre' : (P.wf && P.closed && decide (outLen ≤ maxBufLen) &&
      decide (maxDepth ≤ maxAllowedDepth) && decide (P.fns.size < u32Mod)) = true := by
    cases hb : (P.wf && P.closed && decide (outLen ≤ maxBufLen) &&
      decide (maxDepth ≤ maxAllowedDepth) && decide (P.fns.size < u32Mod))
    · simp [hb] at hpre
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre'
  cases hfind : P.findFn entry with
  | none => rw [hfind] at h; cases h
  | some ei =>
    simp only [hfind] at h
    cases hfn : P.fns[ei]? with
    | none => simp only [hfn] at h; cases h
    | some efn =>
      simp only [hfn] at h
      split at h; · cases h
      rename_i har
      have har' : efn.arity.toNat = abiNumArgs ∧ efn.retCount.toNat = 1 := by
        cases hb : (efn.arity.toNat == abiNumArgs && efn.retCount.toNat == 1)
        · simp [hb] at har
        · simpa [Bool.and_eq_true, beq_iff_eq] using hb
      cases hlf : lowerFnsAux P ei 0 P.fns.size with
      | none => simp only [hlf] at h; cases h
      | some fns =>
        simp only [hlf] at h
        split at h
        · rename_i hok; cases h
          obtain ⟨hhdr, henc⟩ := (Bool.and_eq_true _ _).mp hok
          exact ⟨ei, efn, fns, hpre'.1.1.1.1, hpre'.1.1.1.2, rfl, hfn, har'.1, har'.2, hlf, rfl,
            hhdr, henc⟩
        · cases h

public theorem lowerRB64_headerOk {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} (h : lowerRB64 P entry outLen maxDepth = some m0) :
    headerOk m0 = true :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hhdr, _⟩ := lowerRB64_inv h; hhdr

public theorem lowerRB64_encodable {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} (h : lowerRB64 P entry outLen maxDepth = some m0) :
    EncodableMod m0 :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, henc⟩ := lowerRB64_inv h
  (encodableMod_of_bool henc).1

public theorem lowerRB64_sfiWrap_encodable {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} (h : lowerRB64 P entry outLen maxDepth = some m0) :
    EncodableMod (sfiWrap m0) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, henc⟩ := lowerRB64_inv h
  let ⟨hm, hhead⟩ := encodableMod_of_bool henc
  encodableMod_sfiWrap_of_headroom hm hhead

public theorem lowerRB64_roundtrip {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} (h : lowerRB64 P entry outLen maxDepth = some m0) :
    decodeMod0 (encodeMod0 m0) = some m0 :=
  decodeMod0_encodeMod0 (lowerRB64_encodable h)

public theorem LqbReachIn.refl {m : FlatMod0} (st : ExecState) : LqbReachIn m 0 st st := rfl

public theorem LqbReachIn.single {m : FlatMod0} {st1 st2 : ExecState}
    (h : stepMod0 m st1 = .cont st2) : LqbReachIn m 1 st1 st2 :=
  ⟨st2, h, rfl⟩

public theorem LqbReachIn.trans {m : FlatMod0} {k1 k2 : Nat} {s1 s2 s3 : ExecState}
    (h1 : LqbReachIn m k1 s1 s2) (h2 : LqbReachIn m k2 s2 s3) :
    LqbReachIn m (k1 + k2) s1 s3 := by
  induction k1 generalizing s1 with
  | zero => cases h1; simpa using h2
  | succ _ ih => obtain ⟨sm, hstep, hrest⟩ := h1; rw [Nat.succ_add]; exact ⟨sm, hstep, ih hrest⟩

public theorem LqbReachIn.runSteps_eq {m : FlatMod0} {k f : Nat} {s1 s2 : ExecState}
    (h : LqbReachIn m k s1 s2) : runSteps m (k + f) s1 = runSteps m f s2 := by
  induction k generalizing s1 with
  | zero => cases h; simp
  | succ _ ih =>
    obtain ⟨sm, hstep, hrest⟩ := h
    rw [Nat.succ_add]; simp only [runSteps, hstep]; exact ih hrest

private theorem emitConst64_bounds (dst : Nat) (v : UInt64) :
    0 < (emitConst64 dst v).length ∧ (emitConst64 dst v).length ≤ 2 := by
  unfold emitConst64; dsimp only; split <;> simp

private theorem emitSext_bounds (dst src t0 sh : Nat) :
    0 < (emitSext dst src t0 sh).length ∧ (emitSext dst src t0 sh).length ≤ 3 := by
  unfold emitSext; split <;> simp

private theorem emitCmpBin_bounds (opC : Nat) (neg : Bool) (d ra rb t0 t1 : Nat) :
    0 < (emitCmpBin opC neg d ra rb t0 t1).length ∧
    (emitCmpBin opC neg d ra rb t0 t1).length ≤ 3 := by
  cases neg <;> simp [emitCmpBin]

private theorem lowerPreOpt_bounds {ns : Nat} {oi : OptOp} {chunk : List Instr0}
    (h : lowerPreOpt ns oi = some chunk) : 0 < chunk.length ∧ chunk.length ≤ 8 := by
  cases oi with
  | cmp o d a b w =>
    unfold lowerPreOpt at h
    by_cases hw0 : (w.shift == 0) = true
    · simp only [hw0, ↓reduceIte] at h
      cases hsp : cmpOpNeg? o with
      | none => rw [hsp] at h; cases h
      | some sp =>
        rw [hsp] at h; injection h with h; subst h
        have := emitCmpBin_bounds sp.1 sp.2 d.toNat a.toNat b.toNat ns (ns + 1); omega
    · simp [hw0] at h
  | cmpi o d a imm w =>
    dsimp only [lowerPreOpt] at h
    cases hsp : cmpOpNeg? o with
    | none => rw [hsp] at h; cases h
    | some sp =>
      rcases sp with ⟨opC, neg⟩; rw [hsp] at h; dsimp only at h
      split at h <;> (injection h with h; subst h; simp only [List.length_append])
      · have := emitConst64_bounds ns imm
        have := emitCmpBin_bounds opC neg d.toNat a.toNat ns ns (ns + 1); omega
      · have := emitSext_bounds ns a.toNat (ns + 2) w.shift.toNat
        have := emitConst64_bounds (ns + 1) (sext64 w.shift imm).toUInt64
        have := emitCmpBin_bounds opC neg d.toNat ns (ns + 1) ns (ns + 1); omega
  | subi _ _ imm =>
    injection h with h; subst h
    have := emitConst64_bounds ns imm
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | _ => cases h

/-- Unified `0 < chunk.length ∧ chunk.length ≤ 8` bound for every lowered `RB64.Instr`
(`0` split bombs). -/
public theorem lowerInstr_length_bounds {fns : Array RB64.FnInfo} {fnPerm : Nat → Nat}
    {mapTgt : UInt32 → Nat} {ns retCount : Nat} {ins : RB64.Instr} {chunk : List Instr0}
    (h : lowerInstr fns fnPerm mapTgt ns retCount ins = some chunk) :
    0 < chunk.length ∧ chunk.length ≤ 8 := by
  cases ins with
  | amode _ | fbr _ => cases h
  | opt oi => exact lowerPreOpt_bounds h
  | core ci =>
    cases ci with
    | bcall fnIdx argBase retBase =>
      change (match fns[fnIdx.toNat]? with
        | none => none
        | some callee =>
          if callee.retCount.toNat == 1 then
            some [mkCall retBase.toNat argBase.toNat callee.arity.toNat (fnPerm fnIdx.toNat)]
          else if callee.retCount.toNat == 0 then
            some [mkCall ns argBase.toNat callee.arity.toNat (fnPerm fnIdx.toNat)]
          else none) = some chunk at h
      cases hfn : fns[fnIdx.toNat]? with
      | none => rw [hfn] at h; cases h
      | some c =>
        rw [hfn] at h; dsimp only at h
        by_cases h1 : (c.retCount.toNat == 1) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; simp
        · by_cases h0 : (c.retCount.toNat == 0) = true
          · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h; simp
          · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | bret resBase =>
      change (if retCount == 1 then some [mkRet resBase.toNat]
        else if retCount == 0 then some [mkConstLo ns 0, mkRet ns]
        else none) = some chunk at h
      by_cases h1 : (retCount == 1) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; simp
      · by_cases h0 : (retCount == 0) = true
        · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; simp
        · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | addi _ _ imm | andi _ _ imm | ori _ _ imm | xori _ _ imm | addizw _ _ imm =>
      injection h with h; subst h
      have := emitConst64_bounds ns imm
      simp only [emitMask32, List.length_append, List.length_cons, List.length_nil]; omega
    | beq a b _ | bltu a b _ =>
      injection h with h; subst h
      simp only [emitCmpBin, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
        List.length_nil]; omega
    | bne a b _ | bgeu a b _ =>
      injection h with h; subst h
      simp only [emitCmpBin, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      omega
    | movi d imm =>
      injection h with h; subst h; have := emitConst64_bounds d.toNat imm; omega
    | lbu _ _ disp | lwu _ _ disp | ld _ _ disp =>
      injection h with h; subst h; have := emitConst64_bounds ns disp
      unfold emitLoadDisp; split <;> simp only [List.length_append, List.length_cons,
        List.length_nil] <;> omega
    | sb _ _ disp | sw _ _ disp | sd _ _ disp =>
      injection h with h; subst h; have := emitConst64_bounds ns disp
      unfold emitStoreDisp; split <;> simp only [List.length_append, List.length_cons,
        List.length_nil] <;> omega
    | _ => first | (cases h; done) | (injection h with h; subst h; simp [emitMask32])

public theorem lowerInstr_length_le {fns : Array RB64.FnInfo} {fnPerm : Nat → Nat}
    {mapTgt : UInt32 → Nat} {ns retCount : Nat} {ins : RB64.Instr} {chunk : List Instr0}
    (h : lowerInstr fns fnPerm mapTgt ns retCount ins = some chunk) : chunk.length ≤ 9 :=
  Nat.le_trans (lowerInstr_length_bounds h).2 (by decide)

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
