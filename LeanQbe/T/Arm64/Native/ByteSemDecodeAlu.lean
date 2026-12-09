module

public import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
public import LeanQbe.T.Arm64.Native.AbiClean

/-!
# AArch64 Primitive Operand Decoders, Canonical Translator & Normalizer
(`LeanQbe.T.Arm64.Native.ByteSemDecodeAlu`)

Pure, arch-isolated (`0` x86-64, `0` legacy `Arm64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
`noLitAddr*` predicates, operand decoders, `decodeToKrakenWith` / `decodeToKraken`, and
`normInstr` / `opClean_of_normInstr` re-exported by `LeanQbe.T.Arm64.Native.ByteSemDecode`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Kraken
open LeanQbe.T
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge

/-! ## 1. No-Literal-Address Predicates -/

/-- True iff `ins` is not a PC-relative data-memory `.lit (.addr _)` load (LeanQbe emits
`.lit (.pool _)` only). -/
@[expose] public def noLitAddrInstr : _root_.Instr → Bool
  | ⟨_, .LDR _ (.lit (.addr _))⟩ => false
  | ⟨_, .LDRSW _ (.lit (.addr _))⟩ => false
  | ⟨_, .ADRP _ (.label _)⟩ => false
  | _ => true

/-- True iff directive `d` is valid for AArch64 `byteSem`: no `.lit (.addr _)` / `.ADRP (.label _)`,
ABI-clean (`opClean`, ruling out `x18`/`d8–d15` writes), and 4-byte aligned size for data blocks. -/
@[expose] public def noLitAddrDir : _root_.Directive → Bool
  | .instr ins => noLitAddrInstr ins && opClean ins.operation
  | .label _ => true
  | .byteArray bs => bs.size % 4 == 0
  | .word n _ => n % 4 == 0

/-- True iff every directive in `prog` satisfies `noLitAddrDir`. -/
@[expose] public def noLitAddrProg (prog : _root_.Program) : Bool :=
  prog.all noLitAddrDir

public theorem noLitAddrProg_append (a b : _root_.Program) :
    noLitAddrProg (a ++ b) = (noLitAddrProg a && noLitAddrProg b) :=
  List.all_append

/-- `noLitAddrProg` distributes over `List.flatten` for `O(K)` chunked composition. -/
public theorem noLitAddrProg_flatten :
    ∀ {chunks : List _root_.Program},
      (∀ ds ∈ chunks, noLitAddrProg ds = true) →
      noLitAddrProg chunks.flatten = true
  | [], _ => rfl
  | ds :: rest, h => by
    simp only [List.flatten_cons, noLitAddrProg_append, Bool.and_eq_true]
    exact ⟨h ds List.mem_cons_self,
      noLitAddrProg_flatten fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

public theorem noLitAddrInstr_of_mem {prog : _root_.Program} {ins : _root_.Instr}
    (hprog : noLitAddrProg prog = true) (hmem : Kraken.Directive.instr ins ∈ prog) :
    noLitAddrInstr ins = true :=
  (Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hprog) (.instr ins) hmem)).1

public theorem noLitAddrInstr_of_getElem? {prog : _root_.Program} {i : Nat} {ins : _root_.Instr}
    (hprog : noLitAddrProg prog = true) (hi : prog[i]? = some (.instr ins)) :
    noLitAddrInstr ins = true :=
  noLitAddrInstr_of_mem hprog (List.mem_of_getElem? hi)

public theorem opClean_of_noLitAddrProg_mem {prog : _root_.Program} {ins : _root_.Instr}
    (hprog : noLitAddrProg prog = true) (hmem : Kraken.Directive.instr ins ∈ prog) :
    opClean ins.operation = true :=
  (Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hprog) (.instr ins) hmem)).2

public theorem opClean_of_noLitAddrProg_getElem? {prog : _root_.Program} {i : Nat}
    {ins : _root_.Instr} (hprog : noLitAddrProg prog = true)
    (hi : prog[i]? = some (.instr ins)) : opClean ins.operation = true :=
  opClean_of_noLitAddrProg_mem hprog (List.mem_of_getElem? hi)

public theorem dirSize_mod4_of_noLitAddrProg {prog : _root_.Program}
    (hprog : noLitAddrProg prog = true) {d : _root_.Directive} (hmem : d ∈ prog) :
    match d with
    | .byteArray bs => bs.size % 4 = 0
    | .word n _ => n % 4 = 0
    | _ => True := by
  have hd := (List.all_eq_true.mp hprog) d hmem
  cases d with
  | instr _ | label _ => trivial
  | byteArray bs => exact beq_iff_eq.mp hd
  | word n _ => exact beq_iff_eq.mp hd

/-! ## 2. Primitive Operand Decoders & Left-Inverse Lemmas -/

/-- Decode a 5-bit GPR index `0..30` into `XReg` (defaulting to `.X0`). -/
@[expose] public def decXReg : Nat → XReg
  | 0 => .X0   | 1 => .X1   | 2 => .X2   | 3 => .X3
  | 4 => .X4   | 5 => .X5   | 6 => .X6   | 7 => .X7
  | 8 => .X8   | 9 => .X9   | 10 => .X10 | 11 => .X11
  | 12 => .X12 | 13 => .X13 | 14 => .X14 | 15 => .X15
  | 16 => .X16 | 17 => .X17 | 18 => .X18 | 19 => .X19
  | 20 => .X20 | 21 => .X21 | 22 => .X22 | 23 => .X23
  | 24 => .X24 | 25 => .X25 | 26 => .X26 | 27 => .X27
  | 28 => .X28 | 29 => .X29 | 30 => .X30 | _ => .X0

/-- Decode a 5-bit register code into `XRegOrSp` (`31` = `.SP`). -/
@[expose] public def decXRegOrSp (n : Nat) : XRegOrSp :=
  if n == 31 then .SP else .reg (decXReg n)

/-- Decode a 5-bit register code into `XRegOrXzr` (`31` = `.XZR`). -/
@[expose] public def decXRegOrXzr (n : Nat) : XRegOrXzr :=
  if n == 31 then .XZR else .reg (decXReg n)

/-- Decode a 5-bit register code at width `w` into `RegOrSp w`. -/
@[expose] public def decRegOrSp (w : RegWidth) (n : Nat) : RegOrSp w :=
  .low (decXRegOrSp n) w

/-- Decode a 5-bit register code at width `w` into `RegOrZr w`. -/
@[expose] public def decRegOrZr (w : RegWidth) (n : Nat) : RegOrZr w :=
  .low (decXRegOrXzr n) w

/-- Decode a 5-bit SIMD/FP vector register index `0..31` into `VReg` (defaulting to `.V0`). -/
@[expose] public def decVReg : Nat → VReg
  | 0 => .V0   | 1 => .V1   | 2 => .V2   | 3 => .V3
  | 4 => .V4   | 5 => .V5   | 6 => .V6   | 7 => .V7
  | 8 => .V8   | 9 => .V9   | 10 => .V10 | 11 => .V11
  | 12 => .V12 | 13 => .V13 | 14 => .V14 | 15 => .V15
  | 16 => .V16 | 17 => .V17 | 18 => .V18 | 19 => .V19
  | 20 => .V20 | 21 => .V21 | 22 => .V22 | 23 => .V23
  | 24 => .V24 | 25 => .V25 | 26 => .V26 | 27 => .V27
  | 28 => .V28 | 29 => .V29 | 30 => .V30 | 31 => .V31
  | _ => .V0

/-- Decode a 4-bit condition code. -/
@[expose] public def decCondCode : Nat → CondCode
  | 0 => .EQ  | 1 => .NE  | 2 => .CS  | 3 => .CC
  | 4 => .MI  | 5 => .PL  | 6 => .VS  | 7 => .VC
  | 8 => .HI  | 9 => .LS  | 10 => .GE | 11 => .LT
  | 12 => .GT | 13 => .LE | 14 => .AL | _ => .NV

/-- Decode a 1-bit `ADD`/`SUB` immediate shift. -/
@[expose] public def decImmShift : Nat → ImmShift
  | 0 => .S0
  | _ => .S12

/-- Decode a 1- or 2-bit `MOVN`/`MOVZ`/`MOVK` shift at width `w`. -/
@[expose] public def decMovShift (w : RegWidth) (n : Nat) : Option (MovShift w) :=
  match w, n with
  | _, 0 => some .LSL0
  | _, 1 => some .LSL16
  | .W64, 2 => some .LSL32
  | .W64, 3 => some .LSL48
  | _, _ => none

/-- Decode a 2-bit shift type. -/
@[expose] public def decShiftType : Nat → ShiftType
  | 0 => .LSL
  | 1 => .LSR
  | 2 => .ASR
  | _ => .ROR

/-- Decode a 3-bit arithmetic extend type. -/
@[expose] public def decExtendType : Nat → ExtendType
  | 0 => .UXTB | 1 => .UXTH | 2 => .UXTW | 3 => .UXTX
  | 4 => .SXTB | 5 => .SXTH | 6 => .SXTW | _ => .SXTX

/-- Decode a 3-bit arithmetic extend shift amount (`0..4`). -/
@[expose] public def decExtendAmt : Nat → Option ExtendAmount
  | 0 => some .E0 | 1 => some .E1 | 2 => some .E2 | 3 => some .E3 | 4 => some .E4
  | _ => none

/-- Decode a 3-bit memory-index extend type (`2, 3, 6, 7`). -/
@[expose] public def decMemExtendType : Nat → Option MemExtendType
  | 2 => some .UXTW | 3 => some .UXTX | 6 => some .SXTW | 7 => some .SXTX
  | _ => none

/-- Decode the `S` bit for register-offset memory ops at access scale `1, 2, 4, 8, 16`. -/
@[expose] public def decMemExtendAmt (scale sBit : Nat) : Option MemExtendAmount :=
  match scale, sBit with
  | 1, 0 => some .E0
  | 1, 1 => some .E0
  | 2, 0 => some .E0
  | 2, 1 => some .E1
  | 4, 0 => some .E0
  | 4, 1 => some .E2
  | 8, 0 => some .E0
  | 8, 1 => some .E3
  | 16, 0 => some .E0
  | _, _ => none

@[scoped grind =] public theorem decRegOrSp_regSpCode {w : RegWidth} (r : RegOrSp w) :
    decRegOrSp w (regSpCode r) = r := by
  rcases r with ⟨rx, w'⟩
  cases rx with
  | reg x => cases x <;> rfl
  | SP => rfl

@[scoped grind =] public theorem decRegOrZr_regZrCode {w : RegWidth} (r : RegOrZr w) :
    decRegOrZr w (regZrCode r) = r := by
  rcases r with ⟨rx, w'⟩
  cases rx with
  | reg x => cases x <;> rfl
  | XZR => rfl

@[scoped grind =] public theorem decVReg_vRegCode (v : VReg) :
    decVReg (vRegCode v) = v := by
  cases v <;> rfl

@[scoped grind =] public theorem decCondCode_condCode (c : CondCode) :
    decCondCode (condCode c) = c := by
  cases c <;> rfl

@[scoped grind =] public theorem decImmShift_immShiftCode (s : ImmShift) :
    decImmShift (immShiftCode s) = s := by
  cases s <;> rfl

@[scoped grind =] public theorem decMovShift_movShiftCode {w : RegWidth} (s : MovShift w) :
    decMovShift w (movShiftCode s) = some s := by
  cases s <;> rfl

@[scoped grind =] public theorem decShiftType_shiftTypeCode (s : ShiftType) :
    decShiftType (shiftTypeCode s) = s := by
  cases s <;> rfl

@[scoped grind =] public theorem decExtendType_extendTypeCode (t : ExtendType) :
    decExtendType (extendTypeCode t) = t := by
  cases t <;> rfl

@[scoped grind =] public theorem decExtendAmt_extendAmtCode (a : ExtendAmount) :
    decExtendAmt (extendAmtCode a) = some a := by
  cases a <;> rfl

@[scoped grind =] public theorem decMemExtendType_memExtendTypeCode (t : MemExtendType) :
    decMemExtendType (memExtendTypeCode t) = some t := by
  cases t <;> rfl

public theorem decMemExtendAmt_of_matches
    {scale sBit : Nat} {amt : MemExtendAmount}
    (h : memExtendSBitMatches scale sBit amt) :
    decMemExtendAmt scale sBit = some amt := by
  rcases scale with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    cases amt <;>
    first
    | (subst h; rfl; done)
    | (rcases h with rfl | rfl <;> rfl; done)
    | (cases h; done)

/-! ## 3. Constructive Canonical Decoder `decodeToKraken` -/

@[expose] public def decAddSubImmOp (op : ArmXmlOp) (w : RegWidth) (rd rn : Nat)
    (rhs : ExtOrImmReg) : Option _root_.Instr :=
  if op == .addImm || op == .addExt then
    some ⟨w, .ADD_e (decRegOrSp w rd) (decRegOrSp w rn) rhs⟩
  else if op == .addsImm || op == .addsExt then
    some ⟨w, .ADDS_e (decRegOrZr w rd) (decRegOrSp w rn) rhs⟩
  else if op == .subImm || op == .subExt then
    some ⟨w, .SUB_e (decRegOrSp w rd) (decRegOrSp w rn) rhs⟩
  else if op == .subsImm || op == .subsExt then
    some ⟨w, .SUBS_e (decRegOrZr w rd) (decRegOrSp w rn) rhs⟩
  else none

@[expose] public def decLogImmConst (dec : ArmXmlDecoded) : Option ConstExpr :=
  let nBit : BitVec 1 := match dec.width with
    | .W32 => 0#1
    | .W64 => BitVec.ofNat 1 (dec.vals.fget .n)
  (decodeBitMask dec.width nBit (BitVec.ofNat 6 (dec.vals.fget .immr))
    (BitVec.ofNat 6 (dec.vals.fget .imms))).map fun bv => .int64 (Int64.ofBitVec bv)

@[expose] public def decPrefetchOp (rt : Nat) : Option PrefetchOp :=
  match rt with
  | 0 => some .pldl1keep
  | 2 => some .pldl2keep
  | _ => none

@[expose] public def decMemScalar (pos : Bool) (op : ArmXmlOp) (w : RegWidth) (rt : Nat)
    (a : AddrExpr) : Option _root_.Instr :=
  let hit (posOp regOp : ArmXmlOp) := if pos then op == posOp else op == regOp
  if hit .ldrPos .ldrReg then some ⟨w, .LDR (decRegOrZr w rt) (.addr a)⟩
  else if hit .strPos .strReg then some ⟨w, .STR (decRegOrZr w rt) a⟩
  else if hit .ldrbPos .ldrbReg then
    if w == .W32 then some ⟨.W32, .LDRB (decRegOrZr .W32 rt) a⟩ else none
  else if hit .strbPos .strbReg then
    if w == .W32 then some ⟨.W32, .STRB (decRegOrZr .W32 rt) a⟩ else none
  else if hit .ldrsbPos .ldrsbReg then some ⟨w, .LDRSB (decRegOrZr w rt) a⟩
  else if hit .ldrhPos .ldrhReg then
    if w == .W32 then some ⟨.W32, .LDRH (decRegOrZr .W32 rt) a⟩ else none
  else if hit .strhPos .strhReg then
    if w == .W32 then some ⟨.W32, .STRH (decRegOrZr .W32 rt) a⟩ else none
  else if hit .ldrshPos .ldrshReg then some ⟨w, .LDRSH (decRegOrZr w rt) a⟩
  else if hit .ldrswPos .ldrswReg then
    if w == .W64 then some ⟨.W64, .LDRSW (decRegOrZr .W64 rt) (.addr a)⟩ else none
  else if hit .prfmPos .prfmReg then
    if w == .W64 then
      match decPrefetchOp rt with
      | some p => some ⟨.W64, .PRFM p a⟩
      | none => none
    else none
  else if hit .vldr64Pos .vldr64Reg then
    if w == .W64 then some ⟨.W64, .NEON (.VLDR .w64 (decVReg rt) a)⟩ else none
  else if hit .vldr128Pos .vldr128Reg then
    if w == .W64 then some ⟨.W64, .NEON (.VLDR .w128 (decVReg rt) a)⟩ else none
  else if hit .vstr64Pos .vstr64Reg then
    if w == .W64 then some ⟨.W64, .NEON (.VSTR .w64 (decVReg rt) a)⟩ else none
  else if hit .vstr128Pos .vstr128Reg then
    if w == .W64 then some ⟨.W64, .NEON (.VSTR .w128 (decVReg rt) a)⟩ else none
  else none

@[expose] public def decMemUnscaled (op : ArmXmlOp) (w : RegWidth) (rt : Nat)
    (u : UnscaledAddrExpr) : Option _root_.Instr :=
  if op == .ldur then some ⟨w, .LDUR (decRegOrZr w rt) u⟩
  else if op == .stur then some ⟨w, .STUR (decRegOrZr w rt) u⟩
  else if op == .ldurb then if w == .W32 then some ⟨.W32, .LDURB (decRegOrZr .W32 rt) u⟩ else none
  else if op == .sturb then if w == .W32 then some ⟨.W32, .STURB (decRegOrZr .W32 rt) u⟩ else none
  else if op == .ldursb then some ⟨w, .LDURSB (decRegOrZr w rt) u⟩
  else if op == .ldurh then if w == .W32 then some ⟨.W32, .LDURH (decRegOrZr .W32 rt) u⟩ else none
  else if op == .sturh then if w == .W32 then some ⟨.W32, .STURH (decRegOrZr .W32 rt) u⟩ else none
  else if op == .ldursh then some ⟨w, .LDURSH (decRegOrZr w rt) u⟩
  else if op == .ldursw then if w == .W64 then some ⟨.W64, .LDURSW (decRegOrZr .W64 rt) u⟩ else none
  else if op == .vldur64 then
    if w == .W64 then some ⟨.W64, .NEON (.VLDUR .w64 (decVReg rt) u)⟩ else none
  else if op == .vldur128 then
    if w == .W64 then some ⟨.W64, .NEON (.VLDUR .w128 (decVReg rt) u)⟩ else none
  else if op == .vstur64 then
    if w == .W64 then some ⟨.W64, .NEON (.VSTUR .w64 (decVReg rt) u)⟩ else none
  else if op == .vstur128 then
    if w == .W64 then some ⟨.W64, .NEON (.VSTUR .w128 (decVReg rt) u)⟩ else none
  else none

@[expose] public def scaleOfScalarMemOp (w : RegWidth) (op : ArmXmlOp) : Option Nat :=
  if op == .ldrPos || op == .ldrReg || op == .strPos || op == .strReg then some w.bytes
  else if op == .ldrbPos || op == .ldrbReg || op == .strbPos || op == .strbReg ||
      op == .ldrsbPos || op == .ldrsbReg then some 1
  else if op == .ldrhPos || op == .ldrhReg || op == .strhPos || op == .strhReg ||
      op == .ldrshPos || op == .ldrshReg then some 2
  else if op == .ldrswPos || op == .ldrswReg then some 4
  else if op == .prfmPos || op == .prfmReg then some 8
  else if op == .vldr64Pos || op == .vldr64Reg || op == .vstr64Pos || op == .vstr64Reg then some 8
  else if op == .vldr128Pos || op == .vldr128Reg || op == .vstr128Pos || op == .vstr128Reg then
    some 16
  else none

@[expose] public def decShiftOp (op : ArmXmlOp) (w : RegWidth) (rd rn : Nat)
    (sr : ShiftRegExpr w) : Option _root_.Instr :=
  if op == .addSh then some ⟨w, .ADD_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else if op == .addsSh then some ⟨w, .ADDS_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else if op == .subSh then some ⟨w, .SUB_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else if op == .subsSh then some ⟨w, .SUBS_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else if op == .andSh then some ⟨w, .AND_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else if op == .orrSh then some ⟨w, .ORR_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else if op == .ornSh then some ⟨w, .ORN_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else if op == .eorSh then some ⟨w, .EOR_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else if op == .andsSh then some ⟨w, .ANDS_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  else none

@[expose] public def readPoolWordAt (text : ByteArray) (pcOff imm19 : Nat) : Option UInt64 :=
  let addrInt : Int := (pcOff : Int) + signedWordDelta 19 imm19
  if 0 ≤ addrInt ∧ addrInt.toNat + 8 ≤ text.size then
    some (readU64LE text addrInt.toNat)
  else
    none

@[expose] public def decLogImmInstr
    (mk : {w : RegWidth} → RegOrSp w → RegOrZr w → ConstExpr → Operation w)
    (dec : ArmXmlDecoded) : Option _root_.Instr := do
  let c ← decLogImmConst dec
  some ⟨dec.width, mk (decRegOrSp dec.width (dec.vals.fget .rd))
    (decRegOrZr dec.width (dec.vals.fget .rn)) c⟩

@[expose] public def decMov16Instr
    (mk : {w : RegWidth} → RegOrZr w → ConstExpr → MovShift w → Operation w)
    (dec : ArmXmlDecoded) : Option _root_.Instr := do
  let sh ← decMovShift dec.width (dec.vals.fget .hw)
  some ⟨dec.width, mk (decRegOrZr dec.width (dec.vals.fget .rd))
    (.int64 (Int64.ofNat (dec.vals.fget .imm16))) sh⟩

@[expose] public def decPairMemInstr (isLoad hasWb : Bool) (idx : Option Index)
    (dec : ArmXmlDecoded) : Option _root_.Instr :=
  let w := dec.width
  let rt := dec.vals.fget .rt
  let rt2 := dec.vals.fget .rt2
  let rn := dec.vals.fget .rn
  if (isLoad && rt == rt2) || (hasWb && rn != 31 && (rt == rn || rt2 == rn)) then none
  else
    let sc : Nat := if w == .W64 then 8 else 4
    let imm : ConstExpr := .int64 (Int64.ofInt (signedPairDelta sc (dec.vals.fget .imm7)))
    let a : AddrExpr := { base := decRegOrSp .W64 rn, off := .imm { imm, index := idx } }
    some ⟨w, if isLoad then .LDP (decRegOrZr w rt) (decRegOrZr w rt2) a
             else .STP (decRegOrZr w rt) (decRegOrZr w rt2) a⟩

@[expose] public def wrapNeon64 (w : RegWidth) (nop : NeonOp) : Option _root_.Instr :=
  if w == .W64 then some ⟨.W64, .NEON nop⟩ else none

/-- Constructively decode `dec : ArmXmlDecoded` into a canonical `Kraken.AArch64.Instr`,
parameterized by a literal-pool oracle `readPool : Nat → Option UInt64` on `imm19`. -/
@[expose] public def decodeToKrakenWith (readPool : Nat → Option UInt64) (dec : ArmXmlDecoded) :
    Option _root_.Instr :=
  let w := dec.width
  let rd := dec.vals.fget .rd; let rn := dec.vals.fget .rn; let rm := dec.vals.fget .rm
  let ra := dec.vals.fget .ra; let rt := dec.vals.fget .rt
  match dec.op with
  | .addImm | .addsImm | .subImm | .subsImm =>
    let rhs : ExtOrImmReg := .imm {
      imm := .int64 (Int64.ofNat (dec.vals.fget .imm12))
      shift := decImmShift (dec.vals.fget .sh)
    }
    decAddSubImmOp dec.op w rd rn rhs
  | .addExt | .addsExt | .subExt | .subsExt => do
    let extAmt ← decExtendAmt (dec.vals.fget .imm3)
    let extType := decExtendType (dec.vals.fget .option)
    let regW := expectedExtRegWidth w extType
    let rhs : ExtOrImmReg := .ext { reg := ⟨regW, decRegOrZr regW rm⟩, ext := ⟨extType, extAmt⟩ }
    decAddSubImmOp dec.op w rd rn rhs
  | .andImm => decLogImmInstr .AND_i dec
  | .orrImm => decLogImmInstr .ORR_i dec
  | .eorImm => decLogImmInstr .EOR_i dec
  | .andsImm => do
    let c ← decLogImmConst dec
    some ⟨w, .ANDS_i (decRegOrZr w rd) (decRegOrZr w rn) c⟩
  | .movn => decMov16Instr .MOVN dec
  | .movz => decMov16Instr .MOVZ dec
  | .movk => decMov16Instr .MOVK dec
  | .sbfm =>
    let immr := dec.vals.fget .immr; let imms := dec.vals.fget .imms
    if immr < w.bits ∧ imms < w.bits then
      some ⟨w, .SBFM (decRegOrZr w rd) (decRegOrZr w rn) immr imms⟩
    else none
  | .ubfm =>
    let immr := dec.vals.fget .immr; let imms := dec.vals.fget .imms
    if immr < w.bits ∧ imms < w.bits then
      some ⟨w, .UBFM (decRegOrZr w rd) (decRegOrZr w rn) immr imms⟩
    else none
  | .extr =>
    let lsb := dec.vals.fget .imms
    if lsb < w.bits then some ⟨w, .EXTR (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm) lsb⟩
    else none
  | .adr =>
    some ⟨.W64, .ADR (decRegOrZr .W64 rd)
      (.int64 (Int64.ofInt (signedAdrDelta (dec.vals.fget .immhi) (dec.vals.fget .immlo))))⟩
  | .adrp =>
    some ⟨.W64, .ADRP (decRegOrZr .W64 rd)
      (.int64 (Int64.ofInt (signedAdrDelta (dec.vals.fget .immhi) (dec.vals.fget .immlo) * 4096)))⟩
  | .b => some ⟨.W64, .B (.int64 (Int64.ofInt (signedWordDelta 26 (dec.vals.fget .imm26))))⟩
  | .bl => some ⟨.W64, .BL (.int64 (Int64.ofInt (signedWordDelta 26 (dec.vals.fget .imm26))))⟩
  | .bCond =>
    some ⟨.W64, .B_cond (decCondCode (dec.vals.fget .cond))
      (.int64 (Int64.ofInt (signedWordDelta 19 (dec.vals.fget .imm19))))⟩
  | .cbz =>
    some ⟨w, .CBZ (decRegOrZr w rt)
      (.int64 (Int64.ofInt (signedWordDelta 19 (dec.vals.fget .imm19))))⟩
  | .cbnz =>
    some ⟨w, .CBNZ (decRegOrZr w rt)
      (.int64 (Int64.ofInt (signedWordDelta 19 (dec.vals.fget .imm19))))⟩
  | .tbz =>
    let bit := dec.vals.fget .b5 * 32 + dec.vals.fget .b40
    if bit < 64 then
      some ⟨.W64, .TBZ (decRegOrZr .W64 rt) bit
        (.int64 (Int64.ofInt (signedWordDelta 14 (dec.vals.fget .imm14))))⟩
    else none
  | .tbnz =>
    let bit := dec.vals.fget .b5 * 32 + dec.vals.fget .b40
    if bit < 64 then
      some ⟨.W64, .TBNZ (decRegOrZr .W64 rt) bit
        (.int64 (Int64.ofInt (signedWordDelta 14 (dec.vals.fget .imm14))))⟩
    else none
  | .br => some ⟨.W64, .BR (decRegOrZr .W64 rn)⟩
  | .blr => some ⟨.W64, .BLR (decRegOrZr .W64 rn)⟩
  | .ret => some ⟨.W64, .RET (decRegOrZr .W64 rn)⟩
  | .nop => some ⟨.W64, .NOP⟩
  | .ldrLit => do
    let v ← readPool (dec.vals.fget .imm19)
    some ⟨w, .LDR (decRegOrZr w rt) (.lit (.pool { expr := .int64 (Int64.ofBitVec v.toBitVec) }))⟩
  | .ldrswLit => do
    if w == .W64 then
      let v ← readPool (dec.vals.fget .imm19)
      some ⟨.W64, .LDRSW (decRegOrZr .W64 rt)
        (.lit (.pool { expr := .int64 (Int64.ofBitVec v.toBitVec) }))⟩
    else none
  | .ldp => decPairMemInstr true false none dec
  | .ldpPre => decPairMemInstr true true (some .Pre) dec
  | .ldpPost => decPairMemInstr true true (some .Post) dec
  | .stp => decPairMemInstr false false none dec
  | .stpPre => decPairMemInstr false true (some .Pre) dec
  | .stpPost => decPairMemInstr false true (some .Post) dec
  | .ldrPos | .strPos | .ldrbPos | .strbPos | .ldrsbPos
  | .ldrhPos | .strhPos | .ldrshPos | .ldrswPos | .prfmPos
  | .vldr64Pos | .vldr128Pos | .vstr64Pos | .vstr128Pos => do
    let sc ← scaleOfScalarMemOp w dec.op
    let imm : ConstExpr := .int64 (Int64.ofNat (dec.vals.fget .imm12 * sc))
    decMemScalar true dec.op w rt { base := decRegOrSp .W64 rn, off := .imm { imm, index := none } }
  | .ldrReg | .strReg | .ldrbReg | .strbReg | .ldrsbReg
  | .ldrhReg | .strhReg | .ldrshReg | .ldrswReg | .prfmReg
  | .vldr64Reg | .vldr128Reg | .vstr64Reg | .vstr128Reg => do
    let sc ← scaleOfScalarMemOp w dec.op
    let extType ← decMemExtendType (dec.vals.fget .option)
    let amt ← decMemExtendAmt sc (dec.vals.fget .sBit)
    let regW := expectedMemRegWidth extType
    decMemScalar false dec.op w rt {
      base := decRegOrSp .W64 rn
      off := .reg { reg := ⟨regW, decRegOrZr regW rm⟩, ext := ⟨extType, amt⟩ }
    }
  | .ldur | .stur | .ldurb | .sturb | .ldursb | .ldurh | .sturh | .ldursh | .ldursw
  | .vldur64 | .vldur128 | .vstur64 | .vstur128 =>
    let imm : ConstExpr := .int64 (Int64.ofInt (signedUnscaledImm (dec.vals.fget .imm9)))
    decMemUnscaled dec.op w rt { base := decRegOrSp .W64 rn, imm }
  | .addSh | .addsSh | .subSh | .subsSh =>
    let sh := decShiftType (dec.vals.fget .shift); let imm6 := dec.vals.fget .imm6
    if sh != .ROR ∧ imm6 < w.bits then
      decShiftOp dec.op w rd rn { reg := decRegOrZr w rm, amount := Int64.ofNat imm6, shift := sh }
    else none
  | .andSh | .orrSh | .ornSh | .eorSh | .andsSh =>
    let sh := decShiftType (dec.vals.fget .shift); let imm6 := dec.vals.fget .imm6
    if imm6 < w.bits then
      decShiftOp dec.op w rd rn { reg := decRegOrZr w rm, amount := Int64.ofNat imm6, shift := sh }
    else none
  | .adcs => some ⟨w, .ADCS (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)⟩
  | .sbcs => some ⟨w, .SBCS (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)⟩
  | .ccmpReg =>
    let nzcv := dec.vals.fget .nzcv
    if nzcv < 16 then
      some ⟨w, .CCMP_reg (decRegOrZr w rn) (decRegOrZr w rm) nzcv
        (decCondCode (dec.vals.fget .cond))⟩
    else none
  | .ccmpImm =>
    let imm5 := dec.vals.fget .imm5; let nzcv := dec.vals.fget .nzcv
    if imm5 < 32 ∧ nzcv < 16 then
      some ⟨w, .CCMP_imm (decRegOrZr w rn) imm5 nzcv (decCondCode (dec.vals.fget .cond))⟩
    else none
  | .ccmnImm =>
    let imm5 := dec.vals.fget .imm5; let nzcv := dec.vals.fget .nzcv
    if imm5 < 32 ∧ nzcv < 16 then
      some ⟨w, .CCMN_imm (decRegOrZr w rn) imm5 nzcv (decCondCode (dec.vals.fget .cond))⟩
    else none
  | .csel =>
    some ⟨w, .CSEL (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)
      (decCondCode (dec.vals.fget .cond))⟩
  | .csinc =>
    some ⟨w, .CSINC (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)
      (decCondCode (dec.vals.fget .cond))⟩
  | .csinv =>
    some ⟨w, .CSINV (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)
      (decCondCode (dec.vals.fget .cond))⟩
  | .csneg =>
    some ⟨w, .CSNEG (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)
      (decCondCode (dec.vals.fget .cond))⟩
  | .udiv => some ⟨w, .UDIV (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)⟩
  | .sdiv => some ⟨w, .SDIV (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)⟩
  | .lslv => some ⟨w, .LSLV (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)⟩
  | .lsrv => some ⟨w, .LSRV (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)⟩
  | .asrv => some ⟨w, .ASRV (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)⟩
  | .rorv => some ⟨w, .RORV (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm)⟩
  | .rbit => some ⟨w, .RBIT (decRegOrZr w rd) (decRegOrZr w rn)⟩
  | .rev16 => some ⟨w, .REV16 (decRegOrZr w rd) (decRegOrZr w rn)⟩
  | .rev => some ⟨w, .REV (decRegOrZr w rd) (decRegOrZr w rn)⟩
  | .clz => some ⟨w, .CLZ (decRegOrZr w rd) (decRegOrZr w rn)⟩
  | .cls => some ⟨w, .CLS (decRegOrZr w rd) (decRegOrZr w rn)⟩
  | .madd => some ⟨w, .MADD (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm) (decRegOrZr w ra)⟩
  | .msub => some ⟨w, .MSUB (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm) (decRegOrZr w ra)⟩
  | .smaddl =>
    if w == .W64 then
      some ⟨.W64, .SMADDL (decRegOrZr .W64 rd) (decRegOrZr .W32 rn)
        (decRegOrZr .W32 rm) (decRegOrZr .W64 ra)⟩
    else none
  | .umaddl =>
    if w == .W64 then
      some ⟨.W64, .UMADDL (decRegOrZr .W64 rd) (decRegOrZr .W32 rn)
        (decRegOrZr .W32 rm) (decRegOrZr .W64 ra)⟩
    else none
  | .smulh =>
    if w == .W64 then
      some ⟨.W64, .SMULH (decRegOrZr .W64 rd) (decRegOrZr .W64 rn) (decRegOrZr .W64 rm)⟩
    else none
  | .umulh =>
    if w == .W64 then
      some ⟨.W64, .UMULH (decRegOrZr .W64 rd) (decRegOrZr .W64 rn) (decRegOrZr .W64 rm)⟩
    else none
  | .vadd4s => wrapNeon64 w (.VADD .v4s (decVReg rd) (decVReg rn) (decVReg rm))
  | .vadd2d => wrapNeon64 w (.VADD .v2d (decVReg rd) (decVReg rn) (decVReg rm))
  | .vsub4s => wrapNeon64 w (.VSUB .v4s (decVReg rd) (decVReg rn) (decVReg rm))
  | .vsub2d => wrapNeon64 w (.VSUB .v2d (decVReg rd) (decVReg rn) (decVReg rm))
  | .vand16b => wrapNeon64 w (.VBIT2 .and (decVReg rd) (decVReg rn) (decVReg rm))
  | .vorr16b => wrapNeon64 w (.VBIT2 .orr (decVReg rd) (decVReg rn) (decVReg rm))
  | .veor16b => wrapNeon64 w (.VBIT2 .eor (decVReg rd) (decVReg rn) (decVReg rm))
  | .vmvn16b => wrapNeon64 w (.VMVN (decVReg rd) (decVReg rn))
  | .vshl4s =>
    let sh := dec.vals.fget .imm5
    if w == .W64 ∧ sh < 32 then some ⟨.W64, .NEON (.SHL_I .v4s (decVReg rd) (decVReg rn) sh)⟩
    else none
  | .vshl2d =>
    let sh := dec.vals.fget .imm6
    if w == .W64 ∧ sh < 64 then some ⟨.W64, .NEON (.SHL_I .v2d (decVReg rd) (decVReg rn) sh)⟩
    else none
  | .vushr4s =>
    let imm5 := dec.vals.fget .imm5
    if w == .W64 ∧ imm5 < 32 then
      some ⟨.W64, .NEON (.USHR_I .v4s (decVReg rd) (decVReg rn) (32 - imm5))⟩
    else none
  | .vushr2d =>
    let imm6 := dec.vals.fget .imm6
    if w == .W64 ∧ imm6 < 64 then
      some ⟨.W64, .NEON (.USHR_I .v2d (decVReg rd) (decVReg rn) (64 - imm6))⟩
    else none
  | .fmovDX => wrapNeon64 w (.FMOV_D_X (decVReg rd) (decRegOrZr .W64 rn))
  | .fmovXD => wrapNeon64 w (.FMOV_X_D (decRegOrZr .W64 rd) (decVReg rn))
  | .insD1X => wrapNeon64 w (.INS_D1_X (decVReg rd) (decRegOrZr .W64 rn))
  | .umovWS =>
    let idx := dec.vals.fget .idx2
    if w == .W64 ∧ idx < 4 then some ⟨.W64, .NEON (.UMOV_W_S (decRegOrZr .W32 rd) (decVReg rn) idx)⟩
    else none
  | .umovXD1 => wrapNeon64 w (.UMOV_X_D1 (decRegOrZr .W64 rd) (decVReg rn))
  | .zip12d => wrapNeon64 w (.ZIP1_2D (decVReg rd) (decVReg rn) (decVReg rm))
  | .ext16b =>
    let imm4 := dec.vals.fget .imm4
    if w == .W64 ∧ imm4 < 16 then
      some ⟨.W64, .NEON (.EXT_16B (decVReg rd) (decVReg rn) (decVReg rm) imm4)⟩
    else none
  | .bsl16b => wrapNeon64 w (.BSL_16B (decVReg rd) (decVReg rn) (decVReg rm))

/-- Constructively decode `dec` at byte offset `pcOff` in image bytes `text`. -/
@[expose] public def decodeToKraken (text : ByteArray) (pcOff : Nat) (dec : ArmXmlDecoded) :
    Option _root_.Instr :=
  decodeToKrakenWith (readPoolWordAt text pcOff) dec

/-! ## 4. Canonical Instruction Normalization -/

@[expose] public def normConstExpr (c : ConstExpr) : Option ConstExpr :=
  match evalConstInt c with
  | .ok v => some (.int64 (Int64.ofInt v))
  | .error _ => none

@[expose] public def normLogImmExpr (w : RegWidth) (c : ConstExpr) : Option ConstExpr :=
  match evalConstInt c with
  | .ok v =>
    let bv := match w with
      | .W32 => ((BitVec.ofInt 64 v).setWidth 32).setWidth 64
      | .W64 => BitVec.ofInt 64 v
    some (.int64 (Int64.ofBitVec bv))
  | .error _ => none

@[expose] public def normBranchTarget (pcOff : Nat) (labelsNat : String → Option Nat) :
    ConstExpr → Option ConstExpr
  | .label l =>
    (labelsNat l).map fun (tgtPc : Nat) => .int64 (Int64.ofInt ((tgtPc : Int) - (pcOff : Int)))
  | .int64 i => some (.int64 i)
  | _ => none

@[expose] public def normExtOrImmReg : ExtOrImmReg → Option ExtOrImmReg
  | .imm { imm, shift } => do
    let imm' ← normConstExpr imm
    some (.imm { imm := imm', shift })
  | .ext er => some (.ext er)

@[expose] public def normAddrExpr (a : AddrExpr) : Option AddrExpr :=
  match a.off with
  | .imm { imm, index } => do
    let imm' ← normConstExpr imm
    some { base := a.base, off := .imm { imm := imm', index } }
  | .reg re => some { base := a.base, off := .reg re }

@[expose] public def normUnscaledAddrExpr (u : UnscaledAddrExpr) : Option UnscaledAddrExpr := do
  let imm' ← normConstExpr u.imm
  some { base := u.base, imm := imm' }

@[expose] public def normLiteral : Literal → Option Literal
  | .addr _ => none
  | .pool { expr } => do
    match evalConstInt expr with
    | .ok v =>
      let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
      some (.pool { expr := .int64 (Int64.ofBitVec u.toBitVec) })
    | .error _ => none

@[expose] public def normNeonOp : NeonOp → Option NeonOp
  | .VLDR mw vt a => do some (.VLDR mw vt (← normAddrExpr a))
  | .VSTR mw vt a => do some (.VSTR mw vt (← normAddrExpr a))
  | .VLDUR mw vt u => do some (.VLDUR mw vt (← normUnscaledAddrExpr u))
  | .VSTUR mw vt u => do some (.VSTUR mw vt (← normUnscaledAddrExpr u))
  | op => some op

/-- Normalize a Kraken `Instr` at byte offset `pcOff` into canonical form: pure integer
`ConstExpr`s become `.int64`, branch targets become `.int64` PC-relative deltas via `labelsNat`,
literal-pool loads become `.int64` `UInt64` constants, and `TBZ`/`TBNZ`/`NOP` normalize to `.W64`.
Returns `none` for `.lit (.addr _)` and unsupported directives. -/
@[expose] public def normInstr (pcOff : Nat) (labelsNat : String → Option Nat) :
    _root_.Instr → Option _root_.Instr
  | ⟨w, .ADD_e rd rn rhs⟩ => do some ⟨w, .ADD_e rd rn (← normExtOrImmReg rhs)⟩
  | ⟨w, .ADDS_e rd rn rhs⟩ => do some ⟨w, .ADDS_e rd rn (← normExtOrImmReg rhs)⟩
  | ⟨w, .SUB_e rd rn rhs⟩ => do some ⟨w, .SUB_e rd rn (← normExtOrImmReg rhs)⟩
  | ⟨w, .SUBS_e rd rn rhs⟩ => do some ⟨w, .SUBS_e rd rn (← normExtOrImmReg rhs)⟩
  | ⟨w, .AND_i rd rn c⟩ => do some ⟨w, .AND_i rd rn (← normLogImmExpr w c)⟩
  | ⟨w, .ORR_i rd rn c⟩ => do some ⟨w, .ORR_i rd rn (← normLogImmExpr w c)⟩
  | ⟨w, .EOR_i rd rn c⟩ => do some ⟨w, .EOR_i rd rn (← normLogImmExpr w c)⟩
  | ⟨w, .ANDS_i rd rn c⟩ => do some ⟨w, .ANDS_i rd rn (← normLogImmExpr w c)⟩
  | ⟨w, .MOVN rd c sh⟩ => do some ⟨w, .MOVN rd (← normConstExpr c) sh⟩
  | ⟨w, .MOVZ rd c sh⟩ => do some ⟨w, .MOVZ rd (← normConstExpr c) sh⟩
  | ⟨w, .MOVK rd c sh⟩ => do some ⟨w, .MOVK rd (← normConstExpr c) sh⟩
  | ⟨w, .SBFM rd rn immr imms⟩ => some ⟨w, .SBFM rd rn immr imms⟩
  | ⟨w, .UBFM rd rn immr imms⟩ => some ⟨w, .UBFM rd rn immr imms⟩
  | ⟨w, .EXTR rd rn rm lsb⟩ => some ⟨w, .EXTR rd rn rm lsb⟩
  | ⟨_, .ADR dst tgt⟩ => do some ⟨.W64, .ADR dst (← normBranchTarget pcOff labelsNat tgt)⟩
  | ⟨_, .ADRP dst (.int64 i)⟩ => some ⟨.W64, .ADRP dst (.int64 i)⟩
  | ⟨_, .B tgt⟩ => do some ⟨.W64, .B (← normBranchTarget pcOff labelsNat tgt)⟩
  | ⟨_, .BL tgt⟩ => do some ⟨.W64, .BL (← normBranchTarget pcOff labelsNat tgt)⟩
  | ⟨_, .B_cond cc tgt⟩ => do some ⟨.W64, .B_cond cc (← normBranchTarget pcOff labelsNat tgt)⟩
  | ⟨w, .CBZ rt tgt⟩ => do some ⟨w, .CBZ rt (← normBranchTarget pcOff labelsNat tgt)⟩
  | ⟨w, .CBNZ rt tgt⟩ => do some ⟨w, .CBNZ rt (← normBranchTarget pcOff labelsNat tgt)⟩
  | ⟨_, .TBZ rt bit tgt⟩ => do
    let tgt' ← normBranchTarget pcOff labelsNat tgt
    some ⟨.W64, .TBZ (.low rt.base .W64) bit tgt'⟩
  | ⟨_, .TBNZ rt bit tgt⟩ => do
    let tgt' ← normBranchTarget pcOff labelsNat tgt
    some ⟨.W64, .TBNZ (.low rt.base .W64) bit tgt'⟩
  | ⟨_, .BR rn⟩ => some ⟨.W64, .BR rn⟩
  | ⟨_, .BLR rn⟩ => some ⟨.W64, .BLR rn⟩
  | ⟨_, .RET rn⟩ => some ⟨.W64, .RET rn⟩
  | ⟨_, .NOP⟩ => some ⟨.W64, .NOP⟩
  | ⟨w, .LDR rt (.addr a)⟩ => do some ⟨w, .LDR rt (.addr (← normAddrExpr a))⟩
  | ⟨w, .LDR rt (.lit l)⟩ => do some ⟨w, .LDR rt (.lit (← normLiteral l))⟩
  | ⟨w, .STR rt a⟩ => do some ⟨w, .STR rt (← normAddrExpr a)⟩
  | ⟨w, .LDP rt1 rt2 a⟩ => do some ⟨w, .LDP rt1 rt2 (← normAddrExpr a)⟩
  | ⟨w, .STP rt1 rt2 a⟩ => do some ⟨w, .STP rt1 rt2 (← normAddrExpr a)⟩
  | ⟨_, .LDRB rt a⟩ => do some ⟨.W32, .LDRB rt (← normAddrExpr a)⟩
  | ⟨_, .STRB rt a⟩ => do some ⟨.W32, .STRB rt (← normAddrExpr a)⟩
  | ⟨w, .LDRSB rt a⟩ => do some ⟨w, .LDRSB rt (← normAddrExpr a)⟩
  | ⟨_, .LDRH rt a⟩ => do some ⟨.W32, .LDRH rt (← normAddrExpr a)⟩
  | ⟨_, .STRH rt a⟩ => do some ⟨.W32, .STRH rt (← normAddrExpr a)⟩
  | ⟨w, .LDRSH rt a⟩ => do some ⟨w, .LDRSH rt (← normAddrExpr a)⟩
  | ⟨_, .LDRSW rt (.addr a)⟩ => do some ⟨.W64, .LDRSW rt (.addr (← normAddrExpr a))⟩
  | ⟨_, .LDRSW rt (.lit l)⟩ => do some ⟨.W64, .LDRSW rt (.lit (← normLiteral l))⟩
  | ⟨w, .LDUR rt u⟩ => do some ⟨w, .LDUR rt (← normUnscaledAddrExpr u)⟩
  | ⟨w, .STUR rt u⟩ => do some ⟨w, .STUR rt (← normUnscaledAddrExpr u)⟩
  | ⟨_, .LDURB rt u⟩ => do some ⟨.W32, .LDURB rt (← normUnscaledAddrExpr u)⟩
  | ⟨_, .STURB rt u⟩ => do some ⟨.W32, .STURB rt (← normUnscaledAddrExpr u)⟩
  | ⟨w, .LDURSB rt u⟩ => do some ⟨w, .LDURSB rt (← normUnscaledAddrExpr u)⟩
  | ⟨_, .LDURH rt u⟩ => do some ⟨.W32, .LDURH rt (← normUnscaledAddrExpr u)⟩
  | ⟨_, .STURH rt u⟩ => do some ⟨.W32, .STURH rt (← normUnscaledAddrExpr u)⟩
  | ⟨w, .LDURSH rt u⟩ => do some ⟨w, .LDURSH rt (← normUnscaledAddrExpr u)⟩
  | ⟨_, .LDURSW rt u⟩ => do some ⟨.W64, .LDURSW rt (← normUnscaledAddrExpr u)⟩
  | ⟨_, .ADD_s rd rn sr⟩ => some ⟨_, .ADD_s rd rn sr⟩
  | ⟨_, .ADDS_s rd rn sr⟩ => some ⟨_, .ADDS_s rd rn sr⟩
  | ⟨_, .SUB_s rd rn sr⟩ => some ⟨_, .SUB_s rd rn sr⟩
  | ⟨_, .SUBS_s rd rn sr⟩ => some ⟨_, .SUBS_s rd rn sr⟩
  | ⟨_, .AND_s rd rn sr⟩ => some ⟨_, .AND_s rd rn sr⟩
  | ⟨_, .ORR_s rd rn sr⟩ => some ⟨_, .ORR_s rd rn sr⟩
  | ⟨_, .ORN_s rd rn sr⟩ => some ⟨_, .ORN_s rd rn sr⟩
  | ⟨_, .EOR_s rd rn sr⟩ => some ⟨_, .EOR_s rd rn sr⟩
  | ⟨_, .ANDS_s rd rn sr⟩ => some ⟨_, .ANDS_s rd rn sr⟩
  | ⟨w, .ADCS rd rn rm⟩ => some ⟨w, .ADCS rd rn rm⟩
  | ⟨w, .SBCS rd rn rm⟩ => some ⟨w, .SBCS rd rn rm⟩
  | ⟨w, .CCMP_reg rn rm nzcv cc⟩ => some ⟨w, .CCMP_reg rn rm nzcv cc⟩
  | ⟨w, .CCMP_imm rn imm5 nzcv cc⟩ => some ⟨w, .CCMP_imm rn imm5 nzcv cc⟩
  | ⟨w, .CCMN_imm rn imm5 nzcv cc⟩ => some ⟨w, .CCMN_imm rn imm5 nzcv cc⟩
  | ⟨w, .CSEL rd rn rm cc⟩ => some ⟨w, .CSEL rd rn rm cc⟩
  | ⟨w, .CSINC rd rn rm cc⟩ => some ⟨w, .CSINC rd rn rm cc⟩
  | ⟨w, .CSINV rd rn rm cc⟩ => some ⟨w, .CSINV rd rn rm cc⟩
  | ⟨w, .CSNEG rd rn rm cc⟩ => some ⟨w, .CSNEG rd rn rm cc⟩
  | ⟨w, .UDIV rd rn rm⟩ => some ⟨w, .UDIV rd rn rm⟩
  | ⟨w, .SDIV rd rn rm⟩ => some ⟨w, .SDIV rd rn rm⟩
  | ⟨w, .LSLV rd rn rm⟩ => some ⟨w, .LSLV rd rn rm⟩
  | ⟨w, .LSRV rd rn rm⟩ => some ⟨w, .LSRV rd rn rm⟩
  | ⟨w, .ASRV rd rn rm⟩ => some ⟨w, .ASRV rd rn rm⟩
  | ⟨w, .RORV rd rn rm⟩ => some ⟨w, .RORV rd rn rm⟩
  | ⟨w, .RBIT rd rn⟩ => some ⟨w, .RBIT rd rn⟩
  | ⟨w, .REV16 rd rn⟩ => some ⟨w, .REV16 rd rn⟩
  | ⟨w, .REV rd rn⟩ => some ⟨w, .REV rd rn⟩
  | ⟨w, .CLZ rd rn⟩ => some ⟨w, .CLZ rd rn⟩
  | ⟨w, .CLS rd rn⟩ => some ⟨w, .CLS rd rn⟩
  | ⟨w, .MADD rd rn rm ra⟩ => some ⟨w, .MADD rd rn rm ra⟩
  | ⟨w, .MSUB rd rn rm ra⟩ => some ⟨w, .MSUB rd rn rm ra⟩
  | ⟨_, .SMADDL rd rn rm ra⟩ => some ⟨.W64, .SMADDL rd rn rm ra⟩
  | ⟨_, .UMADDL rd rn rm ra⟩ => some ⟨.W64, .UMADDL rd rn rm ra⟩
  | ⟨_, .SMULH rd rn rm⟩ => some ⟨.W64, .SMULH rd rn rm⟩
  | ⟨_, .UMULH rd rn rm⟩ => some ⟨.W64, .UMULH rd rn rm⟩
  | ⟨_, .PRFM prfop a⟩ => do some ⟨.W64, .PRFM prfop (← normAddrExpr a)⟩
  | ⟨.W64, .NEON op⟩ => do some ⟨.W64, .NEON (← normNeonOp op)⟩
  | _ => none

private theorem addrClean_of_normAddrExpr {a a' : AddrExpr} (h : normAddrExpr a = some a') :
    addrClean a' = addrClean a := by
  rcases a with ⟨base, off⟩
  cases off with
  | reg re =>
    dsimp only [normAddrExpr] at h
    simp only [Option.some.injEq] at h
    subst h; rfl
  | imm im =>
    rcases im with ⟨immE, idx⟩
    dsimp only [normAddrExpr, bind, Option.bind] at h
    cases hn : normConstExpr immE with
    | none => rw [hn] at h; cases h
    | some imm' =>
      rw [hn] at h; dsimp only at h
      simp only [Option.some.injEq] at h
      subst h
      rcases base with ⟨x, _⟩
      cases x with
      | SP => cases idx <;> rfl
      | reg rx => cases rx <;> cases idx <;> rfl

/-- `normInstr` preserves `opClean` (register destinations and writeback modes are unchanged). -/
public theorem opClean_of_normInstr {pcOff : Nat} {labelsNat : String → Option Nat}
    {ins ins' : _root_.Instr} (h : normInstr pcOff labelsNat ins = some ins') :
    opClean ins'.operation = opClean ins.operation := by
  rcases ins with ⟨w, op⟩
  cases op with
  | LDR rt src =>
    cases src with
    | addr a =>
      dsimp only [normInstr, bind, Option.bind] at h
      cases ha : normAddrExpr a with
      | none => rw [ha] at h; cases h
      | some a' =>
        rw [ha] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
        dsimp only [opClean]; rw [addrClean_of_normAddrExpr ha]
    | lit l =>
      dsimp only [normInstr, bind, Option.bind] at h
      cases hl : normLiteral l with
      | none => rw [hl] at h; cases h
      | some l' =>
        rw [hl] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h; rfl
  | LDRSW rt src =>
    cases src with
    | addr a =>
      dsimp only [normInstr, bind, Option.bind] at h
      cases ha : normAddrExpr a with
      | none => rw [ha] at h; cases h
      | some a' =>
        rw [ha] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
        dsimp only [opClean]; rw [addrClean_of_normAddrExpr ha]
    | lit l =>
      dsimp only [normInstr, bind, Option.bind] at h
      cases hl : normLiteral l with
      | none => rw [hl] at h; cases h
      | some l' =>
        rw [hl] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h; rfl
  | LDP _ _ a | STP _ _ a | STR _ a | LDRB _ a | STRB _ a | LDRSB _ a | LDRH _ a | STRH _ a
  | LDRSH _ a =>
    dsimp only [normInstr, bind, Option.bind] at h
    cases ha : normAddrExpr a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
      dsimp only [opClean]; rw [addrClean_of_normAddrExpr ha]
  | ADRP dst tgt =>
    cases tgt <;> dsimp only [normInstr] at h
    case int64 => simp only [Option.some.injEq] at h; subst h; rfl
    all_goals cases h
  | NEON nop =>
    cases nop with
    | VLDR mw vt a | VSTR mw vt a =>
      dsimp only [normInstr, normNeonOp, bind, Option.bind] at h
      cases ha : normAddrExpr a with
      | none => rw [ha] at h; cases h
      | some a' =>
        rw [ha] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
        dsimp only [opClean, neonOpClean]; rw [addrClean_of_normAddrExpr ha]
    | VLDUR mw vt u | VSTUR mw vt u =>
      dsimp only [normInstr, normNeonOp, bind, Option.bind] at h
      cases hu : normUnscaledAddrExpr u with
      | none => rw [hu] at h; cases h
      | some u' =>
        rw [hu] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h; rfl
    | _ =>
      dsimp only [normInstr, normNeonOp, bind, Option.bind] at h
      simp only [Option.some.injEq] at h; subst h; rfl
  | _ =>
    dsimp only [normInstr] at h
    first
    | (cases h; rfl; done)
    | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; cases h; rfl; done)
    | (cases h; done)

end LeanQbe.T.Arm64.Native
