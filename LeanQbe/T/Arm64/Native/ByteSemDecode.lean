module

public import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
public import LeanQbe.T.Arm64.Native.AbiClean

/-!
# AArch64 Byte-Fetching Decoder, Decode Determinism, and Semantic Equivalence
(`LeanQbe.T.Arm64.Native.ByteSemDecode`)

Pure, arch-isolated (`0` x86-64, `0` legacy `Arm64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
constructive decoder from `ArmXmlSpec` + `img.text` to `Kraken.AArch64.Instr`, together with:
1. `noLitAddrInstr` / `noLitAddrProg`: checks that no instruction uses PC-relative data-memory
   `.lit (.addr _)` (LeanQbe emits only `.lit (.pool _)`).
2. `decodeToKraken`: constructive canonical Kraken `Instr` decoder from `(text, pcOff, dec)`.
3. `normInstr`: canonical syntax normalization of `Instr` modulo constant expressions, label/delta
   branch targets, literal-pool constant expressions, and `TBZ`/`TBNZ`/`NOP` width erasure.
4. `armMatchesKraken_deterministic` & `armXmlKrakenDecodeRel_deterministic`: decode determinism of
   the official Arm XML decode relation on emitted LeanQbe AArch64 code.
5. `decodeToKraken_of_decodeRel` & `instr_interp_eq_of_decodeRel`: every instruction certified by
   `ArmXmlKrakenDecodeRel` + `Arm64PoolSound` decodes via `decodeToKraken` to a Kraken `Instr`
   with identical operational `Effects` (and zero label/pool-table dependency).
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

@[scoped grind =] private theorem decRegOrSp_regSpCode {w : RegWidth} (r : RegOrSp w) :
    decRegOrSp w (regSpCode r) = r := by
  rcases r with ⟨rx, w'⟩
  cases rx with
  | reg x => cases x <;> rfl
  | SP => rfl

@[scoped grind =] private theorem decRegOrZr_regZrCode {w : RegWidth} (r : RegOrZr w) :
    decRegOrZr w (regZrCode r) = r := by
  rcases r with ⟨rx, w'⟩
  cases rx with
  | reg x => cases x <;> rfl
  | XZR => rfl

@[scoped grind =] private theorem decVReg_vRegCode (v : VReg) :
    decVReg (vRegCode v) = v := by
  cases v <;> rfl

@[scoped grind =] private theorem decCondCode_condCode (c : CondCode) :
    decCondCode (condCode c) = c := by
  cases c <;> rfl

@[scoped grind =] private theorem decImmShift_immShiftCode (s : ImmShift) :
    decImmShift (immShiftCode s) = s := by
  cases s <;> rfl

@[scoped grind =] private theorem decMovShift_movShiftCode {w : RegWidth} (s : MovShift w) :
    decMovShift w (movShiftCode s) = some s := by
  cases s <;> rfl

@[scoped grind =] private theorem decShiftType_shiftTypeCode (s : ShiftType) :
    decShiftType (shiftTypeCode s) = s := by
  cases s <;> rfl

@[scoped grind =] private theorem decExtendType_extendTypeCode (t : ExtendType) :
    decExtendType (extendTypeCode t) = t := by
  cases t <;> rfl

@[scoped grind =] private theorem decExtendAmt_extendAmtCode (a : ExtendAmount) :
    decExtendAmt (extendAmtCode a) = some a := by
  cases a <;> rfl

@[scoped grind =] private theorem decMemExtendType_memExtendTypeCode (t : MemExtendType) :
    decMemExtendType (memExtendTypeCode t) = some t := by
  cases t <;> rfl

private theorem decMemExtendAmt_of_matches
    {scale sBit : Nat} {amt : MemExtendAmount}
    (h : memExtendSBitMatches scale sBit amt) :
    decMemExtendAmt scale sBit = some amt := by
  unfold memExtendSBitMatches at h
  split at h
  · rcases h with rfl | rfl <;> rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · exact absurd h id

/-! ## 3. Constructive Canonical Decoder `decodeToKraken` -/

@[expose] public def decAddSubImmOp (op : ArmXmlOp) (w : RegWidth) (rd rn : Nat)
    (rhs : ExtOrImmReg) : Option _root_.Instr :=
  match op with
  | .addImm | .addExt => some ⟨w, .ADD_e (decRegOrSp w rd) (decRegOrSp w rn) rhs⟩
  | .addsImm | .addsExt => some ⟨w, .ADDS_e (decRegOrZr w rd) (decRegOrSp w rn) rhs⟩
  | .subImm | .subExt => some ⟨w, .SUB_e (decRegOrSp w rd) (decRegOrSp w rn) rhs⟩
  | .subsImm | .subsExt => some ⟨w, .SUBS_e (decRegOrZr w rd) (decRegOrSp w rn) rhs⟩
  | _ => none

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
  match pos, op with
  | true, .ldrPos | false, .ldrReg => some ⟨w, .LDR (decRegOrZr w rt) (.addr a)⟩
  | true, .strPos | false, .strReg => some ⟨w, .STR (decRegOrZr w rt) a⟩
  | true, .ldrbPos | false, .ldrbReg =>
    if w == .W32 then some ⟨.W32, .LDRB (decRegOrZr .W32 rt) a⟩ else none
  | true, .strbPos | false, .strbReg =>
    if w == .W32 then some ⟨.W32, .STRB (decRegOrZr .W32 rt) a⟩ else none
  | true, .ldrsbPos | false, .ldrsbReg => some ⟨w, .LDRSB (decRegOrZr w rt) a⟩
  | true, .ldrhPos | false, .ldrhReg =>
    if w == .W32 then some ⟨.W32, .LDRH (decRegOrZr .W32 rt) a⟩ else none
  | true, .strhPos | false, .strhReg =>
    if w == .W32 then some ⟨.W32, .STRH (decRegOrZr .W32 rt) a⟩ else none
  | true, .ldrshPos | false, .ldrshReg => some ⟨w, .LDRSH (decRegOrZr w rt) a⟩
  | true, .ldrswPos | false, .ldrswReg =>
    if w == .W64 then some ⟨.W64, .LDRSW (decRegOrZr .W64 rt) (.addr a)⟩ else none
  | true, .prfmPos | false, .prfmReg =>
    if w == .W64 then
      match decPrefetchOp rt with
      | some p => some ⟨.W64, .PRFM p a⟩
      | none => none
    else none
  | true, .vldr64Pos | false, .vldr64Reg =>
    if w == .W64 then some ⟨.W64, .NEON (.VLDR .w64 (decVReg rt) a)⟩ else none
  | true, .vldr128Pos | false, .vldr128Reg =>
    if w == .W64 then some ⟨.W64, .NEON (.VLDR .w128 (decVReg rt) a)⟩ else none
  | true, .vstr64Pos | false, .vstr64Reg =>
    if w == .W64 then some ⟨.W64, .NEON (.VSTR .w64 (decVReg rt) a)⟩ else none
  | true, .vstr128Pos | false, .vstr128Reg =>
    if w == .W64 then some ⟨.W64, .NEON (.VSTR .w128 (decVReg rt) a)⟩ else none
  | _, _ => none

@[expose] public def decMemUnscaled (op : ArmXmlOp) (w : RegWidth) (rt : Nat)
    (u : UnscaledAddrExpr) : Option _root_.Instr :=
  match op with
  | .ldur => some ⟨w, .LDUR (decRegOrZr w rt) u⟩
  | .stur => some ⟨w, .STUR (decRegOrZr w rt) u⟩
  | .ldurb => if w == .W32 then some ⟨.W32, .LDURB (decRegOrZr .W32 rt) u⟩ else none
  | .sturb => if w == .W32 then some ⟨.W32, .STURB (decRegOrZr .W32 rt) u⟩ else none
  | .ldursb => some ⟨w, .LDURSB (decRegOrZr w rt) u⟩
  | .ldurh => if w == .W32 then some ⟨.W32, .LDURH (decRegOrZr .W32 rt) u⟩ else none
  | .sturh => if w == .W32 then some ⟨.W32, .STURH (decRegOrZr .W32 rt) u⟩ else none
  | .ldursh => some ⟨w, .LDURSH (decRegOrZr w rt) u⟩
  | .ldursw => if w == .W64 then some ⟨.W64, .LDURSW (decRegOrZr .W64 rt) u⟩ else none
  | .vldur64 => if w == .W64 then some ⟨.W64, .NEON (.VLDUR .w64 (decVReg rt) u)⟩ else none
  | .vldur128 => if w == .W64 then some ⟨.W64, .NEON (.VLDUR .w128 (decVReg rt) u)⟩ else none
  | .vstur64 => if w == .W64 then some ⟨.W64, .NEON (.VSTUR .w64 (decVReg rt) u)⟩ else none
  | .vstur128 => if w == .W64 then some ⟨.W64, .NEON (.VSTUR .w128 (decVReg rt) u)⟩ else none
  | _ => none

@[expose] public def scaleOfScalarMemOp (w : RegWidth) : ArmXmlOp → Option Nat
  | .ldrPos | .ldrReg | .strPos | .strReg => some w.bytes
  | .ldrbPos | .ldrbReg | .strbPos | .strbReg | .ldrsbPos | .ldrsbReg => some 1
  | .ldrhPos | .ldrhReg | .strhPos | .strhReg | .ldrshPos | .ldrshReg => some 2
  | .ldrswPos | .ldrswReg => some 4
  | .prfmPos | .prfmReg => some 8
  | .vldr64Pos | .vldr64Reg | .vstr64Pos | .vstr64Reg => some 8
  | .vldr128Pos | .vldr128Reg | .vstr128Pos | .vstr128Reg => some 16
  | _ => none

@[expose] public def decShiftOp (op : ArmXmlOp) (w : RegWidth) (rd rn : Nat)
    (sr : ShiftRegExpr w) : Option _root_.Instr :=
  match op with
  | .addSh => some ⟨w, .ADD_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | .addsSh => some ⟨w, .ADDS_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | .subSh => some ⟨w, .SUB_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | .subsSh => some ⟨w, .SUBS_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | .andSh => some ⟨w, .AND_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | .orrSh => some ⟨w, .ORR_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | .ornSh => some ⟨w, .ORN_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | .eorSh => some ⟨w, .EOR_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | .andsSh => some ⟨w, .ANDS_s (decRegOrZr w rd) (decRegOrZr w rn) sr⟩
  | _ => none

@[expose] public def readPoolWordAt (text : ByteArray) (pcOff imm19 : Nat) : Option UInt64 :=
  let addrInt : Int := (pcOff : Int) + signedWordDelta 19 imm19
  if 0 ≤ addrInt ∧ addrInt.toNat + 8 ≤ text.size then
    some (readU64LE text addrInt.toNat)
  else
    none

/-- Constructively decode `dec : ArmXmlDecoded` into a canonical `Kraken.AArch64.Instr`,
parameterized by a literal-pool oracle `readPool : Nat → Option UInt64` on `imm19`. -/
@[expose] public def decodeToKrakenWith (readPool : Nat → Option UInt64) (dec : ArmXmlDecoded) :
    Option _root_.Instr :=
  let w := dec.width
  let rd := dec.vals.fget .rd
  let rn := dec.vals.fget .rn
  let rm := dec.vals.fget .rm
  let ra := dec.vals.fget .ra
  let rt := dec.vals.fget .rt
  let rt2 := dec.vals.fget .rt2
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
    let rhs : ExtOrImmReg := .ext {
      reg := ⟨regW, decRegOrZr regW rm⟩
      ext := ⟨extType, extAmt⟩
    }
    decAddSubImmOp dec.op w rd rn rhs
  | .andImm => do
    let c ← decLogImmConst dec
    some ⟨w, .AND_i (decRegOrSp w rd) (decRegOrZr w rn) c⟩
  | .orrImm => do
    let c ← decLogImmConst dec
    some ⟨w, .ORR_i (decRegOrSp w rd) (decRegOrZr w rn) c⟩
  | .eorImm => do
    let c ← decLogImmConst dec
    some ⟨w, .EOR_i (decRegOrSp w rd) (decRegOrZr w rn) c⟩
  | .andsImm => do
    let c ← decLogImmConst dec
    some ⟨w, .ANDS_i (decRegOrZr w rd) (decRegOrZr w rn) c⟩
  | .movn => do
    let sh ← decMovShift w (dec.vals.fget .hw)
    some ⟨w, .MOVN (decRegOrZr w rd) (.int64 (Int64.ofNat (dec.vals.fget .imm16))) sh⟩
  | .movz => do
    let sh ← decMovShift w (dec.vals.fget .hw)
    some ⟨w, .MOVZ (decRegOrZr w rd) (.int64 (Int64.ofNat (dec.vals.fget .imm16))) sh⟩
  | .movk => do
    let sh ← decMovShift w (dec.vals.fget .hw)
    some ⟨w, .MOVK (decRegOrZr w rd) (.int64 (Int64.ofNat (dec.vals.fget .imm16))) sh⟩
  | .sbfm =>
    let immr := dec.vals.fget .immr
    let imms := dec.vals.fget .imms
    if immr < w.bits ∧ imms < w.bits then
      some ⟨w, .SBFM (decRegOrZr w rd) (decRegOrZr w rn) immr imms⟩
    else none
  | .ubfm =>
    let immr := dec.vals.fget .immr
    let imms := dec.vals.fget .imms
    if immr < w.bits ∧ imms < w.bits then
      some ⟨w, .UBFM (decRegOrZr w rd) (decRegOrZr w rn) immr imms⟩
    else none
  | .extr =>
    let lsb := dec.vals.fget .imms
    if lsb < w.bits then
      some ⟨w, .EXTR (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm) lsb⟩
    else none
  | .adr =>
    some ⟨.W64, .ADR (decRegOrZr .W64 rd)
      (.int64 (Int64.ofInt (signedAdrDelta (dec.vals.fget .immhi) (dec.vals.fget .immlo))))⟩
  | .adrp =>
    some ⟨.W64, .ADRP (decRegOrZr .W64 rd)
      (.int64 (Int64.ofInt (signedAdrDelta (dec.vals.fget .immhi) (dec.vals.fget .immlo) * 4096)))⟩
  | .b =>
    some ⟨.W64, .B (.int64 (Int64.ofInt (signedWordDelta 26 (dec.vals.fget .imm26))))⟩
  | .bl =>
    some ⟨.W64, .BL (.int64 (Int64.ofInt (signedWordDelta 26 (dec.vals.fget .imm26))))⟩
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
  | .ldp =>
    if rt == rt2 then none
    else
      let sc : Nat := if w == .W64 then 8 else 4
      let imm : ConstExpr := .int64 (Int64.ofInt (signedPairDelta sc (dec.vals.fget .imm7)))
      some ⟨w, .LDP (decRegOrZr w rt) (decRegOrZr w rt2)
        { base := decRegOrSp .W64 rn, off := .imm { imm, index := none } }⟩
  | .ldpPre =>
    if rt == rt2 || (rn != 31 && (rt == rn || rt2 == rn)) then none
    else
      let sc : Nat := if w == .W64 then 8 else 4
      let imm : ConstExpr := .int64 (Int64.ofInt (signedPairDelta sc (dec.vals.fget .imm7)))
      some ⟨w, .LDP (decRegOrZr w rt) (decRegOrZr w rt2)
        { base := decRegOrSp .W64 rn, off := .imm { imm, index := some .Pre } }⟩
  | .ldpPost =>
    if rt == rt2 || (rn != 31 && (rt == rn || rt2 == rn)) then none
    else
      let sc : Nat := if w == .W64 then 8 else 4
      let imm : ConstExpr := .int64 (Int64.ofInt (signedPairDelta sc (dec.vals.fget .imm7)))
      some ⟨w, .LDP (decRegOrZr w rt) (decRegOrZr w rt2)
        { base := decRegOrSp .W64 rn, off := .imm { imm, index := some .Post } }⟩
  | .stp =>
    let sc : Nat := if w == .W64 then 8 else 4
    let imm : ConstExpr := .int64 (Int64.ofInt (signedPairDelta sc (dec.vals.fget .imm7)))
    some ⟨w, .STP (decRegOrZr w rt) (decRegOrZr w rt2)
      { base := decRegOrSp .W64 rn, off := .imm { imm, index := none } }⟩
  | .stpPre =>
    if rn != 31 && (rt == rn || rt2 == rn) then none
    else
      let sc : Nat := if w == .W64 then 8 else 4
      let imm : ConstExpr := .int64 (Int64.ofInt (signedPairDelta sc (dec.vals.fget .imm7)))
      some ⟨w, .STP (decRegOrZr w rt) (decRegOrZr w rt2)
        { base := decRegOrSp .W64 rn, off := .imm { imm, index := some .Pre } }⟩
  | .stpPost =>
    if rn != 31 && (rt == rn || rt2 == rn) then none
    else
      let sc : Nat := if w == .W64 then 8 else 4
      let imm : ConstExpr := .int64 (Int64.ofInt (signedPairDelta sc (dec.vals.fget .imm7)))
      some ⟨w, .STP (decRegOrZr w rt) (decRegOrZr w rt2)
        { base := decRegOrSp .W64 rn, off := .imm { imm, index := some .Post } }⟩
  | .ldrPos | .strPos | .ldrbPos | .strbPos | .ldrsbPos
  | .ldrhPos | .strhPos | .ldrshPos | .ldrswPos | .prfmPos
  | .vldr64Pos | .vldr128Pos | .vstr64Pos | .vstr128Pos => do
    let sc ← scaleOfScalarMemOp w dec.op
    let imm : ConstExpr := .int64 (Int64.ofNat (dec.vals.fget .imm12 * sc))
    decMemScalar true dec.op w rt
      { base := decRegOrSp .W64 rn, off := .imm { imm, index := none } }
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
  | .ldur | .stur | .ldurb | .sturb | .ldursb
  | .ldurh | .sturh | .ldursh | .ldursw
  | .vldur64 | .vldur128 | .vstur64 | .vstur128 =>
    let imm : ConstExpr := .int64 (Int64.ofInt (signedUnscaledImm (dec.vals.fget .imm9)))
    decMemUnscaled dec.op w rt { base := decRegOrSp .W64 rn, imm }
  | .addSh | .addsSh | .subSh | .subsSh =>
    let sh := decShiftType (dec.vals.fget .shift)
    let imm6 := dec.vals.fget .imm6
    if sh != .ROR ∧ imm6 < w.bits then
      decShiftOp dec.op w rd rn
        { reg := decRegOrZr w rm, amount := Int64.ofNat imm6, shift := sh }
    else none
  | .andSh | .orrSh | .ornSh | .eorSh | .andsSh =>
    let sh := decShiftType (dec.vals.fget .shift)
    let imm6 := dec.vals.fget .imm6
    if imm6 < w.bits then
      decShiftOp dec.op w rd rn
        { reg := decRegOrZr w rm, amount := Int64.ofNat imm6, shift := sh }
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
    let imm5 := dec.vals.fget .imm5
    let nzcv := dec.vals.fget .nzcv
    if imm5 < 32 ∧ nzcv < 16 then
      some ⟨w, .CCMP_imm (decRegOrZr w rn) imm5 nzcv (decCondCode (dec.vals.fget .cond))⟩
    else none
  | .ccmnImm =>
    let imm5 := dec.vals.fget .imm5
    let nzcv := dec.vals.fget .nzcv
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
  | .madd =>
    some ⟨w, .MADD (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm) (decRegOrZr w ra)⟩
  | .msub =>
    some ⟨w, .MSUB (decRegOrZr w rd) (decRegOrZr w rn) (decRegOrZr w rm) (decRegOrZr w ra)⟩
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
  | .vadd4s =>
    if w == .W64 then some ⟨.W64, .NEON (.VADD .v4s (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none
  | .vadd2d =>
    if w == .W64 then some ⟨.W64, .NEON (.VADD .v2d (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none
  | .vsub4s =>
    if w == .W64 then some ⟨.W64, .NEON (.VSUB .v4s (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none
  | .vsub2d =>
    if w == .W64 then some ⟨.W64, .NEON (.VSUB .v2d (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none
  | .vand16b =>
    if w == .W64 then some ⟨.W64, .NEON (.VBIT2 .and (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none
  | .vorr16b =>
    if w == .W64 then some ⟨.W64, .NEON (.VBIT2 .orr (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none
  | .veor16b =>
    if w == .W64 then some ⟨.W64, .NEON (.VBIT2 .eor (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none
  | .vmvn16b =>
    if w == .W64 then some ⟨.W64, .NEON (.VMVN (decVReg rd) (decVReg rn))⟩
    else none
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
  | .fmovDX =>
    if w == .W64 then some ⟨.W64, .NEON (.FMOV_D_X (decVReg rd) (decRegOrZr .W64 rn))⟩
    else none
  | .fmovXD =>
    if w == .W64 then some ⟨.W64, .NEON (.FMOV_X_D (decRegOrZr .W64 rd) (decVReg rn))⟩
    else none
  | .insD1X =>
    if w == .W64 then some ⟨.W64, .NEON (.INS_D1_X (decVReg rd) (decRegOrZr .W64 rn))⟩
    else none
  | .umovWS =>
    let idx := dec.vals.fget .idx2
    if w == .W64 ∧ idx < 4 then
      some ⟨.W64, .NEON (.UMOV_W_S (decRegOrZr .W32 rd) (decVReg rn) idx)⟩
    else none
  | .umovXD1 =>
    if w == .W64 then some ⟨.W64, .NEON (.UMOV_X_D1 (decRegOrZr .W64 rd) (decVReg rn))⟩
    else none
  | .zip12d =>
    if w == .W64 then some ⟨.W64, .NEON (.ZIP1_2D (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none
  | .ext16b =>
    let imm4 := dec.vals.fget .imm4
    if w == .W64 ∧ imm4 < 16 then
      some ⟨.W64, .NEON (.EXT_16B (decVReg rd) (decVReg rn) (decVReg rm) imm4)⟩
    else none
  | .bsl16b =>
    if w == .W64 then some ⟨.W64, .NEON (.BSL_16B (decVReg rd) (decVReg rn) (decVReg rm))⟩
    else none

/-- Constructively decode `dec` at byte offset `pcOff` in image bytes `text`. -/
@[expose] public def decodeToKraken (text : ByteArray) (pcOff : Nat) (dec : ArmXmlDecoded) :
    Option _root_.Instr :=
  decodeToKrakenWith (readPoolWordAt text pcOff) dec

/-! ## 4. Canonical Instruction Normalization & Decode Determinism -/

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
    dsimp only [normInstr, bind, Option.bind] at h
    repeat (first
      | contradiction
      | (cases h; rfl)
      | (split at h))

/-! ## 5. Arithmetic, `ConstExpr`, and Matcher Equivalence Lemmas -/

public theorem int64_eq_of_toBitVec_eq {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with | ofUInt64 x => cases b with | ofUInt64 y =>
    congr; exact UInt64.toBitVec_inj.mp h

public theorem int64_ofInt_toInt (x : Int64) : Int64.ofInt x.toInt = x := by
  apply int64_eq_of_toBitVec_eq
  simp

private theorem int64_ofInt_natCast (n : Nat) : Int64.ofInt (Int.ofNat n) = Int64.ofNat n := by
  apply int64_eq_of_toBitVec_eq
  simp [Int64.toBitVec_ofInt, Int64.toBitVec_ofNat']

@[scoped grind =] private theorem bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  bv_omega

@[scoped grind =] private theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  bv_omega

public theorem evalConstInt_interp [Labels] (p : Std.Rco Int64) :
    ∀ {c : ConstExpr} {v : Int}, evalConstInt c = .ok v →
      c.interp! p = Int64.ofInt v
  | .int64 i, _, h => by
    dsimp only [evalConstInt] at h
    simp only [Except.ok.injEq] at h
    subst h
    exact (int64_ofInt_toInt i).symm
  | .add a b, v, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error _ => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error _ => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h; dsimp only at h
        simp only [Except.ok.injEq] at h
        subst h
        dsimp only [ConstExpr.interp!]
        rw [evalConstInt_interp p ha, evalConstInt_interp p hb]
        apply int64_eq_of_toBitVec_eq
        simp [Int64.toBitVec_add, Int64.toBitVec_ofInt, bv64_ofInt_add]
  | .sub a b, v, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error _ => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error _ => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h; dsimp only at h
        simp only [Except.ok.injEq] at h
        subst h
        dsimp only [ConstExpr.interp!]
        rw [evalConstInt_interp p ha, evalConstInt_interp p hb]
        apply int64_eq_of_toBitVec_eq
        simp [Int64.toBitVec_sub, Int64.toBitVec_ofInt, bv64_ofInt_sub]
  | .lo12 e, v, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases he : evalConstInt e with
    | error _ => rw [he] at h; cases h
    | ok ve =>
      rw [he] at h; dsimp only at h
      simp only [Except.ok.injEq] at h
      subst h
      dsimp only [ConstExpr.interp!]
      rw [evalConstInt_interp p he]
      have hbv : BitVec.ofInt 64 (Int64.ofInt ve).toInt = BitVec.ofInt 64 ve := by
        have h1 : (Int64.ofInt ve).toBitVec = BitVec.ofInt 64 ve := Int64.toBitVec_ofInt ve
        have h2 : BitVec.ofInt 64 (Int64.ofInt ve).toInt = (Int64.ofInt ve).toBitVec := by
          change BitVec.ofInt 64 (Int64.ofInt ve).toBitVec.toInt = _
          exact BitVec.ofInt_toInt
        exact h2.trans h1
      rw [hbv]
      apply int64_eq_of_toBitVec_eq
      simp [Int64.toBitVec_ofInt]
  | .label _, _, h | .before_current_instruction, _, h | .after_current_instruction, _, h
  | .pg_hi21 _, _, h => by dsimp only [evalConstInt] at h; cases h

private theorem bv_ofInt_toInt_int64_ofInt (w : Nat) (v : Int)
    (hw : w = 32 ∨ w = 64) :
    BitVec.ofInt w (Int64.ofInt v).toInt = BitVec.ofInt w v := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (Int64.ofInt v).toBitVec = BitVec.ofInt 64 v := Int64.toBitVec_ofInt v
  have h2 : BitVec.ofInt 64 (Int64.ofInt v).toInt = (Int64.ofInt v).toBitVec := by
    change BitVec.ofInt 64 (Int64.ofInt v).toBitVec.toInt = _
    exact BitVec.ofInt_toInt
  have h3 := congrArg BitVec.toNat (h2.trans h1)
  simp only [BitVec.toNat_ofInt] at h3 ⊢
  rcases hw with rfl | rfl
  · have hm : (2 ^ 64 : Int) = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
    omega
  · exact h3

private theorem normBranchTarget_of_matches {bits raw pcOff off : Nat}
    {labelsNat : String → Option Nat} {tgt : ConstExpr}
    (h : pcRelTargetMatches bits raw pcOff labelsNat tgt)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off) :
    normBranchTarget off labelsNat tgt =
      some (.int64 (Int64.ofInt (signedWordDelta bits raw))) := by
  cases tgt with
  | int64 i =>
    dsimp only [pcRelTargetMatches] at h
    dsimp only [normBranchTarget]
    simp only [Option.some.injEq, ConstExpr.int64.injEq]
    rw [h, int64_ofInt_toInt]
  | label l =>
    rcases h with ⟨tgtPc, hlab, hdelta⟩
    dsimp only [normBranchTarget]
    have hlab' : labelsNat l = some tgtPc := hlab
    rw [hlab']
    simp only [Option.map_some, Option.some.injEq, ConstExpr.int64.injEq]
    apply int64_eq_of_toBitVec_eq
    have hpc : (Int64.ofNat pcOff).toBitVec = (Int64.ofNat off).toBitVec :=
      congrArg Int64.toBitVec hoff
    simp only [Int64.toBitVec_ofNat'] at hpc
    have hbv := congrArg BitVec.toNat hpc
    simp only [BitVec.toNat_ofNat] at hbv
    have heq : BitVec.ofInt 64 ((tgtPc : Int) - (off : Int)) =
        BitVec.ofInt 64 (signedWordDelta bits raw) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt]
      omega
    rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofInt]
    exact heq
  | before_current_instruction | after_current_instruction | add _ _ | sub _ _
  | pg_hi21 _ | lo12 _ => exact False.elim h

private theorem normAddSubE_of_matches {immOp extOp : ArmXmlOp} {w : RegWidth}
    {rdCode rnCode : Nat} {rhs : ExtOrImmReg} {dec : ArmXmlDecoded}
    (h : addSubEMatches immOp extOp w rdCode rnCode rhs dec) :
    dec.width = w ∧ dec.vals.fget .rd = rdCode ∧ dec.vals.fget .rn = rnCode ∧
    ((dec.op = immOp ∧ ∃ sh,
        normExtOrImmReg rhs =
          some (.imm { imm := .int64 (Int64.ofNat (dec.vals.fget .imm12)), shift := sh }) ∧
        decImmShift (dec.vals.fget .sh) = sh) ∨
     (dec.op = extOp ∧
        normExtOrImmReg rhs = some (.ext {
          reg := ⟨expectedExtRegWidth w (decExtendType (dec.vals.fget .option)),
            decRegOrZr (expectedExtRegWidth w (decExtendType (dec.vals.fget .option)))
              (dec.vals.fget .rm)⟩
          ext := ⟨decExtendType (dec.vals.fget .option),
            (decExtendAmt (dec.vals.fget .imm3)).getD .E0⟩
        }) ∧
        ∃ a, decExtendAmt (dec.vals.fget .imm3) = some a)) := by
  rcases h with ⟨hw, hrd, hrn, hm⟩
  refine ⟨hw, hrd, hrn, ?_⟩
  cases rhs with
  | imm im =>
    rcases im with ⟨imm, shift⟩
    rcases hm with ⟨hop, hsh, v, hev, hveq⟩
    refine Or.inl ⟨hop, shift, ?_, by rw [hsh, decImmShift_immShiftCode]⟩
    dsimp only [normExtOrImmReg, normConstExpr]
    rw [hev]; dsimp only
    rw [hveq, int64_ofInt_natCast]
    rfl
  | ext er =>
    rcases er with ⟨reg, ext⟩
    rcases reg with ⟨rw, rreg⟩
    rcases ext with ⟨etype, eamt⟩
    rcases hm with ⟨hop, hrw, hrm, hopt, himm3⟩
    dsimp only at hrw hrm hopt himm3
    subst hrw
    have ha : decExtendAmt (dec.vals.fget .imm3) = some eamt := by
      rw [himm3, decExtendAmt_extendAmtCode]
    have ht : decExtendType (dec.vals.fget .option) = etype := by
      rw [hopt, decExtendType_extendTypeCode]
    refine Or.inr ⟨hop, ?_, eamt, ha⟩
    dsimp only [normExtOrImmReg]
    simp only [Option.some.injEq]
    have hreg : (⟨expectedExtRegWidth w etype, decRegOrZr (expectedExtRegWidth w etype)
        (dec.vals.fget .rm)⟩ : RegOrZrW) = ⟨expectedExtRegWidth w etype, rreg⟩ := by
      congr 1
      rw [hrm, decRegOrZr_regZrCode]
    rw [ht, ha]
    dsimp only [Option.getD]
    rw [hreg]

private theorem decLogImmConst_of_matches {w : RegWidth} {dec : ArmXmlDecoded} {c : ConstExpr}
    (hw : dec.width = w) (h : logImmMatches w dec c) :
    normLogImmExpr w c = decLogImmConst dec := by
  rcases h with ⟨v, hev, hdb⟩
  dsimp only [normLogImmExpr, decLogImmConst]
  rw [hev, hw]; dsimp only
  cases w <;> (dsimp only at hdb ⊢; rw [hdb]; rfl)

private theorem normAddrExpr_memPos_of_matches {scale : Nat} {dec : ArmXmlDecoded} {a : AddrExpr}
    (h : memPosMatches scale dec a) :
    normAddrExpr a = some {
      base := decRegOrSp .W64 (dec.vals.fget .rn)
      off := .imm { imm := .int64 (Int64.ofNat (dec.vals.fget .imm12 * scale)), index := none }
    } := by
  rcases a with ⟨base, off⟩
  rcases h with ⟨hrn, imm, offV, hoff, hev, hveq⟩
  subst hoff
  dsimp only [normAddrExpr, normConstExpr, bind, Option.bind]
  rw [hev]; dsimp only
  rw [hveq, int64_ofInt_natCast]
  simp only [Option.some.injEq]
  congr 1
  rw [hrn, decRegOrSp_regSpCode]

private theorem normAddrExpr_memReg_of_matches {scale : Nat} {dec : ArmXmlDecoded} {a : AddrExpr}
    (h : memRegMatches scale dec a) :
    ∃ extType amt,
      decMemExtendType (dec.vals.fget .option) = some extType ∧
      decMemExtendAmt scale (dec.vals.fget .sBit) = some amt ∧
      normAddrExpr a = some {
        base := decRegOrSp .W64 (dec.vals.fget .rn)
        off := .reg {
          reg := ⟨expectedMemRegWidth extType,
            decRegOrZr (expectedMemRegWidth extType) (dec.vals.fget .rm)⟩
          ext := ⟨extType, amt⟩
        }
      } := by
  rcases a with ⟨base, off⟩
  rcases h with ⟨hrn, reg, ext, hoff, hrw, hrm, hopt, hsbit⟩
  rcases reg with ⟨rw, rreg⟩
  rcases ext with ⟨etype, eamt⟩
  subst hoff; dsimp only at hrw hrm hopt hsbit
  subst hrw
  have ht : decMemExtendType (dec.vals.fget .option) = some etype := by
    rw [hopt, decMemExtendType_memExtendTypeCode]
  have ha : decMemExtendAmt scale (dec.vals.fget .sBit) = some eamt :=
    decMemExtendAmt_of_matches hsbit
  refine ⟨etype, eamt, ht, ha, ?_⟩
  dsimp only [normAddrExpr]
  simp only [Option.some.injEq]
  congr 1
  · rw [hrn, decRegOrSp_regSpCode]
  · congr 1; congr 1; congr 1
    rw [hrm, decRegOrZr_regZrCode]

private theorem normPairMem_of_matches {isLoad : Bool} {offOp preOp postOp : ArmXmlOp}
    {w : RegWidth} {rt1 rt2 : RegOrZr w} {a : AddrExpr} {dec : ArmXmlDecoded}
    (h : pairMemMatches isLoad offOp preOp postOp w rt1 rt2 a dec) :
    ∃ idx, dec.op = pairMemOpForIndex offOp preOp postOp idx ∧ dec.width = w ∧
      (isLoad = true → dec.vals.fget .rt ≠ dec.vals.fget .rt2) ∧
      (idx.isSome = true → dec.vals.fget .rn ≠ 31 →
        dec.vals.fget .rt ≠ dec.vals.fget .rn ∧ dec.vals.fget .rt2 ≠ dec.vals.fget .rn) ∧
      decRegOrZr w (dec.vals.fget .rt) = rt1 ∧
      decRegOrZr w (dec.vals.fget .rt2) = rt2 ∧
      normAddrExpr a = some {
        base := decRegOrSp .W64 (dec.vals.fget .rn)
        off := .imm {
          imm := .int64 (Int64.ofInt
            (signedPairDelta (if w == .W64 then 8 else 4) (dec.vals.fget .imm7)))
          index := idx
        }
      } := by
  rcases h with ⟨hw, hrt1, hrt2, hrn, hldp, imm, idx, offV, hoff, hwb, hop, hev, hveq⟩
  refine ⟨idx, hop, hw, fun hl => by rw [hrt1, hrt2]; exact hldp hl,
    fun hi hrn31 => by rw [hrt1, hrt2, hrn]; exact hwb hi (hrn ▸ hrn31),
    by rw [hrt1, decRegOrZr_regZrCode], by rw [hrt2, decRegOrZr_regZrCode], ?_⟩
  rcases a with ⟨base, off⟩
  subst hoff
  dsimp only [normAddrExpr, normConstExpr, bind, Option.bind]
  rw [hev, hveq]; dsimp only
  simp only [Option.some.injEq]
  congr 1
  rw [hrn, decRegOrSp_regSpCode]

private theorem shiftReg_of_matches {op : ArmXmlOp} {allowRor : Bool} {w : RegWidth}
    {rd rn : RegOrZr w} {sr : ShiftRegExpr w} {dec : ArmXmlDecoded}
    (h : shiftRegMatches op allowRor rd rn sr dec) :
    dec.op = op ∧ dec.width = w ∧
    (allowRor = false → decShiftType (dec.vals.fget .shift) ≠ .ROR) ∧
    dec.vals.fget .imm6 < w.bits ∧
    decRegOrZr w (dec.vals.fget .rd) = rd ∧
    decRegOrZr w (dec.vals.fget .rn) = rn ∧
    { reg := decRegOrZr w (dec.vals.fget .rm)
      amount := Int64.ofNat (dec.vals.fget .imm6)
      shift := decShiftType (dec.vals.fget .shift) } = sr := by
  rcases h with ⟨hop, hw, hror, hrd, hrn, hrm, hsh, himm6, hamt⟩
  refine ⟨hop, hw, ?_, himm6, by rw [hrd, decRegOrZr_regZrCode],
    by rw [hrn, decRegOrZr_regZrCode], ?_⟩
  · intro ha; rw [hsh, decShiftType_shiftTypeCode]; exact hror ha
  · rcases sr with ⟨sreg, samt, ssh⟩
    dsimp only at hrm hsh hamt
    have hwb : w.bits ≤ 64 := by cases w <;> decide
    have hamtEq : Int64.ofNat (dec.vals.fget .imm6) = samt := by
      apply int64_eq_of_toBitVec_eq
      have h1 : (Int64.ofNat (dec.vals.fget .imm6)).toBitVec =
          BitVec.ofNat 64 (dec.vals.fget .imm6) := Int64.toBitVec_ofNat'
      have h2 : samt.toBitVec = BitVec.ofInt 64 samt.toInt := by
        change samt.toBitVec = BitVec.ofInt 64 samt.toBitVec.toInt
        exact BitVec.ofInt_toInt.symm
      rw [h1, h2, hamt]
      simp [Int.ofNat_eq_natCast]
    have hreg : decRegOrZr w (dec.vals.fget .rm) = sreg := by rw [hrm, decRegOrZr_regZrCode]
    have hshEq : decShiftType (dec.vals.fget .shift) = ssh := by
      rw [hsh, decShiftType_shiftTypeCode]
    simp only [hreg, hamtEq, hshEq]

private theorem decodeMemScalar_pos {posOp regOp : ArmXmlOp} {w : RegWidth}
    {scale rtCode : Nat} {a : AddrExpr} {dec : ArmXmlDecoded}
    (hm : memScalarMatches posOp regOp w scale rtCode a dec) :
    dec.width = w ∧ dec.vals.fget .rt = rtCode ∧
    ((dec.op = posOp ∧
      normAddrExpr a = some {
        base := decRegOrSp .W64 (dec.vals.fget .rn)
        off := .imm { imm := .int64 (Int64.ofNat (dec.vals.fget .imm12 * scale)), index := none }
      }) ∨
     (dec.op = regOp ∧ ∃ extType amt,
      decMemExtendType (dec.vals.fget .option) = some extType ∧
      decMemExtendAmt scale (dec.vals.fget .sBit) = some amt ∧
      normAddrExpr a = some {
        base := decRegOrSp .W64 (dec.vals.fget .rn)
        off := .reg {
          reg := ⟨expectedMemRegWidth extType,
            decRegOrZr (expectedMemRegWidth extType) (dec.vals.fget .rm)⟩
          ext := ⟨extType, amt⟩
        }
      })) := by
  rcases hm with ⟨hw, hrt, hpos | hreg⟩
  · exact ⟨hw, hrt, Or.inl ⟨hpos.1, normAddrExpr_memPos_of_matches hpos.2⟩⟩
  · exact ⟨hw, hrt, Or.inr ⟨hreg.1, normAddrExpr_memReg_of_matches hreg.2⟩⟩


private theorem normUnscaledAddrExpr_of_matches {op : ArmXmlOp} {w : RegWidth}
    {rtCode : Nat} {u : UnscaledAddrExpr} {dec : ArmXmlDecoded}
    (hm : memUnscaledMatches op w rtCode u dec) :
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rt = rtCode ∧
    normUnscaledAddrExpr u = some {
      base := decRegOrSp .W64 (dec.vals.fget .rn)
      imm := .int64 (Int64.ofInt (signedUnscaledImm (dec.vals.fget .imm9)))
    } := by
  rcases hm with ⟨hop, hw, hrt, hrn, off, hev, hoff⟩
  refine ⟨hop, hw, hrt, ?_⟩
  rcases u with ⟨base, imm⟩
  dsimp only at hrn hev
  unfold normUnscaledAddrExpr normConstExpr
  simp only [hev, bind, Option.bind, hoff, hrn, decRegOrSp_regSpCode]

/-! ## 6. Master Normalization & Decode Determinism Theorems -/

private theorem normInstr_eq_of_addSubE {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (hcase : (∃ rd rn rhs, op = .ADD_e rd rn rhs) ∨ (∃ rd rn rhs, op = .ADDS_e rd rn rhs) ∨
      (∃ rd rn rhs, op = .SUB_e rd rn rhs) ∨ (∃ rd rn rhs, op = .SUBS_e rd rn rhs)) :
    normInstr pcOff labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hcase with ⟨rd, rn, rhs, rfl⟩ | ⟨rd, rn, rhs, rfl⟩ | ⟨rd, rn, rhs, rfl⟩ |
      ⟨rd, rn, rhs, rfl⟩ <;>
  · obtain ⟨hw, hrd, hrn, ⟨hop, sh, hnorm, hsh⟩ | ⟨hop, hnorm, a, ha⟩⟩ :=
      normAddSubE_of_matches hm
    · dsimp only at hw hrd hrn hop hnorm hsh
      subst hw
      unfold normInstr decodeToKrakenWith
      dsimp only
      rw [hop, hnorm]
      dsimp only [bind, Option.bind, decAddSubImmOp]
      simp only [hrd, hrn, hsh, decRegOrSp_regSpCode, decRegOrZr_regZrCode,
        Option.isSome_some, and_self]
    · dsimp only at hw hrd hrn hop hnorm ha
      subst hw
      unfold normInstr decodeToKrakenWith
      dsimp only
      rw [hop, hnorm, ha]
      dsimp only [bind, Option.bind, decAddSubImmOp]
      simp only [hrd, hrn, decRegOrSp_regSpCode, decRegOrZr_regZrCode,
        Option.getD_some, Option.isSome_some, and_self]

private theorem w32_beq : (RegWidth.W32 == RegWidth.W32) = true := rfl
private theorem w64_beq : (RegWidth.W64 == RegWidth.W64) = true := rfl

private theorem normInstr_eq_of_memUnscaled {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (hcase : (∃ rt u, op = .LDUR rt u) ∨ (∃ rt u, op = .STUR rt u) ∨
      (∃ (h : w = .W32), ∃ rt u, op = h ▸ .LDURB rt u) ∨
      (∃ (h : w = .W32), ∃ rt u, op = h ▸ .STURB rt u) ∨
      (∃ rt u, op = .LDURSB rt u) ∨
      (∃ (h : w = .W32), ∃ rt u, op = h ▸ .LDURH rt u) ∨
      (∃ (h : w = .W32), ∃ rt u, op = h ▸ .STURH rt u) ∨
      (∃ rt u, op = .LDURSH rt u) ∨
      (∃ (h : w = .W64), ∃ rt u, op = h ▸ .LDURSW rt u)) :
    normInstr pcOff labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hcase with ⟨rt, u, rfl⟩ | ⟨rt, u, rfl⟩ | ⟨rfl, rt, u, rfl⟩ | ⟨rfl, rt, u, rfl⟩ |
      ⟨rt, u, rfl⟩ | ⟨rfl, rt, u, rfl⟩ | ⟨rfl, rt, u, rfl⟩ | ⟨rt, u, rfl⟩ |
      ⟨rfl, rt, u, rfl⟩ <;>
  · obtain ⟨hop, hw, hrt, hnorm⟩ := normUnscaledAddrExpr_of_matches hm
    dsimp only at hop hw hrt hnorm
    subst hw
    unfold normInstr decodeToKrakenWith
    dsimp only
    rw [hop]; dsimp only
    rw [hnorm]
    dsimp only [bind, Option.bind, decMemUnscaled]
    simp only [hrt, decRegOrZr_regZrCode, w32_beq, w64_beq,
      Option.isSome_some, and_self, ite_true]

private theorem shiftType_bne_ror : ∀ {s : ShiftType}, s ≠ .ROR → (s != .ROR) = true
  | .LSL, _ => rfl
  | .LSR, _ => rfl
  | .ASR, _ => rfl
  | .ROR, h => absurd rfl h

private theorem normInstr_eq_of_memScalar {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (hcase : (∃ rt a, op = .LDR rt (.addr a)) ∨ (∃ rt a, op = .STR rt a) ∨
      (∃ (h : w = .W32), ∃ rt a, op = h ▸ .LDRB rt a) ∨
      (∃ (h : w = .W32), ∃ rt a, op = h ▸ .STRB rt a) ∨
      (∃ rt a, op = .LDRSB rt a) ∨
      (∃ (h : w = .W32), ∃ rt a, op = h ▸ .LDRH rt a) ∨
      (∃ (h : w = .W32), ∃ rt a, op = h ▸ .STRH rt a) ∨
      (∃ rt a, op = .LDRSH rt a) ∨
      (∃ (h : w = .W64), ∃ rt a, op = h ▸ .LDRSW rt (.addr a))) :
    normInstr pcOff labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hcase with ⟨rt, a, rfl⟩ | ⟨rt, a, rfl⟩ | ⟨rfl, rt, a, rfl⟩ | ⟨rfl, rt, a, rfl⟩ |
      ⟨rt, a, rfl⟩ | ⟨rfl, rt, a, rfl⟩ | ⟨rfl, rt, a, rfl⟩ | ⟨rt, a, rfl⟩ |
      ⟨rfl, rt, a, rfl⟩ <;>
  · obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ :=
      decodeMemScalar_pos hm
    · dsimp only at hw hrt hop hnorm
      subst hw
      unfold normInstr decodeToKrakenWith
      dsimp only
      rw [hop]; dsimp only
      rw [hnorm]
      dsimp only [bind, Option.bind, scaleOfScalarMemOp, decMemScalar]
      simp only [hrt, decRegOrZr_regZrCode, w32_beq, w64_beq, ↓reduceIte,
        Option.isSome_some, and_self]
    · dsimp only at hw hrt hop ht ha hnorm
      subst hw
      unfold normInstr decodeToKrakenWith
      dsimp only
      rw [hop]; dsimp only
      dsimp only [bind, Option.bind, scaleOfScalarMemOp, decMemScalar]
      simp only [hnorm, ht, ha, hrt, decRegOrZr_regZrCode, w32_beq, w64_beq,
        ↓reduceIte, Option.isSome_some, and_self]

/-- Every instruction satisfying `ArmMatchesKraken` (with `noLitAddrInstr`) normalizes to the
canonical output of `decodeToKrakenWith readPool dec`, provided `readPool` agrees with `poolAddr`
on literal-pool loads. -/
public theorem normInstr_eq_decodeToKrakenWith
    {dec : ArmXmlDecoded} {ins : _root_.Instr} {pcOff off : Nat}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ins pcOff labelsNat poolAddr)
    (hno : noLitAddrInstr ins = true)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off)
    (hpool : ∀ u addr, poolAddr u = some addr →
      (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int) →
      readPool (dec.vals.fget .imm19) = some u) :
    normInstr off labelsNat ins = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases ins with ⟨w, op⟩
  cases op with
  | ADD_e rd rn rhs =>
    exact normInstr_eq_of_addSubE (poolAddr := poolAddr) hm (Or.inl ⟨rd, rn, rhs, rfl⟩)
  | ADDS_e rd rn rhs =>
    exact normInstr_eq_of_addSubE (poolAddr := poolAddr) hm (Or.inr (Or.inl ⟨rd, rn, rhs, rfl⟩))
  | SUB_e rd rn rhs =>
    exact normInstr_eq_of_addSubE (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inl ⟨rd, rn, rhs, rfl⟩)))
  | SUBS_e rd rn rhs =>
    exact normInstr_eq_of_addSubE (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr ⟨rd, rn, rhs, rfl⟩)))
  | AND_i rd rn c | ORR_i rd rn c | EOR_i rd rn c | ANDS_i rd rn c =>
    rcases hm with ⟨hop, hw, hrd, hrn, hlog⟩
    dsimp only at hw hrd hrn hop hlog
    have hc := decLogImmConst_of_matches hw hlog
    rcases hlog with ⟨v, hev, hdb⟩
    subst hw
    dsimp only at hdb
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    rw [hc]; unfold decLogImmConst
    cases dw <;>
      (dsimp only at hdb ⊢; rw [hdb]; simp only [Option.map_some, bind, Option.bind,
        hrd, hrn, decRegOrSp_regSpCode, decRegOrZr_regZrCode, Option.isSome_some, and_self])
  | MOVN rd c sh | MOVZ rd c sh | MOVK rd c sh =>
    rcases hm with ⟨hop, hw, hrd, hhw, v, hev, hveq⟩
    dsimp only at hop hw hrd hhw; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    dsimp only [bind, Option.bind, normConstExpr]
    rw [hev, hveq]; dsimp only
    simp only [int64_ofInt_natCast, hrd, hhw,
      decRegOrZr_regZrCode, decMovShift_movShiftCode, Option.isSome_some, and_self]
  | SBFM rd rn immr imms | UBFM rd rn immr imms =>
    rcases hm with ⟨hop, hw, hrd, hrn, himmr, himms, hlt1, hlt2⟩
    dsimp only at hop hw hrd hrn himmr himms; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, himmr, himms, hlt1, hlt2, and_self, ↓reduceIte,
      decRegOrZr_regZrCode, Option.isSome_some]
  | EXTR rd rn rm lsb =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm, himms, hlt⟩
    dsimp only at hop hw hrd hrn hrm himms; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, himms, hlt, ↓reduceIte, decRegOrZr_regZrCode,
      Option.isSome_some, and_self]
  | ADR dst tgt =>
    rcases hm with ⟨hop, _, hrd, htgt⟩
    dsimp only at hop hrd
    have hnb : normBranchTarget off labelsNat tgt =
        some (.int64 (Int64.ofInt (signedAdrDelta (vals.fget .immhi) (vals.fget .immlo)))) := by
      cases tgt with
      | label l =>
        rcases htgt with ⟨tgtPc, hlab, hdelta⟩
        dsimp only at hdelta
        dsimp only [normBranchTarget]
        have hlab' : labelsNat l = some tgtPc := hlab
        rw [hlab']
        simp only [Option.map_some, Option.some.injEq, ConstExpr.int64.injEq]
        apply int64_eq_of_toBitVec_eq
        have hpc : (Int64.ofNat pcOff).toBitVec = (Int64.ofNat off).toBitVec :=
          congrArg Int64.toBitVec hoff
        simp only [Int64.toBitVec_ofNat'] at hpc
        have hbv := congrArg BitVec.toNat hpc
        simp only [BitVec.toNat_ofNat] at hbv
        have heq : BitVec.ofInt 64 ((tgtPc : Int) - (off : Int)) =
            BitVec.ofInt 64 (signedAdrDelta (vals.fget .immhi) (vals.fget .immlo)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofInt]
          omega
        rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofInt]
        exact heq
      | int64 i =>
        dsimp only [normBranchTarget]
        congr 1; congr 1
        have heq : signedAdrDelta (vals.fget .immhi) (vals.fget .immlo) = i.toInt := htgt
        rw [heq]; exact (int64_ofInt_toInt i).symm
      | _ => exact False.elim htgt
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hrd, decRegOrZr_regZrCode, hnb, Option.isSome_some, and_self]
  | ADRP dst tgt =>
    rcases hm with ⟨hop, _, hrd, htgt⟩
    dsimp only at hop hrd
    cases tgt with
    | label _ => dsimp only [noLitAddrInstr] at hno; cases hno
    | int64 i =>
      have heq : signedAdrDelta (vals.fget .immhi) (vals.fget .immlo) * 4096 = i.toInt := htgt
      unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
      simp only [hrd, decRegOrZr_regZrCode, heq, int64_ofInt_toInt, Option.isSome_some, and_self]
    | _ => exact False.elim htgt
  | B tgt | BL tgt =>
    rcases hm with ⟨hop, htgt⟩
    dsimp only at hop
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, normBranchTarget_of_matches htgt hoff,
      Option.isSome_some, and_self]
  | B_cond cc tgt =>
    rcases hm with ⟨hop, hcc, htgt⟩
    dsimp only at hop hcc
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hcc, decCondCode_condCode,
      normBranchTarget_of_matches htgt hoff, Option.isSome_some, and_self]
  | CBZ rt tgt | CBNZ rt tgt =>
    rcases hm with ⟨hop, hw, hrt, htgt⟩
    dsimp only at hop hw hrt; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hrt, decRegOrZr_regZrCode,
      normBranchTarget_of_matches htgt hoff, Option.isSome_some, and_self]
  | TBZ rt bit tgt | TBNZ rt bit tgt =>
    rcases hm with ⟨hop, hbit, _, hb, hrt, htgt⟩
    dsimp only at hop hbit hb hrt
    have hrt64 : decRegOrZr .W64 (vals.fget .rt) = .low rt.base .W64 := by
      rcases rt with ⟨rx, w'⟩; rw [hrt]
      exact decRegOrZr_regZrCode (.low rx .W64)
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hb, hbit, hrt64, ↓reduceIte,
      normBranchTarget_of_matches htgt hoff, Option.isSome_some, and_self]
  | BR rn | BLR rn | RET rn =>
    rcases hm with ⟨hop, hrn⟩
    dsimp only at hop hrn
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrn, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | NOP =>
    have hop : dop = .nop := hm
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [Option.isSome_some, and_self]
  | LDR rt src =>
    cases src with
    | addr a => exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm (Or.inl ⟨rt, a, rfl⟩)
    | lit l =>
      cases l with
      | addr _ => dsimp only [noLitAddrInstr] at hno; cases hno
      | pool lp =>
        rcases hm with ⟨hop, hw, hrt, v, hev, addr, hpa, hpc⟩
        dsimp only at hop hw hrt hpc
        have hrp := hpool (UInt64.ofBitVec (BitVec.ofInt 64 v)) addr hpa hpc
        subst hw
        unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
        dsimp only [bind, Option.bind, normLiteral]
        rw [hev]; dsimp only
        simp only [hrp, hrt, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | STR rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm (Or.inr (Or.inl ⟨rt, a, rfl⟩))
  | LDP rt1 rt2 a =>
    rcases normPairMem_of_matches hm with ⟨idx, hop, hw, hldp, hwb, hrt1, hrt2, hnorm⟩
    dsimp only at hop hw hldp hwb hrt1 hrt2; subst hw
    have hne : (vals.fget .rt == vals.fget .rt2) = false := beq_false_of_ne (hldp rfl)
    cases idx with
    | none =>
      unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
      dsimp only [pairMemOpForIndex, bind, Option.bind]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hrt1, hrt2, hnorm,
        Option.isSome_some, and_self]
    | some i =>
      have hwbF : (vals.fget .rn != 31 &&
          (vals.fget .rt == vals.fget .rn || vals.fget .rt2 == vals.fget .rn)) = false := by
        by_cases h31 : vals.fget .rn = 31
        · simp [h31]
        · obtain ⟨h1, h2⟩ := hwb rfl h31
          simp [beq_false_of_ne h1, beq_false_of_ne h2]
      cases i <;> (
        unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
        dsimp only [pairMemOpForIndex, bind, Option.bind]
        simp only [hne, hwbF, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          hrt1, hrt2, hnorm, Option.isSome_some, and_self])
  | STP rt1 rt2 a =>
    rcases normPairMem_of_matches hm with ⟨idx, hop, hw, _, hwb, hrt1, hrt2, hnorm⟩
    dsimp only at hop hw hwb hrt1 hrt2; subst hw
    cases idx with
    | none =>
      unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
      dsimp only [pairMemOpForIndex, bind, Option.bind]
      simp only [hrt1, hrt2, hnorm, Option.isSome_some, and_self]
    | some i =>
      have hwbF : (vals.fget .rn != 31 &&
          (vals.fget .rt == vals.fget .rn || vals.fget .rt2 == vals.fget .rn)) = false := by
        by_cases h31 : vals.fget .rn = 31
        · simp [h31]
        · obtain ⟨h1, h2⟩ := hwb rfl h31
          simp [beq_false_of_ne h1, beq_false_of_ne h2]
      cases i <;> (
        unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
        dsimp only [pairMemOpForIndex, bind, Option.bind]
        simp only [hwbF, Bool.false_eq_true, ↓reduceIte, hrt1, hrt2, hnorm,
          Option.isSome_some, and_self])
  | LDRB rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inl ⟨rfl, rt, a, rfl⟩)))
  | STRB rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, a, rfl⟩))))
  | LDRSB rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rt, a, rfl⟩)))))
  | LDRH rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, a, rfl⟩))))))
  | STRH rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, a, rfl⟩)))))))
  | LDRSH rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rt, a, rfl⟩))))))))
  | LDRSW rt src =>
    cases src with
    | addr a =>
      exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rt, a, rfl⟩))))))))
    | lit l =>
      cases l with
      | addr _ => dsimp only [noLitAddrInstr] at hno; cases hno
      | pool lp =>
        rcases hm with ⟨hop, hw, hrt, v, hev, addr, hpa, hpc⟩
        dsimp only at hop hw hrt hpc
        have hrp := hpool (UInt64.ofBitVec (BitVec.ofInt 64 v)) addr hpa hpc
        subst hw
        unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
        dsimp only [bind, Option.bind, normLiteral]
        rw [hev]; dsimp only
        simp only [hrp, hrt, decRegOrZr_regZrCode, w64_beq, ↓reduceIte,
          Option.isSome_some, and_self]
  | ADD_s rd rn sr | ADDS_s rd rn sr | SUB_s rd rn sr | SUBS_s rd rn sr =>
    rcases shiftReg_of_matches hm with ⟨hop, hw, hror, himm6, hrd, hrn, hsr⟩
    dsimp only at hop hw hror himm6 hrd hrn hsr; subst hw
    have hne : (decShiftType (vals.fget .shift) != .ROR) = true := shiftType_bne_ror (hror rfl)
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    dsimp only [decShiftOp]
    simp only [hne, himm6, hrd, hrn, hsr, ↓reduceIte, Option.isSome_some, and_self]
  | AND_s rd rn sr | ORR_s rd rn sr | ORN_s rd rn sr | EOR_s rd rn sr | ANDS_s rd rn sr =>
    rcases shiftReg_of_matches hm with ⟨hop, hw, _, himm6, hrd, hrn, hsr⟩
    dsimp only at hop hw himm6 hrd hrn hsr; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    dsimp only [decShiftOp]
    simp only [himm6, hrd, hrn, hsr, ↓reduceIte, Option.isSome_some, and_self]
  | ADCS rd rn rm | SBCS rd rn rm
  | UDIV rd rn rm | SDIV rd rn rm | LSLV rd rn rm | LSRV rd rn rm | ASRV rd rn rm
  | RORV rd rn rm =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩
    dsimp only at hop hw hrd hrn hrm; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | CCMP_reg rn rm nzcv cc =>
    rcases hm with ⟨hop, hw, hrn, hrm, hcc, hnzcv, hlt⟩
    dsimp only at hop hw hrn hrm hcc hnzcv hlt; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrn, hrm, hcc, hnzcv, hlt, ↓reduceIte, decRegOrZr_regZrCode,
      decCondCode_condCode, Option.isSome_some, and_self]
  | CCMP_imm rn imm5 nzcv cc | CCMN_imm rn imm5 nzcv cc =>
    rcases hm with ⟨hop, hw, hrn, himm5, hcc, hnzcv, hlt1, hlt2⟩
    dsimp only at hop hw hrn himm5 hcc hnzcv; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrn, himm5, hcc, hnzcv, hlt1, hlt2, and_self, ↓reduceIte,
      decRegOrZr_regZrCode, decCondCode_condCode, Option.isSome_some]
  | CSEL rd rn rm cc | CSINC rd rn rm cc | CSINV rd rn rm cc | CSNEG rd rn rm cc =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm, hcc⟩
    dsimp only at hop hw hrd hrn hrm hcc; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, hcc, decRegOrZr_regZrCode, decCondCode_condCode,
      Option.isSome_some, and_self]
  | RBIT rd rn | REV16 rd rn | REV rd rn | CLZ rd rn | CLS rd rn =>
    rcases hm with ⟨hop, hw, hrd, hrn⟩
    dsimp only at hop hw hrd hrn; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | MADD rd rn rm ra | MSUB rd rn rm ra =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm, hra⟩
    dsimp only at hop hw hrd hrn hrm hra; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, hra, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | SMADDL rd rn rm ra | UMADDL rd rn rm ra =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm, hra⟩
    dsimp only at hop hw hrd hrn hrm hra; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, hra, decRegOrZr_regZrCode, w64_beq, ↓reduceIte,
      Option.isSome_some, and_self]
  | SMULH rd rn rm | UMULH rd rn rm =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩
    dsimp only at hop hw hrd hrn hrm; subst hw
    unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, decRegOrZr_regZrCode, w64_beq, ↓reduceIte,
      Option.isSome_some, and_self]
  | PRFM prfop a =>
    obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ :=
      decodeMemScalar_pos hm
    · dsimp only at hw hrt hop hnorm; subst hw
      unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
      rw [hnorm]
      cases prfop <;>
        (dsimp only [bind, Option.bind, scaleOfScalarMemOp, decMemScalar, prefetchOpCode]
         rw [hrt, w64_beq]
         dsimp only [decPrefetchOp]
         exact ⟨rfl, rfl⟩)
    · dsimp only at hw hrt hop ht ha hnorm; subst hw
      unfold normInstr decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
      cases prfop <;>
        (dsimp only [bind, Option.bind, scaleOfScalarMemOp, decMemScalar, prefetchOpCode]
         rw [ht, ha, hrt, w64_beq]
         dsimp only [bind, Option.bind, decPrefetchOp]
         rw [hnorm]
         exact ⟨rfl, rfl⟩)
  | LDUR rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm (Or.inl ⟨rt, u, rfl⟩)
  | STUR rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm (Or.inr (Or.inl ⟨rt, u, rfl⟩))
  | LDURB rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inl ⟨rfl, rt, u, rfl⟩)))
  | STURB rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, u, rfl⟩))))
  | LDURSB rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rt, u, rfl⟩)))))
  | LDURH rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, u, rfl⟩))))))
  | STURH rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, u, rfl⟩)))))))
  | LDURSH rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rt, u, rfl⟩))))))))
  | LDURSW rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rt, u, rfl⟩))))))))
  | NEON nop =>
    cases nop with
    | VLDR mw vt a =>
      cases mw <;> (
        obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ :=
          decodeMemScalar_pos hm
        · dsimp only at hw hrt hop hnorm; subst hw
          unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
          rw [hnorm]
          dsimp only [bind, Option.bind, scaleOfScalarMemOp, decMemScalar]
          simp only [hrt, decVReg_vRegCode, w64_beq, ↓reduceIte, Option.isSome_some, and_self]
        · dsimp only at hw hrt hop ht ha hnorm; subst hw
          unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
          dsimp only [bind, Option.bind, scaleOfScalarMemOp, decMemScalar]
          simp only [hnorm, ht, ha, hrt, decVReg_vRegCode, w64_beq, ↓reduceIte,
            Option.isSome_some, and_self])
    | VSTR mw vt a =>
      cases mw <;> (
        obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ :=
          decodeMemScalar_pos hm
        · dsimp only at hw hrt hop hnorm; subst hw
          unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
          rw [hnorm]
          dsimp only [bind, Option.bind, scaleOfScalarMemOp, decMemScalar]
          simp only [hrt, decVReg_vRegCode, w64_beq, ↓reduceIte, Option.isSome_some, and_self]
        · dsimp only at hw hrt hop ht ha hnorm; subst hw
          unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
          dsimp only [bind, Option.bind, scaleOfScalarMemOp, decMemScalar]
          simp only [hnorm, ht, ha, hrt, decVReg_vRegCode, w64_beq, ↓reduceIte,
            Option.isSome_some, and_self])
    | VLDUR mw vt u | VSTUR mw vt u =>
      cases mw <;> (
        obtain ⟨hop, hw, hrt, hnorm⟩ := normUnscaledAddrExpr_of_matches hm
        dsimp only at hop hw hrt hnorm; subst hw
        unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
        rw [hnorm]
        dsimp only [bind, Option.bind, decMemUnscaled]
        simp only [hrt, decVReg_vRegCode, w64_beq, ↓reduceIte, Option.isSome_some, and_self])
    | VADD arr vd vn vm | VSUB arr vd vn vm =>
      cases arr <;> (
        rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩
        dsimp only at hop hw hrd hrn hrm; subst hw
        unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
        simp only [bind, Option.bind, hrd, hrn, hrm, decVReg_vRegCode, w64_beq, ↓reduceIte,
          Option.isSome_some, and_self])
    | VBIT2 bitOp vd vn vm =>
      cases bitOp <;> (
        rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩
        dsimp only at hop hw hrd hrn hrm; subst hw
        unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
        simp only [bind, Option.bind, hrd, hrn, hrm, decVReg_vRegCode, w64_beq, ↓reduceIte,
          Option.isSome_some, and_self])
    | VMVN vd vn =>
      rcases hm with ⟨hop, hw, hrd, hrn⟩
      dsimp only at hop hw hrd hrn; subst hw
      unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, hrd, hrn, decVReg_vRegCode, w64_beq, ↓reduceIte,
        Option.isSome_some, and_self]
    | SHL_I arr vd vn sh =>
      cases arr <;> (
        rcases hm with ⟨hop, hw, hlt, himm, hrd, hrn⟩
        dsimp only at hop hw himm hrd hrn; subst hw
        unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
        simp only [bind, Option.bind, himm, hlt, hrd, hrn, decVReg_vRegCode, w64_beq,
          and_self, ↓reduceIte, Option.isSome_some])
    | USHR_I arr vd vn sh =>
      cases arr with
      | v4s =>
        rcases hm with ⟨hop, hw, hlo, hhi, hsum, hrd, hrn⟩
        dsimp only at hop hw hsum hrd hrn; subst hw
        have hlt : vals.fget .imm5 < 32 := by omega
        have hsub : 32 - vals.fget .imm5 = sh := by omega
        unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
        simp only [bind, Option.bind, hlt, hsub, hrd, hrn, decVReg_vRegCode, w64_beq,
          and_self, ↓reduceIte, Option.isSome_some]
      | v2d =>
        rcases hm with ⟨hop, hw, hlo, hhi, hsum, hrd, hrn⟩
        dsimp only at hop hw hsum hrd hrn; subst hw
        have hlt : vals.fget .imm6 < 64 := by omega
        have hsub : 64 - vals.fget .imm6 = sh := by omega
        unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
        simp only [bind, Option.bind, hlt, hsub, hrd, hrn, decVReg_vRegCode, w64_beq,
          and_self, ↓reduceIte, Option.isSome_some]
    | FMOV_D_X vd xn | INS_D1_X vd xn =>
      rcases hm with ⟨hop, hw, hrd, hrn⟩
      dsimp only at hop hw hrd hrn; subst hw
      unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, hrd, hrn, decVReg_vRegCode, decRegOrZr_regZrCode,
        w64_beq, ↓reduceIte, Option.isSome_some, and_self]
    | FMOV_X_D xd vn | UMOV_X_D1 xd vn =>
      rcases hm with ⟨hop, hw, hrd, hrn⟩
      dsimp only at hop hw hrd hrn; subst hw
      unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, hrd, hrn, decVReg_vRegCode, decRegOrZr_regZrCode,
        w64_beq, ↓reduceIte, Option.isSome_some, and_self]
    | UMOV_W_S xd vn idx =>
      rcases hm with ⟨hop, hw, hlt, hidx, hrd, hrn⟩
      dsimp only at hop hw hidx hrd hrn; subst hw
      unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, hidx, hlt, hrd, hrn, decVReg_vRegCode, decRegOrZr_regZrCode,
        w64_beq, and_self, ↓reduceIte, Option.isSome_some]
    | ZIP1_2D vd vn vm | BSL_16B vd vn vm =>
      rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩
      dsimp only at hop hw hrd hrn hrm; subst hw
      unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, hrd, hrn, hrm, decVReg_vRegCode, w64_beq, ↓reduceIte,
        Option.isSome_some, and_self]
    | EXT_16B vd vn vm imm4 =>
      rcases hm with ⟨hop, hw, hlt, himm, hrd, hrn, hrm⟩
      dsimp only at hop hw himm hrd hrn hrm; subst hw
      unfold normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, himm, hlt, hrd, hrn, hrm, decVReg_vRegCode, w64_beq,
        and_self, ↓reduceIte, Option.isSome_some]
  | _ => exact False.elim hm

/-- **Decode determinism of `ArmMatchesKraken`**: at any instruction `pcOff`, `labelsNat`, and
sound `poolAddr` (at most one constant per pool slot), no two distinct normalized Kraken
instructions match the same `ArmXmlDecoded` record. -/
public theorem armMatchesKraken_deterministic
    {dec : ArmXmlDecoded} {pcOff : Nat}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (hpool : ∀ u₁ u₂ addr, poolAddr u₁ = some addr → poolAddr u₂ = some addr → u₁ = u₂)
    {ins₁ ins₂ : _root_.Instr}
    (hno₁ : noLitAddrInstr ins₁ = true) (hno₂ : noLitAddrInstr ins₂ = true)
    (hm₁ : ArmMatchesKraken dec ins₁ pcOff labelsNat poolAddr)
    (hm₂ : ArmMatchesKraken dec ins₂ pcOff labelsNat poolAddr) :
    normInstr pcOff labelsNat ins₁ = normInstr pcOff labelsNat ins₂ ∧
    (normInstr pcOff labelsNat ins₁).isSome = true := by
  classical
  let P := ∃ u : UInt64, ∃ addr : Nat, poolAddr u = some addr ∧
    (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int)
  let readPool : Nat → Option UInt64 := fun _ =>
    if h : P then some h.choose else none
  have hread : ∀ u addr, poolAddr u = some addr →
      (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int) →
      readPool (dec.vals.fget .imm19) = some u := by
    intro u addr hpa hpc
    have hex : P := ⟨u, addr, hpa, hpc⟩
    simp only [readPool, hex, ↓reduceDIte, Option.some.injEq]
    obtain ⟨addr', hpa', hpc'⟩ := hex.choose_spec
    have haddrEq : addr = addr' := by omega
    subst haddrEq
    exact hpool hex.choose u addr hpa' hpa
  obtain ⟨hn1, hs1⟩ := normInstr_eq_decodeToKrakenWith hm₁ hno₁ rfl hread
  obtain ⟨hn2, _⟩ := normInstr_eq_decodeToKrakenWith hm₂ hno₂ rfl hread
  exact ⟨hn1.trans hn2.symm, hn1 ▸ hs1⟩

private theorem armDecodeWordList_of_readU32LE_local (bs : ByteArray) (off : Nat)
    (hoff : off + 4 ≤ bs.size) (tail : List UInt8) :
    armDecodeWordList ((bs.extract off (off + 4)).data.toList ++ tail) =
      some (readU32LE bs off) := by
  have hexLen : (bs.extract off (off + 4)).size = 4 := by rw [ByteArray.size_extract]; omega
  have hlen : (bs.extract off (off + 4)).data.toList.length = 4 := by
    rw [Array.length_toList]; exact hexLen
  have hk : ∀ (k : Nat) (_hk4 : k < 4),
      ((bs.extract off (off + 4)).data.toList)[k]? = some (bs[off + k]'(by omega)) := by
    intro k hk4
    have hk' : k < (bs.extract off (off + 4)).data.toList.length := by omega
    rw [List.getElem?_eq_getElem hk']
    have hke : k < (bs.extract off (off + 4)).size := by omega
    change some ((bs.extract off (off + 4))[k]'hke) = _
    rw [ByteArray.getElem_extract hke]
  have h0 := hk 0 (by decide); have h1 := hk 1 (by decide)
  have h2 := hk 2 (by decide); have h3 := hk 3 (by decide)
  cases hL : (bs.extract off (off + 4)).data.toList with
  | nil => rw [hL] at hlen; cases hlen
  | cons b0 l1 =>
    cases l1 with
    | nil => rw [hL] at hlen; cases hlen
    | cons b1 l2 =>
      cases l2 with
      | nil => rw [hL] at hlen; cases hlen
      | cons b2 l3 =>
        cases l3 with
        | nil => rw [hL] at hlen; cases hlen
        | cons b3 l4 =>
          cases l4 with
          | cons _ _ => rw [hL] at hlen; simp at hlen
          | nil =>
            rw [hL] at h0 h1 h2 h3
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
              at h0 h1 h2 h3
            subst h0 h1 h2 h3
            simp only [List.cons_append, List.nil_append, armDecodeWordList, Option.some.injEq,
              readU32LE, byteAt, Nat.add_zero]
            simp only [show off < bs.size by omega, show off + 1 < bs.size by omega,
              show off + 2 < bs.size by omega, show off + 3 < bs.size by omega, ↓reduceDIte]

private theorem signedWordDelta_lo (raw : Nat) :
    -(2 ^ 20 : Int) ≤ signedWordDelta 19 raw := by
  unfold signedWordDelta
  have hse : ((BitVec.ofNat 19 raw).signExtend 64).toInt =
      (BitVec.ofNat 19 raw).toInt.bmod (2 ^ min 64 19) :=
    BitVec.toInt_signExtend (BitVec.ofNat 19 raw)
  have hlo : -(2 ^ (19 - 1) : Int) ≤ (BitVec.ofNat 19 raw).toInt := BitVec.le_toInt _
  have hhi : (BitVec.ofNat 19 raw).toInt < (2 ^ (19 - 1) : Int) := BitVec.toInt_lt
  have hmin : min 64 19 = 19 := by decide
  rw [hmin] at hse
  have hbmod : (BitVec.ofNat 19 raw).toInt.bmod (2 ^ 19) =
      (BitVec.ofNat 19 raw).toInt := by
    unfold Int.bmod
    dsimp only
    split <;> omega
  rw [hse, hbmod]
  omega

private theorem pcOff_eq_of_poolAddr {text : ByteArray} {poolAddr : UInt64 → Option Nat}
    (hpool : Arm64PoolSound text poolAddr) (hsz : text.size < 2 ^ 63)
    {off pcOff : Nat} (hoff : off < text.size) (heq : Int64.ofNat pcOff = Int64.ofNat off)
    {u : UInt64} {addr imm19 : Nat} (hpa : poolAddr u = some addr)
    (hpc : (pcOff : Int) + signedWordDelta 19 imm19 = (addr : Int)) :
    pcOff = off := by
  have haddr := (hpool u addr hpa).1
  have h1 : (Int64.ofNat pcOff).toBitVec = (Int64.ofNat off).toBitVec := congrArg Int64.toBitVec heq
  simp only [Int64.toBitVec_ofNat'] at h1
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  have hsw := signedWordDelta_lo imm19
  have hmod : pcOff % 2 ^ 64 = off := by rw [h2, Nat.mod_eq_of_lt (by omega)]
  cases Nat.lt_or_ge pcOff (2 ^ 64) with
  | inl hlt => rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
  | inr hge => omega

/-- Every `ArmXmlKrakenDecodeRel`-certified instruction (with `Arm64PoolSound` and
`noLitAddrInstr`) decodes constructively via `decodeToKraken text off dec` and equals
`normInstr off labelsNat ins`. -/
public theorem decodeToKraken_of_decodeRel
    {base : Int64} {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {text : ByteArray} (hpool : Arm64PoolSound text poolAddr) (hsz : text.size < 2 ^ 63)
    {off : Nat} (hoff : off + 4 ≤ text.size) {tail : List UInt8}
    {sz : Nat} {ins : _root_.Instr} {labels : Kraken.Label → Int64}
    (hno : noLitAddrInstr ins = true)
    (hrel : ArmXmlKrakenDecodeRel base labelsNat poolAddr
      ((text.extract off (off + 4)).data.toList ++ tail) sz ins (base + Int64.ofNat off) labels) :
    sz = 4 ∧ ∃ dec, decodeWord (readU32LE text off) = some dec ∧
      normInstr off labelsNat ins = decodeToKraken text off dec ∧
      ∃ ins', decodeToKraken text off dec = some ins' := by
  rcases hrel with ⟨rfl, w, dec, pcOff, hwl, hdec, hpc, _, hm⟩
  rw [armDecodeWordList_of_readU32LE_local text off hoff tail, Option.some.injEq] at hwl
  subst hwl
  have heqOff : Int64.ofNat pcOff = Int64.ofNat off := (Int64.add_right_inj base).mp hpc.symm
  have hread : ∀ u addr, poolAddr u = some addr →
      (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int) →
      readPoolWordAt text off (dec.vals.fget .imm19) = some u := by
    intro u addr hpa hpceq
    have hpcEqOff : pcOff = off :=
      pcOff_eq_of_poolAddr hpool hsz (by omega) heqOff hpa hpceq
    subst hpcEqOff
    obtain ⟨hb, hr⟩ := hpool u addr hpa
    simp [readPoolWordAt, hpceq, hb, hr]
  obtain ⟨hnorm, hsome⟩ := normInstr_eq_decodeToKrakenWith hm hno heqOff hread
  rcases Option.isSome_iff_exists.mp hsome with ⟨ins', hins'⟩
  exact ⟨rfl, dec, hdec, hnorm, ins', hins'⟩

/-- **Decode determinism of `ArmXmlKrakenDecodeRel`** on emitted LeanQbe AArch64 images:
two instructions matching the same 4-byte window at `pc = base + Int64.ofNat off` must have
size `4` and normalize to the exact same canonical Kraken instruction. -/
public theorem armXmlKrakenDecodeRel_deterministic
    {base : Int64} {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {text : ByteArray} (hpool : Arm64PoolSound text poolAddr) (hsz : text.size < 2 ^ 63)
    {off : Nat} (hoff : off + 4 ≤ text.size) {tail : List UInt8}
    {sz₁ sz₂ : Nat} {ins₁ ins₂ : _root_.Instr} {labels₁ labels₂ : Kraken.Label → Int64}
    (hno₁ : noLitAddrInstr ins₁ = true) (hno₂ : noLitAddrInstr ins₂ = true)
    (hrel₁ : ArmXmlKrakenDecodeRel base labelsNat poolAddr
      ((text.extract off (off + 4)).data.toList ++ tail) sz₁ ins₁
      (base + Int64.ofNat off) labels₁)
    (hrel₂ : ArmXmlKrakenDecodeRel base labelsNat poolAddr
      ((text.extract off (off + 4)).data.toList ++ tail) sz₂ ins₂
      (base + Int64.ofNat off) labels₂) :
    sz₁ = 4 ∧ sz₂ = 4 ∧ normInstr off labelsNat ins₁ = normInstr off labelsNat ins₂ := by
  obtain ⟨hsz1, dec₁, hdec₁, hnorm₁, _⟩ :=
    decodeToKraken_of_decodeRel hpool hsz hoff hno₁ hrel₁
  obtain ⟨hsz2, dec₂, hdec₂, hnorm₂, _⟩ :=
    decodeToKraken_of_decodeRel hpool hsz hoff hno₂ hrel₂
  have hdecEq : dec₁ = dec₂ := Option.some.inj (hdec₁.symm.trans hdec₂)
  subst hdecEq
  exact ⟨hsz1, hsz2, hnorm₁.trans hnorm₂.symm⟩
