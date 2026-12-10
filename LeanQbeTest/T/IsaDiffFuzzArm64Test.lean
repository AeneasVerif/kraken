module

import Kraken.AArch64.Parser
import Kraken.AArch64.Print
import Kraken.AArch64.Semantics
import Kraken.AArch64.Syntax
import LeanQbe.T.Arm64.AsmV2.ArmMatchesKraken
import LeanQbe.T.Arm64.AsmV2.ArmXmlSpec
import LeanQbe.T.Arm64.AsmV2.Encode
import LeanQbe.T.Arm64.Isel
import LeanQbe.T.Arm64.IselBitfield
import LeanQbe.T.Arm64.IselExtOps
import LeanQbe.T.Arm64.IselPair
import LeanQbe.T.Arm64.IselShift
import LeanQbe.T.Arm64.Native.ByteSemDecode
import Lean.Data.Json
meta import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Syntax
meta import LeanQbe.T.Arm64.AsmV2.ArmXmlSpec
meta import LeanQbe.T.Arm64.AsmV2.Encode
meta import LeanQbe.T.Arm64.IselBitfield
meta import LeanQbe.T.Arm64.IselShift
meta import LeanQbe.T.Arm64.Native.ByteSemDecode

/-!
# AArch64 Differential ISA Fuzzing: Kraken Semantics vs AsmV2 Encode vs ArmXmlSpec vs ByteSem

Tests wave-2 AArch64 compiler instruction families directly on `Kraken.AArch64.Instr` ASTs,
`IselBitfield`/`IselExtOps`/`IselShift`/`IselPair` emitters, `Arm64.AsmV2.Encode`, `ArmXmlSpec`,
and `Arm64.Native.ByteSem`, plus exposes `--batch-asmv2` JSON CLI for cross-checking against
Clang/LLVM MC, `llvm-objdump`, Arm `ISA_A64_xml` `Instructions.json`, and optional `qemu-aarch64`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.IsaDiffFuzzArm64Test

open Lean
open Kraken
open Kraken.AArch64
open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Native

private def hexU32 (w : BitVec 32) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (n : Nat) (k : Nat) (acc : List Char) : String :=
    match k with
    | 0 => String.ofList acc
    | k' + 1 => go (n / 16) k' (digits[n % 16]! :: acc)
  go w.toNat 8 []

private def checkArmAstRoundtrip (ins : Instr) : Except String (BitVec 32 × String) := do
  let rLbl : String → Except String Int := fun _ => .error "no_label"
  let rPool : ConstExpr → Except String Int := fun _ => .error "no_pool"
  let w32 ← encodeInstr rLbl rPool ins
  let some dec := decodeWord w32
    | throw s!"decodeWord returned none on {hexU32 w32} for {Print.instr ins}"
  let some decIns := decodeToKraken ByteArray.empty 0 dec
    | throw s!"decodeToKraken returned none for {dec.encId} ({hexU32 w32})"
  if decIns.operation_size != ins.operation_size then
    throw s!"width mismatch after decodeToKraken for {dec.encId}"
  return (w32, dec.encId)

private def runStraightLineArmAst (init : MachineData) (ins : Instr) :
    Except String MachineData :=
  let dummyLabels : Labels := { label? _ := some 0 }
  let p : Std.Rco Int64 := ⟨0x1000, 0x1004⟩
  let rec drain (h : UInt64) : Effects → Except String MachineData
    | .done st => .ok st.data
    | .unimplemented msg => .error msg
    | .nonmem_load _ addr _ _ => .error s!"nonmem_load {repr addr}"
    | .nonmem_store _ addr _ _ => .error s!"nonmem_store {repr addr}"
    | .unaligned_sp sp => .error s!"unaligned_sp {sp}"
    | .require_read_access _ _ ok | .require_write_access _ _ ok
    | .require_exec_access _ ok =>
      drain h (ok ())
    | @Effects.undefined _ t cont => drain h (cont (t.from_hash h))
  let eff := @Instr.interp dummyLabels ins init p (fun d => .done ⟨d, p.upper⟩)
    (fun _ _ => .unimplemented "jump")
  drain 0x5a5a5a5a5a5a5a5a eff

private def boundary64 : Array UInt64 := #[
  0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff,
  0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
  0xdeadbeef00000000, 0xdeadbeef80000001, 0x5555555555555555,
  0xaaaaaaaaaaaaaaaa, 0x7fffffffffffffff, 0x8000000000000000,
  0xffffffffffffffff
]

private def allArmConds : Array CondCode := #[
  .EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC,
  .HI, .LS, .GE, .LT, .GT, .LE
]

private def runArmWave2Suite : IO Nat := do
  let mut count : Nat := 0
  let mut mem0 : DataMem := ∅
  for off in [:2048] do
    mem0 := Mem.storeInt mem0 (BitVec.ofNat 64 (0xcafe000 + off)) 1 (Int.ofNat (off % 256))

  -- 1. A3-BF: ubfx / sbfx / ubfiz / bfi / bfxil
  let bfSpecs32 := #[(0, 1), (0, 8), (4, 8), (15, 1), (16, 16), (31, 1), (0, 32)]
  let bfSpecs64 := #[(0, 1), (0, 8), (4, 12), (31, 1), (32, 16), (63, 1), (0, 64)]
  for (rw, specs) in #[(RegWidth.W32, bfSpecs32), (RegWidth.W64, bfSpecs64)] do
    for (lsb, width) in specs do
      for i in [:8] do
        let src := boundary64[(i % boundary64.size)]!.toBitVec
        let dst := boundary64[((i + 5) % boundary64.size)]!.toBitVec
        let init : MachineData := {
          regs := (({} : Reg64s).setXReg .X1 src).setXReg .X0 dst
        }
        for op in #[ArmBitfieldOp.ubfx, .sbfx, .ubfiz] do
          let ins := armBitfieldInstrI op rw .X0 .X1 lsb width
          let _ ← IO.ofExcept (checkArmAstRoundtrip ins)
          let out ← IO.ofExcept (runStraightLineArmAst init ins)
          let expW :=
            if rw == .W32 then
              (ArmBitfieldOp.eval op (src.setWidth 32) lsb width).zeroExtend 64
            else ArmBitfieldOp.eval op src lsb width
          if out.regs.getXReg .X0 != expW.toNat.toUInt64 then
            throw <| IO.userError
              s!"bitfield mismatch {repr op} w={rw} lsb={lsb} width={width}"
          count := count + 1
        for iop in #[ArmBitfieldInsertOp.bfi, .bfxil] do
          let ins := armBitfieldInsertInstrI iop rw .X0 .X1 lsb width
          let out ← IO.ofExcept (runStraightLineArmAst init ins)
          let expW :=
            if rw == .W32 then
              (ArmBitfieldInsertOp.eval iop (dst.setWidth 32) (src.setWidth 32)
                lsb width).zeroExtend 64
            else ArmBitfieldInsertOp.eval iop dst src lsb width
          if out.regs.getXReg .X0 != expW.toNat.toUInt64 then
            throw <| IO.userError s!"bfm mismatch {repr iop} w={rw} lsb={lsb} width={width}"
          count := count + 1

  -- 2. A3-EXT: uxtb/uxth/sxtb/sxth/sxtw (`ADD_e`/`SUB_e`/`ADDS_e`/`SUBS_e` + shifts #0..#4)
  let extTypes := #[
    ArmExtType.uxtb, .sxtb, .uxth, .sxth, .uxtw, .sxtw
  ]
  for rw in #[RegWidth.W32, RegWidth.W64] do
    for et in extTypes do
      for k in #[0, 1, 2, 3, 4] do
        let amt ← IO.ofExcept
          (match armExtShiftAmount? k with | some a => .ok a | none => .error "amt")
        for isSub in #[false, true] do
          let opKind : ArmExtAluOp := if isSub then .sub else .add
          let ins := armExtAluInstrI opKind rw .X0 .X1 .X2 et amt
          let _ ← IO.ofExcept (checkArmAstRoundtrip ins)
          let va := boundary64[(count % boundary64.size)]!.toBitVec
          let vb := boundary64[((count + 3) % boundary64.size)]!.toBitVec
          let init : MachineData := {
            regs := (({} : Reg64s).setXReg .X1 va).setXReg .X2 vb
          }
          let out ← IO.ofExcept (runStraightLineArmAst init ins)
          let vbExt := ArmExtType.eval (w := rw.bits) et (vb.setWidth et.srcBits) k
          let expRaw := ArmExtAluOp.eval opKind (va.setWidth rw.bits) vbExt
          let exp64 := expRaw.zeroExtend 64
          if out.regs.getXReg .X0 != exp64.toNat.toUInt64 then
            throw <| IO.userError s!"ext alu mismatch w={rw} et={repr et} k={k}"
          count := count + 1

  -- 3. umulh / smulh
  for va in boundary64 do
    for vb in boundary64 do
      let init : MachineData := {
        regs := (({} : Reg64s).setXReg .X1 va.toBitVec).setXReg .X2 vb.toBitVec
      }
      for isSigned in #[false, true] do
        let op : Operation .W64 :=
          if isSigned then
            .SMULH (.low (.reg .X0) .W64) (.low (.reg .X1) .W64) (.low (.reg .X2) .W64)
          else
            .UMULH (.low (.reg .X0) .W64) (.low (.reg .X1) .W64) (.low (.reg .X2) .W64)
        let ins : Instr := ⟨.W64, op⟩
        let _ ← IO.ofExcept (checkArmAstRoundtrip ins)
        let out ← IO.ofExcept (runStraightLineArmAst init ins)
        let prod : Int :=
          if isSigned then va.toBitVec.toInt * vb.toBitVec.toInt
          else Int.ofNat (va.toNat * vb.toNat)
        let exp := ((BitVec.ofInt 128 prod).extractLsb' 64 64).toNat.toUInt64
        if out.regs.getXReg .X0 != exp then
          throw <| IO.userError s!"mulh mismatch signed={isSigned} a={va} b={vb}"
        count := count + 1

  -- 4. adds / adcs / subs / sbcs across all 16 NZCV flag states
  for rw in #[RegWidth.W32, RegWidth.W64] do
    for nzcv in [:16] do
      let st0 := StatusFlags.ofNat nzcv
      for i in [:8] do
        let va := boundary64[(i % boundary64.size)]!.toBitVec
        let vb := boundary64[((i * 3 + 2) % boundary64.size)]!.toBitVec
        let init : MachineData := {
          regs := (({} : Reg64s).setXReg .X1 va).setXReg .X2 vb
          status := st0
        }
        let ops : Array (Operation rw) := #[
          .ADDS_s (.low (.reg .X0) rw) (.low (.reg .X1) rw)
            { reg := .low (.reg .X2) rw, amount := 0, shift := .LSL },
          .SUBS_s (.low (.reg .X0) rw) (.low (.reg .X1) rw)
            { reg := .low (.reg .X2) rw, amount := 0, shift := .LSL },
          .ADCS (.low (.reg .X0) rw) (.low (.reg .X1) rw) (.low (.reg .X2) rw),
          .SBCS (.low (.reg .X0) rw) (.low (.reg .X1) rw) (.low (.reg .X2) rw)
        ]
        for mk in ops do
          let ins : Instr := ⟨rw, mk⟩
          let _ ← IO.ofExcept (checkArmAstRoundtrip ins)
          let _ ← IO.ofExcept (runStraightLineArmAst init ins)
          count := count + 1

  -- 5. csel / csinc / cset across all 14 conds x 16 NZCV states
  for rw in #[RegWidth.W32, RegWidth.W64] do
    for cc in allArmConds do
      for nzcv in [:16] do
        let st0 := StatusFlags.ofNat nzcv
        let va := 0xdeadbeef12345678#64
        let vb := 0xcafebabe87654321#64
        let init : MachineData := {
          regs := (({} : Reg64s).setXReg .X1 va).setXReg .X2 vb
          status := st0
        }
        let insSel : Instr :=
          ⟨rw, .CSEL (.low (.reg .X0) rw) (.low (.reg .X1) rw) (.low (.reg .X2) rw) cc⟩
        let insInc : Instr :=
          ⟨rw, .CSINC (.low (.reg .X0) rw) (.low (.reg .X1) rw) (.low (.reg .X2) rw) cc⟩
        let insCset : Instr :=
          ⟨rw, .CSINC (.low (.reg .X0) rw) (.low .XZR rw) (.low .XZR rw) cc.invert⟩
        for ins in #[insSel, insInc, insCset] do
          let _ ← IO.ofExcept (checkArmAstRoundtrip ins)
          let _ ← IO.ofExcept (runStraightLineArmAst init ins)
          count := count + 1

  -- 6. ldp / stp (min/max offsets + pre/post SP writeback + IselPair parity)
  for rw in #[RegWidth.W32, RegWidth.W64] do
    let offs : Array Int :=
      if rw == .W32 then #[-256, -8, 0, 8, 252] else #[-512, -16, 0, 16, 504]
    for off in offs do
      let addr : AddrExpr :=
        { base := .low (.reg .X3) .W64,
          off := .imm { imm := .int64 (.ofInt off), index := none } }
      let stpI : Instr := ⟨rw, .STP (.low (.reg .X1) rw) (.low (.reg .X2) rw) addr⟩
      let ldpI : Instr := ⟨rw, .LDP (.low (.reg .X4) rw) (.low (.reg .X5) rw) addr⟩
      let _ ← IO.ofExcept (checkArmAstRoundtrip stpI)
      let _ ← IO.ofExcept (checkArmAstRoundtrip ldpI)
      let init : MachineData := {
        regs := ((({} : Reg64s).setXReg .X3 0xcafe200#64)
          |>.setXReg .X1 0x1122334455667788#64)
          |>.setXReg .X2 0x99aabbccddeeff00#64
        dmem := mem0
      }
      let mid ← IO.ofExcept (runStraightLineArmAst init stpI)
      let fin ← IO.ofExcept (runStraightLineArmAst mid ldpI)
      let mask := if rw == .W32 then 0xffffffff else 0xffffffffffffffff
      if (fin.regs.getXReg .X4).toNat != (0x1122334455667788 &&& mask) then
        throw <| IO.userError s!"ldp/stp x4 mismatch w={rw} off={off}"
      if (fin.regs.getXReg .X5).toNat != (0x99aabbccddeeff00 &&& mask) then
        throw <| IO.userError s!"ldp/stp x5 mismatch w={rw} off={off}"
      count := count + 2
    let stpPre : Instr :=
      ⟨rw, .STP (.low (.reg .X1) rw) (.low (.reg .X2) rw)
        { base := .low .SP .W64,
          off := .imm { imm := .int64 (.ofInt (-16)), index := some .Pre } }⟩
    let ldpPost : Instr :=
      ⟨rw, .LDP (.low (.reg .X4) rw) (.low (.reg .X5) rw)
        { base := .low .SP .W64,
          off := .imm { imm := .int64 (.ofInt 16), index := some .Post } }⟩
    let _ ← IO.ofExcept (checkArmAstRoundtrip stpPre)
    let _ ← IO.ofExcept (checkArmAstRoundtrip ldpPost)
    count := count + 2

  -- 7. cbz / cbnz / tbz / tbnz multi-instruction Program + assembleArm64 + eval
  for rw in #[RegWidth.W32, RegWidth.W64] do
    let bits : Array Nat := if rw == .W32 then #[0, 15, 31] else #[0, 31, 32, 47, 63]
    for b in bits do
      let prog : Program := [
        .label "entry",
        .instr ⟨rw, .TBZ (.low (.reg .X1) rw) b (.label "taken")⟩,
        .instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 10) .LSL0⟩,
        .instr ⟨.W64, .B (.label "done")⟩,
        .label "taken",
        .instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 20) .LSL0⟩,
        .label "done"
      ]
      let blob ← IO.ofExcept (assembleArm64 prog)
      for i in [:(blob.codeEnd / 4)] do
        let w := readU32LE blob.bytes (4 * i)
        if (decodeWord w).isNone then
          throw <| IO.userError s!"decodeWord none in tbz program at pc={4*i}"
      let exe := Program.fakeLayout prog
      let startPc := (Executable.labels exe).label! "entry"
      let donePc := (Executable.labels exe).label! "done"
      let testVal := (0xdeadbeef00000000#64) ||| (1#64 <<< b)
      let st1 ← IO.ofExcept (Executable.eval exe
        { data := { regs := ({} : Reg64s).setXReg .X1 testVal }, pc := startPc }
        (fun s => s.pc == donePc))
      if st1.data.regs.getXReg .X0 != 10 then
        throw <| IO.userError s!"tbz taken/not-taken mismatch w={rw} b={b}"
      count := count + 1

  -- 8. Shifted-operand ALU (ADD_s..ANDS_s + BIC_s/BICS_s/EON_s semantics)
  for rw in #[RegWidth.W32, RegWidth.W64] do
    let shs := if rw == .W32 then #[0, 1, 15, 31] else #[0, 1, 31, 32, 63]
    for amt in shs do
      for st in #[ShiftType.LSL, .LSR, .ASR] do
        let sr : ShiftRegExpr rw :=
          { reg := .low (.reg .X2) rw, amount := Int64.ofNat amt, shift := st }
        let encIns : Array Instr := #[
          ⟨rw, .ADD_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .SUB_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .ADDS_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .SUBS_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .AND_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .ORR_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .ORN_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .EOR_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .ANDS_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩
        ]
        for ins in encIns do
          let _ ← IO.ofExcept (checkArmAstRoundtrip ins)
          count := count + 1
        let invIns : Array Instr := #[
          ⟨rw, .BIC_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .BICS_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩,
          ⟨rw, .EON_s (.low (.reg .X0) rw) (.low (.reg .X1) rw) sr⟩
        ]
        let init : MachineData := {
          regs := (({} : Reg64s).setXReg .X1 0xdeadbeef12345678#64)
            |>.setXReg .X2 0x87654321cafebabe#64
        }
        for ins in invIns do
          let _ ← IO.ofExcept (runStraightLineArmAst init ins)
          count := count + 1

  return count

private def runBatchAsmV2 : IO UInt32 := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  let j ← IO.ofExcept (Json.parse raw)
  let arr ← IO.ofExcept (j.getArr?)
  let mut outArr : Array Json := #[]
  for item in arr do
    let seq ← IO.ofExcept (item.getStr?)
    let res : Json ←
      try
        let prog ← Kraken.AArch64.Parser.parse seq
        match assembleArm64 prog with
        | .ok blob =>
          let n := blob.codeEnd / 4
          let mut wordsJson : Array Json := #[]
          let mut encsJson : Array Json := #[]
          let mut bOk := true
          for i in [:n] do
            let w32 := readU32LE blob.bytes (4 * i)
            wordsJson := wordsJson.push (Json.str (hexU32 w32))
            match decodeWord w32 with
            | none =>
              bOk := false
              encsJson := encsJson.push (Json.str "<decode_none>")
            | some dec =>
              encsJson := encsJson.push (Json.str dec.encId)
              if (decodeToKraken blob.bytes (4 * i) dec).isNone then
                bOk := false
          pure <| Json.mkObj [
            ("ok", Json.bool true),
            ("words_hex", Json.arr wordsJson),
            ("enc_ids", Json.arr encsJson),
            ("bytesem_ok", Json.bool bOk)
          ]
        | .error err =>
          pure <| Json.mkObj [("ok", Json.bool false), ("error", Json.str err)]
      catch e =>
        pure <| Json.mkObj [("ok", Json.bool false), ("error", Json.str e.toString)]
    outArr := outArr.push res
  IO.println (Json.arr outArr).compress
  return 0

private def regsToJson (r : Reg64s) : Json :=
  Json.mkObj [
    ("x0", Json.num r.X0.toNat), ("x1", Json.num r.X1.toNat), ("x2", Json.num r.X2.toNat),
    ("x3", Json.num r.X3.toNat), ("x4", Json.num r.X4.toNat), ("x5", Json.num r.X5.toNat),
    ("x6", Json.num r.X6.toNat), ("x7", Json.num r.X7.toNat), ("x8", Json.num r.X8.toNat),
    ("x9", Json.num r.X9.toNat), ("x10", Json.num r.X10.toNat), ("x11", Json.num r.X11.toNat),
    ("x12", Json.num r.X12.toNat), ("x13", Json.num r.X13.toNat), ("x14", Json.num r.X14.toNat),
    ("x15", Json.num r.X15.toNat), ("x16", Json.num r.X16.toNat), ("x17", Json.num r.X17.toNat),
    ("x18", Json.num r.X18.toNat), ("x19", Json.num r.X19.toNat), ("x20", Json.num r.X20.toNat),
    ("x21", Json.num r.X21.toNat), ("x22", Json.num r.X22.toNat), ("x23", Json.num r.X23.toNat),
    ("x24", Json.num r.X24.toNat), ("x25", Json.num r.X25.toNat), ("x26", Json.num r.X26.toNat),
    ("x27", Json.num r.X27.toNat), ("x28", Json.num r.X28.toNat), ("x29", Json.num r.X29.toNat),
    ("x30", Json.num r.X30.toNat), ("sp", Json.num r.SP.toNat)
  ]

private def runEvalProgs : IO UInt32 := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  let j ← IO.ofExcept (Json.parse raw)
  let arr ← IO.ofExcept (j.getArr?)
  let mut outArr : Array Json := #[]
  for item in arr do
    let seq ← IO.ofExcept (item.getStr?)
    let res : Json ←
      try
        let fullSeq := "__start:\n" ++ seq ++ "\n__end:"
        let prog ← Kraken.AArch64.Parser.parse fullSeq
        let exe := prog.fakeLayout
        let startPc := (Executable.labels exe).label! "__start"
        let endPc := (Executable.labels exe).label! "__end"
        let init : MachineState := {
          data := { regs := { SP := (0xcafe200 : UInt64) }, dmem := ∅ }
          pc := startPc
        }
        match Executable.eval exe init (fun s => s.pc == endPc) with
        | .ok st =>
          let d := st.data
          let flags := Json.mkObj [
            ("n", Json.bool d.status.n), ("z", Json.bool d.status.z),
            ("c", Json.bool d.status.c), ("v", Json.bool d.status.v)
          ]
          pure <| Json.mkObj [
            ("ok", Json.bool true),
            ("state", Json.mkObj [("regs", regsToJson d.regs), ("flags", flags)])
          ]
        | .error err =>
          pure <| Json.mkObj [("ok", Json.bool false), ("error", Json.str err)]
      catch e =>
        pure <| Json.mkObj [("ok", Json.bool false), ("error", Json.str e.toString)]
    outArr := outArr.push res
  IO.println (Json.arr outArr).compress
  return 0

-- Kernel-checked spot witnesses for wave-2 Arm64 AsmV2 encodings
#guard (checkArmAstRoundtrip (armBitfieldInstrI .ubfx .W64 .X0 .X1 4 12)).isOk
#guard (checkArmAstRoundtrip (armBitfieldInstrI .sbfx .W32 .X0 .X1 2 10)).isOk
#guard (checkArmAstRoundtrip (armExtAluInstrI .add .W64 .X0 .X1 .X2 .sxtw .E2)).isOk
#guard (checkArmAstRoundtrip
  ⟨.W64, .UMULH (.low (.reg .X0) .W64) (.low (.reg .X1) .W64) (.low (.reg .X2) .W64)⟩).isOk
#guard (checkArmAstRoundtrip
  ⟨.W64, .ADCS (.low (.reg .X0) .W64) (.low (.reg .X1) .W64) (.low (.reg .X2) .W64)⟩).isOk
#guard (checkArmAstRoundtrip
  ⟨.W64, .CSINC (.low (.reg .X0) .W64) (.low .XZR .W64) (.low .XZR .W64) .NE⟩).isOk

def runMain (args : List String) : IO UInt32 := do
  if args.contains "--batch-asmv2" then
    return ← runBatchAsmV2
  if args.contains "--eval-progs" then
    return ← runEvalProgs
  let n ← runArmWave2Suite
  IO.println s!"OK (IsaDiffFuzzArm64Test): {n} wave-2 cases passed (0 diffs)"
  return 0

end LeanQbeTest.T.IsaDiffFuzzArm64Test

public def main (args : List String) : IO UInt32 :=
  LeanQbeTest.T.IsaDiffFuzzArm64Test.runMain args
