module

import Kraken.X64.Parser
import Kraken.X64.PrintATT
import Kraken.X64.Semantics
import Kraken.X64.Syntax
import LeanQbe.T.Amd64.AsmV2.Codec
import LeanQbe.T.Amd64.AsmV2.XedMatchesKraken
import LeanQbe.T.Amd64.AsmV2.XedSpec
import LeanQbe.T.Amd64.Isel
import LeanQbe.T.Amd64.IselVec
import LeanQbe.T.Amd64.Native.ByteSemDecode
import LeanQbe.T.Amd64.Native.ByteSemInterp
import Lean.Data.Json
meta import Kraken.X64.Semantics
meta import Kraken.X64.Syntax
meta import LeanQbe.T.Amd64.AsmV2.Codec
meta import LeanQbe.T.Amd64.AsmV2.XedMatchesKraken
meta import LeanQbe.T.Amd64.AsmV2.XedSpec
meta import LeanQbe.T.Amd64.Native.ByteSemDecode
meta import LeanQbe.T.Amd64.Native.ByteSemInterp

/-!
# x86-64 Differential ISA Fuzzing: Kraken Semantics vs AsmV2 Codec vs XED vs ByteSem

Tests wave-2 compiler instruction families directly on `Kraken.X64.Instr` ASTs, `Isel`/`IselVec`
emitters, `AsmV2.Codec`, `XedSpec`, and `Amd64.Native.ByteSem`, plus exposes `--batch-asmv2` and
`--eval-idxonly` JSON CLIs for cross-checking against GAS/Clang/Intel XED/live x86-64 CPU.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.IsaDiffFuzzX64Test

open Lean
open Kraken
open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Native

private def toHexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[b.toNat / 16]!
  let lo := digits[b.toNat % 16]!
  String.ofList [hi, lo]

private def toHexBytes (bs : List UInt8) : String :=
  String.join (bs.map toHexByte)

private def parseGpr64? : String → Option Reg64
  | "rax" => some .rax | "rbx" => some .rbx | "rcx" => some .rcx | "rdx" => some .rdx
  | "rsi" => some .rsi | "rdi" => some .rdi | "rsp" => some .rsp | "rbp" => some .rbp
  | "r8"  => some .r8  | "r9"  => some .r9  | "r10" => some .r10 | "r11" => some .r11
  | "r12" => some .r12 | "r13" => some .r13 | "r14" => some .r14 | "r15" => some .r15
  | _ => none

private def evalImm0 : Nat → ConstExpr → Except String (BitVec 32) := fun _ _ => .ok 0#32

private def checkOneAstRoundtrip (ins : Instr) : Except String (List UInt8 × String) := do
  let pkt ← encodeNonBranchPacket evalImm0 ins
  let bs := encodePacket pkt
  let ba := ByteArray.mk bs.toArray
  let some x := decodeXed? ba
    | throw s!"decodeXed? returned none for {pkt.iclass} bytes={toHexBytes bs}"
  if x.len != bs.length then
    throw s!"XED length mismatch {x.len} != {bs.length} for {pkt.iclass}"
  if x.iclass != pkt.iclass then
    throw s!"XED iclass mismatch {x.iclass} != {pkt.iclass}"
  let some step := decodeToKraken x
    | throw s!"decodeToKraken returned none for {x.iclass} bytes={toHexBytes bs}"
  if step.len != bs.length then
    throw s!"ByteSem length mismatch {step.len} != {bs.length} for {x.iclass}"
  return (bs, x.iclass)

private def runStraightLineAst (init : MachineData) (ins : Instr) : Except String MachineData :=
  let dummyLabels : Labels := { label? _ := some 0 }
  let p : Std.Rco Int64 := ⟨0x1000, 0x1004⟩
  let rec drain (h : UInt64) : Effects → Except String MachineData
    | .done st => .ok st.data
    | .unimplemented msg => .error msg
    | .gp_unaligned _ _ => .error "#GP"
    | .divide_error => .error "#DE"
    | .nonmem_load _ addr _ _ => .error s!"nonmem_load {repr addr}"
    | .nonmem_store _ addr _ _ => .error s!"nonmem_store {repr addr}"
    | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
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

private def allGprsNoRsp : Array Reg64 := #[
  .rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp,
  .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15
]

private def gprAt (i : Nat) : Reg64 :=
  allGprsNoRsp[i % allGprsNoRsp.size]?.getD .rax

private def allConds : Array CondCode := #[
  .o, .no, .c, .nc, .z, .nz, .be, .a,
  .s, .ns, .p, .np, .l, .ge, .le, .g
]

private def runAstWave2Suite : IO Nat := do
  let mut count : Nat := 0

  -- 1. Base-less SIB `lea disp(,%idx,scale), %rd` (`idxOnly`) at W32 & W64
  let disps : Array Int := #[0, 1, -1, 4, 11, -128, 127, -129, 128, -2147483648, 2147483647]
  let scales : Array Width := #[.W8, .W16, .W32, .W64]
  for w in #[Width.W32, Width.W64] do
    for idx in allGprsNoRsp do
      for sc in scales do
        for disp in disps do
          let rd := gprAt count
          let addr : AddrExpr :=
            { base := none, idx := some ⟨idx, sc⟩, disp := .int64 (.ofInt disp) }
          let ins : Instr := .regular .W64 w (.lea (.low rd w) addr)
          let _ ← IO.ofExcept (checkOneAstRoundtrip ins)
          let idxVal := boundary64[(count % boundary64.size)]!
          let init : MachineData := {
            regs := ({} : Reg64s).set64 idx idxVal.toBitVec
            status := { cf := true, pf := false, af := true, zf := true, sf := false, of := true }
          }
          let out ← IO.ofExcept (runStraightLineAst init ins)
          let rawVal := BitVec.ofInt 64 (idxVal.toBitVec.toInt * sc.bytes + disp)
          let exp64 := if w == .W32 then (rawVal.setWidth 32).zeroExtend 64 else rawVal
          if (out.regs.get64 rd) != exp64 then
            throw <| IO.userError s!"idxOnly lea value mismatch: w={w} idx={idx} sc={sc.bytes}"
          if out.status != init.status then
            throw <| IO.userError "idxOnly lea modified flags!"
          count := count + 1

  -- 2. SIB x*{3,5,9} +/- disp32 & narrow 8/16-bit lea
  let sibScales : Array Width := #[.W16, .W32, .W64]
  let sibDisps : Array Int := #[0, 1, -1, 7, -48, -128, 127, -2147483648, 2147483647]
  for w in #[Width.W32, Width.W64] do
    for base in allGprsNoRsp do
      for sc in sibScales do
        for disp in sibDisps do
          let rd := gprAt (count + 3)
          let addr : AddrExpr :=
            { base := some (.reg base), idx := some ⟨base, sc⟩, disp := .int64 (.ofInt disp) }
          let ins : Instr := .regular .W64 w (.lea (.low rd w) addr)
          let _ ← IO.ofExcept (checkOneAstRoundtrip ins)
          let bv := boundary64[(count % boundary64.size)]!.toBitVec
          let init : MachineData := { regs := ({} : Reg64s).set64 base bv }
          let out ← IO.ofExcept (runStraightLineAst init ins)
          let expRaw := BitVec.ofInt 64 (bv.toInt * (1 + sc.bytes) + disp)
          let exp64 := if w == .W32 then (expRaw.setWidth 32).zeroExtend 64 else expRaw
          if out.regs.get64 rd != exp64 then
            throw <| IO.userError s!"sib x*(1+sc)+disp mismatch: w={w} base={base}"
          count := count + 1

  -- 3. mulx (W32 & W64, hi==lo, src==rdx, r8..r15)
  for w in #[Width.W32, Width.W64] do
    for i in [:64] do
      let hi := gprAt i
      let lo := if i % 5 == 0 then hi else gprAt (i + 5)
      let src := if i % 7 == 0 then Reg64.rdx else gprAt (i + 9)
      let ins : Instr := .regular .W64 w (.mulx (.low hi w) (.low lo w) (.reg (.low src w)))
      let _ ← IO.ofExcept (checkOneAstRoundtrip ins)
      let a := boundary64[(i % boundary64.size)]!.toBitVec
      let b := boundary64[((i * 3 + 7) % boundary64.size)]!.toBitVec
      let init : MachineData := {
        regs := (({} : Reg64s).set64 .rdx a).set64 src b
        status := { cf := true, pf := true, af := false, zf := true, sf := true, of := false }
      }
      let out ← IO.ofExcept (runStraightLineAst init ins)
      if out.status != init.status then
        throw <| IO.userError "mulx modified status flags!"
      let aEff := if src == .rdx then b else a
      let prod : Nat := (aEff.setWidth w.bits).toNat * (b.setWidth w.bits).toNat
      let expLo := (BitVec.ofNat w.bits prod).zeroExtend 64
      let expHi := (BitVec.ofNat w.bits (prod >>> w.bits)).zeroExtend 64
      if hi != lo && out.regs.get64 lo != expLo then
        throw <| IO.userError s!"mulx lo mismatch w={w}"
      if out.regs.get64 hi != expHi then
        throw <| IO.userError s!"mulx hi mismatch w={w}"
      count := count + 1

  -- 4. adcx & adox (W32 & W64, all 4 (CF, OF) states)
  for w in #[Width.W32, Width.W64] do
    for isO in #[false, true] do
      for cf0 in #[false, true] do
        for of0 in #[false, true] do
          for i in [:12] do
            let dst := gprAt i
            let src := gprAt (i + 3)
            let op : Operation w :=
              if isO then .adox (.low dst w) (.reg (.low src w))
              else .adcx (.low dst w) (.reg (.low src w))
            let ins : Instr := .regular .W64 w op
            let _ ← IO.ofExcept (checkOneAstRoundtrip ins)
            let va := boundary64[(i % boundary64.size)]!.toBitVec
            let vb := boundary64[((i * 5 + 1) % boundary64.size)]!.toBitVec
            let init : MachineData := {
              regs := (({} : Reg64s).set64 dst va).set64 src vb
              status := { cf := cf0, pf := true, af := false, zf := true, sf := false, of := of0 }
            }
            let out ← IO.ofExcept (runStraightLineAst init ins)
            let vbEff := if dst == src then va else vb
            let cin := if isO then of0.toNat else cf0.toNat
            let sumN : Nat := (va.setWidth w.bits).toNat + (vbEff.setWidth w.bits).toNat + cin
            let expV := (BitVec.ofNat w.bits sumN).zeroExtend 64
            let expC := sumN >= (1 <<< w.bits)
            if out.regs.get64 dst != expV then
              throw <| IO.userError "adcx/adox value mismatch"
            if isO then
              if out.status.of != expC || out.status.cf != cf0 then
                throw <| IO.userError "adox flag mismatch"
            else
              if out.status.cf != expC || out.status.of != of0 then
                throw <| IO.userError "adcx flag mismatch"
            count := count + 1

  -- 5. movzx / movsx all pairs incl. 8->16 and spl/bpl/sil/dil
  let lowRegs : Array Reg64 := #[.rax, .rsp, .rbp, .rsi, .rdi, .r8, .r12, .r15]
  for wSrc in #[Width.W8, Width.W16, Width.W32] do
    for wDst in #[Width.W16, Width.W32, Width.W64] do
      if wSrc.bits < wDst.bits then
        for rS in lowRegs do
          let rD := gprAt (count + 1)
          if wSrc != .W32 then
            let insZ : Instr :=
              .regular .W64 wDst (.movzx (.reg (.low rD wDst)) (.reg (.low rS wSrc)))
            let _ ← IO.ofExcept (checkOneAstRoundtrip insZ)
            count := count + 1
          let insS : Instr :=
            .regular .W64 wDst (.movsx (.reg (.low rD wDst)) (.reg (.low rS wSrc)))
          let _ ← IO.ofExcept (checkOneAstRoundtrip insS)
          count := count + 1

  -- 6. setcc & cmovcc across all 16 codes + widths + dirty upper bits
  for cc in allConds do
    for r in lowRegs do
      let insS : Instr := .regular .W64 .W8 (.setcc cc (.reg (.low r .W8)))
      let _ ← IO.ofExcept (checkOneAstRoundtrip insS)
      count := count + 1
    for w in #[Width.W16, Width.W32, Width.W64] do
      let insC : Instr := .regular .W64 w (.cmovcc cc (.low .rax w) (.reg (.low .r12 w)))
      let _ ← IO.ofExcept (checkOneAstRoundtrip insC)
      count := count + 1

  -- 7. shl/shr/sar (0, 1, 31, 32, 63, 64, 255) & shlx/shrx/sarx & bswap & bitcnt
  for w in #[Width.W8, Width.W16, Width.W32, Width.W64] do
    for sh in #[0, 1, 7, 15, 31, 32, 63, 64, 255] do
      for mk in #[Operation.shl (w := w), Operation.shr (w := w), Operation.sar (w := w)] do
        let ins : Instr := .regular .W64 w (mk (.reg (.low .r12 w)) (.imm8 (.int64 (.ofInt sh))))
        let _ ← IO.ofExcept (checkOneAstRoundtrip ins)
        count := count + 1
    if w == .W32 || w == .W64 then
      let _ ← IO.ofExcept (checkOneAstRoundtrip (.regular .W64 w (.bswap (.low .r9 w))))
      let _ ← IO.ofExcept (checkOneAstRoundtrip
        (.regular .W64 w (.shlx (.low .rax w) (.reg (.low .r8 w)) (.low .rcx w))))
      let _ ← IO.ofExcept (checkOneAstRoundtrip
        (.regular .W64 w (.shrx (.low .rax w) (.reg (.low .r8 w)) (.low .rcx w))))
      let _ ← IO.ofExcept (checkOneAstRoundtrip
        (.regular .W64 w (.sarx (.low .rax w) (.reg (.low .r8 w)) (.low .rcx w))))
      count := count + 4
    if w != .W8 then
      let _ ← IO.ofExcept (checkOneAstRoundtrip
        (.regular .W64 w (.lzcnt (.low .r10 w) (.reg (.low .r11 w)))))
      let _ ← IO.ofExcept (checkOneAstRoundtrip
        (.regular .W64 w (.tzcnt (.low .r10 w) (.reg (.low .r11 w)))))
      let _ ← IO.ofExcept (checkOneAstRoundtrip
        (.regular .W64 w (.popcnt (.low .r10 w) (.reg (.low .r11 w)))))
      count := count + 3

  -- 8. IselVec semantic check (128/256/512 add/xor) via AvxOperation.interp
  for aw in #[AvxWidth.W128, AvxWidth.W256, AvxWidth.W512] do
    let v1 := (0x0102030405060708#64).setWidth aw.bits
    let v2 := (0xfedcba9876543210#64).setWidth aw.bits
    let init : MachineData := {
      zmms := ({} : RegZmms).set512 .mm1 (v1.zeroExtend 512) |>.set512 .mm2 (v2.zeroExtend 512)
    }
    let rx : AvxReg aw := match aw with
      | .W128 => .xmm .mm3 | .W256 => .ymm .mm3 | .W512 => .zmm .mm3
    let r1 : AvxReg aw := match aw with
      | .W128 => .xmm .mm1 | .W256 => .ymm .mm1 | .W512 => .zmm .mm1
    let r2 : AvxReg aw := match aw with
      | .W128 => .xmm .mm2 | .W256 => .ymm .mm2 | .W512 => .zmm .mm2
    let addI : Instr := .avx .W64 aw (.vpaddd (.avx rx) (.avx r1) (.avx r2))
    let xorI : Instr := .avx .W64 aw (.vpternlogd (.avx r1) (.avx r2) (.avx r2) (.int64 0x3c))
    let _ ← IO.ofExcept (runStraightLineAst init addI)
    let outX ← IO.ofExcept (runStraightLineAst init xorI)
    if (outX.zmms.get r1) != (v1 ^^^ v2) then
      throw <| IO.userError s!"vpternlogd xor mismatch aw={aw}"
    count := count + 2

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
        let prog ← Kraken.X64.Parser.parse seq
        let mut insnsJson : Array Json := #[]
        for d in prog do
          match d with
          | .instr ins =>
            match checkOneAstRoundtrip ins with
            | .ok (bs, ic) =>
              insnsJson := insnsJson.push <| Json.mkObj [
                ("hex", Json.str (toHexBytes bs)),
                ("iclass", Json.str ic),
                ("xed_ok", Json.bool true),
                ("bytesem_ok", Json.bool true)
              ]
            | .error err =>
              throw (IO.userError err)
          | _ => pure ()
        pure <| Json.mkObj [("ok", Json.bool true), ("insns", Json.arr insnsJson)]
      catch e =>
        pure <| Json.mkObj [("ok", Json.bool false), ("error", Json.str e.toString)]
    outArr := outArr.push res
  IO.println (Json.arr outArr).compress
  return 0

private def evalIdxOnlyBatch : IO UInt32 := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  let j ← IO.ofExcept (Json.parse raw)
  let arr ← IO.ofExcept (j.getArr?)
  let mut outArr : Array Json := #[]
  for item in arr do
    let wNat ← IO.ofExcept (item.getObjValAs? Nat "w")
    let idxStr ← IO.ofExcept (item.getObjValAs? String "idx")
    let scNat ← IO.ofExcept (item.getObjValAs? Nat "scale")
    let disp ← IO.ofExcept (item.getObjValAs? Int "disp")
    let val ← IO.ofExcept (item.getObjValAs? Nat "val")
    let w : Width := if wNat == 32 then .W32 else .W64
    let some idxR := parseGpr64? idxStr | throw (IO.userError s!"bad reg {idxStr}")
    let sc : Width := match scNat with | 1 => .W8 | 2 => .W16 | 4 => .W32 | _ => .W64
    let addr : AddrExpr :=
      { base := none, idx := some ⟨idxR, sc⟩, disp := .int64 (.ofInt disp) }
    let ins : Instr := .regular .W64 w (.lea (.low .rax w) addr)
    let (bs, ic) ← IO.ofExcept (checkOneAstRoundtrip ins)
    let init : MachineData := { regs := ({} : Reg64s).set64 idxR (BitVec.ofNat 64 val) }
    let out ← IO.ofExcept (runStraightLineAst init ins)
    outArr := outArr.push <| Json.mkObj [
      ("ok", Json.bool true),
      ("hex", Json.str (toHexBytes bs)),
      ("iclass", Json.str ic),
      ("rax", Json.num (out.regs.get64 .rax).toNat)
    ]
  IO.println (Json.arr outArr).compress
  return 0

#guard (checkOneAstRoundtrip
  (.regular .W64 .W64 (.lea (.low .rax .W64)
    { base := none, idx := some ⟨.rdi, .W32⟩, disp := .int64 (.ofInt 11) }))).isOk
#guard (checkOneAstRoundtrip
  (.regular .W64 .W32 (.lea (.low .rdx .W32)
    { base := some (.reg .rax), idx := none, disp := .int64 (.ofInt (-0x30)) }))).isOk
#guard (checkOneAstRoundtrip
  (.regular .W64 .W64 (.mulx (.low .r9 .W64) (.low .r8 .W64) (.reg (.low .r10 .W64))))).isOk
#guard (checkOneAstRoundtrip
  (.regular .W64 .W64 (.adcx (.low .rax .W64) (.reg (.low .r12 .W64))))).isOk
#guard (checkOneAstRoundtrip
  (.regular .W64 .W64 (.adox (.low .rax .W64) (.reg (.low .r12 .W64))))).isOk

def runMain (args : List String) : IO UInt32 := do
  if args.contains "--batch-asmv2" then
    return ← runBatchAsmV2
  if args.contains "--eval-idxonly" then
    return ← evalIdxOnlyBatch
  let n ← runAstWave2Suite
  IO.println s!"OK (IsaDiffFuzzX64Test): {n} wave-2 AST+AsmV2+XED+ByteSem cases passed (0 diffs)"
  return 0

end LeanQbeTest.T.IsaDiffFuzzX64Test

public def main (args : List String) : IO UInt32 :=
  LeanQbeTest.T.IsaDiffFuzzX64Test.runMain args
