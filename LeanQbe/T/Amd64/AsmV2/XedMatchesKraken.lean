module

public import Kraken.X64.Syntax
public import LeanQbe.T.Amd64.AsmV2.XedSpec

/-!
# Trusted Bridge: `XedDecodedInst` ↔ `Kraken.X64.Instr` (`XedMatchesKraken`)

Concise, human-auditable specification relating `XedSpec.XedDecodes` directly to
`Kraken.X64.Instr` at runtime address `pc`, byte length `sz`, and label environment `labels`
(without any intermediate `ResolvedInstr` AST hop).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken

/-! ## 1. Helper Predicates & ConstExpr Evaluation -/

@[expose] def evalConstInt : ConstExpr → Except String Int
  | .int64 i => .ok i.toInt
  | .add a b => do .ok ((← evalConstInt a) + (← evalConstInt b))
  | .sub a b => do .ok ((← evalConstInt a) - (← evalConstInt b))
  | _ => .error "expected constant integer expression"

@[expose] def extractRelLabel? : ConstExpr → Option String
  | .label l => some l
  | .sub (.label l) .after_current_instruction => some l
  | _ => none

@[expose] def reg64Index : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3
  | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8  => 8 | .r9  => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

@[expose] def regName (w : Width) (r : Reg64) : String :=
  let idx := reg64Index r
  match w with
  | .W8 => gpr8RexNames.getD idx "AL"
  | .W16 => gpr16Names.getD idx "AX"
  | .W32 => gpr32Names.getD idx "EAX"
  | .W64 => gpr64Names.getD idx "RAX"

@[expose] def condIclass : CondCode → String
  | .o => "O" | .no => "NO" | .c => "B" | .nc => "NB"
  | .z => "Z" | .nz => "NZ" | .be => "BE" | .a => "NBE"
  | .s => "S" | .ns => "NS" | .p => "P" | .np => "NP"
  | .l => "L" | .ge => "NL" | .le => "LE" | .g => "NLE"

@[expose] def xedRegMatches {w : Width} (r : Reg w) (nm : String) : Prop :=
  ∃ r64 : Reg64, r = .low r64 w ∧ nm = regName w r64

@[expose] def xedDispMatches (c : ConstExpr) (disp dispWidth : Nat) : Prop :=
  ∃ v : Int, evalConstInt c = .ok v ∧
    ((dispWidth = 0 ∧ v = 0) ∨
     (dispWidth = 8 ∧ (BitVec.ofNat 8 disp).signExtend 64 = BitVec.ofInt 64 v) ∨
     (dispWidth = 32 ∧ (BitVec.ofNat 32 disp).signExtend 64 = BitVec.ofInt 64 v))

@[expose] def xedMemMatches (a : AddrExpr) (m : XedMem)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match a.base, a.idx with
  | some .rip, none =>
    m.base? = some "RIP" ∧ m.index? = none ∧ m.scale = 1 ∧ m.dispWidth = 32 ∧
    let d32 := BitVec.ofNat 32 m.disp
    match extractRelLabel? a.disp with
    | some sym => pc + Int64.ofNat sz + Int64.ofBitVec (d32.signExtend 64) = labels sym
    | none => ∃ v : Int, evalConstInt a.disp = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v
  | some (.reg rb), idx? =>
    m.base? = some (regName .W64 rb) ∧
    m.index? = idx?.map (fun i => regName .W64 i.reg) ∧
    m.scale = (match idx? with | some i => i.scale.bytes | none => 1) ∧
    (∀ i, idx? = some i → i.reg ≠ .rsp) ∧
    xedDispMatches a.disp m.disp m.dispWidth
  | none, some i =>
    m.base? = none ∧
    m.index? = some (regName .W64 i.reg) ∧
    m.scale = i.scale.bytes ∧
    i.reg ≠ .rsp ∧
    m.dispWidth = 32 ∧
    (∃ v : Int, evalConstInt a.disp = .ok v ∧
      (BitVec.ofNat 32 m.disp).signExtend 64 = BitVec.ofInt 64 v)
  | none, none => False
  | some .rip, some _ => False

@[expose] def xedRmMatches {w : Width} (rm : RegOrMem w) (op : XedDecOp)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match rm with
  | .reg r => ∃ nm, op.reg? = some nm ∧ xedRegMatches r nm
  | .mem a => ∃ m, op.mem? = some m ∧ xedMemMatches a m pc sz labels

@[expose] def xedImmMatches (w : Width) (immWidth immVal : Nat) (c : ConstExpr) : Prop :=
  ∃ v : Int, evalConstInt c = .ok v ∧
    ((immWidth = 8 ∧ (BitVec.ofNat 8 immVal).signExtend w.bits = BitVec.ofInt w.bits v) ∨
     (immWidth = w.bits ∧ BitVec.ofNat w.bits immVal = BitVec.ofInt w.bits v) ∨
     (w = .W64 ∧ immWidth = 32 ∧
       (BitVec.ofNat 32 immVal).signExtend 64 = BitVec.ofInt 64 v))

@[expose] def xedOpdMatches {w : Width} (opd : Operand w) (op : XedDecOp)
    (immWidth : Nat) (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match opd with
  | .regOrMem rm => xedRmMatches rm op pc sz labels
  | .imm c => ∃ iv, op.imm? = some iv ∧ xedImmMatches w immWidth iv c

@[expose] def xedShiftMatches (cnt : ShiftCountExpr) (op : XedDecOp) : Prop :=
  match cnt with
  | .cl => op.reg? = some "CL"
  | .imm8 c => ∃ n : Int, evalConstInt c = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ op.imm? = some n.toNat

@[expose] def xedRelMatches (c : ConstExpr) (op : XedDecOp) (dispWidth : Nat)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  op.lhs = "RELBR" ∧ (dispWidth = 8 ∨ dispWidth = 32) ∧
  ∃ disp : Nat, op.imm? = some disp ∧
    let ext := (BitVec.ofNat dispWidth disp).signExtend 64
    match extractRelLabel? c with
    | some sym => pc + Int64.ofNat sz + Int64.ofBitVec ext = labels sym
    | none => ∃ v : Int, evalConstInt c = .ok v ∧ ext = BitVec.ofInt 64 v

/-! ## 2. Direct `XedMatchesKraken` Specification -/

/-- Direct trusted relation stating that decoded XED instruction `x` matches `Kraken.X64.Instr`
`inst` at `(pc, sz, labels)`. -/
@[expose] def XedMatchesKraken (x : XedDecodedInst) (inst : Instr)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  let ops := x.ops.filter (fun o => o.vis != "SUPP")
  let iw := x.env.get "IMM_WIDTH"
  let dw := x.env.get "DISP_WIDTH"
  x.len = sz ∧
  match inst with
  | .regular .W64 w op =>
    match op with
    | .add d s | .or d s | .adc d s | .sbb d s | .and d s | .sub d s | .xor d s | .cmp d s =>
      let ic := match op with
        | .add .. => "ADD" | .or .. => "OR" | .adc .. => "ADC" | .sbb .. => "SBB"
        | .and .. => "AND" | .sub .. => "SUB" | .xor .. => "XOR" | _ => "CMP"
      x.iclass = ic ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches d o0 pc sz labels ∧ xedOpdMatches s o1 iw pc sz labels
    | .not d | .neg d | .mul d | .imul1 d | .div d | .idiv d =>
      let ic := match op with
        | .not .. => "NOT" | .neg .. => "NEG" | .mul .. => "MUL"
        | .imul1 .. => "IMUL" | .div .. => "DIV" | _ => "IDIV"
      x.iclass = ic ∧
      ∃ o0, ops = [o0] ∧ xedRmMatches d o0 pc sz labels
    | .inc d | .dec d =>
      let ic := match op with | .inc .. => "INC" | _ => "DEC"
      x.iclass = ic ∧ ∃ o0, ops = [o0] ∧ xedRmMatches d o0 pc sz labels
    | .rol d cnt | .ror d cnt | .shl d cnt | .shr d cnt | .sar d cnt =>
      let ic := match op with
        | .rol .. => "ROL" | .ror .. => "ROR" | .shl .. => "SHL"
        | .shr .. => "SHR" | _ => "SAR"
      x.iclass = ic ∧
      ∃ o0 o1, ops = [o0, o1] ∧ xedRmMatches d o0 pc sz labels ∧ xedShiftMatches cnt o1
    | .shld d s cnt | .shrd d s cnt =>
      let ic := match op with | .shld .. => "SHLD" | _ => "SHRD"
      w ≠ .W8 ∧ x.iclass = ic ∧
      ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
        xedRmMatches d o0 pc sz labels ∧
        (∃ nm, o1.reg? = some nm ∧ xedRegMatches s nm) ∧
        xedShiftMatches cnt o2
    | .shlx d s1 s2 | .sarx d s1 s2 | .shrx d s1 s2 =>
      let ic := match op with | .shlx .. => "SHLX" | .sarx .. => "SARX" | _ => "SHRX"
      (w = .W32 ∨ w = .W64) ∧ x.iclass = ic ∧
      ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedRmMatches s1 o1 pc sz labels ∧
        (∃ nm, o2.reg? = some nm ∧ xedRegMatches s2 nm)
    | .popcnt d s | .tzcnt d s | .lzcnt d s =>
      let ic := match op with
        | .popcnt .. => "POPCNT" | .tzcnt .. => "TZCNT" | _ => "LZCNT"
      w ≠ .W8 ∧ x.iclass = ic ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧ xedRmMatches s o1 pc sz labels
    | .adcx d s | .adox d s =>
      let ic := match op with | .adcx .. => "ADCX" | _ => "ADOX"
      (w = .W32 ∨ w = .W64) ∧ x.iclass = ic ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧ xedRmMatches s o1 pc sz labels
    | .mov d s =>
      x.iclass = "MOV" ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches d o0 pc sz labels ∧ xedOpdMatches s o1 iw pc sz labels
    | .movsx (w' := wSrc) d s =>
      ((wSrc = .W8 ∧ w ≠ .W8) ∨
       (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) ∨
       (wSrc = .W32 ∧ w = .W64)) ∧
      x.iclass = (if wSrc == .W32 then "MOVSXD" else "MOVSX") ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches d o0 pc sz labels ∧ (match d with | .reg _ => True | .mem _ => False) ∧
        xedRmMatches s o1 pc sz labels
    | .movzx (w' := wSrc) d s =>
      ((wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64))) ∧
      x.iclass = "MOVZX" ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches d o0 pc sz labels ∧ (match d with | .reg _ => True | .mem _ => False) ∧
        xedRmMatches s o1 pc sz labels
    | .setcc cc d =>
      w = .W8 ∧ x.iclass = "SET" ++ condIclass cc ∧
      ∃ o0, ops = [o0] ∧ xedRmMatches d o0 pc sz labels
    | .cmovcc cc d s =>
      w ≠ .W8 ∧ x.iclass = "CMOV" ++ condIclass cc ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧ xedRmMatches s o1 pc sz labels
    | .lea d a =>
      w ≠ .W8 ∧ x.iclass = "LEA" ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        (∃ m, o1.mem? = some m ∧ xedMemMatches a m pc sz labels)
    | .test a b =>
      x.iclass = "TEST" ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches a o0 pc sz labels ∧ xedOpdMatches b o1 iw pc sz labels
    | .imul none (.reg d) s2 =>
      w ≠ .W8 ∧ x.iclass = "IMUL" ∧
      (match s2 with
      | .regOrMem rm =>
        ∃ o0 o1, ops = [o0, o1] ∧
          (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧ xedRmMatches rm o1 pc sz labels
      | .imm c =>
        ∃ o0 o1 o2 iv, ops = [o0, o1, o2] ∧
          (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
          (∃ nm, o1.reg? = some nm ∧ xedRegMatches d nm) ∧
          o2.imm? = some iv ∧ xedImmMatches w iw iv c)
    | .bswap d =>
      (w = .W32 ∨ w = .W64) ∧ x.iclass = "BSWAP" ∧
      ∃ o0, ops = [o0] ∧ (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm)
    | .rorx d s c =>
      (w = .W32 ∨ w = .W64) ∧ x.iclass = "RORX" ∧
      ∃ o0 o1 o2 n, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedRmMatches s o1 pc sz labels ∧
        evalConstInt c = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat
    | .mulx hi lo s =>
      (w = .W32 ∨ w = .W64) ∧ x.iclass = "MULX" ∧
      ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches hi nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedRegMatches lo nm) ∧
        xedRmMatches s o2 pc sz labels
    | .jcc cc l =>
      w = .W64 ∧ x.iclass = "J" ++ condIclass cc ∧
      ∃ o0, ops = [o0] ∧ xedRelMatches (.label l) o0 dw pc sz labels
    | .jmp (.rel c) =>
      w = .W64 ∧ x.iclass = "JMP" ∧
      ∃ o0, ops = [o0] ∧ xedRelMatches c o0 dw pc sz labels
    | .jmp (.reg r) =>
      w = .W64 ∧ x.iclass = "JMP" ∧
      ∃ o0 nm, ops = [o0] ∧ o0.reg? = some nm ∧ xedRegMatches r nm
    | .jmp (.mem a) =>
      w = .W64 ∧ x.iclass = "JMP" ∧
      ∃ o0 m, ops = [o0] ∧ o0.mem? = some m ∧ xedMemMatches a m pc sz labels
    | .call (.rel c) =>
      w = .W64 ∧ x.iclass = "CALL_NEAR" ∧ dw = 32 ∧
      ∃ o0, ops = [o0] ∧ xedRelMatches c o0 dw pc sz labels
    | .call (.reg r) =>
      w = .W64 ∧ x.iclass = "CALL_NEAR" ∧
      ∃ o0 nm, ops = [o0] ∧ o0.reg? = some nm ∧ xedRegMatches r nm
    | .call (.mem a) =>
      w = .W64 ∧ x.iclass = "CALL_NEAR" ∧
      ∃ o0 m, ops = [o0] ∧ o0.mem? = some m ∧ xedMemMatches a m pc sz labels
    | .push (.regOrMem (.reg r)) =>
      w = .W64 ∧ x.iclass = "PUSH" ∧
      ∃ o0 nm, ops = [o0] ∧ o0.reg? = some nm ∧ xedRegMatches r nm
    | .pop (.reg r) =>
      w = .W64 ∧ x.iclass = "POP" ∧
      ∃ o0 nm, ops = [o0] ∧ o0.reg? = some nm ∧ xedRegMatches r nm
    | .ret => w = .W64 ∧ x.iclass = "RET_NEAR" ∧ ops = []
    | _ => False
  | _ => False

/-- Combined `DecodeRel` for `CodeBlobRefinesProg`: bytes decode under verbatim XED (`XedDecodes`)
to an instruction `x` matching `Kraken.X64.Instr` (`XedMatchesKraken`). -/
@[expose] def XedKrakenDecodeRel (bs : List UInt8) (sz : Nat) (inst : Instr)
    (pc : Int64) (labels : Kraken.Label → Int64) : Prop :=
  ∃ x : XedDecodedInst,
    XedDecodes (ByteArray.mk bs.toArray) x ∧ XedMatchesKraken x inst pc sz labels

end LeanQbe.T.Amd64.AsmV2
