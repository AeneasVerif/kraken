module

public import Kraken.X64.Syntax
public import LeanQbe.T.Amd64.AsmV2.XedSpec

/-!
# Trusted Bridge: `XedDecodedInst` ↔ `Kraken.X64.Instr` (`XedMatchesKraken`)

Concise, human-auditable specification relating `XedSpec.XedDecodes` directly to
`Kraken.X64.Instr` at runtime address `pc`, byte length `sz`, and label environment `labels`
(without any intermediate `ResolvedInstr` AST hop).

Target CPUID assumption (inherited from `XedSpec.evalSpinePrefix`): 64-bit long mode with
`CPUID.80000001H:ECX.LZCNT[bit 5] = 1` (`ABM`/`LZCNT`) and
`CPUID.(EAX=07H,ECX=0):EBX.BMI1[bit 3] = 1` (`TZCNT`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64

/-- Map a `1..9`-byte multi-byte NOP length to `(addrW, opW)` on `.regular addrW opW .nop`. -/
@[expose] def nopWidths : Nat → Width × Width
  | 1 => (.W64, .W64)
  | 2 => (.W64, .W16)
  | 3 => (.W64, .W32)
  | 4 => (.W64, .W8)
  | 5 => (.W32, .W64)
  | 6 => (.W32, .W32)
  | 7 => (.W32, .W16)
  | 8 => (.W32, .W8)
  | 9 => (.W16, .W64)
  | _ => (.W64, .W64)

/-- Recover the `1..9`-byte NOP length tag from `(addrW, opW)` on `.regular addrW opW .nop`. -/
@[expose] def nopLen? : Width → Width → Option Nat
  | .W64, .W64 => some 1
  | .W64, .W16 => some 2
  | .W64, .W32 => some 3
  | .W64, .W8  => some 4
  | .W32, .W64 => some 5
  | .W32, .W32 => some 6
  | .W32, .W16 => some 7
  | .W32, .W8  => some 8
  | .W16, .W64 => some 9
  | _, _ => none


/-! ## 1. Helper Predicates & ConstExpr Evaluation -/

@[expose] def evalConstInt : ConstExpr → Except String Int
  | .int64 i => .ok i.toInt
  | .add a b => do .ok ((← evalConstInt a) + (← evalConstInt b))
  | .sub a b => do .ok ((← evalConstInt a) - (← evalConstInt b))
  | _ => .error "expected constant integer expression"

@[expose] def extractRelLabel? : ConstExpr → Option String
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

/-- Architectural 0..31 index of an x86-64 vector register `RegMm` (AVX/VEX uses `0..15`). -/
@[expose] def regMmIndex : RegMm → Nat
  | .mm0  => 0  | .mm1  => 1  | .mm2  => 2  | .mm3  => 3
  | .mm4  => 4  | .mm5  => 5  | .mm6  => 6  | .mm7  => 7
  | .mm8  => 8  | .mm9  => 9  | .mm10 => 10 | .mm11 => 11
  | .mm12 => 12 | .mm13 => 13 | .mm14 => 14 | .mm15 => 15
  | .mm16 => 16 | .mm17 => 17 | .mm18 => 18 | .mm19 => 19
  | .mm20 => 20 | .mm21 => 21 | .mm22 => 22 | .mm23 => 23
  | .mm24 => 24 | .mm25 => 25 | .mm26 => 26 | .mm27 => 27
  | .mm28 => 28 | .mm29 => 29 | .mm30 => 30 | .mm31 => 31

/-- Intel XED register name for VEX-addressable 128-bit registers `XMM0..XMM15`
(prep for `.avx`/`f64` scalar `vmovq`/`vaddsd`..`vdivsd` emission lanes). -/
@[expose] def xmmRegName (r : RegMm) : Option String :=
  xmmNames[regMmIndex r]?

@[expose] def xedXmmRegMatches (r : RegMm) (nm : String) : Prop :=
  xmmRegName r = some nm

@[expose] def ymmRegName (r : RegMm) : Option String :=
  ymmNames[regMmIndex r]?

@[expose] def xedYmmRegMatches (r : RegMm) (nm : String) : Prop :=
  ymmRegName r = some nm

@[expose] def zmmRegName (r : RegMm) : Option String :=
  zmmNames[regMmIndex r]?

@[expose] def xedZmmRegMatches (r : RegMm) (nm : String) : Prop :=
  zmmRegName r = some nm

@[expose] def xedAvxRegMatches {w : AvxWidth} (reg : AvxReg w) (nm : String) : Prop :=
  match reg with
  | .xmm r => xedXmmRegMatches r nm
  | .ymm r => xedYmmRegMatches r nm
  | .zmm r => xedZmmRegMatches r nm

@[expose] def xedDispMatches (c : ConstExpr) (disp dispWidth : Nat)
    (dispScale : Nat := 1) : Prop :=
  ∃ v : Int, evalConstInt c = .ok v ∧
    ((dispWidth = 0 ∧ v = 0) ∨
     (dispWidth = 8 ∧
       (BitVec.ofNat 8 disp).signExtend 64 * BitVec.ofNat 64 dispScale = BitVec.ofInt 64 v) ∨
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
    xedDispMatches a.disp m.disp m.dispWidth m.dispScale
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

@[expose] def xedAvx128RmMatches (rm : AvxRegOrMem .W128) (op : XedDecOp)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match rm with
  | .avx (.xmm r) => ∃ nm, op.reg? = some nm ∧ xedXmmRegMatches r nm
  | .mem a => ∃ m, op.mem? = some m ∧ op.width = "ps" ∧ xedMemMatches a m pc sz labels

@[expose] def xedAvxRmMatches (memW : String) {w : AvxWidth} (rm : AvxRegOrMem w) (op : XedDecOp)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match rm with
  | .avx r => ∃ nm, op.reg? = some nm ∧ xedAvxRegMatches r nm
  | .mem a => ∃ m, op.mem? = some m ∧ op.width = memW ∧ xedMemMatches a m pc sz labels

@[expose] def xedMemWidthMatches (w : Width) (op : XedDecOp) (env : FieldEnv) : Prop :=
  match w with
  | .W8 => op.width = "b"
  | .W16 => op.width = "v" ∧ env.get "EOSZ" = 1
  | .W32 => op.width = "v" ∧ env.get "EOSZ" = 2
  | .W64 => op.width = "v" ∧ env.get "EOSZ" = 3

@[expose] def xedMemFixedWidthMatches (w : Width) (op : XedDecOp) (env : FieldEnv) : Prop :=
  match w with
  | .W32 => op.width = "d" ∧ env.get "REXW" = 0
  | .W64 => op.width = "q" ∧ env.get "EOSZ" = 3
  | _ => False

@[expose] def xedMemSrcWidthMatches (wSrc : Width) (op : XedDecOp) (env : FieldEnv) : Prop :=
  match wSrc with
  | .W8 => op.width = "b"
  | .W16 => op.width = "w"
  | .W32 => op.width = "d" ∧ env.get "EOSZ" = 3
  | .W64 => False

@[expose] def xedRmMatches {w : Width} (rm : RegOrMem w) (op : XedDecOp) (env : FieldEnv)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match rm with
  | .reg r => ∃ nm, op.reg? = some nm ∧ xedRegMatches r nm
  | .mem a =>
    ∃ m, op.mem? = some m ∧ xedMemMatches a m pc sz labels ∧ xedMemWidthMatches w op env

@[expose] def xedFixedRmMatches {w : Width} (rm : RegOrMem w) (op : XedDecOp) (env : FieldEnv)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match rm with
  | .reg r => ∃ nm, op.reg? = some nm ∧ xedRegMatches r nm
  | .mem a =>
    ∃ m, op.mem? = some m ∧ xedMemMatches a m pc sz labels ∧ xedMemFixedWidthMatches w op env

@[expose] def xedVexGprRmMatches {w : Width} (rm : RegOrMem w) (op : XedDecOp)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match rm with
  | .reg r => ∃ nm, op.reg? = some nm ∧ xedRegMatches r nm
  | .mem a =>
    ∃ m, op.mem? = some m ∧ op.width = (if w == .W64 then "q" else "d") ∧
      xedMemMatches a m pc sz labels

@[expose] def xedMovExtSrcMatches {wSrc : Width} (rm : RegOrMem wSrc) (op : XedDecOp)
    (env : FieldEnv) (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match rm with
  | .reg r => ∃ nm, op.reg? = some nm ∧ xedRegMatches r nm
  | .mem a =>
    ∃ m, op.mem? = some m ∧ xedMemMatches a m pc sz labels ∧
      xedMemSrcWidthMatches wSrc op env

@[expose] def xedImmMatches (w : Width) (immWidth immVal : Nat) (c : ConstExpr) : Prop :=
  ∃ v : Int, evalConstInt c = .ok v ∧
    ((immWidth = 8 ∧ (BitVec.ofNat 8 immVal).signExtend w.bits = BitVec.ofInt w.bits v) ∨
     (immWidth = w.bits ∧ BitVec.ofNat w.bits immVal = BitVec.ofInt w.bits v) ∨
     (w = .W64 ∧ immWidth = 32 ∧
       (BitVec.ofNat 32 immVal).signExtend 64 = BitVec.ofInt 64 v))

@[expose] def xedOpdMatches {w : Width} (opd : Operand w) (op : XedDecOp)
    (env : FieldEnv) (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match opd with
  | .regOrMem rm => xedRmMatches rm op env pc sz labels
  | .imm c => ∃ iv, op.imm? = some iv ∧ xedImmMatches w (env.get "IMM_WIDTH") iv c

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

@[expose] def xedUsesF3 : Instr → Bool
  | .regular .W64 _ (.popcnt _ _)
  | .regular .W64 _ (.tzcnt _ _)
  | .regular .W64 _ (.lzcnt _ _)
  | .regular .W64 _ (.adox _ _)
  | .avx .W64 .W128 (.movdqu _ _) => true
  | _ => false

@[expose] def xedPrefixOk (x : XedDecodedInst) (inst : Instr) : Prop :=
  x.env.get "ASZ" = 0 ∧
  x.env.get "SEG_OVD" = 0 ∧
  x.env.get "LOCK" = 0 ∧
  x.env.get "REP" = (if xedUsesF3 inst then 3 else 0)

@[expose] def xedEvexUnmasked (x : XedDecodedInst) (oMask : XedDecOp) : Prop :=
  oMask.reg? = some "K0" ∧ x.env.get "ZEROING" = 0 ∧ x.env.get "BCRC" = 0

/-- Shared matcher for VEX256 `ymm, xmm/m` unary ops (`VBROADCASTSD`, `VCVTPS2PD`). -/
@[expose, reducible] def xedVex256YmmRm128Matches (ic memW : String) (x : XedDecodedInst)
    (ops : List XedDecOp) (rd : RegMm) (s : AvxRegOrMem .W128) (pc : Int64) (sz : Nat)
    (labels : Kraken.Label → Int64) : Prop :=
  x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
  ∃ o0 o1, ops = [o0, o1] ∧
    (∃ nm, o0.reg? = some nm ∧ xedYmmRegMatches rd nm) ∧
    xedAvxRmMatches memW s o1 pc sz labels

/-- Direct trusted relation stating that decoded XED instruction `x` matches `Kraken.X64.Instr`
`inst` at `(pc, sz, labels)`. -/
@[expose] def XedMatchesKraken (x : XedDecodedInst) (inst : Instr)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  let ops := x.ops.filter (fun o => o.vis != "SUPP")
  let dw := x.env.get "DISP_WIDTH"
  x.len = sz ∧
  xedPrefixOk x inst ∧
  match inst with
  | .regular aw w .nop =>
    match nopLen? aw w with
    | some len =>
      1 ≤ len ∧ len ≤ 9 ∧ sz = len ∧ x.iclass = "NOP" ∧
      (len ≤ 2 →
        ops = [] ∧ x.env.get "OSZ" = (if len == 2 then 1 else 0) ∧
        x.env.get "EOSZ" = (if len == 2 then 1 else 2)) ∧
      (3 ≤ len →
        ∃ o0 m, ops = [o0] ∧ o0.mem? = some m ∧ o0.width = "v" ∧
        x.env.get "OSZ" = (if len == 6 || len == 9 then 1 else 0) ∧
        x.env.get "EOSZ" = (if len == 6 || len == 9 then 1 else 2))
    | none => False
  | .regular .W64 w op =>
    match op with
    | .add d s | .or d s | .adc d s | .sbb d s | .and d s | .sub d s | .xor d s | .cmp d s =>
      let ic := match op with
        | .add .. => "ADD" | .or .. => "OR" | .adc .. => "ADC" | .sbb .. => "SBB"
        | .and .. => "AND" | .sub .. => "SUB" | .xor .. => "XOR" | _ => "CMP"
      x.iclass = ic ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches d o0 x.env pc sz labels ∧ xedOpdMatches s o1 x.env pc sz labels
    | .not d | .neg d | .mul d | .imul1 d | .div d | .idiv d =>
      let ic := match op with
        | .not .. => "NOT" | .neg .. => "NEG" | .mul .. => "MUL"
        | .imul1 .. => "IMUL" | .div .. => "DIV" | _ => "IDIV"
      x.iclass = ic ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0, ops = [o0] ∧ xedRmMatches d o0 x.env pc sz labels
    | .inc d | .dec d =>
      let ic := match op with | .inc .. => "INC" | _ => "DEC"
      x.iclass = ic ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0, ops = [o0] ∧ xedRmMatches d o0 x.env pc sz labels
    | .rol d cnt | .ror d cnt | .shl d cnt | .shr d cnt | .sar d cnt =>
      let ic := match op with
        | .rol .. => "ROL" | .ror .. => "ROR" | .shl .. => "SHL"
        | .shr .. => "SHR" | _ => "SAR"
      x.iclass = ic ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧ xedRmMatches d o0 x.env pc sz labels ∧ xedShiftMatches cnt o1
    | .shld d s cnt | .shrd d s cnt =>
      let ic := match op with | .shld .. => "SHLD" | _ => "SHRD"
      w ≠ .W8 ∧ x.iclass = ic ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
        xedRmMatches d o0 x.env pc sz labels ∧
        (∃ nm, o1.reg? = some nm ∧ xedRegMatches s nm) ∧
        xedShiftMatches cnt o2
    | .shlx d s1 s2 | .sarx d s1 s2 | .shrx d s1 s2 =>
      let ic := match op with | .shlx .. => "SHLX" | .sarx .. => "SARX" | _ => "SHRX"
      (w = .W32 ∨ w = .W64) ∧ x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedFixedRmMatches s1 o1 x.env pc sz labels ∧
        (∃ nm, o2.reg? = some nm ∧ xedRegMatches s2 nm)
    | .popcnt d s | .tzcnt d s | .lzcnt d s =>
      let ic := match op with
        | .popcnt .. => "POPCNT" | .tzcnt .. => "TZCNT" | _ => "LZCNT"
      w ≠ .W8 ∧ x.iclass = ic ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedRmMatches s o1 x.env pc sz labels
    | .adcx d s =>
      (w = .W32 ∨ w = .W64) ∧ x.iclass = "ADCX" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 1 ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedFixedRmMatches s o1 x.env pc sz labels
    | .adox d s =>
      (w = .W32 ∨ w = .W64) ∧ x.iclass = "ADOX" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedFixedRmMatches s o1 x.env pc sz labels
    | .mov d s =>
      x.iclass = "MOV" ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches d o0 x.env pc sz labels ∧ xedOpdMatches s o1 x.env pc sz labels
    | .movsx (w' := wSrc) d s =>
      ((wSrc = .W8 ∧ w ≠ .W8) ∨
       (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) ∨
       (wSrc = .W32 ∧ w = .W64)) ∧
      x.iclass = (if wSrc == .W32 then "MOVSXD" else "MOVSX") ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches d o0 x.env pc sz labels ∧ (match d with | .reg _ => True | .mem _ => False) ∧
        xedMovExtSrcMatches s o1 x.env pc sz labels
    | .movzx (w' := wSrc) d s =>
      ((wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64))) ∧
      x.iclass = "MOVZX" ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches d o0 x.env pc sz labels ∧ (match d with | .reg _ => True | .mem _ => False) ∧
        xedMovExtSrcMatches s o1 x.env pc sz labels
    | .setcc cc d =>
      w = .W8 ∧ x.iclass = "SET" ++ condIclass cc ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0, ops = [o0] ∧ xedRmMatches d o0 x.env pc sz labels
    | .cmovcc cc d s =>
      w ≠ .W8 ∧ x.iclass = "CMOV" ++ condIclass cc ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedRmMatches s o1 x.env pc sz labels
    | .lea d a =>
      w ≠ .W8 ∧ x.iclass = "LEA" ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        (∃ m, o1.mem? = some m ∧ xedMemMatches a m pc sz labels)
    | .test a b =>
      x.iclass = "TEST" ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches a o0 x.env pc sz labels ∧ xedOpdMatches b o1 x.env pc sz labels
    | .imul none (.reg d) s2 =>
      w ≠ .W8 ∧ x.iclass = "IMUL" ∧ x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      (match s2 with
      | .regOrMem rm =>
        ∃ o0 o1, ops = [o0, o1] ∧
          (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
          xedRmMatches rm o1 x.env pc sz labels
      | .imm c =>
        ∃ o0 o1 o2 iv, ops = [o0, o1, o2] ∧
          (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
          (∃ nm, o1.reg? = some nm ∧ xedRegMatches d nm) ∧
          o2.imm? = some iv ∧ xedImmMatches w (x.env.get "IMM_WIDTH") iv c)
    | .bswap d =>
      (w = .W32 ∨ w = .W64) ∧ x.iclass = "BSWAP" ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0, ops = [o0] ∧ (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm)
    | .rorx d s c =>
      (w = .W32 ∨ w = .W64) ∧ x.iclass = "RORX" ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2 n, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedFixedRmMatches s o1 x.env pc sz labels ∧
        evalConstInt c = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat
    | .mulx hi lo s =>
      (w = .W32 ∨ w = .W64) ∧ x.iclass = "MULX" ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches hi nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedRegMatches lo nm) ∧
        xedFixedRmMatches s o2 x.env pc sz labels
    | .jcc cc l =>
      w = .W64 ∧ x.iclass = "J" ++ condIclass cc ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0, ops = [o0] ∧
        xedRelMatches (.sub (.label l) .after_current_instruction) o0 dw pc sz labels
    | .jmp (.rel c) =>
      w = .W64 ∧ x.iclass = "JMP" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0, ops = [o0] ∧ xedRelMatches c o0 dw pc sz labels
    | .jmp (.reg r) =>
      w = .W64 ∧ x.iclass = "JMP" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 nm, ops = [o0] ∧ o0.reg? = some nm ∧ xedRegMatches r nm
    | .jmp (.mem a) =>
      w = .W64 ∧ x.iclass = "JMP" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧
      ∃ o0 m, ops = [o0] ∧ o0.mem? = some m ∧ xedMemMatches a m pc sz labels ∧
        xedMemWidthMatches .W64 o0 x.env
    | .call (.rel c) =>
      w = .W64 ∧ x.iclass = "CALL_NEAR" ∧ dw = 32 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0, ops = [o0] ∧ xedRelMatches c o0 dw pc sz labels
    | .call (.reg r) =>
      w = .W64 ∧ x.iclass = "CALL_NEAR" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 nm, ops = [o0] ∧ o0.reg? = some nm ∧ xedRegMatches r nm
    | .call (.mem a) =>
      w = .W64 ∧ x.iclass = "CALL_NEAR" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧
      ∃ o0 m, ops = [o0] ∧ o0.mem? = some m ∧ xedMemMatches a m pc sz labels ∧
        xedMemWidthMatches .W64 o0 x.env
    | .push (.regOrMem (.reg r)) =>
      w = .W64 ∧ x.iclass = "PUSH" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 nm, ops = [o0] ∧ o0.reg? = some nm ∧ xedRegMatches r nm
    | .pop (.reg r) =>
      w = .W64 ∧ x.iclass = "POP" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 nm, ops = [o0] ∧ o0.reg? = some nm ∧ xedRegMatches r nm
    | .ret =>
      w = .W64 ∧ x.iclass = "RET_NEAR" ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧ ops = []
    | .prefetch hint a =>
      match hint with
      | .t0 | .t1 =>
        w = .W64 ∧ x.iclass = (match hint with | .t0 => "PREFETCHT0" | _ => "PREFETCHT1") ∧
        x.env.get "OSZ" = 0 ∧
        ∃ o0 m, ops = [o0] ∧ o0.mem? = some m ∧ o0.width = "mprefetch" ∧
          xedMemMatches a m pc sz labels
      | .t2 | .nta => False
    | _ => False
  | .avx .W64 .W128 (.movups d s) =>
    x.iclass = "MOVUPS" ∧ x.env.get "OSZ" = 0 ∧
    (match d, s with | .mem _, .mem _ => False | _, _ => True) ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      xedAvx128RmMatches d o0 pc sz labels ∧ xedAvx128RmMatches s o1 pc sz labels
  | .avx .W64 .W128 (.movaps d s) =>
    x.iclass = "MOVAPS" ∧ x.env.get "OSZ" = 0 ∧
    (match d, s with | .mem _, .mem _ => False | _, _ => True) ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      xedAvx128RmMatches d o0 pc sz labels ∧ xedAvx128RmMatches s o1 pc sz labels
  | .avx .W64 .W128 (.movdqu d s) =>
    x.iclass = "MOVDQU" ∧ x.env.get "OSZ" = 0 ∧
    (match d, s with | .mem _, .mem _ => False | _, _ => True) ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      xedAvxRmMatches "dq" d o0 pc sz labels ∧ xedAvxRmMatches "dq" s o1 pc sz labels
  | .avx .W64 .W128 (.movdqa d s) =>
    x.iclass = "MOVDQA" ∧ x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 1 ∧
    (match d, s with | .mem _, .mem _ => False | _, _ => True) ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      xedAvxRmMatches "dq" d o0 pc sz labels ∧ xedAvxRmMatches "dq" s o1 pc sz labels
  | .avx .W64 .W128 (.addps d s) | .avx .W64 .W128 (.subps d s) =>
    let ic := match inst with | .avx _ _ (.addps ..) => "ADDPS" | _ => "SUBPS"
    x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    match d with
    | .avx (.xmm rd) =>
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
        xedAvx128RmMatches s o1 pc sz labels
    | .mem _ => False
  | .avx .W64 .W128 (.padd .W32 d s) | .avx .W64 .W128 (.pshufb d s) =>
    let ic := match inst with | .avx _ _ (.padd .W32 ..) => "PADDD" | _ => "PSHUFB"
    x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 1 ∧
    match d with
    | .avx (.xmm rd) =>
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
        xedAvxRmMatches "dq" s o1 pc sz labels
    | .mem _ => False
  | .avx .W64 .W128 (.sha256rnds2 d s) | .avx .W64 .W128 (.sha256msg1 d s)
  | .avx .W64 .W128 (.sha256msg2 d s) =>
    let ic := match inst with
      | .avx _ _ (.sha256rnds2 ..) => "SHA256RNDS2"
      | .avx _ _ (.sha256msg1 ..) => "SHA256MSG1"
      | _ => "SHA256MSG2"
    x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    match d with
    | .avx (.xmm rd) =>
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
        xedAvxRmMatches "dq" s o1 pc sz labels
    | .mem _ => False
  | .avx .W64 .W128 (.pshufd d s imm) | .avx .W64 .W128 (.palignr d s imm)
  | .avx .W64 .W128 (.pblendw d s imm) =>
    let ic := match inst with
      | .avx _ _ (.pshufd ..) => "PSHUFD"
      | .avx _ _ (.palignr ..) => "PALIGNR"
      | _ => "PBLENDW"
    x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 1 ∧
    match d with
    | .avx (.xmm rd) =>
      ∃ o0 o1 o2 n, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
        xedAvxRmMatches "dq" s o1 pc sz labels ∧
        evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat
    | .mem _ => False
  | .avx .W64 aw (.vmovups d s) | .avx .W64 aw (.vmovdqu d s) =>
    let ic := match inst with | .avx _ _ (.vmovups ..) => "VMOVUPS" | _ => "VMOVDQU"
    let memW := if aw == .W256 then "qq" else "dq"
    (aw = .W128 ∨ aw = .W256) ∧ x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    (match d, s with | .mem _, .mem _ => False | _, _ => True) ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      xedAvxRmMatches memW d o0 pc sz labels ∧ xedAvxRmMatches memW s o1 pc sz labels
  | .avx .W64 .W128 (.vmovIn n (.xmm rd) s) =>
    (n = .W32 ∨ n = .W64) ∧
    x.iclass = (if n == .W64 then "VMOVQ" else "VMOVD") ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
      xedVexGprRmMatches s o1 pc sz labels
  | .avx .W64 .W128 (.vmovOut n d (.xmm rs)) =>
    (n = .W32 ∨ n = .W64) ∧
    x.iclass = (if n == .W64 then "VMOVQ" else "VMOVD") ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      xedVexGprRmMatches d o0 pc sz labels ∧
      (∃ nm, o1.reg? = some nm ∧ xedXmmRegMatches rs nm)
  | .avx .W64 .W128 (.vmovq (.xmm rd) (.xmm rs)) =>
    x.iclass = "VMOVQ" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedXmmRegMatches rs nm)
  | .avx .W64 .W128 .vzeroupper =>
    x.iclass = "VZEROUPPER" ∧ x.env.get "OSZ" = 0 ∧ ops = []
  | .avx .W64 aw (.vpadd .W32 d s1 s2) =>
    let memW := if aw == .W256 then "qq" else "dq"
    (aw = .W128 ∨ aw = .W256) ∧ x.iclass = "VPADDD" ∧ x.env.get "OSZ" = 0 ∧
    match d, s1 with
    | .avx rd, .avx r1 =>
      ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches r1 nm) ∧
        xedAvxRmMatches memW s2 o2 pc sz labels
    | _, _ => False
  | .avx .W64 aw (.vpsrl .W32 d s (.imm8 imm)) =>
    (aw = .W128 ∨ aw = .W256) ∧ x.iclass = "VPSRLD" ∧ x.env.get "OSZ" = 0 ∧
    match d, s with
    | .avx rd, .avx rs =>
      ∃ o0 o1 o2 n, ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches rs nm) ∧
        evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat
    | _, _ => False
  | .avx .W64 .W128 (.vaddsd (.xmm rd) (.xmm r1) s2)
  | .avx .W64 .W128 (.vsubsd (.xmm rd) (.xmm r1) s2)
  | .avx .W64 .W128 (.vmulsd (.xmm rd) (.xmm r1) s2)
  | .avx .W64 .W128 (.vdivsd (.xmm rd) (.xmm r1) s2)
  | .avx .W64 .W128 (.vsqrtsd (.xmm rd) (.xmm r1) s2)
  | .avx .W64 .W128 (.vfmadd231sd (.xmm rd) (.xmm r1) s2) =>
    let ic := match inst with
      | .avx _ _ (.vaddsd ..) => "VADDSD"
      | .avx _ _ (.vsubsd ..) => "VSUBSD"
      | .avx _ _ (.vmulsd ..) => "VMULSD"
      | .avx _ _ (.vdivsd ..) => "VDIVSD"
      | .avx _ _ (.vsqrtsd ..) => "VSQRTSD"
      | _ => "VFMADD231SD"
    x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
      (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedXmmRegMatches r1 nm) ∧
      xedAvxRmMatches "q" s2 o2 pc sz labels
  | .avx .W64 .W128 (.vucomisd (.xmm r1) s2) =>
    x.iclass = "VUCOMISD" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches r1 nm) ∧
      xedAvxRmMatches "q" s2 o1 pc sz labels
  | .avx .W64 .W128 (.vcvtsi2sd n (.xmm rd) (.xmm r1) s2) =>
    (n = .W32 ∨ n = .W64) ∧ x.iclass = "VCVTSI2SD" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
      (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedXmmRegMatches r1 nm) ∧
      xedVexGprRmMatches s2 o2 pc sz labels
  | .avx .W64 .W128 (.vcvttsd2si n rd s) =>
    (n = .W32 ∨ n = .W64) ∧ x.iclass = "VCVTTSD2SI" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1, ops = [o0, o1] ∧
      (∃ nm, o0.reg? = some nm ∧ xedRegMatches rd nm) ∧
      xedAvxRmMatches "q" s o1 pc sz labels
  | .avx .W64 .W512 (.vmovdqu32 d s) | .avx .W64 .W512 (.vmovupd d s) =>
    let ic := match inst with | .avx _ _ (.vmovdqu32 ..) => "VMOVDQU32" | _ => "VMOVUPD"
    x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    (match d, s with | .mem _, .mem _ => False | _, _ => True) ∧
    ∃ o0 oMask o1, ops = [o0, oMask, o1] ∧
      xedEvexUnmasked x oMask ∧
      xedAvxRmMatches "zd" d o0 pc sz labels ∧ xedAvxRmMatches "zd" s o1 pc sz labels
  | .avx .W64 .W512 (.vaddpd rd r1 s2)
  | .avx .W64 .W512 (.vsubpd rd r1 s2)
  | .avx .W64 .W512 (.vmulpd rd r1 s2)
  | .avx .W64 .W512 (.vfmadd231pd rd r1 s2)
  | .avx .W64 .W512 (.vpandq rd r1 s2)
  | .avx .W64 .W512 (.vpxorq rd r1 s2) =>
    let ic := match inst with
      | .avx _ _ (.vaddpd ..) => "VADDPD"
      | .avx _ _ (.vsubpd ..) => "VSUBPD"
      | .avx _ _ (.vmulpd ..) => "VMULPD"
      | .avx _ _ (.vfmadd231pd ..) => "VFMADD231PD"
      | .avx _ _ (.vpandq ..) => "VPANDQ"
      | _ => "VPXORQ"
    x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 oMask o1 o2, ops = [o0, oMask, o1, o2] ∧
      xedEvexUnmasked x oMask ∧
      (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches r1 nm) ∧
      xedAvxRmMatches "vv" s2 o2 pc sz labels
  | .avx .W64 .W512 (.vpternlog .W32 d s2 s3 imm) =>
    x.iclass = "VPTERNLOGD" ∧ x.env.get "OSZ" = 0 ∧
    match d, s2 with
    | .avx rd, .avx r2 =>
      ∃ o0 oMask o1 o2 o3 n, ops = [o0, oMask, o1, o2, o3] ∧
        xedEvexUnmasked x oMask ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches r2 nm) ∧
        xedAvxRmMatches "vv" s3 o2 pc sz labels ∧
        evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o3.imm? = some n.toNat
    | _, _ => False
  | .avx .W64 .W512 (.vpsrl .W64 (.avx rd) (.avx rs) (.imm8 imm))
  | .avx .W64 .W512 (.vpsll .W64 (.avx rd) (.avx rs) (.imm8 imm)) =>
    let ic := match inst with | .avx _ _ (.vpsrl ..) => "VPSRLQ" | _ => "VPSLLQ"
    x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 oMask o1 o2 n, ops = [o0, oMask, o1, o2] ∧
      xedEvexUnmasked x oMask ∧
      (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches rs nm) ∧
      evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat
  | .avx .W64 .W512 (.vbroadcastsd (.zmm rd) s) =>
    x.iclass = "VBROADCASTSD" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 oMask o1, ops = [o0, oMask, o1] ∧
      xedEvexUnmasked x oMask ∧
      (∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm) ∧
      xedAvxRmMatches "q" s o1 pc sz labels
  | .avx .W64 .W512 (.vinsertf64x4 (.zmm rd) (.zmm r1) s2 imm) =>
    x.iclass = "VINSERTF64X4" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 oMask o1 o2 o3 n, ops = [o0, oMask, o1, o2, o3] ∧
      xedEvexUnmasked x oMask ∧
      (∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches r1 nm) ∧
      xedAvxRmMatches "qq" s2 o2 pc sz labels ∧
      evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o3.imm? = some n.toNat
  | .avx .W64 .W512 (.vextractf64x4 d (.zmm rs) imm) =>
    x.iclass = "VEXTRACTF64X4" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 oMask o1 o2 n, ops = [o0, oMask, o1, o2] ∧
      xedEvexUnmasked x oMask ∧
      xedAvxRmMatches "qq" d o0 pc sz labels ∧
      (∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches rs nm) ∧
      evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat
  | .avx .W64 aw (.vpand (.avx rd) (.avx r1) s2)
  | .avx .W64 aw (.vpxor (.avx rd) (.avx r1) s2)
  | .avx .W64 aw (.vpcmpeq .W32 (.avx rd) (.avx r1) s2)
  | .avx .W64 aw (.vaddpd rd r1 s2)
  | .avx .W64 aw (.vsubpd rd r1 s2)
  | .avx .W64 aw (.vmulpd rd r1 s2)
  | .avx .W64 aw (.vfmadd231pd rd r1 s2)
  | .avx .W64 aw (.vunpcklpd rd r1 s2)
  | .avx .W64 aw (.vunpckhpd rd r1 s2) =>
    let ic := match inst with
      | .avx _ _ (.vpand ..) => "VPAND"
      | .avx _ _ (.vpxor ..) => "VPXOR"
      | .avx _ _ (.vpcmpeq ..) => "VPCMPEQD"
      | .avx _ _ (.vaddpd ..) => "VADDPD"
      | .avx _ _ (.vsubpd ..) => "VSUBPD"
      | .avx _ _ (.vmulpd ..) => "VMULPD"
      | .avx _ _ (.vfmadd231pd ..) => "VFMADD231PD"
      | .avx _ _ (.vunpcklpd ..) => "VUNPCKLPD"
      | _ => "VUNPCKHPD"
    let memW := if aw == .W256 then "qq" else "dq"
    (aw = .W128 ∨ aw = .W256) ∧ x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1 o2, ops = [o0, o1, o2] ∧
      (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches r1 nm) ∧
      xedAvxRmMatches memW s2 o2 pc sz labels
  | .avx .W64 aw (.vpsrl .W64 (.avx rd) (.avx rs) (.imm8 imm))
  | .avx .W64 aw (.vpsll .W64 (.avx rd) (.avx rs) (.imm8 imm)) =>
    let ic := match inst with | .avx _ _ (.vpsrl ..) => "VPSRLQ" | _ => "VPSLLQ"
    (aw = .W128 ∨ aw = .W256) ∧ x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1 o2 n, ops = [o0, o1, o2] ∧
      (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches rs nm) ∧
      evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat
  | .avx .W64 .W256 (.vbroadcastsd (.ymm rd) s) =>
    xedVex256YmmRm128Matches "VBROADCASTSD" "q" x ops rd s pc sz labels
  | .avx .W64 .W256 (.vcvtps2pd (.ymm rd) s) =>
    xedVex256YmmRm128Matches "VCVTPS2PD" "dq" x ops rd s pc sz labels
  | .avx .W64 .W256 (.vinsertf128 (.ymm rd) (.ymm r1) s2 imm) =>
    x.iclass = "VINSERTF128" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1 o2 o3 n, ops = [o0, o1, o2, o3] ∧
      (∃ nm, o0.reg? = some nm ∧ xedYmmRegMatches rd nm) ∧
      (∃ nm, o1.reg? = some nm ∧ xedYmmRegMatches r1 nm) ∧
      xedAvxRmMatches "dq" s2 o2 pc sz labels ∧
      evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o3.imm? = some n.toNat
  | .avx .W64 .W256 (.vextractf128 d (.ymm rs) imm) =>
    x.iclass = "VEXTRACTF128" ∧ x.env.get "OSZ" = 0 ∧
    ∃ o0 o1 o2 n, ops = [o0, o1, o2] ∧
      xedAvxRmMatches "dq" d o0 pc sz labels ∧
      (∃ nm, o1.reg? = some nm ∧ xedYmmRegMatches rs nm) ∧
      evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat
  | _ => False

/-- Combined `DecodeRel` for `CodeBlobRefinesProg`: bytes decode under verbatim XED (`XedDecodes`,
assuming `CPUID.LZCNT = 1` and `CPUID.BMI1` / `TZCNT = 1`) to an instruction `x` matching
`Kraken.X64.Instr` (`XedMatchesKraken`). -/
@[expose] def XedKrakenDecodeRel (bs : List UInt8) (sz : Nat) (inst : Instr)
    (pc : Int64) (labels : Kraken.Label → Int64) : Prop :=
  ∃ x : XedDecodedInst,
    XedDecodes (ByteArray.mk bs.toArray) x ∧ XedMatchesKraken x inst pc sz labels

end LeanQbe.T.Amd64.AsmV2
