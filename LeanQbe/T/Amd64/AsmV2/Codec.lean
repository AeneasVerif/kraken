module

public import Kraken.X64.Syntax
public import Kraken.ToBytes
public import LeanQbe.T.Asm.CodeBlob
public import LeanQbe.T.Amd64.AsmV2.XedMatchesKraken
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clean-Slate Table-Driven x86-64 Encoder & 2-Pass `CodeBlob` Assembler (`Codec`)

Table-driven minimal x86-64 encoder covering all `Kraken.X64` instructions emitted by LeanQbe:
1. Uniform packet framing (`EncPacket`: `Spine`, `opcodes`, `srm?`, `modrm?`, `imm`).
2. `resolveAndEncodeNonBranch` & `encodeBranchPacket` parameterized over `RelaxChoices`
   (defaulting to `RelaxChoices.allRel32` fixed-width `rel32`, zero loop alignment).
3. 2-pass `assembleX64With` / `assembleX64` producing a relocation-free `CodeBlob` with entry
   at byte offset `0` (using a 1-instruction `jmp` trampoline iff `entry?` is not at `0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open LeanQbe.T.Asm Kraken.X64

/-! ## 1. Bitfield & Low-Level Framing Types -/

@[expose] def regLo3 (r : Reg64) : BitVec 3 :=
  BitVec.ofNat 3 (reg64Index r % 8)

@[expose] def regHi1 (r : Reg64) : Bool :=
  reg64Index r >= 8

@[expose] def isLow8Rex : Reg64 → Bool
  | .rsp | .rbp | .rsi | .rdi => true
  | _ => false

@[expose] def encReg64 (r : Reg64) : BitVec 4 :=
  BitVec.ofNat 4 (reg64Index r)

/-- Encode VEX-addressable `XMM0..XMM15` register into `(hi1, lo3, vvvv4)` (prep for `.avx`/`f64`
emission lanes; rejects EVEX-only `mm16..mm31`). -/
@[expose] def encXmmVex? (r : RegMm) : Option (Bool × BitVec 3 × BitVec 4) :=
  let i := regMmIndex r
  if i < 16 then some (i >= 8, BitVec.ofNat 3 (i % 8), BitVec.ofNat 4 i) else none

/-- Map `XMM0..XMM15` to the `Reg64` sharing the same 4-bit architectural register index
(`0..15`, for legacy ModRM/REX encoding; rejects EVEX-only `mm16..mm31`). -/
@[expose] def xmmToReg64? : RegMm → Option Reg64
  | .mm0  => some .rax | .mm1  => some .rcx | .mm2  => some .rdx | .mm3  => some .rbx
  | .mm4  => some .rsp | .mm5  => some .rbp | .mm6  => some .rsi | .mm7  => some .rdi
  | .mm8  => some .r8  | .mm9  => some .r9  | .mm10 => some .r10 | .mm11 => some .r11
  | .mm12 => some .r12 | .mm13 => some .r13 | .mm14 => some .r14 | .mm15 => some .r15
  | _ => none

@[expose] def encCond : CondCode → BitVec 4
  | .o => 0#4 | .no => 1#4 | .c => 2#4 | .nc => 3#4
  | .z => 4#4 | .nz => 5#4 | .be => 6#4 | .a => 7#4
  | .s => 8#4 | .ns => 9#4 | .p => 10#4 | .np => 11#4
  | .l => 12#4 | .ge => 13#4 | .le => 14#4 | .g => 15#4

@[expose] def encScale : Width → BitVec 2
  | .W8 => 0#2 | .W16 => 1#2 | .W32 => 2#2 | .W64 => 3#2

-- `@[expose]`: the derived `DecidableEq` instances are evaluated by the kernel when the encoder
-- is run on a program literal in an importing module (`ImageCheck.checkImage`).
@[expose] section

inductive Disp where
  | none
  | disp8 (d : BitVec 8)
  | disp32 (d : BitVec 32)
  deriving Repr, DecidableEq

inductive MemAddr where
  | baseDisp (base : Reg64) (disp : Disp)
  | sib (base idx : Reg64) (scale : Width) (disp : Disp)
  | idxOnly (idx : Reg64) (scale : Width) (disp32 : BitVec 32)
  | ripRel (disp32 : BitVec 32)
  deriving Repr, DecidableEq

inductive Rm where
  | reg (r : Reg64)
  | mem (a : MemAddr)
  deriving Repr, DecidableEq

end

inductive Spine where
  | legacy (has66 hasF3 : Bool) (rex : Option (Bool × Bool × Bool × Bool))
  | vex3 (r x b : Bool) (map : BitVec 5) (w : Bool) (vvvv : BitVec 4) (pp : BitVec 2)
  | vexAvx (r x b : Bool) (map : BitVec 5) (w : Bool) (vvvv : BitVec 4) (l : Bool) (pp : BitVec 2)
  | evex (r r4 x b : Bool) (map : BitVec 3) (w : Bool)
         (vvvv : BitVec 4) (v4 : Bool) (pp : BitVec 2)
         (z : Bool) (vl : BitVec 2) (bcrc : Bool) (aaa : BitVec 3)
  deriving Repr, DecidableEq

inductive Imm where
  | none
  | u8 (v : BitVec 8)
  | u16 (v : BitVec 16)
  | u32 (v : BitVec 32)
  | u64 (v : BitVec 64)
  deriving Repr, DecidableEq

structure EncPacket where
  iclass : String
  spine : Spine
  opcodes : List UInt8
  srm? : Option (UInt8 × Reg64) := none
  modrm? : Option (BitVec 3 × Rm) := none
  imm : Imm := .none
  deriving Repr, DecidableEq

/-! ## 2. Uniform Byte-Packet Serializer (`encodePacket`) -/

@[inline, expose] def u8 (v : BitVec 8) : UInt8 := UInt8.ofNat v.toNat

@[expose] def u16LE (v : BitVec 16) : List UInt8 :=
  let n := v.toNat
  [UInt8.ofNat (n &&& 0xff), UInt8.ofNat ((n >>> 8) &&& 0xff)]

@[expose] def u32LE (v : BitVec 32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n &&& 0xff)
  , UInt8.ofNat ((n >>> 8) &&& 0xff)
  , UInt8.ofNat ((n >>> 16) &&& 0xff)
  , UInt8.ofNat ((n >>> 24) &&& 0xff) ]

@[expose] def u64LE (v : BitVec 64) : List UInt8 :=
  let n := v.toNat
  u32LE (BitVec.ofNat 32 (n &&& 0xffffffff)) ++ u32LE (BitVec.ofNat 32 (n >>> 32))

@[expose] def mkModRM (mod : BitVec 2) (reg rm : BitVec 3) : UInt8 :=
  UInt8.ofNat (mod.toNat * 64 + reg.toNat * 8 + rm.toNat)

@[expose] def mkSIB (ss : BitVec 2) (idx base : BitVec 3) : UInt8 :=
  UInt8.ofNat (ss.toNat * 64 + idx.toNat * 8 + base.toNat)

@[expose] def dispMod : Disp → BitVec 2
  | .none => 0#2
  | .disp8 _ => 1#2
  | .disp32 _ => 2#2

@[expose] def dispBytes : Disp → List UInt8
  | .none => []
  | .disp8 d => [u8 d]
  | .disp32 d => u32LE d

@[expose] def encodeMemAddr (reg3 : BitVec 3) : MemAddr → List UInt8
  | .baseDisp base disp =>
    if base == .rsp || base == .r12 then
      [mkModRM (dispMod disp) reg3 4#3, mkSIB 0#2 4#3 4#3] ++ dispBytes disp
    else
      [mkModRM (dispMod disp) reg3 (regLo3 base)] ++ dispBytes disp
  | .sib base idx sc disp =>
    [mkModRM (dispMod disp) reg3 4#3,
     mkSIB (encScale sc) (regLo3 idx) (regLo3 base)] ++ dispBytes disp
  | .idxOnly idx sc disp32 =>
    [mkModRM 0#2 reg3 4#3, mkSIB (encScale sc) (regLo3 idx) 5#3] ++ u32LE disp32
  | .ripRel disp32 =>
    [mkModRM 0#2 reg3 5#3] ++ u32LE disp32

@[expose] def encodeRm (reg3 : BitVec 3) : Rm → List UInt8
  | .reg r => [mkModRM 3#2 reg3 (regLo3 r)]
  | .mem a => encodeMemAddr reg3 a

@[expose] def mkRexByte (w r x b : Bool) : UInt8 :=
  UInt8.ofNat (0x40 + (if w then 8 else 0) + (if r then 4 else 0) +
    (if x then 2 else 0) + (if b then 1 else 0))

@[expose] def encodeSpine : Spine → List UInt8
  | .legacy h66 hF3 rex? =>
    (if h66 then [0x66] else []) ++
    (if hF3 then [0xF3] else []) ++
    (match rex? with | none => [] | some (w, r, x, b) => [mkRexByte w r x b])
  | .vex3 r x b mmmmm w vvvv pp =>
    let r' := if r then 0 else 1
    let x' := if x then 0 else 1
    let b' := if b then 0 else 1
    let b1 := UInt8.ofNat (r' * 128 + x' * 64 + b' * 32 + mmmmm.toNat)
    let v' := 15 - vvvv.toNat
    let b2 := UInt8.ofNat ((if w then 128 else 0) + v' * 8 + pp.toNat)
    [0xC4, b1, b2]
  | .vexAvx r x b mmmmm w vvvv l pp =>
    let r' := if r then 0 else 1
    let v' := 15 - vvvv.toNat
    let l' := if l then 4 else 0
    if !x && !b && !w && mmmmm == 1#5 then
      [0xC5, UInt8.ofNat (r' * 128 + v' * 8 + l' + pp.toNat)]
    else
      let x' := if x then 0 else 1
      let b' := if b then 0 else 1
      let b1 := UInt8.ofNat (r' * 128 + x' * 64 + b' * 32 + mmmmm.toNat)
      let b2 := UInt8.ofNat ((if w then 128 else 0) + v' * 8 + l' + pp.toNat)
      [0xC4, b1, b2]
  | .evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
    let r' := if r then 0 else 1
    let x' := if x then 0 else 1
    let b' := if b then 0 else 1
    let r4' := if r4 then 0 else 1
    let p0 := UInt8.ofNat (r' * 128 + x' * 64 + b' * 32 + r4' * 16 + map.toNat)
    let v' := 15 - vvvv.toNat
    let p1 := UInt8.ofNat ((if w then 128 else 0) + v' * 8 + 4 + pp.toNat)
    let v4' := if v4 then 0 else 1
    let p2 := UInt8.ofNat ((if z then 128 else 0) + vl.toNat * 32 +
      (if bcrc then 16 else 0) + v4' * 8 + aaa.toNat)
    [0x62, p0, p1, p2]

@[expose] def encodeImm : Imm → List UInt8
  | .none => []
  | .u8 v => [u8 v]
  | .u16 v => u16LE v
  | .u32 v => u32LE v
  | .u64 v => u64LE v

@[expose] def encodePacket (p : EncPacket) : List UInt8 :=
  encodeSpine p.spine ++
  p.opcodes ++
  (match p.srm? with
  | none => []
  | some (base, r) => [UInt8.ofNat (base.toNat + (regLo3 r).toNat)]) ++
  (match p.modrm? with | none => [] | some (reg3, rm) => encodeRm reg3 rm) ++
  encodeImm p.imm

/-! ## 3. Table-Driven Opcode & Packet Construction -/

@[expose] def fitsImm8 (w : Width) (v : BitVec 32) : Bool :=
  match w with
  | .W8 => false
  | .W16 => ((v.truncate 8).signExtend 16) == v.truncate 16
  | .W32 | .W64 => ((v.truncate 8).signExtend 32) == v

@[expose] def fitsImm32 (v : BitVec 64) : Bool :=
  (v.truncate 32).signExtend 64 == v

@[expose] def addrRexXB : MemAddr → Bool × Bool
  | .baseDisp base _ => (false, regHi1 base)
  | .sib base idx _ _ => (regHi1 idx, regHi1 base)
  | .idxOnly idx _ _ => (regHi1 idx, false)
  | .ripRel _ => (false, false)

@[expose] def rmRexXB : Rm → Bool × Bool
  | .reg r => (false, regHi1 r)
  | .mem a => addrRexXB a

@[expose] def rmNeed8 (w : Width) : Rm → Bool
  | .reg r => w == .W8 && isLow8Rex r
  | .mem _ => false

@[expose] def mkRex? (w r x b need8 : Bool) : Option (Bool × Bool × Bool × Bool) :=
  if w || r || x || b || need8 then some (w, r, x, b) else none

@[expose] def mkLegacySpine (w : Width) (hF3 : Bool := false)
    (rBit : Bool := false) (rm : Rm) (extraNeed8 : Bool := false) : Spine :=
  let (x, b) := rmRexXB rm
  .legacy (w == .W16) hF3 (mkRex? (w == .W64) rBit x b (rmNeed8 w rm || extraNeed8))

@[expose] def mkImmWidth (w : Width) (v : BitVec 32) : Imm :=
  match w with
  | .W8 => .u8 (v.truncate 8)
  | .W16 => .u16 (v.truncate 16)
  | .W32 | .W64 => .u32 v

@[expose] def checkSignedBits (name : String) (bits : Nat) (val : Int) :
    Except String (BitVec bits) :=
  let lo : Int := -(Int.ofNat (1 <<< (bits - 1)))
  let hi : Int := Int.ofNat ((1 <<< (bits - 1)) - 1)
  if val < lo || val > hi then
    .error s!"{name}: signed offset {val} out of {bits}-bit range [{lo}, {hi}]"
  else
    .ok (BitVec.ofInt bits val)

@[expose] def resolveReg64 {w : Width} : Reg w → Except String Reg64
  | .low r _ => .ok r
  | _ => .error "high 8-bit registers (%ah/%bh/%ch/%dh) not supported"

@[expose] def resolveDisp (base : Reg64) (disp : ConstExpr) : Except String Disp := do
  let v ← evalConstInt disp
  let d32 ← checkSignedBits "disp32" 32 v
  if d32 == 0#32 then
    if base == .rbp || base == .r13 then .ok (.disp8 0#8)
    else .ok .none
  else if -128 <= v && v <= 127 then
    .ok (.disp8 (BitVec.ofInt 8 v))
  else
    .ok (.disp32 d32)

@[expose] def resolveDispScaled (scale : Nat) (base : Reg64) (disp : ConstExpr) :
    Except String Disp := do
  let v ← evalConstInt disp
  let d32 ← checkSignedBits "disp32" 32 v
  if d32 == 0#32 then
    if base == .rbp || base == .r13 then .ok (.disp8 0#8)
    else .ok .none
  else if scale > 0 && v % (scale : Int) == 0 &&
          -128 <= v / (scale : Int) && v / (scale : Int) <= 127 then
    .ok (.disp8 (BitVec.ofInt 8 (v / (scale : Int))))
  else
    .ok (.disp32 d32)

@[expose] def resolveMemAddrScaled (scale : Nat)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (insLen : Nat) (a : AddrExpr) : Except String MemAddr := do
  match a.base, a.idx with
  | none, none => .error "pure absolute memory address [disp] not supported"
  | some .rip, some _ => .error "RIP-relative address cannot have index"
  | some .rip, none => .ok (.ripRel (← resRip insLen a.disp))
  | some (.reg rb), none => .ok (.baseDisp rb (← resolveDispScaled scale rb a.disp))
  | some (.reg rb), some ⟨ri, sc⟩ =>
    if ri == .rsp then .error "%rsp cannot be a SIB index"
    .ok (.sib rb ri sc (← resolveDispScaled scale rb a.disp))
  | none, some ⟨ri, sc⟩ =>
    if ri == .rsp then .error "%rsp cannot be a SIB index"
    let v ← evalConstInt a.disp
    .ok (.idxOnly ri sc (← checkSignedBits "idxOnly disp32" 32 v))

@[expose] def resolveMemAddr (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (insLen : Nat) (a : AddrExpr) : Except String MemAddr := do
  match a.base, a.idx with
  | none, none => .error "pure absolute memory address [disp] not supported"
  | some .rip, some _ => .error "RIP-relative address cannot have index"
  | some .rip, none => .ok (.ripRel (← resRip insLen a.disp))
  | some (.reg rb), none => .ok (.baseDisp rb (← resolveDisp rb a.disp))
  | some (.reg rb), some ⟨ri, sc⟩ =>
    if ri == .rsp then .error "%rsp cannot be a SIB index"
    .ok (.sib rb ri sc (← resolveDisp rb a.disp))
  | none, some ⟨ri, sc⟩ =>
    if ri == .rsp then .error "%rsp cannot be a SIB index"
    let v ← evalConstInt a.disp
    .ok (.idxOnly ri sc (← checkSignedBits "idxOnly disp32" 32 v))

@[expose] def resolveRm (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (insLen : Nat) {w : Width} : RegOrMem w → Except String Rm
  | .reg r => do .ok (.reg (← resolveReg64 r))
  | .mem a => do .ok (.mem (← resolveMemAddr resRip insLen a))

@[expose] def resolveImmVal (w : Width) (c : ConstExpr) : Except String (BitVec 32) := do
  let v ← evalConstInt c
  let bv64 := BitVec.ofInt 64 v
  match w with
  | .W8 => .ok ((bv64.setWidth 8).setWidth 32)
  | .W16 => .ok ((bv64.setWidth 16).setWidth 32)
  | .W32 => .ok (bv64.setWidth 32)
  | .W64 =>
    if fitsImm32 bv64 then .ok (bv64.setWidth 32)
    else .error s!"64-bit immediate {v} does not fit in signed 32-bit"

@[expose] def resolveImm8Const (name : String) (c : ConstExpr) : Except String (BitVec 8) := do
  let v ← evalConstInt c
  if v < 0 || v >= 256 then .error s!"{name}: imm8 {v} out of range [0, 255]"
  .ok (BitVec.ofNat 8 v.toNat)

inductive AluKind where | add | or | adc | sbb | and | sub | xor | cmp
  deriving Repr, BEq, DecidableEq

@[expose] def aluInfo : AluKind → String × BitVec 3
  | .add => ("ADD", 0#3) | .or  => ("OR",  1#3) | .adc => ("ADC", 2#3) | .sbb => ("SBB", 3#3)
  | .and => ("AND", 4#3) | .sub => ("SUB", 5#3) | .xor => ("XOR", 6#3) | .cmp => ("CMP", 7#3)

@[expose] def aluImmPacket (k : AluKind) (w : Width) (dst : Rm) (v : BitVec 32) : EncPacket :=
  let (ic, grp) := aluInfo k
  let base := grp.toNat * 8
  if w == .W8 then
    if dst == .reg .rax then
      { iclass := ic, spine := .legacy false false none,
        opcodes := [UInt8.ofNat (base + 4)], imm := .u8 (v.truncate 8) }
    else
      { iclass := ic, spine := mkLegacySpine .W8 false false dst,
        opcodes := [0x80], modrm? := some (grp, dst), imm := .u8 (v.truncate 8) }
  else if fitsImm8 w v then
    { iclass := ic, spine := mkLegacySpine w false false dst,
      opcodes := [0x83], modrm? := some (grp, dst), imm := .u8 (v.truncate 8) }
  else if dst == .reg .rax then
    { iclass := ic, spine := .legacy (w == .W16) false (mkRex? (w == .W64) false false false false),
      opcodes := [UInt8.ofNat (base + 5)], imm := mkImmWidth w v }
  else
    { iclass := ic, spine := mkLegacySpine w false false dst,
      opcodes := [0x81], modrm? := some (grp, dst), imm := mkImmWidth w v }

@[expose] def aluRegRmPacket (k : AluKind) (w : Width) (dst : Rm) (r : Reg64) : EncPacket :=
  let (ic, grp) := aluInfo k
  let base := grp.toNat * 8
  let op := UInt8.ofNat (if w == .W8 then base else base + 1)
  let e8 := w == .W8 && isLow8Rex r
  { iclass := ic, spine := mkLegacySpine w false (regHi1 r) dst e8,
    opcodes := [op], modrm? := some (regLo3 r, dst) }

@[expose] def aluMemSrcPacket (k : AluKind) (w : Width) (d : Reg64) (a : MemAddr) : EncPacket :=
  let (ic, grp) := aluInfo k
  let base := grp.toNat * 8
  let op := UInt8.ofNat (if w == .W8 then base + 2 else base + 3)
  let e8 := w == .W8 && isLow8Rex d
  { iclass := ic, spine := mkLegacySpine w false (regHi1 d) (.mem a) e8,
    opcodes := [op], modrm? := some (regLo3 d, .mem a) }

@[expose] def withRipEst
    (mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket := do
  let p0 ← mk (fun _ _ => .ok 0#32)
  mk (fun _ disp => resRip (encodePacket p0).length disp)

@[expose] def encodeAluOp (k : AluKind) (w : Width) (dst : Dst w) (src : Operand w)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket :=
  withRipEst (fun rr => do
    let d ← resolveRm rr 0 dst
    match src with
    | .imm c => do
      let iv ← resolveImmVal w c
      .ok (aluImmPacket k w d iv)
    | .regOrMem (.reg sr) => do
      let rs ← resolveReg64 sr
      .ok (aluRegRmPacket k w d rs)
    | .regOrMem (.mem sa) =>
      match d with
      | .mem _ => throw "ALU instruction cannot have two memory operands"
      | .reg rd => do
        let a ← resolveMemAddr rr 0 sa
        .ok (aluMemSrcPacket k w rd a)) resRip

@[expose] def encodeRmGrp (ic : String) (grp : BitVec 3) (op8 opV : UInt8) (w : Width)
    (rm : RegOrMem w) (resRip : Nat → ConstExpr → Except String (BitVec 32)) :
    Except String EncPacket :=
  withRipEst (fun rr => do
    let r ← resolveRm rr 0 rm
    let op := if w == .W8 then op8 else opV
    .ok { iclass := ic, spine := mkLegacySpine w false false r,
          opcodes := [op], modrm? := some (grp, r) }) resRip

@[expose] def encodeShiftOp (ic : String) (grp : BitVec 3) (w : Width) (dst : Dst w)
    (cnt : ShiftCountExpr) (resRip : Nat → ConstExpr → Except String (BitVec 32)) :
    Except String EncPacket :=
  withRipEst (fun rr => do
    let d ← resolveRm rr 0 dst
    let (op, imm) ← match cnt with
      | .cl => .ok (if w == .W8 then (0xD2 : UInt8) else 0xD3, Imm.none)
      | .imm8 c => do
        let v ← resolveImm8Const "shift count" c
        if v == 1#8 then .ok (if w == .W8 then (0xD0 : UInt8) else 0xD1, Imm.none)
        else .ok (if w == .W8 then (0xC0 : UInt8) else 0xC1, Imm.u8 v)
    .ok { iclass := ic, spine := mkLegacySpine w false false d,
          opcodes := [op], modrm? := some (grp, d), imm }) resRip

@[expose] def encodeDoubleShiftOp (ic : String) (opCl opImm : UInt8) (w : Width)
    (dst : Dst w) (src : Reg w) (cnt : ShiftCountExpr)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket := do
  if w == .W8 then throw s!"{ic} does not support W8"
  let rs ← resolveReg64 src
  withRipEst (fun rr => do
    let d ← resolveRm rr 0 dst
    let (op2, imm) ← match cnt with
      | .cl => .ok (opCl, Imm.none)
      | .imm8 c => do .ok (opImm, Imm.u8 (← resolveImm8Const "shift count" c))
    .ok { iclass := ic, spine := mkLegacySpine w false (regHi1 rs) d,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rs, d), imm }) resRip

@[expose] def encodeBmi2ShiftOp (ic : String) (pp : BitVec 2) (w : Width)
    (dst : Reg w) (src1 : RegOrMem w) (src2 : Reg w)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket := do
  if w != .W32 && w != .W64 then throw s!"{ic} requires W32/W64"
  let rd ← resolveReg64 dst
  let r2 ← resolveReg64 src2
  withRipEst (fun rr => do
    let s1 ← resolveRm rr 0 src1
    let (xBit, bBit) := rmRexXB s1
    .ok { iclass := ic,
          spine := .vex3 (regHi1 rd) xBit bBit 2#5 (w == .W64) (encReg64 r2) pp,
          opcodes := [0xF7], modrm? := some (regLo3 rd, s1) }) resRip

@[expose] def encodeMovOp (w : Width) (dst : Dst w) (src : Operand w)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket :=
  withRipEst (fun rr => do
    match src with
    | .imm c =>
      let v ← evalConstInt c
      let bv64 := BitVec.ofInt 64 v
      match dst with
      | .reg dr =>
        let r ← resolveReg64 dr
        if w == .W64 && !fitsImm32 bv64 then
          .ok { iclass := "MOV",
                spine := .legacy false false (mkRex? true false false (regHi1 r) false),
                opcodes := [], srm? := some (0xB8, r), imm := .u64 bv64 }
        else if w == .W64 then
          let iv ← resolveImmVal w c
          .ok { iclass := "MOV", spine := mkLegacySpine .W64 false false (.reg r),
                opcodes := [0xC7], modrm? := some (0#3, .reg r), imm := .u32 iv }
        else
          let iv ← resolveImmVal w c
          let base : UInt8 := if w == .W8 then 0xB0 else 0xB8
          let rex := mkRex? false false false (regHi1 r) (w == .W8 && isLow8Rex r)
          .ok { iclass := "MOV", spine := .legacy (w == .W16) false rex,
                opcodes := [], srm? := some (base, r), imm := mkImmWidth w iv }
      | .mem ma =>
        let iv ← resolveImmVal w c
        let a ← resolveMemAddr rr 0 ma
        let op : UInt8 := if w == .W8 then 0xC6 else 0xC7
        .ok { iclass := "MOV", spine := mkLegacySpine w false false (.mem a),
              opcodes := [op], modrm? := some (0#3, .mem a), imm := mkImmWidth w iv }
    | .regOrMem (.reg sr) =>
      let d ← resolveRm rr 0 dst
      let rs ← resolveReg64 sr
      let op : UInt8 := if w == .W8 then 0x88 else 0x89
      let e8 := w == .W8 && isLow8Rex rs
      .ok { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rs) d e8,
            opcodes := [op], modrm? := some (regLo3 rs, d) }
    | .regOrMem (.mem sa) =>
      match dst with
      | .mem _ => throw "mov cannot have two memory operands"
      | .reg dr =>
        let rd ← resolveReg64 dr
        let a ← resolveMemAddr rr 0 sa
        let op : UInt8 := if w == .W8 then 0x8A else 0x8B
        let e8 := w == .W8 && isLow8Rex rd
        .ok { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rd) (.mem a) e8,
              opcodes := [op], modrm? := some (regLo3 rd, .mem a) }) resRip

@[expose] def encodeMovsxOp (w wSrc : Width) (dst : Dst w) (src : RegOrMem wSrc)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket := do
  let rd ← match dst with | .reg r => resolveReg64 r | .mem _ => throw "movsx dst must be reg"
  let ok := (wSrc == .W8 && w != .W8) ||
    (wSrc == .W16 && (w == .W32 || w == .W64)) || (wSrc == .W32 && w == .W64)
  if !ok then throw "invalid movsx width pair"
  withRipEst (fun rr => do
    let s ← resolveRm rr 0 src
    let (ic, ops) : String × List UInt8 := match wSrc with
      | .W8 => ("MOVSX", [0x0F, 0xBE])
      | .W16 => ("MOVSX", [0x0F, 0xBF])
      | _ => ("MOVSXD", [0x63])
    let (x, b) := rmRexXB s
    let rex := mkRex? (w == .W64) (regHi1 rd) x b (rmNeed8 wSrc s)
    .ok { iclass := ic, spine := .legacy (w == .W16) false rex,
          opcodes := ops, modrm? := some (regLo3 rd, s) }) resRip

@[expose] def encodeMovzxOp (w wSrc : Width) (dst : Dst w) (src : RegOrMem wSrc)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket := do
  let rd ← match dst with | .reg r => resolveReg64 r | .mem _ => throw "movzx dst must be reg"
  let ok := (wSrc == .W8 && w != .W8) || (wSrc == .W16 && (w == .W32 || w == .W64))
  if !ok then throw "invalid movzx width pair"
  withRipEst (fun rr => do
    let s ← resolveRm rr 0 src
    let op2 : UInt8 := match wSrc with | .W8 => 0xB6 | _ => 0xB7
    let (x, b) := rmRexXB s
    let rex := mkRex? (w == .W64) (regHi1 rd) x b (rmNeed8 wSrc s)
    .ok { iclass := "MOVZX", spine := .legacy (w == .W16) false rex,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rd, s) }) resRip

@[expose] def encodeTestOp (w : Width) (a : RegOrMem w) (b : Operand w)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket :=
  withRipEst (fun rr => do
    let ra ← resolveRm rr 0 a
    match b with
    | .imm c =>
      let iv ← resolveImmVal w c
      if ra == .reg .rax then
        .ok { iclass := "TEST",
              spine := .legacy (w == .W16) false (mkRex? (w == .W64) false false false false),
              opcodes := [if w == .W8 then 0xA8 else 0xA9], imm := mkImmWidth w iv }
      else
        .ok { iclass := "TEST", spine := mkLegacySpine w false false ra,
              opcodes := [if w == .W8 then 0xF6 else 0xF7],
              modrm? := some (0#3, ra), imm := mkImmWidth w iv }
    | .regOrMem (.reg sr) =>
      let rs ← resolveReg64 sr
      let e8 := w == .W8 && isLow8Rex rs
      .ok { iclass := "TEST", spine := mkLegacySpine w false (regHi1 rs) ra e8,
            opcodes := [if w == .W8 then 0x84 else 0x85], modrm? := some (regLo3 rs, ra) }
    | .regOrMem (.mem _) => throw "test second operand cannot be memory") resRip

@[expose] def encodeImul2Op (w : Width) (d : Reg w) (s : Operand w)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) : Except String EncPacket := do
  if w == .W8 then throw "2-op imul does not support W8"
  let rd ← resolveReg64 d
  withRipEst (fun rr => do
    match s with
    | .imm c =>
      let iv ← resolveImmVal w c
      let spine := mkLegacySpine w false (regHi1 rd) (.reg rd)
      if fitsImm8 w iv then
        .ok { iclass := "IMUL", spine, opcodes := [0x6B],
              modrm? := some (regLo3 rd, .reg rd), imm := .u8 (iv.truncate 8) }
      else
        .ok { iclass := "IMUL", spine, opcodes := [0x69],
              modrm? := some (regLo3 rd, .reg rd), imm := mkImmWidth w iv }
    | .regOrMem rm =>
      let srm ← resolveRm rr 0 rm
      .ok { iclass := "IMUL", spine := mkLegacySpine w false (regHi1 rd) srm,
            opcodes := [0x0F, 0xAF], modrm? := some (regLo3 rd, srm) }) resRip

/-- Encode a `1..9`-byte Option-A NOP into its `EncPacket`. -/
@[expose] def encodeNopPacket (len : Nat) : Except String EncPacket :=
  match len with
  | 1 => .ok { iclass := "NOP", spine := .legacy false false none, opcodes := [0x90] }
  | 2 => .ok { iclass := "NOP", spine := .legacy true false none, opcodes := [0x90] }
  | 3 => .ok { iclass := "NOP", spine := .legacy false false none, opcodes := [0x0F, 0x1F],
               modrm? := some (0#3, .mem (.baseDisp .rax .none)) }
  | 4 => .ok { iclass := "NOP", spine := .legacy false false none, opcodes := [0x0F, 0x1F],
               modrm? := some (0#3, .mem (.baseDisp .rax (.disp8 0#8))) }
  | 5 => .ok { iclass := "NOP", spine := .legacy false false none, opcodes := [0x0F, 0x1F],
               modrm? := some (0#3, .mem (.sib .rax .rax .W8 (.disp8 0#8))) }
  | 6 => .ok { iclass := "NOP", spine := .legacy true false none, opcodes := [0x0F, 0x1F],
               modrm? := some (0#3, .mem (.sib .rax .rax .W8 (.disp8 0#8))) }
  | 7 => .ok { iclass := "NOP", spine := .legacy false false none, opcodes := [0x0F, 0x1F],
               modrm? := some (0#3, .mem (.baseDisp .rax (.disp32 0#32))) }
  | 8 => .ok { iclass := "NOP", spine := .legacy false false none, opcodes := [0x0F, 0x1F],
               modrm? := some (0#3, .mem (.sib .rax .rax .W8 (.disp32 0#32))) }
  | 9 => .ok { iclass := "NOP", spine := .legacy true false none, opcodes := [0x0F, 0x1F],
               modrm? := some (0#3, .mem (.sib .rax .rax .W8 (.disp32 0#32))) }
  | _ => throw s!"nop requires length in 1..9, got {len}"

/-- Resolve and encode any non-branch `Kraken.X64.Instr` into an `EncPacket`. -/
@[expose] def encodeMovups (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d s : AvxRegOrMem .W128) : Except String EncPacket :=
  match d, s with
  | .avx (.xmm rd), .avx (.xmm rs) => do
    let some r64d := xmmToReg64? rd | throw "movups requires XMM0..XMM15"
    let some r64s := xmmToReg64? rs | throw "movups requires XMM0..XMM15"
    .ok { iclass := "MOVUPS",
          spine := .legacy false false (mkRex? false (regHi1 r64d) false (regHi1 r64s) false),
          opcodes := [0x0F, 0x10], modrm? := some (regLo3 r64d, .reg r64s) }
  | .avx (.xmm rd), .mem a => do
    let some r64d := xmmToReg64? rd | throw "movups requires XMM0..XMM15"
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "MOVUPS",
            spine := .legacy false false (mkRex? false (regHi1 r64d) x b false),
            opcodes := [0x0F, 0x10], modrm? := some (regLo3 r64d, .mem ma) }) resRip
  | .mem a, .avx (.xmm rs) => do
    let some r64s := xmmToReg64? rs | throw "movups requires XMM0..XMM15"
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "MOVUPS",
            spine := .legacy false false (mkRex? false (regHi1 r64s) x b false),
            opcodes := [0x0F, 0x11], modrm? := some (regLo3 r64s, .mem ma) }) resRip
  | .mem _, .mem _ => throw "movups does not support mem-to-mem"

@[expose] def avxRegToReg64? {w : AvxWidth} (reg : AvxReg w) : Option Reg64 :=
  match reg with
  | .xmm r => xmmToReg64? r
  | .ymm r => xmmToReg64? r
  | .zmm _ => none

@[expose] def encodeSseMove (ic : String) (h66 hF3 : Bool) (opLoad opStore : UInt8)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d s : AvxRegOrMem .W128) : Except String EncPacket :=
  match d, s with
  | .avx (.xmm rd), .avx (.xmm rs) => do
    let some r64d := xmmToReg64? rd | throw s!"{ic} requires XMM0..XMM15"
    let some r64s := xmmToReg64? rs | throw s!"{ic} requires XMM0..XMM15"
    .ok { iclass := ic,
          spine := .legacy h66 hF3 (mkRex? false (regHi1 r64d) false (regHi1 r64s) false),
          opcodes := [0x0F, opLoad], modrm? := some (regLo3 r64d, .reg r64s) }
  | .avx (.xmm rd), .mem a => do
    let some r64d := xmmToReg64? rd | throw s!"{ic} requires XMM0..XMM15"
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := .legacy h66 hF3 (mkRex? false (regHi1 r64d) x b false),
            opcodes := [0x0F, opLoad], modrm? := some (regLo3 r64d, .mem ma) }) resRip
  | .mem a, .avx (.xmm rs) => do
    let some r64s := xmmToReg64? rs | throw s!"{ic} requires XMM0..XMM15"
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := .legacy h66 hF3 (mkRex? false (regHi1 r64s) x b false),
            opcodes := [0x0F, opStore], modrm? := some (regLo3 r64s, .mem ma) }) resRip
  | .mem _, .mem _ => throw s!"{ic} does not support mem-to-mem"

@[expose] def encodeSseBinOp (ic : String) (h66 : Bool) (opcodes : List UInt8)
    (imm? : Option ConstExpr) (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d s : AvxRegOrMem .W128) : Except String EncPacket := do
  let .avx (.xmm rd) := d | throw s!"{ic} destination must be XMM0..XMM15"
  let some r64d := xmmToReg64? rd | throw s!"{ic} requires XMM0..XMM15"
  let pktImm ← match imm? with
    | none => .ok Imm.none
    | some c => do .ok (.u8 (← resolveImm8Const ic c))
  match s with
  | .avx (.xmm rs) => do
    let some r64s := xmmToReg64? rs | throw s!"{ic} requires XMM0..XMM15"
    .ok { iclass := ic,
          spine := .legacy h66 false (mkRex? false (regHi1 r64d) false (regHi1 r64s) false),
          opcodes, modrm? := some (regLo3 r64d, .reg r64s), imm := pktImm }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := .legacy h66 false (mkRex? false (regHi1 r64d) x b false),
            opcodes, modrm? := some (regLo3 r64d, .mem ma), imm := pktImm }) resRip

@[expose] def encodeVexMove (ic : String) (pp : BitVec 2) (opLoad opStore : UInt8)
    (aw : AvxWidth) (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d s : AvxRegOrMem aw) : Except String EncPacket := do
  if aw != .W128 && aw != .W256 then throw s!"{ic} requires W128 or W256"
  let l := aw == .W256
  match d, s with
  | .avx rd, .avx rs => do
    let some r64d := avxRegToReg64? rd | throw s!"{ic} requires XMM0..15 / YMM0..15"
    let some r64s := avxRegToReg64? rs | throw s!"{ic} requires XMM0..15 / YMM0..15"
    .ok { iclass := ic,
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 1#5 false 0#4 l pp,
          opcodes := [opLoad], modrm? := some (regLo3 r64d, .reg r64s) }
  | .avx rd, .mem a => do
    let some r64d := avxRegToReg64? rd | throw s!"{ic} requires XMM0..15 / YMM0..15"
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := .vexAvx (regHi1 r64d) x b 1#5 false 0#4 l pp,
            opcodes := [opLoad], modrm? := some (regLo3 r64d, .mem ma) }) resRip
  | .mem a, .avx rs => do
    let some r64s := avxRegToReg64? rs | throw s!"{ic} requires XMM0..15 / YMM0..15"
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := .vexAvx (regHi1 r64s) x b 1#5 false 0#4 l pp,
            opcodes := [opStore], modrm? := some (regLo3 r64s, .mem ma) }) resRip
  | .mem _, .mem _ => throw s!"{ic} does not support mem-to-mem"

@[expose] def encodeVexGprXfer (isOut : Bool) (n : Width)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rx : RegMm) (gprRm : RegOrMem n) : Except String EncPacket := do
  if n != .W32 && n != .W64 then throw "vmovd/vmovq requires W32 or W64"
  let some r64x := xmmToReg64? rx | throw "vmovd/vmovq requires XMM0..XMM15"
  let ic := if n == .W64 then "VMOVQ" else "VMOVD"
  match gprRm with
  | .reg r => do
    let r64g ← resolveReg64 r
    let opc : UInt8 := if isOut then 0x7E else 0x6E
    .ok { iclass := ic,
          spine := .vexAvx (regHi1 r64x) false (regHi1 r64g) 1#5 (n == .W64) 0#4 false 1#2,
          opcodes := [opc], modrm? := some (regLo3 r64x, .reg r64g) }
  | .mem a =>
    let opc : UInt8 :=
      if n == .W64 then (if isOut then 0xD6 else 0x7E) else (if isOut then 0x7E else 0x6E)
    let pp : BitVec 2 :=
      if n == .W64 then (if isOut then 1#2 else 2#2) else 1#2
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := .vexAvx (regHi1 r64x) x b 1#5 false 0#4 false pp,
            opcodes := [opc], modrm? := some (regLo3 r64x, .mem ma) }) resRip

@[expose] def encodeVpaddd (aw : AvxWidth)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d s1 s2 : AvxRegOrMem aw) : Except String EncPacket := do
  if aw != .W128 && aw != .W256 then throw "vpaddd requires W128 or W256"
  let .avx rd := d | throw "vpaddd destination must be register"
  let .avx r1 := s1 | throw "vpaddd src1 must be register"
  let some r64d := avxRegToReg64? rd | throw "vpaddd requires XMM0..15 / YMM0..15"
  let some r64n := avxRegToReg64? r1 | throw "vpaddd requires XMM0..15 / YMM0..15"
  let l := aw == .W256
  match s2 with
  | .avx r2 => do
    let some r64s := avxRegToReg64? r2 | throw "vpaddd requires XMM0..15 / YMM0..15"
    .ok { iclass := "VPADDD",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 1#5 false (encReg64 r64n) l 1#2,
          opcodes := [0xFE], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VPADDD",
            spine := .vexAvx (regHi1 r64d) x b 1#5 false (encReg64 r64n) l 1#2,
            opcodes := [0xFE], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeVpsrld (aw : AvxWidth)
    (d s : AvxRegOrMem aw) (imm : ConstExpr) : Except String EncPacket := do
  if aw != .W128 && aw != .W256 then throw "vpsrld requires W128 or W256"
  let .avx rd := d | throw "vpsrld destination must be register"
  let .avx rs := s | throw "vpsrld source must be register in VEX"
  let some r64d := avxRegToReg64? rd | throw "vpsrld requires XMM0..15 / YMM0..15"
  let some r64s := avxRegToReg64? rs | throw "vpsrld requires XMM0..15 / YMM0..15"
  let imm8 ← resolveImm8Const "vpsrld" imm
  .ok { iclass := "VPSRLD",
        spine := .vexAvx false false (regHi1 r64s) 1#5 false (encReg64 r64d) (aw == .W256) 1#2,
        opcodes := [0x72], modrm? := some (2#3, .reg r64s), imm := .u8 imm8 }

@[expose] def encodeVexScalar3 (ic : String) (mmmmm : BitVec 5) (w : Bool)
    (pp : BitVec 2) (opc : UInt8)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd r1 : RegMm) (s2 : AvxRegOrMem .W128) : Except String EncPacket := do
  let some r64d := xmmToReg64? rd | throw s!"{ic} requires XMM0..XMM15"
  let some r64n := xmmToReg64? r1 | throw s!"{ic} requires XMM0..XMM15"
  match s2 with
  | .avx (.xmm r2) => do
    let some r64s := xmmToReg64? r2 | throw s!"{ic} requires XMM0..XMM15"
    .ok { iclass := ic,
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) mmmmm w (encReg64 r64n) false pp,
          opcodes := [opc], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := .vexAvx (regHi1 r64d) x b mmmmm w (encReg64 r64n) false pp,
            opcodes := [opc], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeVexPd3 (ic : String) (mmmmm : BitVec 5) (w : Bool) (opc : UInt8)
    (aw : AvxWidth) (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd r1 : AvxReg aw) (s2 : AvxRegOrMem aw) : Except String EncPacket := do
  if aw != .W128 && aw != .W256 then throw s!"{ic} requires W128 or W256"
  let l := aw == .W256
  let some r64d := avxRegToReg64? rd | throw s!"{ic} requires XMM0..15 / YMM0..15"
  let some r64n := avxRegToReg64? r1 | throw s!"{ic} requires XMM0..15 / YMM0..15"
  match s2 with
  | .avx r2 => do
    let some r64s := avxRegToReg64? r2 | throw s!"{ic} requires XMM0..15 / YMM0..15"
    .ok { iclass := ic,
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) mmmmm w (encReg64 r64n) l 1#2,
          opcodes := [opc], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := .vexAvx (regHi1 r64d) x b mmmmm w (encReg64 r64n) l 1#2,
            opcodes := [opc], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeVexShiftQ (ic : String) (regExt : BitVec 3) (aw : AvxWidth)
    (rd rs : AvxReg aw) (imm : ConstExpr) : Except String EncPacket := do
  if aw != .W128 && aw != .W256 then throw s!"{ic} requires W128 or W256"
  let some r64d := avxRegToReg64? rd | throw s!"{ic} requires XMM0..15 / YMM0..15"
  let some r64s := avxRegToReg64? rs | throw s!"{ic} requires XMM0..15 / YMM0..15"
  let imm8 ← resolveImm8Const ic imm
  .ok { iclass := ic,
        spine := .vexAvx false false (regHi1 r64s) 1#5 false (encReg64 r64d) (aw == .W256) 1#2,
        opcodes := [0x73], modrm? := some (regExt, .reg r64s), imm := .u8 imm8 }

@[expose] def encodeVbroadcastsd (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd : RegMm) (s : AvxRegOrMem .W128) : Except String EncPacket := do
  let some r64d := xmmToReg64? rd | throw "vbroadcastsd requires YMM0..YMM15"
  match s with
  | .avx (.xmm rs) => do
    let some r64s := xmmToReg64? rs | throw "vbroadcastsd requires XMM0..XMM15"
    .ok { iclass := "VBROADCASTSD",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 2#5 false 0#4 true 1#2,
          opcodes := [0x19], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VBROADCASTSD",
            spine := .vexAvx (regHi1 r64d) x b 2#5 false 0#4 true 1#2,
            opcodes := [0x19], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeVcvtps2pd (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd : RegMm) (s : AvxRegOrMem .W128) : Except String EncPacket := do
  let some r64d := xmmToReg64? rd | throw "vcvtps2pd requires YMM0..YMM15"
  match s with
  | .avx (.xmm rs) => do
    let some r64s := xmmToReg64? rs | throw "vcvtps2pd requires XMM0..XMM15"
    .ok { iclass := "VCVTPS2PD",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 1#5 false 0#4 true 0#2,
          opcodes := [0x5A], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VCVTPS2PD",
            spine := .vexAvx (regHi1 r64d) x b 1#5 false 0#4 true 0#2,
            opcodes := [0x5A], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeVinsertf128 (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd r1 : RegMm) (s2 : AvxRegOrMem .W128) (imm : ConstExpr) : Except String EncPacket := do
  let some r64d := xmmToReg64? rd | throw "vinsertf128 requires YMM0..YMM15"
  let some r64n := xmmToReg64? r1 | throw "vinsertf128 requires YMM0..YMM15"
  let imm8 ← resolveImm8Const "vinsertf128" imm
  match s2 with
  | .avx (.xmm rs) => do
    let some r64s := xmmToReg64? rs | throw "vinsertf128 requires XMM0..XMM15"
    .ok { iclass := "VINSERTF128",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 3#5 false (encReg64 r64n) true 1#2,
          opcodes := [0x18], modrm? := some (regLo3 r64d, .reg r64s), imm := .u8 imm8 }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VINSERTF128",
            spine := .vexAvx (regHi1 r64d) x b 3#5 false (encReg64 r64n) true 1#2,
            opcodes := [0x18], modrm? := some (regLo3 r64d, .mem ma), imm := .u8 imm8 }) resRip

@[expose] def encodeVextractf128 (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d : AvxDst .W128) (rs : RegMm) (imm : ConstExpr) : Except String EncPacket := do
  let some r64s := xmmToReg64? rs | throw "vextractf128 requires YMM0..YMM15"
  let imm8 ← resolveImm8Const "vextractf128" imm
  match d with
  | .avx (.xmm rd) => do
    let some r64d := xmmToReg64? rd | throw "vextractf128 requires XMM0..XMM15"
    .ok { iclass := "VEXTRACTF128",
          spine := .vexAvx (regHi1 r64s) false (regHi1 r64d) 3#5 false 0#4 true 1#2,
          opcodes := [0x19], modrm? := some (regLo3 r64s, .reg r64d), imm := .u8 imm8 }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VEXTRACTF128",
            spine := .vexAvx (regHi1 r64s) x b 3#5 false 0#4 true 1#2,
            opcodes := [0x19], modrm? := some (regLo3 r64s, .mem ma), imm := .u8 imm8 }) resRip

@[expose] def encodeVucomisd (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (r1 : RegMm) (s2 : AvxRegOrMem .W128) : Except String EncPacket := do
  let some r64d := xmmToReg64? r1 | throw "vucomisd requires XMM0..XMM15"
  match s2 with
  | .avx (.xmm r2) => do
    let some r64s := xmmToReg64? r2 | throw "vucomisd requires XMM0..XMM15"
    .ok { iclass := "VUCOMISD",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 1#5 false 0#4 false 1#2,
          opcodes := [0x2E], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VUCOMISD",
            spine := .vexAvx (regHi1 r64d) x b 1#5 false 0#4 false 1#2,
            opcodes := [0x2E], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeVcvtsi2sd (n : Width)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd r1 : RegMm) (s2 : RegOrMem n) : Except String EncPacket := do
  if n != .W32 && n != .W64 then throw "vcvtsi2sd requires W32 or W64"
  let some r64d := xmmToReg64? rd | throw "vcvtsi2sd requires XMM0..XMM15"
  let some r64n := xmmToReg64? r1 | throw "vcvtsi2sd requires XMM0..XMM15"
  match s2 with
  | .reg rg => do
    let r64s ← resolveReg64 rg
    .ok { iclass := "VCVTSI2SD",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 1#5 (n == .W64) (encReg64 r64n)
            false 3#2,
          opcodes := [0x2A], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VCVTSI2SD",
            spine := .vexAvx (regHi1 r64d) x b 1#5 (n == .W64) (encReg64 r64n) false 3#2,
            opcodes := [0x2A], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeVcvttsd2si (n : Width)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (dst : Reg n) (src : AvxRegOrMem .W128) : Except String EncPacket := do
  if n != .W32 && n != .W64 then throw "vcvttsd2si requires W32 or W64"
  let r64d ← resolveReg64 dst
  match src with
  | .avx (.xmm rs) => do
    let some r64s := xmmToReg64? rs | throw "vcvttsd2si requires XMM0..XMM15"
    .ok { iclass := "VCVTTSD2SI",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 1#5 (n == .W64) 0#4 false 3#2,
          opcodes := [0x2C], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VCVTTSD2SI",
            spine := .vexAvx (regHi1 r64d) x b 1#5 (n == .W64) 0#4 false 3#2,
            opcodes := [0x2C], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def mkEvex512Spine (r x b : Bool) (map : BitVec 3) (w : Bool)
    (vvvv : BitVec 4) (pp : BitVec 2) : Spine :=
  .evex r false x b map w vvvv false pp false 2#2 false 0#3

@[expose] def encodeEvexMove (ic : String) (w : Bool) (pp : BitVec 2) (opLoad opStore : UInt8)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d s : AvxRegOrMem .W512) : Except String EncPacket :=
  match d, s with
  | .avx (.zmm rd), .avx (.zmm rs) => do
    let some r64d := xmmToReg64? rd | throw s!"{ic} requires ZMM0..ZMM15"
    let some r64s := xmmToReg64? rs | throw s!"{ic} requires ZMM0..ZMM15"
    .ok { iclass := ic,
          spine := mkEvex512Spine (regHi1 r64d) false (regHi1 r64s) 1#3 w 0#4 pp,
          opcodes := [opLoad], modrm? := some (regLo3 r64d, .reg r64s) }
  | .avx (.zmm rd), .mem a => do
    let some r64d := xmmToReg64? rd | throw s!"{ic} requires ZMM0..ZMM15"
    withRipEst (fun rr => do
      let ma ← resolveMemAddrScaled 64 rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := mkEvex512Spine (regHi1 r64d) x b 1#3 w 0#4 pp,
            opcodes := [opLoad], modrm? := some (regLo3 r64d, .mem ma) }) resRip
  | .mem a, .avx (.zmm rs) => do
    let some r64s := xmmToReg64? rs | throw s!"{ic} requires ZMM0..ZMM15"
    withRipEst (fun rr => do
      let ma ← resolveMemAddrScaled 64 rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := mkEvex512Spine (regHi1 r64s) x b 1#3 w 0#4 pp,
            opcodes := [opStore], modrm? := some (regLo3 r64s, .mem ma) }) resRip
  | .mem _, .mem _ => throw s!"{ic} does not support mem-to-mem"

@[expose] def encodeEvexPd3 (ic : String) (map : BitVec 3) (w : Bool) (opc : UInt8)
    (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd r1 : RegMm) (s2 : AvxRegOrMem .W512) : Except String EncPacket := do
  let some r64d := xmmToReg64? rd | throw s!"{ic} requires ZMM0..ZMM15"
  let some r64n := xmmToReg64? r1 | throw s!"{ic} requires ZMM0..ZMM15"
  match s2 with
  | .avx (.zmm r2) => do
    let some r64s := xmmToReg64? r2 | throw s!"{ic} requires ZMM0..ZMM15"
    .ok { iclass := ic,
          spine := mkEvex512Spine (regHi1 r64d) false (regHi1 r64s) map w (encReg64 r64n) 1#2,
          opcodes := [opc], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddrScaled 64 rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := ic,
            spine := mkEvex512Spine (regHi1 r64d) x b map w (encReg64 r64n) 1#2,
            opcodes := [opc], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeEvexTernlogD (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d s2 s3 : AvxRegOrMem .W512) (imm : ConstExpr) : Except String EncPacket := do
  let .avx (.zmm rd) := d | throw "vpternlogd destination must be ZMM0..ZMM15"
  let .avx (.zmm r2) := s2 | throw "vpternlogd src2 must be ZMM0..ZMM15"
  let some r64d := xmmToReg64? rd | throw "vpternlogd requires ZMM0..ZMM15"
  let some r64n := xmmToReg64? r2 | throw "vpternlogd requires ZMM0..ZMM15"
  let imm8 ← resolveImm8Const "vpternlogd" imm
  match s3 with
  | .avx (.zmm r3) => do
    let some r64s := xmmToReg64? r3 | throw "vpternlogd requires ZMM0..ZMM15"
    .ok { iclass := "VPTERNLOGD",
          spine := mkEvex512Spine (regHi1 r64d) false (regHi1 r64s) 3#3 false (encReg64 r64n) 1#2,
          opcodes := [0x25], modrm? := some (regLo3 r64d, .reg r64s), imm := .u8 imm8 }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddrScaled 64 rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VPTERNLOGD",
            spine := mkEvex512Spine (regHi1 r64d) x b 3#3 false (encReg64 r64n) 1#2,
            opcodes := [0x25], modrm? := some (regLo3 r64d, .mem ma), imm := .u8 imm8 }) resRip

@[expose] def encodeEvexShiftQ (ic : String) (regExt : BitVec 3)
    (rd rs : RegMm) (imm : ConstExpr) : Except String EncPacket := do
  let some r64d := xmmToReg64? rd | throw s!"{ic} requires ZMM0..ZMM15"
  let some r64s := xmmToReg64? rs | throw s!"{ic} requires ZMM0..ZMM15"
  let imm8 ← resolveImm8Const ic imm
  .ok { iclass := ic,
        spine := mkEvex512Spine false false (regHi1 r64s) 1#3 true (encReg64 r64d) 1#2,
        opcodes := [0x73], modrm? := some (regExt, .reg r64s), imm := .u8 imm8 }

@[expose] def encodeEvexBroadcastSd (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd : RegMm) (s : AvxRegOrMem .W128) : Except String EncPacket := do
  let some r64d := xmmToReg64? rd | throw "vbroadcastsd requires ZMM0..ZMM15"
  match s with
  | .avx (.xmm rs) => do
    let some r64s := xmmToReg64? rs | throw "vbroadcastsd requires XMM0..XMM15"
    .ok { iclass := "VBROADCASTSD",
          spine := mkEvex512Spine (regHi1 r64d) false (regHi1 r64s) 2#3 true 0#4 1#2,
          opcodes := [0x19], modrm? := some (regLo3 r64d, .reg r64s) }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddrScaled 8 rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VBROADCASTSD",
            spine := mkEvex512Spine (regHi1 r64d) x b 2#3 true 0#4 1#2,
            opcodes := [0x19], modrm? := some (regLo3 r64d, .mem ma) }) resRip

@[expose] def encodeEvexInsert64x4 (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (rd r1 : RegMm) (s2 : AvxRegOrMem .W256) (imm : ConstExpr) : Except String EncPacket := do
  let some r64d := xmmToReg64? rd | throw "vinsertf64x4 requires ZMM0..ZMM15"
  let some r64n := xmmToReg64? r1 | throw "vinsertf64x4 requires ZMM0..ZMM15"
  let imm8 ← resolveImm8Const "vinsertf64x4" imm
  match s2 with
  | .avx (.ymm rs) => do
    let some r64s := xmmToReg64? rs | throw "vinsertf64x4 requires YMM0..YMM15"
    .ok { iclass := "VINSERTF64X4",
          spine := mkEvex512Spine (regHi1 r64d) false (regHi1 r64s) 3#3 true (encReg64 r64n) 1#2,
          opcodes := [0x1A], modrm? := some (regLo3 r64d, .reg r64s), imm := .u8 imm8 }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddrScaled 32 rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VINSERTF64X4",
            spine := mkEvex512Spine (regHi1 r64d) x b 3#3 true (encReg64 r64n) 1#2,
            opcodes := [0x1A], modrm? := some (regLo3 r64d, .mem ma), imm := .u8 imm8 }) resRip

@[expose] def encodeEvexExtract64x4 (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (d : AvxDst .W256) (rs : RegMm) (imm : ConstExpr) : Except String EncPacket := do
  let some r64s := xmmToReg64? rs | throw "vextractf64x4 requires ZMM0..ZMM15"
  let imm8 ← resolveImm8Const "vextractf64x4" imm
  match d with
  | .avx (.ymm rd) => do
    let some r64d := xmmToReg64? rd | throw "vextractf64x4 requires YMM0..YMM15"
    .ok { iclass := "VEXTRACTF64X4",
          spine := mkEvex512Spine (regHi1 r64s) false (regHi1 r64d) 3#3 true 0#4 1#2,
          opcodes := [0x1B], modrm? := some (regLo3 r64s, .reg r64d), imm := .u8 imm8 }
  | .mem a =>
    withRipEst (fun rr => do
      let ma ← resolveMemAddrScaled 32 rr 0 a
      let (x, b) := addrRexXB ma
      .ok { iclass := "VEXTRACTF64X4",
            spine := mkEvex512Spine (regHi1 r64s) x b 3#3 true 0#4 1#2,
            opcodes := [0x1B], modrm? := some (regLo3 r64s, .mem ma), imm := .u8 imm8 }) resRip

@[expose] def encodeAvxPacket (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (aw : AvxWidth) (op : AvxOperation aw) : Except String EncPacket :=
  match aw, op with
  | .W128, .movups d s => encodeMovups resRip d s
  | .W128, .movaps d s => encodeSseMove "MOVAPS" false false 0x28 0x29 resRip d s
  | .W128, .movdqu d s => encodeSseMove "MOVDQU" false true 0x6F 0x7F resRip d s
  | .W128, .movdqa d s => encodeSseMove "MOVDQA" true false 0x6F 0x7F resRip d s
  | .W128, .addps d s => encodeSseBinOp "ADDPS" false [0x0F, 0x58] none resRip d s
  | .W128, .subps d s => encodeSseBinOp "SUBPS" false [0x0F, 0x5C] none resRip d s
  | .W128, .padd .W32 d s => encodeSseBinOp "PADDD" true [0x0F, 0xFE] none resRip d s
  | .W128, .pshufb d s => encodeSseBinOp "PSHUFB" true [0x0F, 0x38, 0x00] none resRip d s
  | .W128, .sha256rnds2 d s => encodeSseBinOp "SHA256RNDS2" false [0x0F, 0x38, 0xCB] none resRip d s
  | .W128, .sha256msg1 d s => encodeSseBinOp "SHA256MSG1" false [0x0F, 0x38, 0xCC] none resRip d s
  | .W128, .sha256msg2 d s => encodeSseBinOp "SHA256MSG2" false [0x0F, 0x38, 0xCD] none resRip d s
  | .W128, .pshufd d s imm =>
    encodeSseBinOp "PSHUFD" true [0x0F, 0x70] (some imm) resRip d s
  | .W128, .palignr d s imm =>
    encodeSseBinOp "PALIGNR" true [0x0F, 0x3A, 0x0F] (some imm) resRip d s
  | .W128, .pblendw d s imm =>
    encodeSseBinOp "PBLENDW" true [0x0F, 0x3A, 0x0E] (some imm) resRip d s
  | .W128, .vmovIn n (.xmm rd) s => encodeVexGprXfer false n resRip rd s
  | .W128, .vmovOut n d (.xmm rs) => encodeVexGprXfer true n resRip rs d
  | .W128, .vmovq (.xmm rd) (.xmm rs) => do
    let some r64d := xmmToReg64? rd | throw "vmovq requires XMM0..XMM15"
    let some r64s := xmmToReg64? rs | throw "vmovq requires XMM0..XMM15"
    .ok { iclass := "VMOVQ",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 1#5 false 0#4 false 2#2,
          opcodes := [0x7E], modrm? := some (regLo3 r64d, .reg r64s) }
  | .W128, .vzeroupper =>
    .ok { iclass := "VZEROUPPER",
          spine := .vexAvx false false false 1#5 false 0#4 false 0#2,
          opcodes := [0x77] }
  | aw, .vmovups d s => encodeVexMove "VMOVUPS" 0#2 0x10 0x11 aw resRip d s
  | aw, .vmovdqu d s => encodeVexMove "VMOVDQU" 2#2 0x6F 0x7F aw resRip d s
  | aw, .vpadd .W32 d s1 s2 => encodeVpaddd aw resRip d s1 s2
  | aw, .vpsrl .W32 d s (.imm8 imm) => encodeVpsrld aw d s imm
  | .W128, .vaddsd (.xmm rd) (.xmm r1) s2 =>
    encodeVexScalar3 "VADDSD" 1#5 false 3#2 0x58 resRip rd r1 s2
  | .W128, .vsubsd (.xmm rd) (.xmm r1) s2 =>
    encodeVexScalar3 "VSUBSD" 1#5 false 3#2 0x5C resRip rd r1 s2
  | .W128, .vmulsd (.xmm rd) (.xmm r1) s2 =>
    encodeVexScalar3 "VMULSD" 1#5 false 3#2 0x59 resRip rd r1 s2
  | .W128, .vdivsd (.xmm rd) (.xmm r1) s2 =>
    encodeVexScalar3 "VDIVSD" 1#5 false 3#2 0x5E resRip rd r1 s2
  | .W128, .vsqrtsd (.xmm rd) (.xmm r1) s2 =>
    encodeVexScalar3 "VSQRTSD" 1#5 false 3#2 0x51 resRip rd r1 s2
  | .W128, .vfmadd231sd (.xmm rd) (.xmm r1) s2 =>
    encodeVexScalar3 "VFMADD231SD" 2#5 true 1#2 0xB9 resRip rd r1 s2
  | .W128, .vucomisd (.xmm r1) s2 => encodeVucomisd resRip r1 s2
  | .W128, .vcvtsi2sd n (.xmm rd) (.xmm r1) s2 => encodeVcvtsi2sd n resRip rd r1 s2
  | .W128, .vcvttsd2si n rd s => encodeVcvttsd2si n resRip rd s
  | .W512, .vmovdqu32 d s => encodeEvexMove "VMOVDQU32" false 2#2 0x6F 0x7F resRip d s
  | .W512, .vmovupd d s => encodeEvexMove "VMOVUPD" true 1#2 0x10 0x11 resRip d s
  | .W512, .vaddpd (.zmm rd) (.zmm r1) s2 =>
    encodeEvexPd3 "VADDPD" 1#3 true 0x58 resRip rd r1 s2
  | .W512, .vsubpd (.zmm rd) (.zmm r1) s2 =>
    encodeEvexPd3 "VSUBPD" 1#3 true 0x5C resRip rd r1 s2
  | .W512, .vmulpd (.zmm rd) (.zmm r1) s2 =>
    encodeEvexPd3 "VMULPD" 1#3 true 0x59 resRip rd r1 s2
  | .W512, .vfmadd231pd (.zmm rd) (.zmm r1) s2 =>
    encodeEvexPd3 "VFMADD231PD" 2#3 true 0xB8 resRip rd r1 s2
  | .W512, .vpandq (.zmm rd) (.zmm r1) s2 =>
    encodeEvexPd3 "VPANDQ" 1#3 true 0xDB resRip rd r1 s2
  | .W512, .vpxorq (.zmm rd) (.zmm r1) s2 =>
    encodeEvexPd3 "VPXORQ" 1#3 true 0xEF resRip rd r1 s2
  | .W512, .vpternlog .W32 d s2 s3 imm => encodeEvexTernlogD resRip d s2 s3 imm
  | .W512, .vpsrl .W64 (.avx (.zmm rd)) (.avx (.zmm rs)) (.imm8 imm) =>
    encodeEvexShiftQ "VPSRLQ" 2#3 rd rs imm
  | .W512, .vpsll .W64 (.avx (.zmm rd)) (.avx (.zmm rs)) (.imm8 imm) =>
    encodeEvexShiftQ "VPSLLQ" 6#3 rd rs imm
  | .W512, .vbroadcastsd (.zmm rd) s => encodeEvexBroadcastSd resRip rd s
  | .W512, .vinsertf64x4 (.zmm rd) (.zmm r1) s2 imm =>
    encodeEvexInsert64x4 resRip rd r1 s2 imm
  | .W512, .vextractf64x4 d (.zmm rs) imm => encodeEvexExtract64x4 resRip d rs imm
  | aw, .vpand (.avx rd) (.avx r1) s2 => encodeVexPd3 "VPAND" 1#5 false 0xDB aw resRip rd r1 s2
  | aw, .vpxor (.avx rd) (.avx r1) s2 => encodeVexPd3 "VPXOR" 1#5 false 0xEF aw resRip rd r1 s2
  | aw, .vpcmpeq .W32 (.avx rd) (.avx r1) s2 =>
    encodeVexPd3 "VPCMPEQD" 1#5 false 0x76 aw resRip rd r1 s2
  | aw, .vpsrl .W64 (.avx rd) (.avx rs) (.imm8 imm) => encodeVexShiftQ "VPSRLQ" 2#3 aw rd rs imm
  | aw, .vpsll .W64 (.avx rd) (.avx rs) (.imm8 imm) => encodeVexShiftQ "VPSLLQ" 6#3 aw rd rs imm
  | aw, .vaddpd rd r1 s2 => encodeVexPd3 "VADDPD" 1#5 false 0x58 aw resRip rd r1 s2
  | aw, .vsubpd rd r1 s2 => encodeVexPd3 "VSUBPD" 1#5 false 0x5C aw resRip rd r1 s2
  | aw, .vmulpd rd r1 s2 => encodeVexPd3 "VMULPD" 1#5 false 0x59 aw resRip rd r1 s2
  | aw, .vfmadd231pd rd r1 s2 => encodeVexPd3 "VFMADD231PD" 2#5 true 0xB8 aw resRip rd r1 s2
  | .W256, .vbroadcastsd (.ymm rd) s => encodeVbroadcastsd resRip rd s
  | .W256, .vcvtps2pd (.ymm rd) s => encodeVcvtps2pd resRip rd s
  | aw, .vunpcklpd rd r1 s2 => encodeVexPd3 "VUNPCKLPD" 1#5 false 0x14 aw resRip rd r1 s2
  | aw, .vunpckhpd rd r1 s2 => encodeVexPd3 "VUNPCKHPD" 1#5 false 0x15 aw resRip rd r1 s2
  | .W256, .vinsertf128 (.ymm rd) (.ymm r1) s2 imm => encodeVinsertf128 resRip rd r1 s2 imm
  | .W256, .vextractf128 d (.ymm rs) imm => encodeVextractf128 resRip d rs imm
  | _, _ => throw "unsupported Kraken.X64 AVX/EVEX operation"

@[expose] def encodeNonBranchPacket (resRip : Nat → ConstExpr → Except String (BitVec 32)) :
    Instr → Except String EncPacket
  | .regular aw w .nop =>
    match nopLen? aw w with
    | some len => encodeNopPacket len
    | none => throw "unsupported nop width"
  | .regular .W64 w op =>
    match op with
    | .add d s => encodeAluOp .add w d s resRip
    | .or  d s => encodeAluOp .or  w d s resRip
    | .adc d s => encodeAluOp .adc w d s resRip
    | .sbb d s => encodeAluOp .sbb w d s resRip
    | .and d s => encodeAluOp .and w d s resRip
    | .sub d s => encodeAluOp .sub w d s resRip
    | .xor d s => encodeAluOp .xor w d s resRip
    | .cmp a b => encodeAluOp .cmp w a b resRip
    | .not d => encodeRmGrp "NOT" 2#3 0xF6 0xF7 w d resRip
    | .neg d => encodeRmGrp "NEG" 3#3 0xF6 0xF7 w d resRip
    | .mul d => encodeRmGrp "MUL" 4#3 0xF6 0xF7 w d resRip
    | .imul1 d => encodeRmGrp "IMUL" 5#3 0xF6 0xF7 w d resRip
    | .div d => encodeRmGrp "DIV" 6#3 0xF6 0xF7 w d resRip
    | .idiv d => encodeRmGrp "IDIV" 7#3 0xF6 0xF7 w d resRip
    | .inc d => encodeRmGrp "INC" 0#3 0xFE 0xFF w d resRip
    | .dec d => encodeRmGrp "DEC" 1#3 0xFE 0xFF w d resRip
    | .rol d c => encodeShiftOp "ROL" 0#3 w d c resRip
    | .ror d c => encodeShiftOp "ROR" 1#3 w d c resRip
    | .shl d c => encodeShiftOp "SHL" 4#3 w d c resRip
    | .shr d c => encodeShiftOp "SHR" 5#3 w d c resRip
    | .sar d c => encodeShiftOp "SAR" 7#3 w d c resRip
    | .shld d s c => encodeDoubleShiftOp "SHLD" 0xA5 0xA4 w d s c resRip
    | .shrd d s c => encodeDoubleShiftOp "SHRD" 0xAD 0xAC w d s c resRip
    | .shlx d s1 s2 => encodeBmi2ShiftOp "SHLX" 1#2 w d s1 s2 resRip
    | .sarx d s1 s2 => encodeBmi2ShiftOp "SARX" 2#2 w d s1 s2 resRip
    | .shrx d s1 s2 => encodeBmi2ShiftOp "SHRX" 3#2 w d s1 s2 resRip
    | .popcnt d s | .tzcnt d s | .lzcnt d s => do
      if w == .W8 then throw "bitcnt does not support W8"
      let (ic, op2) := match op with
        | .popcnt .. => ("POPCNT", (0xB8 : UInt8))
        | .tzcnt .. => ("TZCNT", 0xBC)
        | _ => ("LZCNT", 0xBD)
      let rd ← resolveReg64 d
      withRipEst (fun rr => do
        let srm ← resolveRm rr 0 s
        .ok { iclass := ic, spine := mkLegacySpine w true (regHi1 rd) srm,
              opcodes := [0x0F, op2], modrm? := some (regLo3 rd, srm) }) resRip
    | .adcx d s | .adox d s => do
      if w != .W32 && w != .W64 then throw "adcx/adox requires W32/W64"
      let isO := match op with | .adox .. => true | _ => false
      let rd ← resolveReg64 d
      withRipEst (fun rr => do
        let srm ← resolveRm rr 0 s
        let (x, b) := rmRexXB srm
        let rex := mkRex? (w == .W64) (regHi1 rd) x b false
        .ok { iclass := if isO then "ADOX" else "ADCX",
              spine := .legacy (!isO) isO rex,
              opcodes := [0x0F, 0x38, 0xF6], modrm? := some (regLo3 rd, srm) }) resRip
    | .mov d s => encodeMovOp w d s resRip
    | .movsx (w' := wSrc) d s => encodeMovsxOp w wSrc d s resRip
    | .movzx (w' := wSrc) d s => encodeMovzxOp w wSrc d s resRip
    | .setcc cc d => do
      if w != .W8 then throw "setcc requires W8"
      withRipEst (fun rr => do
        let rm ← resolveRm rr 0 d
        .ok { iclass := "SET" ++ condIclass cc,
              spine := .legacy false false
                (mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm)),
              opcodes := [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)],
              modrm? := some (0#3, rm) }) resRip
    | .cmovcc cc d s => do
      if w == .W8 then throw "cmovcc does not support W8"
      let rd ← resolveReg64 d
      withRipEst (fun rr => do
        let rm ← resolveRm rr 0 s
        .ok { iclass := "CMOV" ++ condIclass cc,
              spine := mkLegacySpine w false (regHi1 rd) rm,
              opcodes := [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)],
              modrm? := some (regLo3 rd, rm) }) resRip
    | .lea d a => do
      if w == .W8 then throw "lea does not support W8"
      let rd ← resolveReg64 d
      withRipEst (fun rr => do
        let ma ← resolveMemAddr rr 0 a
        .ok { iclass := "LEA", spine := mkLegacySpine w false (regHi1 rd) (.mem ma),
              opcodes := [0x8D], modrm? := some (regLo3 rd, .mem ma) }) resRip
    | .test a b => encodeTestOp w a b resRip
    | .imul none (.reg d) s => encodeImul2Op w d s resRip
    | .imul .. => throw "only 2-op reg-dst imul supported"
    | .bswap d => do
      if w != .W32 && w != .W64 then throw "bswap requires W32/W64"
      let rd ← resolveReg64 d
      .ok { iclass := "BSWAP",
            spine := .legacy false false (mkRex? (w == .W64) false false (regHi1 rd) false),
            opcodes := [0x0F], srm? := some (0xC8, rd) }
    | .rorx d s c => do
      if w != .W32 && w != .W64 then throw "rorx requires W32/W64"
      let rd ← resolveReg64 d
      let imm ← resolveImm8Const "rorx" c
      withRipEst (fun rr => do
        let srm ← resolveRm rr 0 s
        let (x, b) := rmRexXB srm
        .ok { iclass := "RORX",
              spine := .vex3 (regHi1 rd) x b 3#5 (w == .W64) 0#4 3#2,
              opcodes := [0xF0], modrm? := some (regLo3 rd, srm), imm := .u8 imm }) resRip
    | .mulx hi lo s => do
      if w != .W32 && w != .W64 then throw "mulx requires W32/W64"
      let rhi ← resolveReg64 hi; let rlo ← resolveReg64 lo
      withRipEst (fun rr => do
        let srm ← resolveRm rr 0 s
        let (x, b) := rmRexXB srm
        .ok { iclass := "MULX",
              spine := .vex3 (regHi1 rhi) x b 2#5 (w == .W64) (encReg64 rlo) 3#2,
              opcodes := [0xF6], modrm? := some (regLo3 rhi, srm) }) resRip
    | .jmp (.reg r) => do
      if w != .W64 then throw "jmp reg requires W64"
      let rr ← resolveReg64 r
      .ok { iclass := "JMP",
            spine := .legacy false false (mkRex? false false false (regHi1 rr) false),
            opcodes := [0xFF], modrm? := some (4#3, .reg rr) }
    | .jmp (.mem a) => do
      if w != .W64 then throw "jmp mem requires W64"
      withRipEst (fun rr => do
        let ma ← resolveMemAddr rr 0 a
        let (x, b) := addrRexXB ma
        .ok { iclass := "JMP", spine := .legacy false false (mkRex? false false x b false),
              opcodes := [0xFF], modrm? := some (4#3, .mem ma) }) resRip
    | .call (.reg r) => do
      if w != .W64 then throw "call reg requires W64"
      let rr ← resolveReg64 r
      .ok { iclass := "CALL_NEAR",
            spine := .legacy false false (mkRex? false false false (regHi1 rr) false),
            opcodes := [0xFF], modrm? := some (2#3, .reg rr) }
    | .call (.mem a) => do
      if w != .W64 then throw "call mem requires W64"
      withRipEst (fun rr => do
        let ma ← resolveMemAddr rr 0 a
        let (x, b) := addrRexXB ma
        .ok { iclass := "CALL_NEAR", spine := .legacy false false (mkRex? false false x b false),
              opcodes := [0xFF], modrm? := some (2#3, .mem ma) }) resRip
    | .push (.regOrMem (.reg r)) => do
      if w != .W64 then throw "push requires W64"
      let rr ← resolveReg64 r
      .ok { iclass := "PUSH",
            spine := .legacy false false (mkRex? false false false (regHi1 rr) false),
            opcodes := [], srm? := some (0x50, rr) }
    | .pop (.reg r) => do
      if w != .W64 then throw "pop requires W64"
      let rr ← resolveReg64 r
      .ok { iclass := "POP",
            spine := .legacy false false (mkRex? false false false (regHi1 rr) false),
            opcodes := [], srm? := some (0x58, rr) }
    | .ret => do
      if w != .W64 then throw "ret requires W64"
      .ok { iclass := "RET_NEAR", spine := .legacy false false none, opcodes := [0xC3] }
    | .prefetch hint a => do
      if w != .W64 then throw "prefetch requires W64"
      match hint with
      | .t0 | .t1 =>
        withRipEst (fun rr => do
          let ma ← resolveMemAddr rr 0 a
          let (x, b) := addrRexXB ma
          .ok { iclass := match hint with | .t0 => "PREFETCHT0" | _ => "PREFETCHT1",
                spine := .legacy false false (mkRex? false false x b false),
                opcodes := [0x0F, 0x18],
                modrm? := some (match hint with | .t0 => 1#3 | _ => 2#3, .mem ma) }) resRip
      | .t2 | .nta => throw "unsupported prefetch hint"
    | _ => throw "unsupported Kraken.X64 operation"
  | .avx .W64 aw op => encodeAvxPacket resRip aw op
  | _ => throw "unsupported Kraken.X64 instruction"

/-! ## 4. 2-Pass Parameterized `CodeBlob` Assembler (`assembleX64With`) -/

@[expose] def evalWordBytesX64 (n : Nat) (e : ConstExpr) : Option (List UInt8) :=
  if n != 1 && n != 2 && n != 4 && n != 8 then none
  else
    match evalConstInt e with
    | .ok v => some (Int.toBytes n v)
    | .error _ => none

/-- Evaluate a `ConstExpr` allowing symbolic label differences (e.g. `.sub (.label a) (.label b)`
for jump tables and relative `.word` entries) against resolved label offsets `lookup`. -/
@[expose] def evalConstIntWithLabels (lookup : String → Option Nat) :
    ConstExpr → Except String Int
  | .int64 i => .ok i.toInt
  | .label sym =>
    match lookup sym with
    | some off => .ok (Int.ofNat off)
    | none => .error s!"undefined label '{sym}' in .word expression"
  | .add a b => do .ok ((← evalConstIntWithLabels lookup a) + (← evalConstIntWithLabels lookup b))
  | .sub a b => do .ok ((← evalConstIntWithLabels lookup a) - (← evalConstIntWithLabels lookup b))
  | _ => .error "unsupported ConstExpr in symbolic .word"

/-- Encode an `n`-byte little-endian `.word` directive (`n ∈ {1, 2, 4, 8}`) supporting symbolic
label-difference expressions via `lookup`. -/
@[expose] def evalWordWithLabelsX64 (lookup : String → Option Nat) (n : Nat)
    (e : ConstExpr) : Except String (List UInt8) :=
  if n != 1 && n != 2 && n != 4 && n != 8 then
    .error s!"invalid .word width={n}"
  else do
    let v ← evalConstIntWithLabels lookup e
    .ok (Int.toBytes n v)

@[expose] def isRelBranchInstr : Instr → Option (Bool × CondCode × Except String (Sum String Int))
  | .regular .W64 .W64 (.jcc cc l) =>
    if l.isEmpty then some (true, cc, .error "jcc: empty label")
    else some (true, cc, .ok (.inl l))
  | .regular .W64 .W64 (.jmp (.rel c)) =>
    match extractRelLabel? c with
    | some l =>
      if l.isEmpty then some (false, .o, .error "jmp: empty label")
      else some (false, .o, .ok (.inl l))
    | none => some (false, .o, (evalConstInt c).map .inr)
  | _ => none

@[expose] def isRelCallInstr : Instr → Option (Except String (Sum String Int))
  | .regular .W64 .W64 (.call (.rel c)) =>
    match extractRelLabel? c with
    | some l =>
      if l.isEmpty then some (.error "call: empty label")
      else some (.ok (.inl l))
    | none => some ((evalConstInt c).map .inr)
  | _ => none

@[expose] def dirByteLen (rc : RelaxChoices) (brIdx : Nat) : Directive → Except String (Nat × Nat)
  | .label l => if l.isEmpty then throw "empty label" else .ok (0, brIdx)
  | .byteArray bs => .ok (bs.size, brIdx)
  | .word n e =>
    match evalWordBytesX64 n e with
    | some bs => .ok (bs.length, brIdx)
    | none => throw s!"invalid .word width={n}"
  | .align _ _ | .nop _ | .nops _ => throw "unsupported pseudo directive"
  | .instr ins =>
    match isRelBranchInstr ins with
    | some (isJcc, _, res) => do
      let _ ← res
      let isShort := rc.isShortBranch brIdx
      .ok (if isShort then 2 else if isJcc then 6 else 5, brIdx + 1)
    | none =>
      match isRelCallInstr ins with
      | some res => do let _ ← res; .ok (5, brIdx)
      | none => do
        let pkt ← encodeNonBranchPacket (fun _ _ => .ok 0#32) ins
        .ok ((encodePacket pkt).length, brIdx)

@[expose] def resolveBranchPacket (isJcc isShort : Bool) (cc : CondCode)
    (delta : Int) : Except String EncPacket := do
  if isShort then
    let d8 ← checkSignedBits "short branch" 8 delta
    pure (if isJcc then
      { iclass := "J" ++ condIclass cc, spine := .legacy false false none,
        opcodes := [UInt8.ofNat (0x70 + (encCond cc).toNat)], imm := .u8 d8 }
    else
      { iclass := "JMP", spine := .legacy false false none,
        opcodes := [0xEB], imm := .u8 d8 })
  else
    let d32 ← checkSignedBits "near branch" 32 delta
    pure (if isJcc then
      { iclass := "J" ++ condIclass cc, spine := .legacy false false none,
        opcodes := [0x0F, UInt8.ofNat (0x80 + (encCond cc).toNat)], imm := .u32 d32 }
    else
      { iclass := "JMP", spine := .legacy false false none,
        opcodes := [0xE9], imm := .u32 d32 })

@[expose] def encodeDirectiveAt (rc : RelaxChoices) (lookup : String → Option Nat)
    (curPc brIdx : Nat) : Directive → Except String (List UInt8 × Nat)
  | .label _ => .ok ([], brIdx)
  | .byteArray bs => .ok (bs.data.toList, brIdx)
  | .word n e =>
    match evalWordBytesX64 n e with
    | some bs => .ok (bs, brIdx)
    | none => throw s!"invalid .word width={n}"
  | .align _ _ | .nop _ | .nops _ => throw "unsupported pseudo directive"
  | .instr ins =>
    match isRelBranchInstr ins with
    | some (isJcc, cc, res) => do
      let tgt ← res
      let isShort := rc.isShortBranch brIdx
      let len := if isShort then 2 else if isJcc then 6 else 5
      let delta ← match tgt with
        | .inl sym =>
          let some tpc := lookup sym | throw s!"undefined branch target '{sym}'"
          .ok ((tpc : Int) - ((curPc + len : Nat) : Int))
        | .inr d => .ok d
      let pkt ← resolveBranchPacket isJcc isShort cc delta
      .ok (encodePacket pkt, brIdx + 1)
    | none =>
      match isRelCallInstr ins with
      | some res => do
        let tgt ← res
        let delta ← match tgt with
          | .inl sym =>
            let some tpc := lookup sym | throw s!"undefined call target '{sym}'"
            .ok ((tpc : Int) - ((curPc + 5 : Nat) : Int))
          | .inr d => .ok d
        let d32 ← checkSignedBits "call rel32" 32 delta
        let pkt : EncPacket :=
          { iclass := "CALL_NEAR", spine := .legacy false false none,
            opcodes := [0xE8], imm := .u32 d32 }
        .ok (encodePacket pkt, brIdx)
      | none => do
        let rr : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
          match extractRelLabel? disp with
          | some sym =>
            match lookup sym with
            | some tpc => checkSignedBits "ripRel32" 32 ((tpc : Int) - ((curPc + len : Nat) : Int))
            | none => .error s!"undefined RIP-relative target '{sym}'"
          | none => do checkSignedBits "ripRel32" 32 (← evalConstInt disp)
        let pkt ← encodeNonBranchPacket rr ins
        .ok (encodePacket pkt, brIdx)

@[expose] def pushBytes (buf : ByteArray) (bs : List UInt8) : ByteArray :=
  bs.foldl ByteArray.push buf

@[expose] def pass1Aux (rc : RelaxChoices) :
    List Directive → Nat → Nat → Std.HashMap String Nat →
    Except String (Std.HashMap String Nat × Nat)
  | [], pc, _, labels => .ok (labels, pc)
  | d :: rest, pc, brIdx, labels => do
    let labels' ← match d with
      | .label l =>
        if l.isEmpty then throw "empty label"
        if labels.contains l then throw s!"duplicate label '{l}'"
        .ok (labels.insert l pc)
      | _ => .ok labels
    let (sz, brIdx') ← dirByteLen rc brIdx d
    pass1Aux rc rest (pc + sz) brIdx' labels'

/-- Pass 1: collect unique labels -> byte offsets and total `.text` size. -/
@[expose] def pass1Layout (rc : RelaxChoices) (prog : Program) :
    Except String (Std.HashMap String Nat × Nat) :=
  pass1Aux rc prog 0 0 {}

@[expose] def emitProgAux (rc : RelaxChoices) (lookup : String → Option Nat) :
    List Directive → Nat → Nat → ByteArray → Except String ByteArray
  | [], _, _, acc => .ok acc
  | d :: rest, pc, brIdx, acc => do
    let (bs, brIdx') ← encodeDirectiveAt rc lookup pc brIdx d
    emitProgAux rc lookup rest (pc + bs.length) brIdx' (pushBytes acc bs)

/-- Prepend a 1-instruction `jmp rel32 entry` trampoline iff `entry? = some e` is not already
at byte offset `0`. Returns `(effectiveProg, infixStartIdx)`. -/
@[expose] def placeEntryZero (rc : RelaxChoices) (prog : Program) (entry? : Option String) :
    Except String (Program × Nat) := do
  match entry? with
  | none => pure (prog, 0)
  | some entryLbl =>
    let (lbls, _) ← pass1Layout rc prog
    let some off := lbls[entryLbl]?
      | throw s!"entry symbol '{entryLbl}' not defined"
    if off == 0 then
      pure (prog, 0)
    else
      let jmpTramp : Directive :=
        .instr (.regular .W64 .W64
          (.jmp (.rel (.sub (.label entryLbl) .after_current_instruction))))
      pure (jmpTramp :: prog, 1)

/-- Assemble `prog` into a closed, relocation-free `CodeBlob` (entry at offset `0`),
parameterized over `rc : RelaxChoices`. -/
@[expose] def assembleX64With (rc : RelaxChoices) (prog : Program)
    (entry? : Option String := none) :
    Except String CodeBlob := do
  if rc.alignLoopHeaders then
    throw "assembleX64With: loop-header alignment disabled in minimal v2"
  let (effProg, _) ← placeEntryZero rc prog entry?
  let (lbls, totalSz) ← pass1Layout rc effProg
  if !(totalSz < 2 ^ 64) then
    throw "assembleX64With: code size exceeds 2^64 bytes"
  let out ← emitProgAux rc (fun s => lbls[s]?) effProg 0 0 (ByteArray.emptyWithCapacity totalSz)
  pure (CodeBlob.mkChecked .x86_64 out)

/-- Split a byte alignment padding length into `1..9`-byte Option-A `.nop` lengths. -/
@[expose] def splitNopPad (n : Nat) : List Nat :=
  if n = 0 then []
  else if n ≤ 9 then [n]
  else 9 :: splitNopPad (n - 9)
termination_by n

theorem splitNopPad_bounds (n : Nat) : ∀ k, k ∈ splitNopPad n → 1 ≤ k ∧ k ≤ 9 := by
  intro k hk
  by_cases h0 : n = 0
  · subst h0; simp [splitNopPad] at hk
  · by_cases h9 : n ≤ 9
    · have hEq : splitNopPad n = [n] := by rw [splitNopPad]; simp [h0, h9]
      rw [hEq, List.mem_singleton] at hk; subst hk; omega
    · have hEq : splitNopPad n = 9 :: splitNopPad (n - 9) := by rw [splitNopPad]; simp [h0, h9]
      rw [hEq, List.mem_cons] at hk
      rcases hk with rfl | hrest
      · omega
      · exact splitNopPad_bounds (n - 9) k hrest
termination_by n

theorem splitNopPad_sum (n : Nat) : (splitNopPad n).sum = n := by
  by_cases h0 : n = 0
  · subst h0; simp [splitNopPad]
  · by_cases h9 : n ≤ 9
    · rw [splitNopPad]; simp [h0, h9]
    · rw [splitNopPad]; simp [h0, h9, splitNopPad_sum (n - 9)]; omega
termination_by n

@[expose] def nopDir (len : Nat) : Directive :=
  let p := nopWidths len
  .instr (.regular p.1 p.2 .nop)

/-- Insert Option-A multi-byte `.nop` padding directives before each `.label l` according to
`padNopsBeforeLabel l`. -/
@[expose] def insertPadNops (padNopsBeforeLabel : String → List Nat) : Program → Program
  | [] => []
  | .label l :: rest =>
    ((padNopsBeforeLabel l).map nopDir) ++ .label l :: insertPadNops padNopsBeforeLabel rest
  | d :: rest => d :: insertPadNops padNopsBeforeLabel rest

/-- Structural relation recording that `dirsAligned` refines `dirs` solely by inserting valid
`1..9`-byte `.nop` directives immediately before `.label _` directives. -/
inductive DirsNopPadded : Program → Program → Prop where
  | nil : DirsNopPadded [] []
  | label (l : String) (ks : List Nat) (hks : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 9)
      {rest rest' : Program} :
      DirsNopPadded rest rest' →
      DirsNopPadded (.label l :: rest) ((ks.map nopDir) ++ .label l :: rest')
  | cons (d : Directive) {rest rest' : Program} :
      DirsNopPadded rest rest' →
      DirsNopPadded (d :: rest) (d :: rest')

theorem insertPadNops_dirsNopPadded (padNopsBeforeLabel : String → List Nat)
    (hbounds : ∀ l k, k ∈ padNopsBeforeLabel l → 1 ≤ k ∧ k ≤ 9) :
    ∀ prog : Program, DirsNopPadded prog (insertPadNops padNopsBeforeLabel prog)
  | [] => .nil
  | .label l :: rest =>
    .label l (padNopsBeforeLabel l) (hbounds l)
      (insertPadNops_dirsNopPadded padNopsBeforeLabel hbounds rest)
  | .byteArray arr :: rest =>
    .cons (.byteArray arr) (insertPadNops_dirsNopPadded padNopsBeforeLabel hbounds rest)
  | .word n e :: rest =>
    .cons (.word n e) (insertPadNops_dirsNopPadded padNopsBeforeLabel hbounds rest)
  | .instr ins :: rest =>
    .cons (.instr ins) (insertPadNops_dirsNopPadded padNopsBeforeLabel hbounds rest)
  | .align a p :: rest =>
    .cons (.align a p) (insertPadNops_dirsNopPadded padNopsBeforeLabel hbounds rest)
  | .nop sz :: rest =>
    .cons (.nop sz) (insertPadNops_dirsNopPadded padNopsBeforeLabel hbounds rest)
  | .nops n :: rest =>
    .cons (.nops n) (insertPadNops_dirsNopPadded padNopsBeforeLabel hbounds rest)

/-- Default fixed-width `rel32` x86-64 assembler (`RelaxChoices.allRel32`). -/
@[expose] def assembleX64 (prog : Program) (entry? : Option String := none) :
    Except String CodeBlob :=
  assembleX64With .allRel32 prog entry?

/-! ## 6. Pure `ByteArray` & `CodeBlob` Readback Lemmas -/

theorem pushBytes_data_toList (buf : ByteArray) (bs : List UInt8) :
    (pushBytes buf bs).data.toList = buf.data.toList ++ bs := by
  induction bs generalizing buf with
  | nil => simp [pushBytes]
  | cons b bs ih =>
    simp only [pushBytes, List.foldl_cons] at ih ⊢
    rw [ih]
    have hp : (buf.push b).data.toList = buf.data.toList ++ [b] := by
      simp [ByteArray.push, Array.toList_push]
    rw [hp, List.append_assoc]
    rfl

theorem pushBytes_size (buf : ByteArray) (bs : List UInt8) :
    (pushBytes buf bs).size = buf.size + bs.length := by
  have hlen : ∀ a : ByteArray, a.size = a.data.toList.length := by
    intro a; rw [Array.length_toList]; rfl
  rw [hlen, hlen, pushBytes_data_toList, List.length_append]

theorem pushBytes_append (buf : ByteArray) (bs₁ bs₂ : List UInt8) :
    pushBytes (pushBytes buf bs₁) bs₂ = pushBytes buf (bs₁ ++ bs₂) := by
  simp only [pushBytes, List.foldl_append]

theorem byteArray_toList_extract (bs : ByteArray) (lo hi : Nat) :
    (bs.extract lo hi).data.toList = (bs.data.toList.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · have h1 : (bs.extract lo hi).data.toList.length = (bs.extract lo hi).size :=
      Array.length_toList
    have h2 : bs.data.toList.length = bs.size := Array.length_toList
    rw [h1, ByteArray.size_extract, List.length_take, List.length_drop, h2]
    omega
  · intro i h1 _
    have h1' : i < (bs.extract lo hi).size := by
      change i < (bs.extract lo hi).data.size
      rwa [← Array.length_toList]
    have hget := ByteArray.getElem_extract h1'
    change (bs.extract lo hi)[i] = ((bs.data.toList.drop lo).take (hi - lo))[i]
    rw [hget, List.getElem_take, List.getElem_drop]
    rfl

theorem pushBytes_extract_exact (acc : ByteArray) (bs tailBytes : List UInt8)
    {off : Nat} (hoff : acc.size = off) :
    ((pushBytes acc (bs ++ tailBytes)).extract off (off + bs.length)).data.toList = bs := by
  have hlen : acc.data.toList.length = off := by
    rw [Array.length_toList]; exact hoff
  rw [byteArray_toList_extract, pushBytes_data_toList, ← hlen, List.drop_left,
    Nat.add_sub_cancel_left, List.take_left]

theorem assembleX64With_mkChecked {rc : RelaxChoices} {prog : Program}
    {entry? : Option String} {blob : CodeBlob}
    (h : assembleX64With rc prog entry? = .ok blob) :
    blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
    CodeBlob.mkChecked .x86_64 blob.bytes = blob := by
  unfold assembleX64With at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · simp only [Except.ok.injEq] at h
            subst h
            exact ⟨rfl, CodeBlob.verifyDigest_mkChecked .x86_64 _,
              CodeBlob.eq_of_parts (CodeBlob.verifyDigest_mkChecked .x86_64 _)
                (CodeBlob.verifyDigest_mkChecked .x86_64 _) rfl rfl⟩

end LeanQbe.T.Amd64.AsmV2
