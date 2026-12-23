module

public import JasminRISCV.Word

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Jasmin-lang RISC-V Instruction Descriptors (`riscv_instr_decl.v`, `riscv_extra.v`, `arch_decl.v`)

Faithful Lean 4 translation of all 38 `riscv_op` instructions in `riscv_instr_decl.v`,
plus `riscv_extra_op` from `proofs/compiler/riscv_extra.v` and supporting descriptor types from
`proofs/arch/arch_decl.v`, `proofs/arch/arch_utils.v`, and `proofs/lang/sopn.v`.
-/

@[expose] public section

namespace JasminRISCV

/-- Low-level architecture type (`ltype` in `type.v`). -/
inductive LType
  | lbool
  | lword (ws : WSize)
  deriving DecidableEq, Repr, Inhabited

/-- Register ltype (`lreg := lword reg_size` in `arch_decl.v`). -/
@[simp] abbrev lreg : LType := .lword riscvRegSize

/-- Semantic values (`value` subset relevant to `arch_sem.v`). -/
inductive Value
  | vbool (b : Bool)
  | vword (ws : WSize) (w : BitVec ws.bits)
  | vundef (ty : LType)
  deriving Repr

/-- Error type (`error` in `utils.v`). -/
inductive JasminError
  | errType
  | errSemUndef
  | errAddrInvalid
  | errArith
  | errOob
  deriving DecidableEq, Repr, Inhabited

abbrev Exec := Except JasminError

/-- Truncate a word to a smaller or equal width (`truncate_word` in `word.v`). -/
def truncateWord (s : WSize) {s' : WSize} (w : BitVec s'.bits) : Exec (BitVec s.bits) :=
  match WSize.cmp s s' with
  | .eq => .ok (Word.zeroExtend s w)
  | .lt => .ok (Word.zeroExtend s w)
  | .gt => .error .errType

/-- Convert a `Value` to a word of size `ws` (`to_word` in `values.v`). -/
def toWord (ws : WSize) : Value → Exec (BitVec ws.bits)
  | .vword _ w => truncateWord ws w
  | .vundef (.lword _) => .error .errSemUndef
  | _ => .error .errType

/-- MSB handling when writing a sub-register (`msb_flag` in `arch_decl.v`). -/
inductive MsbFlag
  | msbClear
  | msbMerge
  deriving DecidableEq, Repr, Inhabited

/-- Data operand independent timing flag (`doit_t` in `sopn.v`). -/
inductive DoitT
  | doit
  | notDoit
  deriving DecidableEq, Repr, Inhabited

/-- Half-address immediate kind (`rip_imm_kind` in `arch_decl.v`). -/
inductive RipImmKind
  | ripLo16
  | ripHi16
  deriving DecidableEq, Repr, Inhabited

/-- Assembly instruction argument (`asm_arg` in `arch_decl.v`, empty `regx`/`xreg` omitted). -/
inductive AsmArg
  | condt (c : Condt)
  | imm (ws : WSize) (w : BitVec ws.bits)
  | immRip (k : RipImmKind) (p : BitVec riscvRegSize.bits)
  | reg (r : Register)
  | addr (a : Address)
  deriving Repr

/-- Implicit argument (`implicit_arg` in `arch_decl.v`, empty `rflag` omitted). -/
inductive ImplicitArg
  | reg (r : Register)
  deriving DecidableEq, Repr, Inhabited

/-- Memory vs address-computation operand kind (`addr_kind` in `arch_decl.v`). -/
inductive AddrKind
  | akCompute
  | akMem (al : Aligned)
  deriving DecidableEq, Repr, Inhabited

/-- Register constraint (`arg_constrained_register` in `arch_decl.v`). -/
inductive ArgConstrainedRegister
  | acrAny
  | acrExact (r : Register)
  | acrSubset (rs : List Register)
  deriving DecidableEq, Repr, Inhabited

/-- Argument descriptor (`arg_desc` in `arch_decl.v`). -/
inductive ArgDesc
  | adImplicit (ia : ImplicitArg)
  | adExplicit (k : AddrKind) (pos : Nat) (or_ : ArgConstrainedRegister)
  deriving DecidableEq, Repr, Inhabited

@[simp] def ea (n : Nat) : ArgDesc := .adExplicit (.akMem .aligned) n .acrAny
@[simp] def eu (n : Nat) : ArgDesc := .adExplicit (.akMem .unaligned) n .acrAny
@[simp] def ec (n : Nat) : ArgDesc := .adExplicit .akCompute n .acrAny

/-- Register constraint check (`check_oreg` in `arch_decl.v`). -/
def checkOreg (or_ : ArgConstrainedRegister) (ai : AsmArg) : Bool :=
  match or_, ai with
  | .acrExact r, .reg r' => r == r'
  | .acrExact _, .imm _ _ => true
  | .acrExact _, .immRip _ _ => true
  | .acrExact _, _ => false
  | .acrSubset rs, .reg r => !(r ∈ rs)
  | .acrSubset _, _ => false
  | .acrAny, _ => true

/-- Argument kind (`arg_kind` in `arch_decl.v`). -/
inductive ArgKind
  | caCond
  | caReg
  | caMem (checker : RiscvCAmemCond)
  | caImm (checker : Option RiscvCAimmCond) (ws : WSize)
  | caImmRip (k : RipImmKind)
  deriving DecidableEq, Repr

abbrev ArgKinds := List ArgKind
abbrev ArgsKinds := List ArgKinds
abbrev IArgsKinds := List ArgsKinds

def caImmSz (ws : WSize) : ArgKind := .caImm none ws

def akRegReg : IArgsKinds := [[[.caReg], [.caReg]]]
def akRegImm : IArgsKinds := [[[.caReg], [caImmSz riscvRegSize]]]
def akRegRegReg : IArgsKinds := [[[.caReg], [.caReg], [.caReg]]]
def akRegAddrLdst : IArgsKinds := [[[.caReg], [.caMem .ldst]]]
def akRegAddrLa : IArgsKinds := [[[.caReg], [.caMem .la]]]

/-- Check one argument against one `ArgKind` (`check_arg_kind` in `arch_decl.v`). -/
def checkArgKind (a : AsmArg) (cond : ArgKind) : Bool :=
  match a, cond with
  | .condt _, .caCond => true
  | .imm sz z, .caImm checker sz' =>
    (sz == sz') && match checker with
      | some c => riscvCheckCAimm c sz z
      | none => true
  | .immRip k _, .caImmRip k' => k == k'
  | .reg _, .caReg => true
  | .addr a, .caMem checker => riscvCheckCAmem checker a
  | _, _ => false

def checkArgKinds (a : AsmArg) (cond : ArgKinds) : Bool :=
  cond.any (checkArgKind a)

def checkArgsKinds (args : List AsmArg) (cond : ArgsKinds) : Bool :=
  args.length == cond.length && (args.zip cond).all fun (a, c) => checkArgKinds a c

def checkIArgsKinds (cond : IArgsKinds) (args : List AsmArg) : Bool :=
  cond.any (checkArgsKinds args)

/-- RISC-V instruction mnemonics (`riscv_op` in `riscv_instr_decl.v`). -/
inductive RiscvOp
  -- Arithmetic
  | ADD | ADDI | SUB
  -- Set less
  | SLT | SLTI | SLTU | SLTIU
  -- Logical
  | AND | ANDI | OR | ORI | XOR | XORI
  -- Shift
  | SLL | SLLI | SRL | SRLI | SRA | SRAI
  -- Pseudo-instructions
  | MV | LA | LI | NOT | NEG
  -- Loads & stores
  | LOAD (sg : Signedness) (ws : WSize)
  | STORE (ws : WSize)
  -- RV32M
  | MUL | MULH | MULHU | MULHSU
  | DIV | DIVU | REM | REMU
  -- Scalar AES (Zknd / Zkne)
  | AES32DSI | AES32DSMI | AES32ESI | AES32ESMI
  deriving DecidableEq, Repr, Inhabited

/-- Extra pseudo-ops (`riscv_extra_op` in `riscv_extra.v`). -/
inductive RiscvExtraOp
  | swap (ws : WSize)
  | addLargeImm
  deriving DecidableEq, Repr, Inhabited

/-- RISC-V instruction descriptor (`instr_desc_t` in `arch_decl.v`, adapted for Lean).
Every RISC-V descriptor in `riscv_instr_decl.v` has `id_safe = []`, `id_init = [IBool true]`,
and word-typed outputs. -/
structure InstrDesc where
  idValid     : Bool
  idDoit      : DoitT
  idMsbFlag   : MsbFlag
  idTin       : List LType
  idIn        : List ArgDesc
  idTout      : List LType
  idOut       : List ArgDesc
  idSemi      : List Value → Exec (List Value)
  idNargs     : Nat
  idArgsKinds : IArgsKinds
  idStrJas    : String
  idAsmName   : String

/-- Lift a 1-arg word operation `BitVec ws.bits → BitVec out.bits` into `idSemi`. -/
def liftSemi1 (ws : WSize) (out : WSize) (f : BitVec ws.bits → BitVec out.bits) :
    List Value → Exec (List Value)
  | [v] => do
    let w ← toWord ws v
    pure [.vword out (f w)]
  | _ => .error .errType

/-- Lift a 2-arg word operation `BitVec ws1.bits → BitVec ws2.bits → BitVec out.bits`. -/
def liftSemi2 (ws1 ws2 out : WSize)
    (f : BitVec ws1.bits → BitVec ws2.bits → BitVec out.bits) :
    List Value → Exec (List Value)
  | [v1, v2] => do
    let w1 ← toWord ws1 v1
    let w2 ← toWord ws2 v2
    pure [.vword out (f w1 w2)]
  | _ => .error .errType

/-- Lift a 3-arg word operation (used by `AES32*`). -/
def liftSemi3 (ws1 ws2 ws3 out : WSize)
    (f : BitVec ws1.bits → BitVec ws2.bits → BitVec ws3.bits → BitVec out.bits) :
    List Value → Exec (List Value)
  | [v1, v2, v3] => do
    let w1 ← toWord ws1 v1
    let w2 ← toWord ws2 v2
    let w3 ← toWord ws3 v3
    pure [.vword out (f w1 w2 w3)]
  | _ => .error .errType

def rTypeInstr (valid : Bool) (ws2 : WSize)
    (semi : BitVec 32 → BitVec ws2.bits → BitVec 32)
    (jasName asmName : String) (isDoit : DoitT) : InstrDesc :=
  { idValid     := valid
    idDoit      := isDoit
    idMsbFlag   := .msbMerge
    idTin       := [lreg, .lword ws2]
    idIn        := [ea 1, ea 2]
    idTout      := [lreg]
    idOut       := [ea 0]
    idSemi      := liftSemi2 .u32 ws2 .u32 semi
    idNargs     := 3
    idArgsKinds := akRegRegReg
    idStrJas    := jasName
    idAsmName   := asmName }

def iTypeInstr (chk : RiscvCAimmCond) (ws2 : WSize)
    (semi : BitVec 32 → BitVec ws2.bits → BitVec 32)
    (jasName asmName : String) (isDoit : DoitT) : InstrDesc :=
  { idValid     := true
    idDoit      := isDoit
    idMsbFlag   := .msbMerge
    idTin       := [lreg, .lword ws2]
    idIn        := [ea 1, ea 2]
    idTout      := [lreg]
    idOut       := [ea 0]
    idSemi      := liftSemi2 .u32 ws2 .u32 semi
    idNargs     := 3
    idArgsKinds := [[[.caReg], [.caReg], [.caImm (some chk) riscvRegSize]]]
    idStrJas    := jasName
    idAsmName   := asmName }

def unaryRegInstr (semi : BitVec 32 → BitVec 32)
    (jasName asmName : String) (isDoit : DoitT) : InstrDesc :=
  { idValid     := true
    idDoit      := isDoit
    idMsbFlag   := .msbMerge
    idTin       := [lreg]
    idIn        := [ea 1]
    idTout      := [lreg]
    idOut       := [ea 0]
    idSemi      := liftSemi1 .u32 .u32 semi
    idNargs     := 2
    idArgsKinds := akRegReg
    idStrJas    := jasName
    idAsmName   := asmName }

def aes32Semi (fwd mix : Bool) (w1 w2 : BitVec 32) (bs : BitVec 8) : BitVec 32 :=
  let j := bs.toNat
  let si := Word.splitVec .u32 .u8 w2
  let so := si.mapIdx fun i w =>
    if i == j then (if fwd then Word.Waes.sbox else Word.Waes.invSbox) w else 0#8
  let soe := Word.makeVec .u8 .u32 so
  let mixed :=
    if mix then (if fwd then Word.Waes.mixColumnFwd else Word.Waes.mixColumnInv) soe
    else soe
  w1 ^^^ mixed

def zknAesInstr (valid : Bool) (fwd mix : Bool) (jasName asmName : String) :
    InstrDesc :=
  { idValid     := valid
    idDoit      := .doit
    idMsbFlag   := .msbMerge
    idTin       := [lreg, lreg, .lword .u8]
    idIn        := [ea 1, ea 2, ea 3]
    idTout      := [lreg]
    idOut       := [ea 0]
    idSemi      := liftSemi3 .u32 .u32 .u8 .u32 (aes32Semi fwd mix)
    idNargs     := 4
    idArgsKinds := [[[.caReg], [.caReg], [.caReg], [.caImm (some .bits2Unsigned) .u8]]]
    idStrJas    := jasName
    idAsmName   := asmName }

def stringOfSign : Signedness → String
  | .signed => ""
  | .unsigned => "u"

def stringOfLoadStoreSize : WSize → String
  | .u8 => "b"
  | .u16 => "h"
  | .u32 => "w"
  | _ => ""

/-- Total instruction semantics helpers matching `riscv_instr_decl.v`. -/
def riscvAddSemi (wn wm : BitVec 32) : BitVec 32 := wn + wm
def riscvSubSemi (wn wm : BitVec 32) : BitVec 32 := wn - wm
def riscvSltSemi (wn wm : BitVec 32) : BitVec 32 :=
  if Word.wlt .signed wn wm then 1#32 else 0#32
def riscvSltuSemi (wn wm : BitVec 32) : BitVec 32 :=
  if Word.wlt .unsigned wn wm then 1#32 else 0#32
def riscvAndSemi (wn wm : BitVec 32) : BitVec 32 := wn &&& wm
def riscvOrSemi (wn wm : BitVec 32) : BitVec 32 := wn ||| wm
def riscvXorSemi (wn wm : BitVec 32) : BitVec 32 := wn ^^^ wm
def riscvSllSemi (wn : BitVec 32) (wm : BitVec 8) : BitVec 32 :=
  Word.wshl wn (Word.wunsigned (wm &&& Word.wrepr .u8 31))
def riscvSrlSemi (wn : BitVec 32) (wm : BitVec 8) : BitVec 32 :=
  Word.wshr wn (Word.wunsigned (wm &&& Word.wrepr .u8 31))
def riscvSraSemi (wn : BitVec 32) (wm : BitVec 8) : BitVec 32 :=
  Word.wsar wn (Word.wunsigned (wm &&& Word.wrepr .u8 31))
def riscvMulSemi (wn wm : BitVec 32) : BitVec 32 := wn * wm
def riscvMulhSemi (wn wm : BitVec 32) : BitVec 32 := Word.wmulhs wn wm
def riscvMulhuSemi (wn wm : BitVec 32) : BitVec 32 := Word.wmulhu wn wm
def riscvMulhsuSemi (wn wm : BitVec 32) : BitVec 32 := Word.wmulhsu wn wm
def riscvDivSemi (wn wm : BitVec 32) : BitVec 32 :=
  if wm == 0#32 then BitVec.allOnes 32 else Word.wdivi wn wm
def riscvDivuSemi (wn wm : BitVec 32) : BitVec 32 :=
  if wm == 0#32 then BitVec.allOnes 32 else Word.wdiv wn wm
def riscvRemSemi (wn wm : BitVec 32) : BitVec 32 := Word.wmodi wn wm
def riscvRemuSemi (wn wm : BitVec 32) : BitVec 32 := Word.wmod wn wm

def riscvExtendSemi (sg : Signedness) (ws' ws : WSize) (w : BitVec ws.bits) :
    BitVec ws'.bits :=
  match sg with
  | .signed => Word.signExtend ws' w
  | .unsigned => Word.zeroExtend ws' w

/-- Instruction descriptor table (`riscv_instr_desc` in `riscv_instr_decl.v`). -/
def riscvInstrDesc (core : Riscv32Core) : RiscvOp → InstrDesc
  | .ADD => rTypeInstr true .u32 riscvAddSemi "ADD" "add" .doit
  | .ADDI => iTypeInstr .bits12Signed .u32 riscvAddSemi "ADDI" "addi" .doit
  | .SUB => rTypeInstr true .u32 riscvSubSemi "SUB" "sub" .doit
  | .SLT => rTypeInstr true .u32 riscvSltSemi "SLT" "slt" .doit
  | .SLTI => iTypeInstr .bits12Signed .u32 riscvSltSemi "SLTI" "slti" .doit
  | .SLTU => rTypeInstr true .u32 riscvSltuSemi "SLTU" "sltu" .doit
  | .SLTIU => iTypeInstr .bits12Signed .u32 riscvSltuSemi "SLTIU" "sltiu" .doit
  | .AND => rTypeInstr true .u32 riscvAndSemi "AND" "and" .doit
  | .ANDI => iTypeInstr .bits12Signed .u32 riscvAndSemi "ANDI" "andi" .doit
  | .OR => rTypeInstr true .u32 riscvOrSemi "OR" "or" .doit
  | .ORI => iTypeInstr .bits12Signed .u32 riscvOrSemi "ORI" "ori" .doit
  | .XOR => rTypeInstr true .u32 riscvXorSemi "XOR" "xor" .doit
  | .XORI => iTypeInstr .bits12Signed .u32 riscvXorSemi "XORI" "xori" .doit
  | .SLL => rTypeInstr true .u8 riscvSllSemi "SLL" "sll" .doit
  | .SLLI => iTypeInstr .bits5Unsigned .u8 riscvSllSemi "SLLI" "slli" .doit
  | .SRL => rTypeInstr true .u8 riscvSrlSemi "SRL" "srl" .doit
  | .SRLI => iTypeInstr .bits5Unsigned .u8 riscvSrlSemi "SRLI" "srli" .doit
  | .SRA => rTypeInstr true .u8 riscvSraSemi "SRA" "sra" .doit
  | .SRAI => iTypeInstr .bits5Unsigned .u8 riscvSraSemi "SRAI" "srai" .doit
  | .MV => unaryRegInstr id "MV" "mv" .doit
  | .LA =>
    { idValid := true
      idDoit := .doit
      idMsbFlag := .msbMerge
      idTin := [lreg]
      idIn := [ec 1]
      idTout := [lreg]
      idOut := [ea 0]
      idSemi := liftSemi1 .u32 .u32 id
      idNargs := 2
      idArgsKinds := akRegAddrLa
      idStrJas := "LA"
      idAsmName := "la" }
  | .LI =>
    { idValid := true
      idDoit := .doit
      idMsbFlag := .msbMerge
      idTin := [lreg]
      idIn := [ea 1]
      idTout := [lreg]
      idOut := [ea 0]
      idSemi := liftSemi1 .u32 .u32 id
      idNargs := 2
      idArgsKinds := akRegImm
      idStrJas := "LI"
      idAsmName := "li" }
  | .NOT => unaryRegInstr Word.wnot "NOT" "not" .doit
  | .NEG => unaryRegInstr (fun w => -w) "NEG" "neg" .doit
  | .LOAD s ws =>
    let valid := match s with | .signed => ws.le .u32 | .unsigned => ws.le .u16
    { idValid := valid
      idDoit := .doit
      idMsbFlag := .msbMerge
      idTin := [.lword ws]
      idIn := [eu 1]
      idTout := [lreg]
      idOut := [ea 0]
      idSemi := liftSemi1 ws riscvRegSize (riscvExtendSemi s riscvRegSize ws)
      idNargs := 2
      idArgsKinds := akRegAddrLdst
      idStrJas := s!"LOAD_{if s == .signed then "s" else "u"}{ws.bits}"
      idAsmName := s!"l{stringOfLoadStoreSize ws}{stringOfSign s}" }
  | .STORE ws =>
    { idValid := ws.le .u32
      idDoit := .doit
      idMsbFlag := .msbMerge
      idTin := [.lword ws]
      idIn := [ea 0]
      idTout := [.lword ws]
      idOut := [eu 1]
      idSemi := liftSemi1 ws ws (riscvExtendSemi .unsigned ws ws)
      idNargs := 2
      idArgsKinds := akRegAddrLdst
      idStrJas := s!"STORE_{ws.bits}"
      idAsmName := s!"s{stringOfLoadStoreSize ws}" }
  | .MUL => rTypeInstr core.hasM .u32 riscvMulSemi "MUL" "mul" .doit
  | .MULH => rTypeInstr core.hasM .u32 riscvMulhSemi "MULH" "mulh" .doit
  | .MULHU => rTypeInstr core.hasM .u32 riscvMulhuSemi "MULHU" "mulhu" .doit
  | .MULHSU => rTypeInstr core.hasM .u32 riscvMulhsuSemi "MULHSU" "mulhsu" .doit
  | .DIV => rTypeInstr core.hasM .u32 riscvDivSemi "DIV" "div" .notDoit
  | .DIVU => rTypeInstr core.hasM .u32 riscvDivuSemi "DIVU" "divu" .notDoit
  | .REM => rTypeInstr core.hasM .u32 riscvRemSemi "REM" "rem" .notDoit
  | .REMU => rTypeInstr core.hasM .u32 riscvRemuSemi "REMU" "remu" .notDoit
  | .AES32DSI => zknAesInstr core.hasZknd false false "AES32DSI" "aes32dsi"
  | .AES32DSMI => zknAesInstr core.hasZknd false true "AES32DSMI" "aes32dsmi"
  | .AES32ESI => zknAesInstr core.hasZkne true false "AES32ESI" "aes32esi"
  | .AES32ESMI => zknAesInstr core.hasZkne true true "AES32ESMI" "aes32esmi"

end JasminRISCV
