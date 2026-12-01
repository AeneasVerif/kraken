module

public import LeanQbe.T.Amd64.Asm.LayoutBridge
public meta import Lean
public meta import LeanQbe.T.Amd64.Asm.LayoutBridge

/-!
# Pure-Meta Literal `LoweredModule` Elaborators (`LayoutElab`)

M3-allowlisted `*Elab` module providing `assemble_lit!` and `smoke_assemble!` using pure `MetaM`
expression decoding (`decProgramM`) and literal quoting (`qLoweredModule`), with zero `unsafe`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Asm

open Lean Meta Elab Command
open Kraken Kraken.X64
open LeanQbe.T.Asm

meta section

private def qList {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) (xs : List α) : Lean.Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty (f x) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

private def qOpt {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) : Option α → Lean.Expr
  | .none => mkApp (mkConst ``Option.none [Level.zero]) ty
  | .some x => mkApp2 (mkConst ``Option.some [Level.zero]) ty (f x)

private def qBool (b : Bool) : Lean.Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

private def qU8 (b : UInt8) : Lean.Expr :=
  mkApp (mkConst ``UInt8.ofNat) (mkNatLit b.toNat)

private def qBv (n : Nat) (v : BitVec n) : Lean.Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit v.toNat)

private def qReg64 : Reg64 → Lean.Expr
  | .rax => mkConst ``Reg64.rax | .rcx => mkConst ``Reg64.rcx
  | .rdx => mkConst ``Reg64.rdx | .rbx => mkConst ``Reg64.rbx
  | .rsp => mkConst ``Reg64.rsp | .rbp => mkConst ``Reg64.rbp
  | .rsi => mkConst ``Reg64.rsi | .rdi => mkConst ``Reg64.rdi
  | .r8  => mkConst ``Reg64.r8  | .r9  => mkConst ``Reg64.r9
  | .r10 => mkConst ``Reg64.r10 | .r11 => mkConst ``Reg64.r11
  | .r12 => mkConst ``Reg64.r12 | .r13 => mkConst ``Reg64.r13
  | .r14 => mkConst ``Reg64.r14 | .r15 => mkConst ``Reg64.r15

private def qWidth : Width → Lean.Expr
  | .W8 => mkConst ``Width.W8 | .W16 => mkConst ``Width.W16
  | .W32 => mkConst ``Width.W32 | .W64 => mkConst ``Width.W64

private def qCC : CondCode → Lean.Expr
  | .o => mkConst ``CondCode.o   | .no => mkConst ``CondCode.no
  | .c => mkConst ``CondCode.c   | .nc => mkConst ``CondCode.nc
  | .z => mkConst ``CondCode.z   | .nz => mkConst ``CondCode.nz
  | .be => mkConst ``CondCode.be | .a => mkConst ``CondCode.a
  | .s => mkConst ``CondCode.s   | .ns => mkConst ``CondCode.ns
  | .p => mkConst ``CondCode.p   | .np => mkConst ``CondCode.np
  | .l => mkConst ``CondCode.l   | .ge => mkConst ``CondCode.ge
  | .le => mkConst ``CondCode.le | .g => mkConst ``CondCode.g

private def qAluKind : AluKind → Lean.Expr
  | .add => mkConst ``AluKind.add | .or => mkConst ``AluKind.or
  | .adc => mkConst ``AluKind.adc | .sbb => mkConst ``AluKind.sbb
  | .and => mkConst ``AluKind.and | .sub => mkConst ``AluKind.sub
  | .xor => mkConst ``AluKind.xor | .cmp => mkConst ``AluKind.cmp

private def qUnaryKind : UnaryKind → Lean.Expr
  | .not => mkConst ``UnaryKind.not | .neg => mkConst ``UnaryKind.neg
  | .mul => mkConst ``UnaryKind.mul | .imul1 => mkConst ``UnaryKind.imul1
  | .div => mkConst ``UnaryKind.div | .idiv => mkConst ``UnaryKind.idiv

private def qIncDecKind : IncDecKind → Lean.Expr
  | .inc => mkConst ``IncDecKind.inc | .dec => mkConst ``IncDecKind.dec

private def qShiftKind : LeanQbe.T.Amd64.Asm.ShiftKind → Lean.Expr
  | .rol => mkConst ``LeanQbe.T.Amd64.Asm.ShiftKind.rol
  | .ror => mkConst ``LeanQbe.T.Amd64.Asm.ShiftKind.ror
  | .shl => mkConst ``LeanQbe.T.Amd64.Asm.ShiftKind.shl
  | .shr => mkConst ``LeanQbe.T.Amd64.Asm.ShiftKind.shr
  | .sar => mkConst ``LeanQbe.T.Amd64.Asm.ShiftKind.sar

private def qDoubleShiftKind : DoubleShiftKind → Lean.Expr
  | .shld => mkConst ``DoubleShiftKind.shld | .shrd => mkConst ``DoubleShiftKind.shrd

private def qBmi2ShiftKind : Bmi2ShiftKind → Lean.Expr
  | .shlx => mkConst ``Bmi2ShiftKind.shlx | .sarx => mkConst ``Bmi2ShiftKind.sarx
  | .shrx => mkConst ``Bmi2ShiftKind.shrx

private def qBitcntKind : LeanQbe.T.Amd64.Asm.BitcntKind → Lean.Expr
  | .popcnt => mkConst ``LeanQbe.T.Amd64.Asm.BitcntKind.popcnt
  | .tzcnt => mkConst ``LeanQbe.T.Amd64.Asm.BitcntKind.tzcnt
  | .lzcnt => mkConst ``LeanQbe.T.Amd64.Asm.BitcntKind.lzcnt

private def qAdcxKind : AdcxKind → Lean.Expr
  | .adcx => mkConst ``AdcxKind.adcx | .adox => mkConst ``AdcxKind.adox

private def qNopLen : NopLen → Lean.Expr
  | .n1 => mkConst ``NopLen.n1 | .n2 => mkConst ``NopLen.n2
  | .n3 => mkConst ``NopLen.n3 | .n4 => mkConst ``NopLen.n4
  | .n5 => mkConst ``NopLen.n5 | .n6 => mkConst ``NopLen.n6
  | .n7 => mkConst ``NopLen.n7 | .n8 => mkConst ``NopLen.n8
  | .n9 => mkConst ``NopLen.n9 | .n10 => mkConst ``NopLen.n10
  | .n11 => mkConst ``NopLen.n11 | .n12 => mkConst ``NopLen.n12
  | .n13 => mkConst ``NopLen.n13 | .n14 => mkConst ``NopLen.n14
  | .n15 => mkConst ``NopLen.n15

private def qDisp : ResolvedDisp → Lean.Expr
  | .none => mkConst ``ResolvedDisp.none
  | .disp8 d => mkApp (mkConst ``ResolvedDisp.disp8) (qBv 8 d)
  | .disp32 d => mkApp (mkConst ``ResolvedDisp.disp32) (qBv 32 d)

private def qMemAddr : ResolvedMemAddr → Lean.Expr
  | .baseDisp b d => mkApp2 (mkConst ``ResolvedMemAddr.baseDisp) (qReg64 b) (qDisp d)
  | .sib b i s d =>
    mkApp4 (mkConst ``ResolvedMemAddr.sib) (qReg64 b) (qReg64 i) (qWidth s) (qDisp d)
  | .idxOnly i s d =>
    mkApp3 (mkConst ``ResolvedMemAddr.idxOnly) (qReg64 i) (qWidth s) (qBv 32 d)
  | .ripRel d => mkApp (mkConst ``ResolvedMemAddr.ripRel) (qBv 32 d)

private def qRm : ResolvedRm → Lean.Expr
  | .reg r => mkApp (mkConst ``ResolvedRm.reg) (qReg64 r)
  | .mem a => mkApp (mkConst ``ResolvedRm.mem) (qMemAddr a)

private def qOpd : ResolvedOperand → Lean.Expr
  | .reg r => mkApp (mkConst ``ResolvedOperand.reg) (qReg64 r)
  | .mem a => mkApp (mkConst ``ResolvedOperand.mem) (qMemAddr a)
  | .imm v => mkApp (mkConst ``ResolvedOperand.imm) (qBv 32 v)

private def qShiftCnt : ResolvedShiftCount → Lean.Expr
  | .cl => mkConst ``ResolvedShiftCount.cl
  | .imm8 v => mkApp (mkConst ``ResolvedShiftCount.imm8) (qBv 8 v)

private def qResolvedInstr : ResolvedInstr → Lean.Expr
  | .alu k w d s =>
    mkApp4 (mkConst ``ResolvedInstr.alu) (qAluKind k) (qWidth w) (qRm d) (qOpd s)
  | .unary k w d => mkApp3 (mkConst ``ResolvedInstr.unary) (qUnaryKind k) (qWidth w) (qRm d)
  | .incDec k w d => mkApp3 (mkConst ``ResolvedInstr.incDec) (qIncDecKind k) (qWidth w) (qRm d)
  | .shift k w d c =>
    mkApp4 (mkConst ``ResolvedInstr.shift) (qShiftKind k) (qWidth w) (qRm d) (qShiftCnt c)
  | .doubleShift k w d s c =>
    mkApp5 (mkConst ``ResolvedInstr.doubleShift)
      (qDoubleShiftKind k) (qWidth w) (qRm d) (qReg64 s) (qShiftCnt c)
  | .bmi2Shift k w d s1 s2 =>
    mkApp5 (mkConst ``ResolvedInstr.bmi2Shift)
      (qBmi2ShiftKind k) (qWidth w) (qReg64 d) (qRm s1) (qReg64 s2)
  | .bitcnt k w d s =>
    mkApp4 (mkConst ``ResolvedInstr.bitcnt) (qBitcntKind k) (qWidth w) (qReg64 d) (qRm s)
  | .adcCarry k w d s =>
    mkApp4 (mkConst ``ResolvedInstr.adcCarry) (qAdcxKind k) (qWidth w) (qReg64 d) (qRm s)
  | .mov w d s => mkApp3 (mkConst ``ResolvedInstr.mov) (qWidth w) (qRm d) (qOpd s)
  | .movAbs d i => mkApp2 (mkConst ``ResolvedInstr.movAbs) (qReg64 d) (qBv 64 i)
  | .movsx wd ws d s =>
    mkApp4 (mkConst ``ResolvedInstr.movsx) (qWidth wd) (qWidth ws) (qReg64 d) (qRm s)
  | .movzx wd ws d s =>
    mkApp4 (mkConst ``ResolvedInstr.movzx) (qWidth wd) (qWidth ws) (qReg64 d) (qRm s)
  | .setcc cc d => mkApp2 (mkConst ``ResolvedInstr.setcc) (qCC cc) (qRm d)
  | .cmovcc w cc d s =>
    mkApp4 (mkConst ``ResolvedInstr.cmovcc) (qWidth w) (qCC cc) (qReg64 d) (qRm s)
  | .lea w d s => mkApp3 (mkConst ``ResolvedInstr.lea) (qWidth w) (qReg64 d) (qMemAddr s)
  | .test w a b => mkApp3 (mkConst ``ResolvedInstr.test) (qWidth w) (qRm a) (qOpd b)
  | .imul2 w d s => mkApp3 (mkConst ``ResolvedInstr.imul2) (qWidth w) (qReg64 d) (qOpd s)
  | .bswap w d => mkApp2 (mkConst ``ResolvedInstr.bswap) (qWidth w) (qReg64 d)
  | .rorx w d s i =>
    mkApp4 (mkConst ``ResolvedInstr.rorx) (qWidth w) (qReg64 d) (qRm s) (qBv 8 i)
  | .mulx w h l s =>
    mkApp4 (mkConst ``ResolvedInstr.mulx) (qWidth w) (qReg64 h) (qReg64 l) (qRm s)
  | .jcc8 cc d => mkApp2 (mkConst ``ResolvedInstr.jcc8) (qCC cc) (qBv 8 d)
  | .jcc32 cc d => mkApp2 (mkConst ``ResolvedInstr.jcc32) (qCC cc) (qBv 32 d)
  | .jmp8 d => mkApp (mkConst ``ResolvedInstr.jmp8) (qBv 8 d)
  | .jmp32 d => mkApp (mkConst ``ResolvedInstr.jmp32) (qBv 32 d)
  | .jmpInd t => mkApp (mkConst ``ResolvedInstr.jmpInd) (qRm t)
  | .call32 d => mkApp (mkConst ``ResolvedInstr.call32) (qBv 32 d)
  | .callInd t => mkApp (mkConst ``ResolvedInstr.callInd) (qRm t)
  | .push r => mkApp (mkConst ``ResolvedInstr.push) (qReg64 r)
  | .pop r => mkApp (mkConst ``ResolvedInstr.pop) (qReg64 r)
  | .ret => mkConst ``ResolvedInstr.ret
  | .nop len => mkApp (mkConst ``ResolvedInstr.nop) (qNopLen len)

private def qRelocKind : RelocKind → Lean.Expr
  | .aarch64Call26 => mkConst ``RelocKind.aarch64Call26
  | .aarch64Jump26 => mkConst ``RelocKind.aarch64Jump26
  | .x86_64Plt32 => mkConst ``RelocKind.x86_64Plt32
  | .x86_64Pc32 => mkConst ``RelocKind.x86_64Pc32

private def qElfReloc (r : ElfReloc) : Lean.Expr :=
  let addendExpr :=
    mkApp (mkConst ``Int64.ofUInt64)
      (mkApp (mkConst ``UInt64.ofBitVec) (qBv 64 r.addend.toBitVec))
  mkApp4 (mkConst ``ElfReloc.mk) (mkNatLit r.offset) (mkStrLit r.sym)
    (qRelocKind r.kind) addendExpr

private def qLoweredInsn (li : LoweredInsn) : Lean.Expr :=
  mkApp4 (mkConst ``LoweredInsn.mk) (mkNatLit li.offset) (qResolvedInstr li.resolved)
    (qBool li.isAlignNop) (qOpt (mkConst ``ElfReloc) qElfReloc li.reloc?)

private def qLoweredItem : LoweredItem → Lean.Expr
  | .insn li => mkApp (mkConst ``LoweredItem.insn) (qLoweredInsn li)
  | .data o bs =>
    mkApp2 (mkConst ``LoweredItem.data) (mkNatLit o) (qList (mkConst ``UInt8) qU8 bs)

private def qLoweredLabel (l : LoweredLabel) : Lean.Expr :=
  mkApp4 (mkConst ``LoweredLabel.mk) (mkStrLit l.name) (mkNatLit l.offset)
    (qBool l.isGlobal) (qBool l.isLocalBlock)

private def qLoweredModule (lm : LoweredModule) : Lean.Expr :=
  mkApp5 (mkConst ``LoweredModule.mk)
    (qList (mkConst ``LoweredItem) qLoweredItem lm.items)
    (mkNatLit lm.codeEnd)
    (qList (mkConst ``LoweredLabel) qLoweredLabel lm.labels)
    (qList (mkConst ``String) mkStrLit lm.globals)
    (qBool lm.loopAlign)

private partial def decNatM (e : Lean.Expr) : MetaM Nat := do
  if let some n ← Meta.evalNat e then
    return n
  let w := (← whnf e).consumeMData
  if let some n ← Meta.evalNat w then
    return n
  throwError "decodeProgramM: expected Nat, got {w}"

private partial def decStrM (e : Lean.Expr) : MetaM String := do
  let w := (← whnf e).consumeMData
  match w with
  | .lit (.strVal s) => return s
  | _ => throwError "decodeProgramM: expected String, got {w}"

private partial def decIntM (e : Lean.Expr) : MetaM Int := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``Int.ofNat 1 then
    return Int.ofNat (← decNatM (w.getArg! 0))
  if w.isAppOfArity ``Int.negSucc 1 then
    return Int.negSucc (← decNatM (w.getArg! 0))
  throwError "decodeProgramM: expected Int, got {w}"

private partial def decBitVecM (n : Nat) (e : Lean.Expr) : MetaM (BitVec n) := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``BitVec.ofNat 2 then
    return BitVec.ofNat n (← decNatM (e0.getArg! 1))
  if e0.isAppOfArity ``OfNat.ofNat 3 then
    return BitVec.ofNat n (← decNatM (e0.getArg! 1))
  let w := (← whnf e0).consumeMData
  if w.isAppOfArity ``BitVec.ofFin 2 then
    let fw := (← whnf (w.getArg! 1)).consumeMData
    if fw.isAppOfArity ``Fin.mk 3 then
      return BitVec.ofNat n (← decNatM (fw.getArg! 1))
  if w.isAppOfArity ``BitVec.ofNat 2 then
    return BitVec.ofNat n (← decNatM (w.getArg! 1))
  throwError "decodeProgramM: expected BitVec {n}, got {w}"

private partial def decInt64M (e : Lean.Expr) : MetaM Int64 := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``OfNat.ofNat 3 then
    return Int64.ofInt (Int.ofNat (← decNatM (e0.getArg! 1)))
  if e0.isAppOfArity ``Neg.neg 3 then
    return -(← decInt64M (e0.getArg! 2))
  if e0.isAppOfArity ``Int64.ofInt 1 then
    return Int64.ofInt (← decIntM (e0.getArg! 0))
  if e0.isAppOfArity ``Int64.ofNat 1 then
    return Int64.ofNat (← decNatM (e0.getArg! 0))
  let w := (← whnf e0).consumeMData
  if w.isAppOfArity ``Int64.ofBitVec 1 then
    return Int64.ofBitVec (← decBitVecM 64 (w.getArg! 0))
  if w.isAppOfArity ``Int64.ofUInt64 1 then
    let uw := (← whnf (w.getArg! 0)).consumeMData
    if uw.isAppOfArity ``UInt64.ofBitVec 1 then
      return Int64.ofUInt64 (UInt64.ofBitVec (← decBitVecM 64 (uw.getArg! 0)))
  throwError "decodeProgramM: expected Int64, got {w}"

private partial def decListM {α : Type} (f : Lean.Expr → MetaM α) (e : Lean.Expr) :
    MetaM (List α) := do
  let mut cur := (← whnf e).consumeMData
  let mut acc : Array α := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (← f (cur.getArg! 1))
    cur := (← whnf (cur.getArg! 2)).consumeMData
  if cur.isAppOfArity ``List.nil 1 then
    return acc.toList
  throwError "decodeProgramM: expected List, got {cur}"

private partial def decOptM {α : Type} (f : Lean.Expr → MetaM α) (e : Lean.Expr) :
    MetaM (Option α) := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``Option.none 1 then return none
  if w.isAppOfArity ``Option.some 2 then return some (← f (w.getArg! 1))
  throwError "decodeProgramM: expected Option, got {w}"

private def widthTable : List (Name × Width) :=
  [(``Width.W8, .W8), (``Width.W16, .W16), (``Width.W32, .W32), (``Width.W64, .W64)]

private partial def decWidthM (e : Lean.Expr) : MetaM Width := do
  let w := (← whnf e).consumeMData
  if let .const nm _ := w then
    if let some v := widthTable.lookup nm then return v
  throwError "decodeProgramM: expected Width, got {w}"

private def reg64Table : List (Name × Reg64) :=
  [ (``Reg64.rax, .rax), (``Reg64.rbx, .rbx), (``Reg64.rcx, .rcx), (``Reg64.rdx, .rdx)
  , (``Reg64.rsi, .rsi), (``Reg64.rdi, .rdi), (``Reg64.rsp, .rsp), (``Reg64.rbp, .rbp)
  , (``Reg64.r8,  .r8),  (``Reg64.r9,  .r9),  (``Reg64.r10, .r10), (``Reg64.r11, .r11)
  , (``Reg64.r12, .r12), (``Reg64.r13, .r13), (``Reg64.r14, .r14), (``Reg64.r15, .r15) ]

private partial def decReg64M (e : Lean.Expr) : MetaM Reg64 := do
  let w := (← whnf e).consumeMData
  if let .const nm _ := w then
    if let some v := reg64Table.lookup nm then return v
  throwError "decodeProgramM: expected Reg64, got {w}"

private def ccTable : List (Name × CondCode) :=
  [ (``CondCode.o, .o),   (``CondCode.no, .no), (``CondCode.c, .c),   (``CondCode.nc, .nc)
  , (``CondCode.z, .z),   (``CondCode.nz, .nz), (``CondCode.be, .be), (``CondCode.a, .a)
  , (``CondCode.s, .s),   (``CondCode.ns, .ns), (``CondCode.p, .p),   (``CondCode.np, .np)
  , (``CondCode.l, .l),   (``CondCode.ge, .ge), (``CondCode.le, .le), (``CondCode.g, .g) ]

private partial def decCCM (e : Lean.Expr) : MetaM CondCode := do
  let w := (← whnf e).consumeMData
  if let .const nm _ := w then
    if let some v := ccTable.lookup nm then return v
  throwError "decodeProgramM: expected CondCode, got {w}"

private partial def decRegM (wExp : Width) (e : Lean.Expr) : MetaM (Reg wExp) := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``Reg.low 2 then
    let g ← decReg64M (w.getArg! 0)
    let rw ← decWidthM (w.getArg! 1)
    if h : rw = wExp then
      return h ▸ Reg.low g rw
  if h : wExp = .W8 then
    if w.isConstOf ``Reg.ah then return h ▸ Reg.ah
    if w.isConstOf ``Reg.bh then return h ▸ Reg.bh
    if w.isConstOf ``Reg.ch then return h ▸ Reg.ch
    if w.isConstOf ``Reg.dh then return h ▸ Reg.dh
  throwError "decodeProgramM: expected Reg {wExp}, got {w}"

private partial def decConstExprM (e : Lean.Expr) : MetaM ConstExpr := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``ConstExpr.label 1 then return .label (← decStrM (w.getArg! 0))
  if w.isAppOfArity ``ConstExpr.int64 1 then return .int64 (← decInt64M (w.getArg! 0))
  if w.isConstOf ``ConstExpr.before_current_instruction then return .before_current_instruction
  if w.isConstOf ``ConstExpr.after_current_instruction then return .after_current_instruction
  if w.isAppOfArity ``ConstExpr.add 2 then
    return .add (← decConstExprM (w.getArg! 0)) (← decConstExprM (w.getArg! 1))
  if w.isAppOfArity ``ConstExpr.sub 2 then
    return .sub (← decConstExprM (w.getArg! 0)) (← decConstExprM (w.getArg! 1))
  throwError "decodeProgramM: expected ConstExpr, got {w}"

private partial def decRegOrRipM (e : Lean.Expr) : MetaM RegOrRip := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``RegOrRip.reg 1 then return .reg (← decReg64M (w.getArg! 0))
  if w.isConstOf ``RegOrRip.rip then return .rip
  throwError "decodeProgramM: expected RegOrRip, got {w}"

private partial def decAddrIndexM (e : Lean.Expr) : MetaM AddrIndex := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``AddrIndex.mk 2 then
    return ⟨← decReg64M (w.getArg! 0), ← decWidthM (w.getArg! 1)⟩
  throwError "decodeProgramM: expected AddrIndex, got {w}"

private partial def decAddrExprM (e : Lean.Expr) : MetaM AddrExpr := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``AddrExpr.mk 3 then
    return ⟨← decOptM decRegOrRipM (w.getArg! 0),
            ← decOptM decAddrIndexM (w.getArg! 1),
            ← decConstExprM (w.getArg! 2)⟩
  throwError "decodeProgramM: expected AddrExpr, got {w}"

private partial def decRmM (wExp : Width) (e : Lean.Expr) : MetaM (RegOrMem wExp) := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``RegOrMem.reg 2 then return .reg (← decRegM wExp (w.getArg! 1))
  if w.isAppOfArity ``RegOrMem.mem 2 then return .mem (← decAddrExprM (w.getArg! 1))
  throwError "decodeProgramM: expected RegOrMem, got {w}"

private partial def decOpdM (wExp : Width) (e : Lean.Expr) : MetaM (Operand wExp) := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``Operand.regOrMem 2 then return .regOrMem (← decRmM wExp (w.getArg! 1))
  if w.isAppOfArity ``Operand.imm 2 then return .imm (← decConstExprM (w.getArg! 1))
  throwError "decodeProgramM: expected Operand, got {w}"

private partial def decShiftCntM (e : Lean.Expr) : MetaM ShiftCountExpr := do
  let w := (← whnf e).consumeMData
  if w.isConstOf ``ShiftCountExpr.cl then return .cl
  if w.isAppOfArity ``ShiftCountExpr.imm8 1 then return .imm8 (← decConstExprM (w.getArg! 0))
  throwError "decodeProgramM: expected ShiftCountExpr, got {w}"

private partial def decRelRmM (e : Lean.Expr) : MetaM RelRegOrMem := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``RelRegOrMem.rel 1 then return .rel (← decConstExprM (w.getArg! 0))
  if w.isAppOfArity ``RelRegOrMem.reg 1 then return .reg (← decRegM .W64 (w.getArg! 0))
  if w.isAppOfArity ``RelRegOrMem.mem 1 then return .mem (← decAddrExprM (w.getArg! 0))
  throwError "decodeProgramM: expected RelRegOrMem, got {w}"

private partial def decOpM (wExp : Width) (e : Lean.Expr) : MetaM (Operation wExp) := do
  let w := (← whnf e).consumeMData
  let fn := w.getAppFn.constName?
  let args := w.getAppArgs
  match fn, args with
  | some ``Operation.mov, #[_, d, s] => return .mov (← decRmM wExp d) (← decOpdM wExp s)
  | some ``Operation.movsx, #[_, w', d, s] =>
    let rw' ← decWidthM w'
    return .movsx (← decRmM wExp d) (← decRmM rw' s)
  | some ``Operation.movzx, #[_, w', d, s] =>
    let rw' ← decWidthM w'
    return .movzx (← decRmM wExp d) (← decRmM rw' s)
  | some ``Operation.push, #[_, s] => return .push (← decOpdM wExp s)
  | some ``Operation.pop, #[_, d] => return .pop (← decRmM wExp d)
  | some ``Operation.setcc, #[_, cc, d] => return .setcc (← decCCM cc) (← decRmM wExp d)
  | some ``Operation.cmovcc, #[_, cc, d, s] =>
    return .cmovcc (← decCCM cc) (← decRegM wExp d) (← decRmM wExp s)
  | some ``Operation.lea, #[_, d, s] => return .lea (← decRegM wExp d) (← decAddrExprM s)
  | some ``Operation.add, #[_, d, s] => return .add (← decRmM wExp d) (← decOpdM wExp s)
  | some ``Operation.adc, #[_, d, s] => return .adc (← decRmM wExp d) (← decOpdM wExp s)
  | some ``Operation.adcx, #[_, d, s] => return .adcx (← decRegM wExp d) (← decRmM wExp s)
  | some ``Operation.adox, #[_, d, s] => return .adox (← decRegM wExp d) (← decRmM wExp s)
  | some ``Operation.inc, #[_, d] => return .inc (← decRmM wExp d)
  | some ``Operation.dec, #[_, d] => return .dec (← decRmM wExp d)
  | some ``Operation.neg, #[_, d] => return .neg (← decRmM wExp d)
  | some ``Operation.sub, #[_, d, s] => return .sub (← decRmM wExp d) (← decOpdM wExp s)
  | some ``Operation.sbb, #[_, d, s] => return .sbb (← decRmM wExp d) (← decOpdM wExp s)
  | some ``Operation.cmp, #[_, a, b] => return .cmp (← decRmM wExp a) (← decOpdM wExp b)
  | some ``Operation.mul, #[_, s] => return .mul (← decRmM wExp s)
  | some ``Operation.mulx, #[_, h, l, s] =>
    return .mulx (← decRegM wExp h) (← decRegM wExp l) (← decRmM wExp s)
  | some ``Operation.imul1, #[_, s] => return .imul1 (← decRmM wExp s)
  | some ``Operation.imul, #[_, d, s1, s2] =>
    return .imul (← decOptM (decRmM wExp) d) (← decRmM wExp s1) (← decOpdM wExp s2)
  | some ``Operation.div, #[_, s] => return .div (← decRmM wExp s)
  | some ``Operation.idiv, #[_, s] => return .idiv (← decRmM wExp s)
  | some ``Operation.test, #[_, a, b] => return .test (← decRmM wExp a) (← decOpdM wExp b)
  | some ``Operation.and, #[_, d, s] => return .and (← decRmM wExp d) (← decOpdM wExp s)
  | some ``Operation.not, #[_, d] => return .not (← decRmM wExp d)
  | some ``Operation.or, #[_, d, s] => return .or (← decRmM wExp d) (← decOpdM wExp s)
  | some ``Operation.xor, #[_, d, s] => return .xor (← decRmM wExp d) (← decOpdM wExp s)
  | some ``Operation.shl, #[_, d, c] => return .shl (← decRmM wExp d) (← decShiftCntM c)
  | some ``Operation.shr, #[_, d, c] => return .shr (← decRmM wExp d) (← decShiftCntM c)
  | some ``Operation.sar, #[_, d, c] => return .sar (← decRmM wExp d) (← decShiftCntM c)
  | some ``Operation.shld, #[_, d, s, c] =>
    return .shld (← decRmM wExp d) (← decRegM wExp s) (← decShiftCntM c)
  | some ``Operation.shrd, #[_, d, s, c] =>
    return .shrd (← decRmM wExp d) (← decRegM wExp s) (← decShiftCntM c)
  | some ``Operation.rol, #[_, d, c] => return .rol (← decRmM wExp d) (← decShiftCntM c)
  | some ``Operation.ror, #[_, d, c] => return .ror (← decRmM wExp d) (← decShiftCntM c)
  | some ``Operation.bswap, #[_, d] => return .bswap (← decRegM wExp d)
  | some ``Operation.lzcnt, #[_, d, s] => return .lzcnt (← decRegM wExp d) (← decRmM wExp s)
  | some ``Operation.tzcnt, #[_, d, s] => return .tzcnt (← decRegM wExp d) (← decRmM wExp s)
  | some ``Operation.popcnt, #[_, d, s] => return .popcnt (← decRegM wExp d) (← decRmM wExp s)
  | some ``Operation.shlx, #[_, d, s1, s2] =>
    return .shlx (← decRegM wExp d) (← decRmM wExp s1) (← decRegM wExp s2)
  | some ``Operation.shrx, #[_, d, s1, s2] =>
    return .shrx (← decRegM wExp d) (← decRmM wExp s1) (← decRegM wExp s2)
  | some ``Operation.sarx, #[_, d, s1, s2] =>
    return .sarx (← decRegM wExp d) (← decRmM wExp s1) (← decRegM wExp s2)
  | some ``Operation.rorx, #[_, d, s, i] =>
    return .rorx (← decRegM wExp d) (← decRmM wExp s) (← decConstExprM i)
  | some ``Operation.cld, #[_] => return .cld
  | some ``Operation.std, #[_] => return .std
  | some ``Operation.jcc, #[_, cc, lbl] => return .jcc (← decCCM cc) (← decStrM lbl)
  | some ``Operation.jmp, #[_, t] => return .jmp (← decRelRmM t)
  | some ``Operation.call, #[_, t] => return .call (← decRelRmM t)
  | some ``Operation.ret, #[_] => return .ret
  | some ``Operation.nop, #[_, n] => return .nop (← decNatM n)
  | some ``Operation.nopalign, #[_, a, p] =>
    return .nopalign (← decNatM a) (← decOptM decNatM p)
  | _, _ => throwError "decodeProgramM: unsupported Operation {w}"

private partial def decInstrM (e : Lean.Expr) : MetaM _root_.Instr := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``_root_.Instr.regular 3 then
    let aw ← decWidthM (w.getArg! 0)
    let ow ← decWidthM (w.getArg! 1)
    return .regular aw ow (← decOpM ow (w.getArg! 2))
  throwError "decodeProgramM: expected Instr.regular, got {w}"

private partial def decByteArrayM (e : Lean.Expr) : MetaM ByteArray := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``ByteArray.mk 1 then
    let aw := (← whnf (w.getArg! 0)).consumeMData
    if aw.isAppOfArity ``Array.mk 2 then
      let bs ← decListM (fun x => return UInt8.ofNat (← decNatM x)) (aw.getArg! 1)
      return ByteArray.mk bs.toArray
  throwError "decodeProgramM: expected ByteArray, got {w}"

private partial def decDirM (e : Lean.Expr) : MetaM _root_.Directive := do
  let w := (← whnf e).consumeMData
  if w.isAppOfArity ``Kraken.Directive.instr 3 then
    return .instr (← decInstrM (w.getArg! 2))
  if w.isAppOfArity ``Kraken.Directive.label 3 then
    return .label (← decStrM (w.getArg! 2))
  if w.isAppOfArity ``Kraken.Directive.byteArray 3 then
    return .byteArray (← decByteArrayM (w.getArg! 2))
  if w.isAppOfArity ``Kraken.Directive.word 4 then
    return .word (← decNatM (w.getArg! 2)) (← decConstExprM (w.getArg! 3))
  throwError "decodeProgramM: expected Directive, got {w}"

private def decProgramM (e : Lean.Expr) : MetaM _root_.Program :=
  decListM decDirM e

/-- Elaborator assembling `progExpr : _root_.Program` via `assembleValidated` in pure `MetaM`
and emitting a pure literal `LoweredModule` definition `name`. -/
scoped elab "assemble_lit!" name:ident progExpr:term : command => do
  let prog ← liftTermElabM do
    let e ← Term.elabTerm progExpr (some (mkConst ``_root_.Program))
    Term.synthesizeSyntheticMVarsNoPostponing
    decProgramM e
  let lm ← match assembleValidated prog with
    | .ok lm => pure lm
    | .error err => throwError "assemble_lit!: {err}"
  let declName := (← getCurrNamespace) ++ name.getId
  let lmExpr := qLoweredModule lm
  liftCoreM <| addAndCompile <| Declaration.defnDecl {
    name := declName
    levelParams := []
    type := mkConst ``LoweredModule
    value := lmExpr
    hints := .abbrev
    safety := .safe
  }

scoped elab "smoke_assemble!" progExpr:term : command => do
  let prog ← liftTermElabM do
    let e ← Term.elabTerm progExpr (some (mkConst ``_root_.Program))
    Term.synthesizeSyntheticMVarsNoPostponing
    decProgramM e
  let lm ← match assembleValidated prog with
    | .ok lm => pure lm
    | .error e => throwError "smoke_assemble!: {e}"
  unless checkProgLowered prog lm do
    throwError "smoke_assemble!: checkProgLowered failed"
  unless lm.codeEnd > 0 do
    throwError "smoke_assemble!: empty codeEnd"
  logInfo m!"smoke_assemble! OK: {lm.items.length} items, {lm.codeEnd} bytes"

end

end LeanQbe.T.Amd64.Asm
