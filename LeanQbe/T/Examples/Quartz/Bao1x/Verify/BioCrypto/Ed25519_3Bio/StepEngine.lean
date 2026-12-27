/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import Kraken.RISCV.Regs
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Parametric 3-Core Reflective Stepping Engine (`Ed25519_3Bio.StepEngine`)

Private/internal stepping engine parameterized by active core `c : Fin 3`, directly producing
`CoreIoExec (activeCoreId c)` and `CoreEndState c` certificates over `BioIsa.stepCore` with
automatic `NoQuantumAccess` and `NoGpioAccess` discharge.
Imported **privately** (`import`, never `public import`) by verification modules so ZERO
`Kraken` types leak into any exported theorem signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (isSReg isWritableSReg getSReg setSReg regToFifoId? fifoReg bv32_even_and_not1
   imemAgreeOutside imemAgreeOutside_writeWord)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Straight-Line Micro-Operations (`MiniOp`) & Fast Decoder -/

/-- Binary register-register ALU/Zmmul operations used across `ed25519_3core_c{0,1,2}`. -/
inductive BinOp3 where
  | add | sub | xor | and | or | sltu | srl | mul | mulh | mulhsu | mulhu
  deriving DecidableEq, Repr

/-- Immediate ALU/shift/LUI operations used across `ed25519_3core_c{0,1,2}`. -/
inductive ImmOp3 where
  | addi | andi | ori | xori | slli | srli | srai | lui
  deriving DecidableEq, Repr

/-- Deterministic straight-line micro-op (excludes `evWait`, `clkRd`, `fifoPushAny`, branches). -/
inductive MiniOp where
  | nop
  | bin (op : BinOp3) (rd rs1 rs2 : Reg)
  | imm (op : ImmOp3) (rd rs1 : Reg) (v : Int64)
  | lw (rd base : Reg) (ofs : Int64)
  | sw (rs2 base : Reg) (ofs : Int64)
  | fifoPush (fid : FifoId) (rs : Reg)
  | fifoPushZero (fid : FifoId)
  | fifoPop (rd : Reg) (fid : FifoId)
  | evSet (rs : Reg)
  | evClr (rs : Reg)
  deriving DecidableEq, Repr

noncomputable def evalBinOp3 : BinOp3 → BitVec 32 → BitVec 32 → BitVec 32
  | .add,    a, b => a + b
  | .sub,    a, b => a - b
  | .xor,    a, b => a ^^^ b
  | .and,    a, b => a &&& b
  | .or,     a, b => a ||| b
  | .sltu,   a, b => if a.ult b then 1#32 else 0#32
  | .srl,    a, b => a.ushiftRight (b.toNat % 32)
  | .mul,    a, b => a * b
  | .mulh,   a, b => rvMulh a b
  | .mulhsu, a, b => rvMulhsu a b
  | .mulhu,  a, b => rvMulhu a b

noncomputable def evalImmOp3 : ImmOp3 → BitVec 32 → Int64 → BitVec 32
  | .addi, a, v => a + v.toBitVec.setWidth 32
  | .andi, a, v => a &&& v.toBitVec.setWidth 32
  | .ori,  a, v => a ||| v.toBitVec.setWidth 32
  | .xori, a, v => a ^^^ v.toBitVec.setWidth 32
  | .slli, a, v => a <<< v.toBitVec.toNat
  | .srli, a, v => a.ushiftRight v.toBitVec.toNat
  | .srai, a, v => a.sshiftRight v.toBitVec.toNat
  | .lui,  _, v => (v.toBitVec.setWidth 32) <<< 12

noncomputable def opToMini? : Operation → Option MiniOp
  | .ADD rd rs1 rs2 =>
    if rs1 == .x0 then
      if rd == .x28 && isSReg rs2 then some (.evSet rs2)
      else if rd == .x29 && isSReg rs2 then some (.evClr rs2)
      else match regToFifoId? rd, regToFifoId? rs2 with
      | some fid, none => if isSReg rs2 then some (.fifoPush fid rs2) else none
      | none, some fid => if isWritableSReg rd then some (.fifoPop rd fid) else none
      | none, none =>
        if isWritableSReg rd && isSReg rs2 then some (.bin .add rd rs1 rs2) else none
      | _, _ => none
    else if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .add rd rs1 rs2)
    else none
  | .SUB rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .sub rd rs1 rs2) else none
  | .XOR rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .xor rd rs1 rs2) else none
  | .AND rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .and rd rs1 rs2) else none
  | .OR rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .or rd rs1 rs2) else none
  | .SLTU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .sltu rd rs1 rs2) else none
  | .SRL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .srl rd rs1 rs2) else none
  | .MUL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mul rd rs1 rs2) else none
  | .MULH rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulh rd rs1 rs2) else none
  | .MULHSU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhsu rd rs1 rs2) else none
  | .MULHU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhu rd rs1 rs2) else none
  | .ADDI rd rs1 (.int64 imm) =>
    if rd == .x0 && rs1 == .x0 && imm == 0 then some .nop
    else if rs1 == .x0 && imm == 0 then
      match regToFifoId? rd with
      | some fid => some (.fifoPushZero fid)
      | none => if isWritableSReg rd then some (.imm .addi rd rs1 imm) else none
    else if imm == 0 then
      match regToFifoId? rd, regToFifoId? rs1 with
      | some fid, none => if isSReg rs1 then some (.fifoPush fid rs1) else none
      | none, some fid => if isWritableSReg rd then some (.fifoPop rd fid) else none
      | none, none =>
        if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 imm) else none
      | _, _ => none
    else if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 imm) else none
  | .ANDI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .andi rd rs1 imm) else none
  | .ORI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .ori rd rs1 imm) else none
  | .XORI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .xori rd rs1 imm) else none
  | .SLLI rd rs1 sh =>
    if sh < 32 && isWritableSReg rd && isSReg rs1 then
      some (.imm .slli rd rs1 (Int64.ofNat sh))
    else none
  | .SRLI rd rs1 sh =>
    if sh < 32 && isWritableSReg rd && isSReg rs1 then
      some (.imm .srli rd rs1 (Int64.ofNat sh))
    else none
  | .SRAI rd rs1 sh =>
    if sh < 32 && isWritableSReg rd && isSReg rs1 then
      some (.imm .srai rd rs1 (Int64.ofNat sh))
    else none
  | .LUI rd (.int64 imm) =>
    if isWritableSReg rd then some (.imm .lui rd .x0 imm) else none
  | .LW rd ⟨base, .int64 ofs⟩ =>
    if isWritableSReg rd && isSReg base then some (.lw rd base ofs) else none
  | .SW rs2 ⟨base, .int64 ofs⟩ =>
    if isSReg rs2 && isSReg base then some (.sw rs2 base ofs) else none
  | _ => none

/-- Boolean check that decoded instruction `d` never accesses GPIO registers `x21..x25`. -/
noncomputable def bioNoGpio (d : DecodedBioInstr) : Bool :=
  (d.raddr1 != .x21) && (d.raddr2 != .x21) &&
  match d.rd with
  | some rd => rd != .x21 && rd != .x22 && rd != .x23 && rd != .x24 && rd != .x25
  | none => true

noncomputable def decodeMiniAt (c : Fin 3) (pc : Nat) : Option (MiniOp × Nat) :=
  if pc % 2 == 0 && pc < coreTextBytes c &&
      (pc + 2 < coreTextBytes c || (coreHwAt c (pc / 2)).extractLsb' 0 2 != 3#2) then
    match coreDecodeAt c pc with
    | some d =>
      if bioWellFormedInstr d && bioNoGpio d then
        match opToMini? d.instr.op with
        | some op => some (op, d.size)
        | none => none
      else none
    | none => none
  else none

noncomputable def decodeSLBlock (c : Fin 3) : Nat → Nat → Option (List (Nat × MiniOp × Nat))
  | _, 0 => some []
  | pc, n + 1 =>
    match decodeMiniAt c pc with
    | none => none
    | some (op, sz) =>
      match decodeSLBlock c (pc + sz) n with
      | none => none
      | some rest => some ((pc, op, sz) :: rest)

/-- Local address / supplied-pop precondition for one `MiniOp`. -/
def MiniPre (c : Fin 3) (op : MiniOp) (st : BioCoreState) (popVals : List (BitVec 32)) : Prop :=
  match op with
  | .lw _ base ofs => isLocalWordAddr (getSReg st base + ofs.toBitVec.setWidth 32)
  | .sw _ base ofs => isCoreStackAddr c (getSReg st base + ofs.toBitVec.setWidth 32)
  | .fifoPop _ _ => popVals ≠ []
  | _ => True

/-- Pure deterministic evaluator for one `MiniOp`. -/
noncomputable def execMini (op : MiniOp) (sz : Nat)
    (st : BioCoreState) (im : Imem) (popVals : List (BitVec 32)) :
    BioCoreState × Imem × List (BitVec 32) × BioIoOp :=
  let nextPc := st.pc + BitVec.ofNat 32 sz
  match op with
  | .nop => ({ st with pc := nextPc }, im, popVals, .pure)
  | .bin bop rd rs1 rs2 =>
    ({ setSReg st rd (evalBinOp3 bop (getSReg st rs1) (getSReg st rs2)) with pc := nextPc },
     im, popVals, .pure)
  | .imm iop rd rs1 v =>
    ({ setSReg st rd (evalImmOp3 iop (getSReg st rs1) v) with pc := nextPc },
     im, popVals, .pure)
  | .lw rd base ofs =>
    let addr := getSReg st base + ofs.toBitVec.setWidth 32
    let v := im.readWord (addr.extractLsb' 2 10)
    ({ setSReg st rd v with pc := nextPc }, im, popVals, .pure)
  | .sw rs2 base ofs =>
    let addr := getSReg st base + ofs.toBitVec.setWidth 32
    let im' := im.writeWord (addr.extractLsb' 2 10) (getSReg st rs2)
    ({ st with pc := nextPc }, im', popVals, .pure)
  | .fifoPush fid rs =>
    ({ st with pc := nextPc }, im, popVals, .fifoPush fid (getSReg st rs))
  | .fifoPushZero fid =>
    ({ st with pc := nextPc }, im, popVals, .fifoPush fid 0#32)
  | .fifoPop rd fid =>
    let v := popVals.headD 0#32
    ({ setSReg st rd v with pc := nextPc }, im, popVals.tail, .fifoPop fid v)
  | .evSet rs =>
    ({ st with pc := nextPc }, im, popVals, .evSet ((getSReg st rs).extractLsb' 0 24))
  | .evClr rs =>
    ({ st with pc := nextPc }, im, popVals, .evClr ((getSReg st rs).extractLsb' 0 24))

def SLBlockPre (c : Fin 3) :
    List (Nat × MiniOp × Nat) → BioCoreState → Imem → List (BitVec 32) → Prop
  | [], _, _, _ => True
  | (_, op, sz) :: rest, st, im, popVals =>
    let (st', im', popVals', _) := execMini op sz st im popVals
    MiniPre c op st popVals ∧ SLBlockPre c rest st' im' popVals'

noncomputable def evalSLBlock :
    List (Nat × MiniOp × Nat) → BioCoreState → Imem → List (BitVec 32) →
    BioCoreState × Imem × List (BitVec 32) × List (BitVec 32 × BioIoOp)
  | [], st, im, popVals => (st, im, popVals, [])
  | (pc, op, sz) :: rest, st, im, popVals =>
    let (st1, im1, popVals1, ioOp) := execMini op sz st im popVals
    let (st2, im2, popVals2, tr) := evalSLBlock rest st1 im1 popVals1
    (st2, im2, popVals2, (BitVec.ofNat 32 pc, ioOp) :: tr)

/-! ## 2. Control-Flow & Special-Instruction Checkers -/

noncomputable def checkJalAt (c : Fin 3) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  (pc % 2 == 0) && (pc < coreTextBytes c) &&
  (pc + 2 < coreTextBytes c || (coreHwAt c (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isSReg rd &&
  match coreDecodeAt c pc with
  | some d =>
    bioWellFormedInstr d && bioNoGpio d && (d.size == sz) &&
    match d.instr.op with
    | .JAL rd' (.int64 ofs') => (rd' == rd) && (ofs' == ofs)
    | _ => false
  | none => false

noncomputable def checkRetAt (c : Fin 3) (pc : Nat) : Bool :=
  (pc % 2 == 0) && (pc < coreTextBytes c) &&
  (pc + 2 < coreTextBytes c || (coreHwAt c (pc / 2)).extractLsb' 0 2 != 3#2) &&
  match coreDecodeAt c pc with
  | some d =>
    bioWellFormedInstr d && bioNoGpio d &&
    match d.instr.op with
    | .JALR .x0 .x1 (.int64 0) => true
    | _ => false
  | none => false

noncomputable def branchTaken (kind : Nat) (a b : BitVec 32) : Bool :=
  match kind with
  | 0 => a == b
  | 1 => a != b
  | 2 => a.slt b
  | 3 => !a.slt b
  | _ => a.ult b

noncomputable def checkBranchAt (c : Fin 3) (pc kind : Nat) (rs1 rs2 : Reg)
    (ofs : Int64) (sz : Nat) : Bool :=
  (pc % 2 == 0) && (pc + 2 < coreTextBytes c) &&
  isSReg rs1 && isSReg rs2 &&
  match coreDecodeAt c pc with
  | some d =>
    bioWellFormedInstr d && bioNoGpio d && (d.size == sz) &&
    match kind, d.instr.op with
    | 0, .BEQ r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
    | 1, .BNE r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
    | 2, .BLT r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
    | 3, .BGE r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
    | _ + 4, .BLTU r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
    | _, _ => false
  | none => false

noncomputable def checkEvWaitAt (c : Fin 3) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  (pc % 2 == 0) && (pc < coreTextBytes c) &&
  (pc + 2 < coreTextBytes c || (coreHwAt c (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isWritableSReg rd &&
  match coreDecodeAt c pc with
  | some d =>
    bioWellFormedInstr d && bioNoGpio d && (d.size == sz) &&
    match d.instr.op with
    | .ADD rd' .x0 .x30 => rd' == rd
    | _ => false
  | none => false

noncomputable def checkClkRdAt (c : Fin 3) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  (pc % 2 == 0) && (pc < coreTextBytes c) &&
  (pc + 2 < coreTextBytes c || (coreHwAt c (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isWritableSReg rd &&
  match coreDecodeAt c pc with
  | some d =>
    bioWellFormedInstr d && bioNoGpio d && (d.size == sz) &&
    match d.instr.op with
    | .ADD rd' .x0 .x31 => rd' == rd
    | _ => false
  | none => false

noncomputable def checkFifoPushAt (c : Fin 3) (pc : Nat) (fid : FifoId) (rs : Reg)
    (sz : Nat) : Bool :=
  (pc % 2 == 0) && (pc < coreTextBytes c) &&
  (pc + 2 < coreTextBytes c || (coreHwAt c (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isSReg rs &&
  match coreDecodeAt c pc with
  | some d =>
    bioWellFormedInstr d && bioNoGpio d && (d.size == sz) &&
    match d.instr.op with
    | .ADD rd' .x0 rs' => (rd' == fifoReg fid) && (rs' == rs)
    | .ADDI rd' rs' (.int64 imm) => (imm == 0) && (rd' == fifoReg fid) && (rs' == rs)
    | _ => false
  | none => false

noncomputable def checkHaltAt (c : Fin 3) (pc : Nat) : Bool :=
  (pc % 2 == 0) && (pc < coreTextBytes c) &&
  (pc + 2 < coreTextBytes c || (coreHwAt c (pc / 2)).extractLsb' 0 2 != 3#2) &&
  (coreDecodeAt c pc).isNone

end

/-! ## 3. Private `stepCoreCleanOp` & `NoGpioAccess` Soundness Lemmas -/

private theorem bv32_mask_not1_idem (x : BitVec 32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases (~~~1#32).getLsbD i <;> rfl

private theorem pc_next_even (c : Fin 3) {pc sz : Nat} (heven : pc % 2 = 0)
    (hsz : sz = 2 ∨ sz = 4) (hlt : pc < coreTextBytes c) :
    ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 sz := by
  have htb := coreTextBytes_lt_0x1000 c
  rw [bv32_even_and_not1 heven (by omega)]
  have hadd : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [hadd]
  exact bv32_even_and_not1 (by rcases hsz with rfl | rfl <;> omega)
    (by rcases hsz with rfl | rfl <;> omega)

private theorem int64_setWidth32_zext (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem int64_add_setWidth32 (a : BitVec 32) (ofs : Int64) :
    (Int64.ofBitVec (a.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      a + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Int64.toBitVec_add, Int64.toBitVec_ofBitVec,
    BitVec.toNat_add, BitVec.zeroExtend]
  have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h64, Nat.mod_mul_left_mod]
  grind

private theorem sreg_no_fifo {r : Reg} (hr : isSReg r = true) : fifoMaskOfReg r = 0#4 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_no_event {r : Reg} (hr : isSReg r = true) : (some r == some .x30) = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_no_wb {r : Reg} (hr : isSReg r = true) (sh : BioSharedState)
    (env : BioCoreEnv) : checkWriteBlock sh env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_applyDeviceWrite {r : Reg} (hr : isWritableSReg r = true)
    (st : BioCoreState) (sh : BioSharedState) (v : BitVec 32) :
    applyDeviceWrite st sh r v = (setSReg st r v, sh) := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem wsreg_ne_x0 {r : Reg} (hr : isWritableSReg r = true) : r ≠ .x0 := by
  cases r <;> first | exact absurd hr (by decide) | decide

private theorem wsreg_beq_x0_false {r : Reg} (hr : isWritableSReg r = true) :
    (r == .x0) = false := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem wsreg_isSReg {r : Reg} (hr : isWritableSReg r = true) : isSReg r = true := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem reg_beq_eq {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem regToFifoId?_some_eq {r : Reg} {fid : FifoId} (h : regToFifoId? r = some fid) :
    r = fifoReg fid := by
  cases r <;> cases h <;> rfl

private theorem sreg_not_volatile {r : Reg} (hr : isSReg r = true) :
    isVolatileOrSideEffectReg r = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem reg_ne_of_bne {a b : Reg} (h : (a != b) = true) : a ≠ b :=
  fun heq => by subst heq; cases a <;> cases h

private theorem noGpioAccess_of_bioNoGpio {cid : CoreId} {st : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d)
    (hng : bioNoGpio d = true) :
    NoGpioAccess cid st sh := by
  unfold NoGpioAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hbd]
  unfold bioNoGpio at hng
  simp only [Bool.and_eq_true] at hng
  refine ⟨Or.inl ⟨reg_ne_of_bne hng.1.1, reg_ne_of_bne hng.1.2⟩, ?_⟩
  cases hd : d.rd with
  | none => trivial
  | some rd =>
    have h2 := hng.2
    rw [hd] at h2
    simp only [Bool.and_eq_true] at h2
    exact ⟨reg_ne_of_bne h2.1.1.1.1, reg_ne_of_bne h2.1.1.1.2, reg_ne_of_bne h2.1.1.2,
      reg_ne_of_bne h2.1.2, reg_ne_of_bne h2.2⟩

private theorem bioDecode_size_2_or_4 {lo : BitVec 16} {full : BitVec 32} {d : DecodedBioInstr}
    (h : bioDecode lo full = some d) : d.size = 2 ∨ d.size = 4 := by
  unfold bioDecode at h
  cases h3 : (lo.extractLsb' 0 2 == 3#2) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  · cases h16 : decode16 .RV32 lo with
    | none => rw [h16] at h; cases h
    | some _ => rw [h16] at h; dsimp only at h; split at h <;> cases h; exact Or.inl rfl
  · cases h32 : decode32 .RV32 full with
    | none => rw [h32] at h; cases h
    | some _ => rw [h32] at h; dsimp only at h; split at h <;> cases h; exact Or.inr rfl

private theorem set_sreg_get_same (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {r : Reg} (hr : isSReg r = true) :
    (if r.toNat ≥ 16 then st.regs.toRegFile.set r (readBioReg cid st sh env r)
      else st.regs.toRegFile).get r = getSReg st r := by
  cases r <;> first
  | exact absurd hr (by decide)
  | rfl
  | (dsimp only [Reg.toNat]; rw [ite_eq_left (by decide), RegFile.get_set_same _ (by decide)]; rfl)

private theorem toRegFile_get_sreg_lt16 (st : BioCoreState) {r : Reg} (h : r.toNat < 16) :
    st.regs.toRegFile.get r = getSReg st r := by
  cases r <;> first | rfl | exact absurd h (by decide)

private theorem archEvalRegs_get_sreg_1 (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {op : Operation} {r1 : Reg} (hs : opSrcRegs op = (some r1, none))
    (h1 : isSReg r1 = true) :
    (archEvalRegs cid st sh env op).get r1 = getSReg st r1 := by
  unfold archEvalRegs
  rw [hs]
  exact set_sreg_get_same cid st sh env h1

private theorem archEvalRegs_get_sreg_2 (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {op : Operation} {r1 r2 : Reg} (hs : opSrcRegs op = (some r1, some r2))
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    (archEvalRegs cid st sh env op).get r1 = getSReg st r1 ∧
    (archEvalRegs cid st sh env op).get r2 = getSReg st r2 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  have hge_ne0 : ∀ r : Reg, r.toNat ≥ 16 → r ≠ .x0 :=
    fun r h h0 => by subst h0; exact absurd h (by decide)
  have hge_read : ∀ r : Reg, isSReg r = true → r.toNat ≥ 16 →
      readBioReg cid st sh env r = getSReg st r := fun r hr hge => by
    cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hge (by decide)
  constructor
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      by_cases heq : r1 = r2
      · subst heq
        rw [RegFile.get_set_same _ (hge_ne0 r1 h2ge)]
        exact hge_read r1 h1 h2ge
      · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]
        exact set_sreg_get_same cid st sh env h1
    · simp only [h2ge, ↓reduceIte]
      exact set_sreg_get_same cid st sh env h1
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      rw [RegFile.get_set_same _ (hge_ne0 r2 h2ge)]
      exact hge_read r2 h2 h2ge
    · simp only [h2ge, ↓reduceIte]
      have hr2_16 : r2.toNat < 16 := by omega
      by_cases h1ge : r1.toNat ≥ 16
      · simp only [h1ge, ↓reduceIte]
        have hne : r1 ≠ r2 := fun h => by subst h; omega
        rw [RegFile.get_set_of_ne _ hne, toRegFile_get_sreg_lt16 st hr2_16]
      · simp only [h1ge, ↓reduceIte]
        exact toRegFile_get_sreg_lt16 st hr2_16

private noncomputable def mkBinOp3 : BinOp3 → Reg → Reg → Reg → Operation
  | .add,    rd, r1, r2 => .ADD rd r1 r2
  | .sub,    rd, r1, r2 => .SUB rd r1 r2
  | .xor,    rd, r1, r2 => .XOR rd r1 r2
  | .and,    rd, r1, r2 => .AND rd r1 r2
  | .or,     rd, r1, r2 => .OR rd r1 r2
  | .sltu,   rd, r1, r2 => .SLTU rd r1 r2
  | .srl,    rd, r1, r2 => .SRL rd r1 r2
  | .mul,    rd, r1, r2 => .MUL rd r1 r2
  | .mulh,   rd, r1, r2 => .MULH rd r1 r2
  | .mulhsu, rd, r1, r2 => .MULHSU rd r1 r2
  | .mulhu,  rd, r1, r2 => .MULHU rd r1 r2

private theorem stepCoreCleanOp_bin3 (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (bop : BinOp3) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid st sh env (mkBinOp3 bop rd rs1 rs2) sz =
      ({ setSReg st rd (evalBinOp3 bop (getSReg st rs1) (getSReg st rs2)) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1
  have he2 := sreg_no_event h2
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd st sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hs : opSrcRegs (mkBinOp3 bop rd rs1 rs2) = (some rs1, some rs2) := by cases bop <;> rfl
  have hrb : checkArchReadBlock st sh (mkBinOp3 bop rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    rw [hs]
    simp only [hm1, hm2, he1, he2]
    rfl
  have ham : archFifoRdMask (mkBinOp3 bop rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask
    rw [hs]
    dsimp only
    rw [hm1, hm2]
    rfl
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 cid st sh env hs h1 h2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  cases bop <;> (
    unfold mkBinOp3 at hg1 hg2 ⊢
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.hasM, Config.rv32imc, Config.bits, Xlen.bits, evalBinOp3, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hg2, hcw, hdw, int64_setWidth32_zext,
      bv32_mask_not1_idem, BitVec.zeroExtend]
    try rfl
  )

private theorem sh_ofNat_toNat_eq {sh : Nat} (hsh : sh < 32) :
    (Int64.ofNat sh).toBitVec.toNat = sh := by
  grind [Int64.ofNat]

private theorem stepCoreCleanOp_imm3 (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (iop : ImmOp3) (rd rs1 : Reg) (v : Int64) (sz : Nat) (op : Operation)
    (hop : match iop with
      | .addi => op = .ADDI rd rs1 (.int64 v)
      | .andi => op = .ANDI rd rs1 (.int64 v)
      | .ori  => op = .ORI rd rs1 (.int64 v)
      | .xori => op = .XORI rd rs1 (.int64 v)
      | .slli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SLLI rd rs1 n
      | .srli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRLI rd rs1 n
      | .srai => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRAI rd rs1 n
      | .lui  => rs1 = .x0 ∧ op = .LUI rd (.int64 v))
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid st sh env op sz =
      ({ setSReg st rd (evalImmOp3 iop (getSReg st rs1) v) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have he1 := sreg_no_event h1
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd st sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  cases iop with
  | addi | andi | ori | xori =>
    subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock st sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          simp only [hm1, he1]
          rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask
          dsimp only [opSrcRegs]
          rw [hm1]
          rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, evalImmOp3, isFenceOp]
    rw [show (archEvalRegs cid st sh env _).get rs1 = getSReg st rs1 by
          unfold archEvalRegs
          dsimp only [opSrcRegs]
          exact set_sreg_get_same cid st sh env h1]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hcw, hdw, int64_setWidth32_zext, bv32_mask_not1_idem]
  | slli | srli | srai =>
    rcases hop with ⟨n, hn, rfl, rfl⟩
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock st sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          simp only [hm1, he1]
          rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask
          dsimp only [opSrcRegs]
          rw [hm1]
          rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp3, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    rw [show (archEvalRegs cid st sh env _).get rs1 = getSReg st rs1 by
          unfold archEvalRegs
          dsimp only [opSrcRegs]
          exact set_sreg_get_same cid st sh env h1]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hcw, hdw, int64_setWidth32_zext, bv32_mask_not1_idem]
  | lui =>
    rcases hop with ⟨rfl, rfl⟩
    have hrb : checkArchReadBlock st sh (.LUI rd (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      rfl
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.LUI rd (.int64 v)) = 0#4 from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalImmOp3, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw, hdw, int64_setWidth32_zext,
      bv32_mask_not1_idem]

private theorem stepCoreCleanOp_nop3 (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sz : Nat) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid st sh env (.ADDI .x0 .x0 (.int64 0)) sz =
      ({ st with pc := nextPc }, sh, .stepped) := by
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock st sh (.ADDI .x0 .x0 (.int64 0)) = none from rfl,
      show archFifoRdMask (.ADDI .x0 .x0 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, isFenceOp]
  simp only [int64_setWidth32_zext, bv32_mask_not1_idem]
  rfl

private theorem isAligned_W32_of_mod4 {a : BitVec 32} (hm : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

private theorem mem_loadInt_empty_4 (addr : BitVec 32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEffects_require_r {cid : CoreId} {sh : BioSharedState} {addr : BitVec 32}
    {k} : evalBioEffects cid sh (Kraken.require_access require_read_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem evalBioEffects_require_w {cid : CoreId} {sh : BioSharedState} {addr : BitVec 32}
    {k} : evalBioEffects cid sh (Kraken.require_access require_write_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem stepCoreCleanOp_lw3 (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd base : Reg) (ofs : Int64) (sz : Nat)
    (hrd : isWritableSReg rd = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg st base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg st base + ofs.toBitVec.setWidth 32
    stepCoreCleanOp cid st sh env (.LW rd ⟨base, .int64 ofs⟩) sz =
      ({ setSReg st rd ((sh.imems.get cid).readWord (addr.extractLsb' 2 10)) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo hb
  have he1 := sreg_no_event hb
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd st sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hrb : checkArchReadBlock st sh (.LW rd ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm1, he1]
    rfl
  have ham : archFifoRdMask (.LW rd ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm1]
    rfl
  have hg1 := archEvalRegs_get_sreg_1 cid st sh env (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
    MachineData.load, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, isFenceOp]
  simp only [hg1, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_r, mem_loadInt_empty_4]
  dsimp only [evalBioEffects, MachineData.setReg]
  simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, BitVec.signExtend_eq,
    hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, bioReadWord32_of_local cid hloc.1,
    hcw, hdw, int64_setWidth32_zext, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_sw3 (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs2 base : Reg) (ofs : Int64) (sz : Nat)
    (h2 : isSReg rs2 = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg st base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg st base + ofs.toBitVec.setWidth 32
    let im' := (sh.imems.get cid).writeWord (addr.extractLsb' 2 10) (getSReg st rs2)
    stepCoreCleanOp cid st sh env (.SW rs2 ⟨base, .int64 ofs⟩) sz =
      ({ st with pc := nextPc }, { sh with imems := sh.imems.set cid im' }, .stepped) := by
  have hm1 := sreg_no_fifo hb
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event hb
  have he2 := sreg_no_event h2
  have hrb : checkArchReadBlock st sh (.SW rs2 ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm1, hm2, he1, he2]
    rfl
  have ham : archFifoRdMask (.SW rs2 ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm1, hm2]
    rfl
  have ⟨hgb, hg2⟩ :=
    archEvalRegs_get_sreg_2 cid st sh env (op := .SW rs2 ⟨base, .int64 ofs⟩) rfl hb h2
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.SW rs2 ⟨base, .int64 ofs⟩) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
    MachineData.store, evalBioEffects, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits]
  simp only [hgb, hg2, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_w, mem_loadInt_empty_4]
  dsimp only [evalBioEffects]
  simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq,
    bioWriteWord32_of_local cid sh hloc.1, int64_setWidth32_zext, bv32_mask_not1_idem]

private theorem fifo_checkWriteBlock_none (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId)
    (hw : (sh.fifos.get fid).writable = true) :
    checkWriteBlock sh env (fifoReg fid) = none := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [fifoReg, checkWriteBlock, hw]; rfl

private theorem fifo_checkWriteBlock_full (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId)
    (hw : (sh.fifos.get fid).writable = false) :
    checkWriteBlock sh env (fifoReg fid) = some (.fifoFull fid) := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [fifoReg, checkWriteBlock, hw]; rfl

private theorem fifo_applyDeviceWrite (st : BioCoreState) (sh : BioSharedState) (fid : FifoId)
    (w : BitVec 32) :
    applyDeviceWrite st sh (fifoReg fid) w =
      (st, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w) }) := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem fifoReg_ne_x0 (fid : FifoId) : fifoReg fid ≠ .x0 := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => intro h; cases h

private theorem fifoReg_beq_x0 (fid : FifoId) : (fifoReg fid == .x0) = false := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem stepCoreCleanOp_fifoPush (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).writable = false →
      stepCoreCleanOp cid st sh env (.ADD (fifoReg fid) .x0 rs) sz =
        (st, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      stepCoreCleanOp cid st sh env (.ADD (fifoReg fid) .x0 rs) sz =
        ({ st with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg st rs)) },
         .stepped)) := by
  have hm := sreg_no_fifo hrs
  have he := sreg_no_event hrs
  have hv := sreg_not_volatile hrs
  have hrb : checkArchReadBlock st sh (.ADD (fifoReg fid) .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have ⟨hg0, hgrs⟩ :=
    archEvalRegs_get_sreg_2 cid st sh env (op := .ADD (fifoReg fid) .x0 rs) rfl rfl hrs
  have hrd0 := fifoReg_ne_x0 fid
  have hrdne := fifoReg_beq_x0 fid
  have hse : archHasSideEffectOrVolatileRead (.ADD (fifoReg fid) .x0 rs) = false := by
    unfold archHasSideEffectOrVolatileRead archFifoRdMask
    dsimp only [opSrcRegs, isLoadOp]
    simp only [hm, hv]
    rfl
  constructor
  · intro hnw
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADD (fifoReg fid) .x0 rs) = false from rfl, RegFile.get_set_same _ hrd0 _,
      hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add,
      fifo_checkWriteBlock_full sh env fid hnw, hse]
  · intro hw
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADD (fifoReg fid) .x0 rs) = false from rfl, RegFile.get_set_same _ hrd0 _,
      hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add,
      fifo_checkWriteBlock_none sh env fid hw, fifo_applyDeviceWrite,
      int64_setWidth32_zext, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_fifoPushZero (cid : CoreId) (st : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (sz : Nat) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).writable = false →
      stepCoreCleanOp cid st sh env (.ADDI (fifoReg fid) .x0 (.int64 0)) sz =
        (st, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      stepCoreCleanOp cid st sh env (.ADDI (fifoReg fid) .x0 (.int64 0)) sz =
        ({ st with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push 0#32) }, .stepped)) := by
  have hrb : checkArchReadBlock st sh (.ADDI (fifoReg fid) .x0 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    rfl
  have hrd0 := fifoReg_ne_x0 fid
  have hrdne := fifoReg_beq_x0 fid
  have hg0 : (archEvalRegs cid st sh env (.ADDI (fifoReg fid) .x0 (.int64 0))).get .x0 = 0#32 := by
    dsimp only [archEvalRegs, opSrcRegs]
    rfl
  have hse : archHasSideEffectOrVolatileRead (.ADDI (fifoReg fid) .x0 (.int64 0)) = false := by
    unfold archHasSideEffectOrVolatileRead archFifoRdMask
    dsimp only [opSrcRegs, isLoadOp]
    rfl
  constructor
  · intro hnw
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.ADDI (fifoReg fid) .x0 (.int64 0)) = 0#4 from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) .x0 (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hg0, BitVec.zero_add,
      fifo_checkWriteBlock_full sh env fid hnw, hse]
  · intro hw
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.ADDI (fifoReg fid) .x0 (.int64 0)) = 0#4 from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) .x0 (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hg0, BitVec.zero_add,
      fifo_checkWriteBlock_none sh env fid hw, fifo_applyDeviceWrite,
      int64_setWidth32_zext, bv32_mask_not1_idem]
    rfl

private theorem stepCoreCleanOp_addiFifoPush (cid : CoreId) (st : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : isSReg rs = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).writable = false →
      stepCoreCleanOp cid st sh env (.ADDI (fifoReg fid) rs (.int64 0)) sz =
        (st, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      stepCoreCleanOp cid st sh env (.ADDI (fifoReg fid) rs (.int64 0)) sz =
        ({ st with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg st rs)) },
         .stepped)) := by
  have hm := sreg_no_fifo hrs
  have he := sreg_no_event hrs
  have hv := sreg_not_volatile hrs
  have hrb : checkArchReadBlock st sh (.ADDI (fifoReg fid) rs (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.ADDI (fifoReg fid) rs (.int64 0)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have hgrs := archEvalRegs_get_sreg_1 cid st sh env
    (op := .ADDI (fifoReg fid) rs (.int64 0)) rfl hrs
  have hrd0 := fifoReg_ne_x0 fid
  have hrdne := fifoReg_beq_x0 fid
  have hse : archHasSideEffectOrVolatileRead (.ADDI (fifoReg fid) rs (.int64 0)) = false := by
    unfold archHasSideEffectOrVolatileRead archFifoRdMask
    dsimp only [opSrcRegs, isLoadOp]
    simp only [hm, hv]
    rfl
  constructor
  · intro hnw
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) rs (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hgrs,
      show BitVec.setWidth Config.rv32imc.bits (Int64.toBitVec 0) = 0#32 from rfl, BitVec.add_zero,
      fifo_checkWriteBlock_full sh env fid hnw, hse]
  · intro hw
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) rs (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hgrs,
      show BitVec.setWidth Config.rv32imc.bits (Int64.toBitVec 0) = 0#32 from rfl, BitVec.add_zero,
      fifo_checkWriteBlock_none sh env fid hw, fifo_applyDeviceWrite,
      int64_setWidth32_zext, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_fifoPop (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat) (hrd : isWritableSReg rd = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).readable = false →
      stepCoreCleanOp cid st sh env (.ADD rd .x0 (fifoReg fid)) sz =
        (st, sh, .blocked (.fifoEmpty fid))) ∧
    (∀ val rest, (sh.fifos.get fid).entries = val :: rest →
      stepCoreCleanOp cid st sh env (.ADD rd .x0 (fifoReg fid)) sz =
        ({ setSReg st rd val with pc := nextPc },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 },
         .stepped)) := by
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have go : ∀ (f : FifoId) (h : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3),
      ((sh.fifos.get f).readable = false →
        stepCoreCleanOp cid st sh env (.ADD rd .x0 (fifoReg f)) sz =
          (st, sh, .blocked (.fifoEmpty f))) ∧
      (∀ val rest, (sh.fifos.get f).entries = val :: rest →
        stepCoreCleanOp cid st sh env (.ADD rd .x0 (fifoReg f)) sz =
          ({ setSReg st rd val with pc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
           { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 },
           .stepped)) := fun f hf => by
    constructor
    · intro hnr
      rcases hf with rfl | rfl | rfl | rfl <;> (
        unfold stepCoreCleanOp checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
        dsimp only [opSrcRegs, fifoMaskOfReg]
        simp [hnr])
    · intro val rest hent
      have hr : (sh.fifos.get f).readable = true := by simp [BioFifo.readable, hent]
      have hpeek : (sh.fifos.get f).peek = val := by simp [BioFifo.peek, hent]
      have hcw := sreg_no_wb (wsreg_isSReg hrd)
        { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 } env
      have hdw := sreg_applyDeviceWrite hrd st
        { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 }
      have hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 (fifoReg f))) =
          { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 } := by
        rcases hf with rfl | rfl | rfl | rfl <;> (
          unfold popMaskedFifos archFifoRdMask fifoReg
          simp [opSrcRegs, fifoMaskOfReg])
      have hrb : checkArchReadBlock st sh (.ADD rd .x0 (fifoReg f)) = none := by
        rcases hf with rfl | rfl | rfl | rfl <;> (
          unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
          dsimp only [opSrcRegs, fifoMaskOfReg]
          simp [hr]
          try (intro h; exact absurd h (by decide)))
      have hgf : (archEvalRegs cid st sh env (.ADD rd .x0 (fifoReg f))).get (fifoReg f) = val := by
        rcases hf with rfl | rfl | rfl | rfl
        · rw [show fifoReg 0 = .x16 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x16 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 1 = .x17 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x17 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 2 = .x18 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x18 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 3 = .x19 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x19 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
      have hg0 : (archEvalRegs cid st sh env (.ADD rd .x0 (fifoReg f))).get .x0 = 0#32 := by
        rcases hf with rfl | rfl | rfl | rfl
        · rw [show fifoReg 0 = .x16 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x16 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
        · rw [show fifoReg 1 = .x17 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x17 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
        · rw [show fifoReg 2 = .x18 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x18 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
        · rw [show fifoReg 3 = .x19 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x19 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
      unfold stepCoreCleanOp
      rw [hrb, hpop]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
      simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        show isFenceOp (.ADD rd .x0 (fifoReg f)) = false from rfl, RegFile.get_set_same _ hrd0 _,
        hg0, hgf, BitVec.zero_add, hcw, hdw, int64_setWidth32_zext, bv32_mask_not1_idem]
  exact go fid (by
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl)))

private theorem stepCoreCleanOp_addiFifoPop (cid : CoreId) (st : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat)
    (hrd : isWritableSReg rd = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).readable = false →
      stepCoreCleanOp cid st sh env (.ADDI rd (fifoReg fid) (.int64 0)) sz =
        (st, sh, .blocked (.fifoEmpty fid))) ∧
    (∀ val rest, (sh.fifos.get fid).entries = val :: rest →
      stepCoreCleanOp cid st sh env (.ADDI rd (fifoReg fid) (.int64 0)) sz =
        ({ setSReg st rd val with pc := nextPc },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 },
         .stepped)) := by
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have go : ∀ (f : FifoId) (h : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3),
      ((sh.fifos.get f).readable = false →
        stepCoreCleanOp cid st sh env (.ADDI rd (fifoReg f) (.int64 0)) sz =
          (st, sh, .blocked (.fifoEmpty f))) ∧
      (∀ val rest, (sh.fifos.get f).entries = val :: rest →
        stepCoreCleanOp cid st sh env (.ADDI rd (fifoReg f) (.int64 0)) sz =
          ({ setSReg st rd val with pc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
           { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 },
           .stepped)) := fun f hf => by
    constructor
    · intro hnr
      rcases hf with rfl | rfl | rfl | rfl <;> (
        unfold stepCoreCleanOp checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
        dsimp only [opSrcRegs, fifoMaskOfReg]
        simp [hnr])
    · intro val rest hent
      have hr : (sh.fifos.get f).readable = true := by simp [BioFifo.readable, hent]
      have hpeek : (sh.fifos.get f).peek = val := by simp [BioFifo.peek, hent]
      have hcw := sreg_no_wb (wsreg_isSReg hrd)
        { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 } env
      have hdw := sreg_applyDeviceWrite hrd st
        { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 }
      have hpop : popMaskedFifos sh (archFifoRdMask (.ADDI rd (fifoReg f) (.int64 0))) =
          { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 } := by
        rcases hf with rfl | rfl | rfl | rfl <;> (
          unfold popMaskedFifos archFifoRdMask fifoReg
          simp [opSrcRegs, fifoMaskOfReg])
      have hrb : checkArchReadBlock st sh (.ADDI rd (fifoReg f) (.int64 0)) = none := by
        rcases hf with rfl | rfl | rfl | rfl <;> (
          unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
          dsimp only [opSrcRegs, fifoMaskOfReg]
          simp [hr]
          try (intro h; exact absurd h (by decide)))
      have hgf :
          (archEvalRegs cid st sh env (.ADDI rd (fifoReg f) (.int64 0))).get (fifoReg f) = val := by
        rcases hf with rfl | rfl | rfl | rfl
        · rw [show fifoReg 0 = .x16 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x16 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 1 = .x17 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x17 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 2 = .x18 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x18 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 3 = .x19 from rfl]
          dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x19 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
      unfold stepCoreCleanOp
      rw [hrb, hpop]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
        ConstExpr.interp!]
      simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        show isFenceOp (.ADDI rd (fifoReg f) (.int64 0)) = false from rfl,
        RegFile.get_set_same _ hrd0 _, hgf,
        show BitVec.setWidth Config.rv32imc.bits (Int64.toBitVec 0) = 0#32 from rfl,
        BitVec.add_zero, hcw, hdw, int64_setWidth32_zext, bv32_mask_not1_idem]
  exact go fid (by
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl)))

private theorem stepCoreCleanOp_evSet (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid st sh env (.ADD .x28 .x0 rs) sz =
      ({ st with pc := nextPc },
       { sh with eventBits := sh.eventBits ||| (getSReg st rs).extractLsb' 0 24 }, .stepped) := by
  have hm := sreg_no_fifo hrs
  have he := sreg_no_event hrs
  have hrb : checkArchReadBlock st sh (.ADD .x28 .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.ADD .x28 .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2 cid st sh env (op := .ADD .x28 .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp only [show (Reg.x28 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ (by decide : Reg.x28 ≠ .x0) _, hg0, hgrs, getSReg,
    BioRegs.get_x0, BitVec.zero_add, checkWriteBlock, applyDeviceWrite, int64_setWidth32_zext,
    bv32_mask_not1_idem]

private theorem stepCoreCleanOp_evClr (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid st sh env (.ADD .x29 .x0 rs) sz =
      ({ st with pc := nextPc },
       { sh with eventBits := sh.eventBits &&& ~~~((getSReg st rs).extractLsb' 0 24) },
       .stepped) := by
  have hm := sreg_no_fifo hrs
  have he := sreg_no_event hrs
  have hrb : checkArchReadBlock st sh (.ADD .x29 .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.ADD .x29 .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2 cid st sh env (op := .ADD .x29 .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp only [show (Reg.x29 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ (by decide : Reg.x29 ≠ .x0) _, hg0, hgrs, getSReg,
    BioRegs.get_x0, BitVec.zero_add, checkWriteBlock, applyDeviceWrite, int64_setWidth32_zext,
    bv32_mask_not1_idem]

private theorem stepCoreCleanOp_evWait (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (sz : Nat) (hrd : isWritableSReg rd = true)
    (hmask : st.eventMask ≠ 0#32) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((st.eventMask &&& sh.aggregatedEvents) = 0#32 →
      stepCoreCleanOp cid st sh env (.ADD rd .x0 .x30) sz = (st, sh, .blocked .event)) ∧
    ((st.eventMask &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCoreCleanOp cid st sh env (.ADD rd .x0 .x30) sz =
        ({ setSReg st rd sh.aggregatedEvents with pc := nextPc }, sh, .stepped)) := by
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd st sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  constructor
  · intro hz
    unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
    simp [show (Reg.x30 == Reg.x30) = true from rfl, bne_iff_ne.mpr hmask, hz]
  · intro hnz
    have hrb : checkArchReadBlock st sh (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
      simp [show (Reg.x30 == Reg.x30) = true from rfl, bne_iff_ne.mpr hmask, hnz]
    have hg30 : (archEvalRegs cid st sh env (.ADD rd .x0 .x30)).get .x30 = sh.aggregatedEvents := by
      dsimp only [archEvalRegs, opSrcRegs]
      rw [ite_eq_left (by decide : Reg.toNat .x30 ≥ 16), RegFile.get_set_same _ (by decide)]
      rfl
    have hg0 : (archEvalRegs cid st sh env (.ADD rd .x0 .x30)).get .x0 = 0#32 := by
      dsimp only [archEvalRegs, opSrcRegs]
      rw [ite_eq_left (by decide : Reg.toNat .x30 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
      rfl
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg0, hg30, BitVec.zero_add, hcw, hdw,
      int64_setWidth32_zext, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_clkRd (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (sz : Nat) (hrd : isWritableSReg rd = true) :
    let nextPc := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid st sh env (.ADD rd .x0 .x31) sz =
      ({ setSReg st rd ((BitVec.ofNat 2 cid.val) ++ env.clkCount) with pc := nextPc },
       sh, .stepped) := by
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd st sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hrb : checkArchReadBlock st sh (.ADD rd .x0 .x31) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
    rfl
  have hg31 : (archEvalRegs cid st sh env (.ADD rd .x0 .x31)).get .x31 =
      (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
    dsimp only [archEvalRegs, opSrcRegs]
    rw [ite_eq_left (by decide : Reg.toNat .x31 ≥ 16), RegFile.get_set_same _ (by decide)]
    rfl
  have hg0 : (archEvalRegs cid st sh env (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
    dsimp only [archEvalRegs, opSrcRegs]
    rw [ite_eq_left (by decide : Reg.toNat .x31 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    RegFile.get_set_same _ hrd0 _, hg0, hg31, BitVec.zero_add, hcw, hdw,
    int64_setWidth32_zext, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_jal (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (ofs : Int64) (sz : Nat) (hrd : isSReg rd = true)
    (hlink : ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      (st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) :
    let link := (st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz
    let tgt := ((st.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid st sh env (.JAL rd (.int64 ofs)) sz =
      ({ setSReg st rd link with pc := tgt }, sh, .stepped) := by
  have hrb : checkArchReadBlock st sh (.JAL rd (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JAL rd (.int64 ofs)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  by_cases h0 : rd = .x0
  · subst h0
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget, MachineData.setReg,
      evalBioEffects, opArchRd, bioDestReg, setSReg]
    simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte,
      int64_add_setWidth32, int64_setWidth32_zext, bv32_mask_not1_idem]
  · have hws : isWritableSReg rd = true := by
      cases rd <;> first | exact absurd rfl h0 | exact absurd hrd (by decide) | rfl
    have hcw := sreg_no_wb hrd sh env
    have hdw := sreg_applyDeviceWrite hws st sh
    have hrd0 := wsreg_ne_x0 hws
    have hrdne := wsreg_beq_x0_false hws
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget, MachineData.setReg,
      evalBioEffects, opArchRd, bioDestReg, isFenceOp, Config.bits, Xlen.bits]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hcw, hdw, int64_add_setWidth32, int64_setWidth32_zext,
      hlink, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_ret (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sz : Nat) :
    stepCoreCleanOp cid st sh env (.JALR .x0 .x1 (.int64 0)) sz =
      ({ st with pc := st.regs.X1 &&& ~~~1#32 }, sh, .stepped) := by
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock st sh (.JALR .x0 .x1 (.int64 0)) = none from rfl,
      show archFifoRdMask (.JALR .x0 .x1 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.JALR .x0 .x1 (.int64 0)) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
    bioDestReg, isFenceOp, Config.bits, Xlen.bits]
  rw [show (archEvalRegs cid st sh env (.JALR .x0 .x1 (.int64 0))).get .x1 = st.regs.X1 from rfl]
  simp only [show BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 from rfl,
    BitVec.add_zero, int64_setWidth32_zext, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_branch (cid : CoreId) (st : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) (op : Operation)
    (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true)
    (hop : match kind with
      | 0 => op = .BEQ rs1 rs2 (.int64 ofs)
      | 1 => op = .BNE rs1 rs2 (.int64 ofs)
      | 2 => op = .BLT rs1 rs2 (.int64 ofs)
      | 3 => op = .BGE rs1 rs2 (.int64 ofs)
      | _ => op = .BLTU rs1 rs2 (.int64 ofs)) :
    let tgt := ((st.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    let fall := ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid st sh env op sz =
      ({ st with pc := if branchTaken kind (getSReg st rs1) (getSReg st rs2) then tgt else fall },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1
  have he2 := sreg_no_event h2
  rcases kind with _ | _ | _ | _ | k
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock st sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken 0 (getSReg st rs1) (getSReg st rs2) =
          (getSReg st rs1 == getSReg st rs2) from rfl,
        show (archEvalRegs cid st sh env _).get rs1 = getSReg st rs1 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).1,
        show (archEvalRegs cid st sh env _).get rs2 = getSReg st rs2 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).2]
    cases (getSReg st rs1 == getSReg st rs2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_add_setWidth32, int64_setWidth32_zext, bv32_mask_not1_idem]
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock st sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken (0 + 1) (getSReg st rs1) (getSReg st rs2) =
          (getSReg st rs1 != getSReg st rs2) from rfl,
        show (archEvalRegs cid st sh env _).get rs1 = getSReg st rs1 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).1,
        show (archEvalRegs cid st sh env _).get rs2 = getSReg st rs2 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).2]
    cases (getSReg st rs1 != getSReg st rs2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_add_setWidth32, int64_setWidth32_zext, bv32_mask_not1_idem]
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock st sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken (0 + 1 + 1) (getSReg st rs1) (getSReg st rs2) =
          (getSReg st rs1).slt (getSReg st rs2) from rfl,
        show (archEvalRegs cid st sh env _).get rs1 = getSReg st rs1 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).1,
        show (archEvalRegs cid st sh env _).get rs2 = getSReg st rs2 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).2]
    cases (getSReg st rs1).slt (getSReg st rs2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_add_setWidth32, int64_setWidth32_zext, bv32_mask_not1_idem]
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock st sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken (0 + 1 + 1 + 1) (getSReg st rs1) (getSReg st rs2) =
          !(getSReg st rs1).slt (getSReg st rs2) from rfl,
        show (archEvalRegs cid st sh env _).get rs1 = getSReg st rs1 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).1,
        show (archEvalRegs cid st sh env _).get rs2 = getSReg st rs2 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).2]
    cases (getSReg st rs1).slt (getSReg st rs2) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_add_setWidth32, int64_setWidth32_zext, bv32_mask_not1_idem]
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock st sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken (k + 1 + 1 + 1 + 1) (getSReg st rs1) (getSReg st rs2) =
          (getSReg st rs1).ult (getSReg st rs2) from rfl,
        show (archEvalRegs cid st sh env _).get rs1 = getSReg st rs1 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).1,
        show (archEvalRegs cid st sh env _).get rs2 = getSReg st rs2 from
          (archEvalRegs_get_sreg_2 cid st sh env rfl h1 h2).2]
    cases (getSReg st rs1).ult (getSReg st rs2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_add_setWidth32, int64_setWidth32_zext, bv32_mask_not1_idem]

/-! ## 4. Soundness of `decodeMiniAt` & `decodeSLBlock` → `CoreIoExec` -/

private abbrev MiniStepOk (c : Fin 3) (pc sz : Nat) (op : MiniOp)
    (st : BioCoreState) (im : Imem) (popVals : List (BitVec 32)) : Prop :=
  let (st', im', _, ioOp) := execMini op sz st im popVals
  (∀ sh, sh.imems.get (activeCoreId c) = im →
    st.pc = BitVec.ofNat 32 pc ∧ st.trapped = false ∧
    NoQuantumAccess (activeCoreId c) st sh ∧ NoGpioAccess (activeCoreId c) st sh ∧
    IoStepMatches (activeCoreId c) ioOp st sh (fun st1 im1 => st1 = st' ∧ im1 = im')) ∧
  coreImemLoaded c im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
  st'.pc = BitVec.ofNat 32 (pc + sz)

private theorem mkMiniPure {c : Fin 3} {pc sz : Nat} {op : MiniOp}
    {st st' : BioCoreState} {im im' : Imem} {popVals : List (BitVec 32)}
    (he : execMini op sz st im popVals = (st', im', popVals, .pure))
    (hload' : coreImemLoaded c im') (hnt : st.trapped = false)
    (hnt' : st'.trapped = false) (hnp' : st'.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) (hpc' : st'.pc = BitVec.ofNat 32 (pc + sz))
    (hng : ∀ sh, sh.imems.get (activeCoreId c) = im → NoGpioAccess (activeCoreId c) st sh)
    (hst : ∀ sh env, sh.imems.get (activeCoreId c) = im →
      stepCore (activeCoreId c) st sh env =
        (st', { sh with imems := sh.imems.set (activeCoreId c) im' }, .stepped))
    (hag : imemAgreeOutside im im' (coreStackWord c) 1024 := by intro _ _; rfl) :
    MiniStepOk c pc sz op st im popVals := by
  unfold MiniStepOk
  rw [he]
  exact ⟨fun sh him => ⟨hpc, hnt,
    noQuantumAccess_of_stepCore_nonQuantum (activeCoreId c) st sh 0#30
      (by rw [hst sh _ him]; simp) (by rw [hst sh _ him]; simp),
    hng sh him, fun env => ⟨st', im', hst sh env him, fun fc hfc => by
      have : fc = c := Fin.ext (congrArg (Fin.val : CoreId → Nat) hfc)
      subst this; rw [him]; exact hag, rfl, rfl⟩⟩, hload', hnt', hnp', hpc'⟩

private theorem mini_step_add {c : Fin 3} {pc sz : Nat} {op : MiniOp}
    {st : BioCoreState} {im : Imem} {popVals : List (BitVec 32)} {rd rs1 rs2 : Reg}
    (hm : opToMini? (.ADD rd rs1 rs2) = some op)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) (hpre : MiniPre c op st popVals)
    (hclean : ∀ sh env, sh.imems.get (activeCoreId c) = im →
      stepCore (activeCoreId c) st sh env =
        stepCoreCleanOp (activeCoreId c) st sh env (.ADD rd rs1 rs2) sz)
    (hng : ∀ sh, sh.imems.get (activeCoreId c) = im → NoGpioAccess (activeCoreId c) st sh)
    (hnextEq : ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      st.pc + BitVec.ofNat 32 sz)
    (hpcAdd : st.pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz)) :
    MiniStepOk c pc sz op st im popVals := by
  let cid := activeCoreId c
  have hsetPres : ∀ r v, (setSReg st r v).trapped = false ∧ (setSReg st r v).pendingWb = none :=
    fun r v => by cases r <;> exact ⟨hnt, hnp⟩
  unfold opToMini? at hm
  by_cases hrs1 : (rs1 == .x0) = true
  · simp only [hrs1, ↓reduceIte] at hm
    have hrs1Eq := reg_beq_eq hrs1
    subst hrs1Eq
    by_cases h28 : (rd == .x28 && isSReg rs2) = true
    · simp only [h28, ↓reduceIte] at hm
      cases hm
      simp only [Bool.and_eq_true] at h28
      have hrdEq := reg_beq_eq h28.1
      subst hrdEq
      have hst : ∀ sh env, sh.imems.get cid = im →
          stepCore cid st sh env =
            ({ st with pc := st.pc + BitVec.ofNat 32 sz },
             { sh with eventBits := sh.eventBits ||| (getSReg st rs2).extractLsb' 0 24 },
             .stepped) :=
        fun sh env him => by
          rw [hclean sh env him, stepCoreCleanOp_evSet cid st sh env rs2 sz h28.2, hnextEq]
      exact ⟨fun sh him => ⟨hpc, hnt,
        noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
          (by rw [hst sh _ him]; simp) (by rw [hst sh _ him]; simp),
        hng sh him, fun env => ⟨_, hst sh env him, rfl, him⟩⟩, hload, hnt, hnp, hpcAdd⟩
    · simp only [h28, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases h29 : (rd == .x29 && isSReg rs2) = true
      · simp only [h29, ↓reduceIte] at hm
        cases hm
        simp only [Bool.and_eq_true] at h29
        have hrdEq := reg_beq_eq h29.1
        subst hrdEq
        have hst : ∀ sh env, sh.imems.get cid = im →
            stepCore cid st sh env =
              ({ st with pc := st.pc + BitVec.ofNat 32 sz },
               { sh with eventBits := sh.eventBits &&& ~~~((getSReg st rs2).extractLsb' 0 24) },
               .stepped) :=
          fun sh env him => by
            rw [hclean sh env him, stepCoreCleanOp_evClr cid st sh env rs2 sz h29.2, hnextEq]
        exact ⟨fun sh him => ⟨hpc, hnt,
          noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
            (by rw [hst sh _ him]; simp) (by rw [hst sh _ him]; simp),
          hng sh him, fun env => ⟨_, hst sh env him, rfl, him⟩⟩, hload, hnt, hnp, hpcAdd⟩
      · simp only [h29, Bool.false_eq_true, ↓reduceIte] at hm
        cases hfrd : regToFifoId? rd with
        | some fid =>
          rw [hfrd] at hm
          cases hfr2 : regToFifoId? rs2 with
          | none =>
            rw [hfr2] at hm
            cases hs2 : isSReg rs2 <;> simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm
              have hrdEq := regToFifoId?_some_eq hfrd
              subst hrdEq
              have hboth := fun sh env => stepCoreCleanOp_fifoPush cid st sh env fid rs2 sz hs2
              exact ⟨fun sh him => ⟨hpc, hnt,
                noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
                  (by rw [hclean sh _ him]; cases hwr : (sh.fifos.get fid).writable
                      · rw [(hboth sh _).1 hwr]; simp
                      · rw [(hboth sh _).2 hwr]; simp)
                  (by rw [hclean sh _ him]; cases hwr : (sh.fifos.get fid).writable
                      · rw [(hboth sh _).1 hwr]; simp
                      · rw [(hboth sh _).2 hwr]; simp),
                hng sh him,
                ⟨fun hnw env => by rw [hclean sh env him, (hboth sh env).1 hnw],
                 fun hw env => ⟨_, by rw [hclean sh env him, (hboth sh env).2 hw, hnextEq],
                   rfl, him⟩⟩⟩, hload, hnt, hnp, hpcAdd⟩
          | some _ => rw [hfr2] at hm; cases hm
        | none =>
          rw [hfrd] at hm
          cases hfr2 : regToFifoId? rs2 with
          | some fid =>
            rw [hfr2] at hm
            cases hwd : isWritableSReg rd <;> simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm
              have hr2Eq := regToFifoId?_some_eq hfr2
              subst hr2Eq
              have hboth := fun sh env => stepCoreCleanOp_fifoPop cid st sh env rd fid sz hwd
              cases popVals with
              | nil => exact absurd rfl hpre
              | cons v vs =>
                dsimp only [MiniStepOk, execMini, List.headD_cons]
                exact ⟨fun sh him => ⟨hpc, hnt,
                  noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
                    (by rw [hclean sh _ him]; cases hent : (sh.fifos.get fid).entries with
                        | nil => rw [(hboth sh _).1 (by simp [BioFifo.readable, hent])]; simp
                        | cons w ws => rw [(hboth sh _).2 w ws hent]; simp)
                    (by rw [hclean sh _ him]; cases hent : (sh.fifos.get fid).entries with
                        | nil => rw [(hboth sh _).1 (by simp [BioFifo.readable, hent])]; simp
                        | cons w ws => rw [(hboth sh _).2 w ws hent]; simp),
                  hng sh him,
                  ⟨fun hnr env => by rw [hclean sh env him, (hboth sh env).1 hnr],
                   fun rest hent env =>
                     ⟨_, by rw [hclean sh env him, (hboth sh env).2 v rest hent, hnextEq], rfl,
                       by simpa using him⟩⟩⟩, hload, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
          | none =>
            rw [hfr2] at hm
            cases hc2 : (isWritableSReg rd && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hc2
              exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                fun sh env him => by
                  rw [hclean sh env him]
                  have hb := stepCoreCleanOp_bin3 cid st sh env .add rd .x0 rs2 sz hc2.1 rfl hc2.2
                  dsimp only [mkBinOp3] at hb
                  rw [hb, hnextEq, ← him, vec4_set_get_same]
  · simp only [hrs1, Bool.false_eq_true, ↓reduceIte] at hm
    cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
      simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
    · cases hm
    · cases hm
      simp only [Bool.and_eq_true] at hc2
      exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
        fun sh env him => by
          rw [hclean sh env him]
          have hb := stepCoreCleanOp_bin3 cid st sh env .add rd rs1 rs2 sz hc2.1.1 hc2.1.2 hc2.2
          dsimp only [mkBinOp3] at hb
          rw [hb, hnextEq, ← him, vec4_set_get_same]

private theorem mini_step_addi {c : Fin 3} {pc sz : Nat} {op : MiniOp}
    {st : BioCoreState} {im : Imem} {popVals : List (BitVec 32)} {rd rs1 : Reg} {imm : Int64}
    (hm : opToMini? (.ADDI rd rs1 (.int64 imm)) = some op)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) (hpre : MiniPre c op st popVals)
    (hclean : ∀ sh env, sh.imems.get (activeCoreId c) = im →
      stepCore (activeCoreId c) st sh env =
        stepCoreCleanOp (activeCoreId c) st sh env (.ADDI rd rs1 (.int64 imm)) sz)
    (hng : ∀ sh, sh.imems.get (activeCoreId c) = im → NoGpioAccess (activeCoreId c) st sh)
    (hnextEq : ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      st.pc + BitVec.ofNat 32 sz)
    (hpcAdd : st.pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz)) :
    MiniStepOk c pc sz op st im popVals := by
  let cid := activeCoreId c
  have hsetPres : ∀ r v, (setSReg st r v).trapped = false ∧ (setSReg st r v).pendingWb = none :=
    fun r v => by cases r <;> exact ⟨hnt, hnp⟩
  unfold opToMini? at hm
  by_cases hnop : (rd == .x0 && rs1 == .x0 && imm == 0) = true
  · simp only [hnop, ↓reduceIte] at hm
    cases hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hnop
    have h1 := reg_beq_eq hnop.1.1
    have h2 := reg_beq_eq hnop.1.2
    have h3 : imm = 0 := hnop.2
    subst h1; subst h2; subst h3
    exact mkMiniPure rfl hload hnt hnt hnp hpc hpcAdd hng fun sh env him => by
      rw [hclean sh env him, stepCoreCleanOp_nop3 cid st sh env sz, hnextEq, ← him,
        vec4_set_get_same]
  · simp only [hnop, Bool.false_eq_true, ↓reduceIte] at hm
    by_cases h0z : (rs1 == .x0 && imm == 0) = true
    · simp only [h0z, ↓reduceIte] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h0z
      have h2 := reg_beq_eq h0z.1
      have h3 : imm = 0 := h0z.2
      subst h2; subst h3
      cases hfrd : regToFifoId? rd with
      | some fid =>
        rw [hfrd] at hm; cases hm
        have hrdEq := regToFifoId?_some_eq hfrd; subst hrdEq
        have hboth := fun sh env => stepCoreCleanOp_fifoPushZero cid st sh env fid sz
        exact ⟨fun sh him => ⟨hpc, hnt,
          noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
            (by rw [hclean sh _ him]; cases hwr : (sh.fifos.get fid).writable
                · rw [(hboth sh _).1 hwr]; simp
                · rw [(hboth sh _).2 hwr]; simp)
            (by rw [hclean sh _ him]; cases hwr : (sh.fifos.get fid).writable
                · rw [(hboth sh _).1 hwr]; simp
                · rw [(hboth sh _).2 hwr]; simp),
          hng sh him,
          ⟨fun hnw env => by rw [hclean sh env him, (hboth sh env).1 hnw],
           fun hw env => ⟨_, by rw [hclean sh env him, (hboth sh env).2 hw, hnextEq],
             rfl, him⟩⟩⟩, hload, hnt, hnp, hpcAdd⟩
      | none =>
        rw [hfrd] at hm
        cases hwd : isWritableSReg rd <;> simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hm
        · cases hm
        · cases hm
          exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
            fun sh env him => by
              rw [hclean sh env him]
              have hi := stepCoreCleanOp_imm3 cid st sh env .addi rd .x0 0 sz _ rfl hwd rfl
              rw [hi, hnextEq, ← him, vec4_set_get_same]
    · simp only [h0z, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases himm0 : (imm == 0) = true
      · simp only [himm0, ↓reduceIte] at hm
        have himmEq : imm = 0 := beq_iff_eq.mp himm0; subst himmEq
        cases hfrd : regToFifoId? rd with
        | some fid =>
          rw [hfrd] at hm
          cases hfrs : regToFifoId? rs1 with
          | none =>
            rw [hfrs] at hm
            cases hs1 : isSReg rs1 <;> simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm
              have hrdEq := regToFifoId?_some_eq hfrd; subst hrdEq
              have hboth := fun sh env => stepCoreCleanOp_addiFifoPush cid st sh env fid rs1 sz hs1
              exact ⟨fun sh him => ⟨hpc, hnt,
                noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
                  (by rw [hclean sh _ him]; cases hwr : (sh.fifos.get fid).writable
                      · rw [(hboth sh _).1 hwr]; simp
                      · rw [(hboth sh _).2 hwr]; simp)
                  (by rw [hclean sh _ him]; cases hwr : (sh.fifos.get fid).writable
                      · rw [(hboth sh _).1 hwr]; simp
                      · rw [(hboth sh _).2 hwr]; simp),
                hng sh him,
                ⟨fun hnw env => by rw [hclean sh env him, (hboth sh env).1 hnw],
                 fun hw env => ⟨_, by rw [hclean sh env him, (hboth sh env).2 hw, hnextEq],
                   rfl, him⟩⟩⟩, hload, hnt, hnp, hpcAdd⟩
          | some _ => rw [hfrs] at hm; cases hm
        | none =>
          rw [hfrd] at hm
          cases hfrs : regToFifoId? rs1 with
          | some fid =>
            rw [hfrs] at hm
            cases hwd : isWritableSReg rd <;> simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm
              have hrsEq := regToFifoId?_some_eq hfrs; subst hrsEq
              have hboth := fun sh env => stepCoreCleanOp_addiFifoPop cid st sh env rd fid sz hwd
              cases popVals with
              | nil => exact absurd rfl hpre
              | cons v vs =>
                dsimp only [MiniStepOk, execMini, List.headD_cons]
                exact ⟨fun sh him => ⟨hpc, hnt,
                  noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
                    (by rw [hclean sh _ him]; cases hent : (sh.fifos.get fid).entries with
                        | nil => rw [(hboth sh _).1 (by simp [BioFifo.readable, hent])]; simp
                        | cons w ws => rw [(hboth sh _).2 w ws hent]; simp)
                    (by rw [hclean sh _ him]; cases hent : (sh.fifos.get fid).entries with
                        | nil => rw [(hboth sh _).1 (by simp [BioFifo.readable, hent])]; simp
                        | cons w ws => rw [(hboth sh _).2 w ws hent]; simp),
                  hng sh him,
                  ⟨fun hnr env => by rw [hclean sh env him, (hboth sh env).1 hnr],
                   fun rest hent env =>
                     ⟨_, by rw [hclean sh env him, (hboth sh env).2 v rest hent, hnextEq], rfl,
                       by simpa using him⟩⟩⟩, hload, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
          | none =>
            rw [hfrs] at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hc2
              exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                fun sh env him => by
                  rw [hclean sh env him]
                  have hi := stepCoreCleanOp_imm3 cid st sh env .addi rd rs1 0 sz _ rfl hc2.1 hc2.2
                  rw [hi, hnextEq, ← him, vec4_set_get_same]
      · simp only [himm0, Bool.false_eq_true, ↓reduceIte] at hm
        cases hc2 : (isWritableSReg rd && isSReg rs1) <;>
          simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
        · cases hm
        · cases hm
          simp only [Bool.and_eq_true] at hc2
          exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
            fun sh env him => by
              rw [hclean sh env him]
              have hi := stepCoreCleanOp_imm3 cid st sh env .addi rd rs1 imm sz _ rfl hc2.1 hc2.2
              rw [hi, hnextEq, ← him, vec4_set_get_same]

private theorem step_of_decodeMiniAt (c : Fin 3) (pc : Nat) (op : MiniOp) (sz : Nat)
    (st : BioCoreState) (im : Imem) (popVals : List (BitVec 32))
    (hdec : decodeMiniAt c pc = some (op, sz))
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) (hpre : MiniPre c op st popVals) :
    MiniStepOk c pc sz op st im popVals := by
  let cid := activeCoreId c
  unfold decodeMiniAt at hdec
  cases hcond : (pc % 2 == 0 && pc < coreTextBytes c &&
      (pc + 2 < coreTextBytes c || (coreHwAt c (pc / 2)).extractLsb' 0 2 != 3#2))
  · rw [hcond] at hdec; cases hdec
  · rw [hcond] at hdec; simp only [↓reduceIte] at hdec
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨heven, hlt⟩, h16⟩
    cases hd : coreDecodeAt c pc with
    | none => rw [hd] at hdec; cases hdec
    | some d =>
      rw [hd] at hdec; dsimp only at hdec
      cases hwfng : (bioWellFormedInstr d && bioNoGpio d)
      · rw [hwfng] at hdec; cases hdec
      · rw [hwfng] at hdec; simp only [↓reduceIte] at hdec
        simp only [Bool.and_eq_true] at hwfng
        rcases hwfng with ⟨hwf, hngB⟩
        cases hm : opToMini? d.instr.op with
        | none => rw [hm] at hdec; cases hdec
        | some op' =>
          rw [hm] at hdec; cases hdec
          have hsz24 := bioDecode_size_2_or_4 hd
          have hbd : ∀ sh, sh.imems.get cid = im →
              bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
                (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d := fun sh him => by
            rw [hpc, bioDecode_core c (him ▸ hload) heven hlt h16]; exact hd
          have hclean : ∀ sh env, sh.imems.get cid = im →
              stepCore cid st sh env = stepCoreCleanOp cid st sh env d.instr.op d.size :=
            fun sh env him => stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp (hbd sh him) hwf
          have hng : ∀ sh, sh.imems.get cid = im → NoGpioAccess cid st sh :=
            fun sh him => noGpioAccess_of_bioNoGpio hnt hnp (hbd sh him) hngB
          have hnextEq : ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
              st.pc + BitVec.ofNat 32 d.size := by
            rw [hpc]; exact pc_next_even c heven hsz24 hlt
          have hpcAdd : st.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (pc + d.size) := by
            rw [hpc]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          have hsetPres : ∀ r v, (setSReg st r v).trapped = false ∧
              (setSReg st r v).pendingWb = none := fun r v => by cases r <;> exact ⟨hnt, hnp⟩
          have hBin : ∀ (bop : BinOp3) (rd rs1 rs2 : Reg),
              d.instr.op = mkBinOp3 bop rd rs1 rs2 →
              isWritableSReg rd = true → isSReg rs1 = true → isSReg rs2 = true →
              MiniStepOk c pc d.size (.bin bop rd rs1 rs2) st im popVals :=
            fun bop rd rs1 rs2 hop hrd h1 h2 =>
              mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                fun sh env him => by
                  rw [hclean sh env him, hop, stepCoreCleanOp_bin3 cid st sh env bop rd rs1 rs2
                    d.size hrd h1 h2, hnextEq, ← him, vec4_set_get_same]
          cases hop : d.instr.op with
          | ADD rd rs1 rs2 =>
            rw [hop] at hm
            exact mini_step_add hm hload hnt hnp hpc hpre
              (fun sh env him => by rw [hclean sh env him, hop]) hng hnextEq hpcAdd
          | ADDI rd rs1 ce =>
            rw [hop] at hm
            cases ce with
            | int64 imm =>
              exact mini_step_addi hm hload hnt hnp hpc hpre
                (fun sh env him => by rw [hclean sh env him, hop]) hng hnextEq hpcAdd
            | _ => cases hm
          | SUB rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .sub rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | XOR rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .xor rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | AND rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .and rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | OR rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .or rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | SLTU rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .sltu rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | SRL rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .srl rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | MUL rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .mul rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | MULH rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .mulh rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | MULHSU rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .mulhsu rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | MULHU rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hc2
              exact hBin .mulhu rd rs1 rs2 hop hc2.1.1 hc2.1.2 hc2.2
          | ANDI rd rs1 ce =>
            rw [hop] at hm; cases ce with
            | int64 imm =>
              unfold opToMini? at hm
              cases hc2 : (isWritableSReg rd && isSReg rs1) <;>
                simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
              · cases hm
              · cases hm; simp only [Bool.and_eq_true] at hc2
                exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                  fun sh env him => by
                    rw [hclean sh env him, hop]
                    have hi := stepCoreCleanOp_imm3 cid st sh env .andi rd rs1 imm d.size _
                      rfl hc2.1 hc2.2
                    rw [hi, hnextEq, ← him, vec4_set_get_same]
            | _ => cases hm
          | ORI rd rs1 ce =>
            rw [hop] at hm; cases ce with
            | int64 imm =>
              unfold opToMini? at hm
              cases hc2 : (isWritableSReg rd && isSReg rs1) <;>
                simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
              · cases hm
              · cases hm; simp only [Bool.and_eq_true] at hc2
                exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                  fun sh env him => by
                    rw [hclean sh env him, hop]
                    have hi := stepCoreCleanOp_imm3 cid st sh env .ori rd rs1 imm d.size _
                      rfl hc2.1 hc2.2
                    rw [hi, hnextEq, ← him, vec4_set_get_same]
            | _ => cases hm
          | XORI rd rs1 ce =>
            rw [hop] at hm; cases ce with
            | int64 imm =>
              unfold opToMini? at hm
              cases hc2 : (isWritableSReg rd && isSReg rs1) <;>
                simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
              · cases hm
              · cases hm; simp only [Bool.and_eq_true] at hc2
                exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                  fun sh env him => by
                    rw [hclean sh env him, hop]
                    have hi := stepCoreCleanOp_imm3 cid st sh env .xori rd rs1 imm d.size _
                      rfl hc2.1 hc2.2
                    rw [hi, hnextEq, ← him, vec4_set_get_same]
            | _ => cases hm
          | SLLI rd rs1 shamt =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (shamt < 32 && isWritableSReg rd && isSReg rs1) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
              exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                fun sh env him => by
                  rw [hclean sh env him, hop]
                  have hi := stepCoreCleanOp_imm3 cid st sh env .slli rd rs1 (Int64.ofNat shamt)
                    d.size _ ⟨shamt, hc2.1.1, rfl, rfl⟩ hc2.1.2 hc2.2
                  rw [hi, hnextEq, ← him, vec4_set_get_same]
          | SRLI rd rs1 shamt =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (shamt < 32 && isWritableSReg rd && isSReg rs1) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
              exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                fun sh env him => by
                  rw [hclean sh env him, hop]
                  have hi := stepCoreCleanOp_imm3 cid st sh env .srli rd rs1 (Int64.ofNat shamt)
                    d.size _ ⟨shamt, hc2.1.1, rfl, rfl⟩ hc2.1.2 hc2.2
                  rw [hi, hnextEq, ← him, vec4_set_get_same]
          | SRAI rd rs1 shamt =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hc2 : (shamt < 32 && isWritableSReg rd && isSReg rs1) <;>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
              exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                fun sh env him => by
                  rw [hclean sh env him, hop]
                  have hi := stepCoreCleanOp_imm3 cid st sh env .srai rd rs1 (Int64.ofNat shamt)
                    d.size _ ⟨shamt, hc2.1.1, rfl, rfl⟩ hc2.1.2 hc2.2
                  rw [hi, hnextEq, ← him, vec4_set_get_same]
          | LUI rd ce =>
            rw [hop] at hm; cases ce with
            | int64 imm =>
              unfold opToMini? at hm
              cases hwd : isWritableSReg rd <;>
                simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hm
              · cases hm
              · cases hm
                exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                  fun sh env him => by
                    rw [hclean sh env him, hop]
                    have hi := stepCoreCleanOp_imm3 cid st sh env .lui rd .x0 imm d.size _
                      ⟨rfl, rfl⟩ hwd rfl
                    rw [hi, hnextEq, ← him, vec4_set_get_same]
            | _ => cases hm
          | LW rd me =>
            rw [hop] at hm; cases me with
            | mk base ce =>
              cases ce with
              | int64 ofs =>
                unfold opToMini? at hm
                cases hc2 : (isWritableSReg rd && isSReg base) <;>
                  simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
                · cases hm
                · cases hm; simp only [Bool.and_eq_true] at hc2
                  exact mkMiniPure rfl hload hnt (hsetPres _ _).1 (hsetPres _ _).2 hpc hpcAdd hng
                    fun sh env him => by
                      rw [hclean sh env him, hop,
                        stepCoreCleanOp_lw3 cid st sh env rd base ofs d.size hc2.1 hc2.2 hpre,
                        hnextEq, him, ← him, vec4_set_get_same]
              | _ => cases hm
          | SW rs2 me =>
            rw [hop] at hm; cases me with
            | mk base ce =>
              cases ce with
              | int64 ofs =>
                unfold opToMini? at hm
                cases hc2 : (isSReg rs2 && isSReg base) <;>
                  simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
                · cases hm
                · cases hm; simp only [Bool.and_eq_true] at hc2
                  have hloc : isLocalWordAddr (getSReg st base + ofs.toBitVec.setWidth 32) :=
                    ⟨hpre.2.1, hpre.2.2⟩
                  have hge := isCoreStackAddr_wordIdx_ge hpre
                  have hlt1024 :=
                    ((getSReg st base + ofs.toBitVec.setWidth 32).extractLsb' 2 10).isLt
                  have hag := imemAgreeOutside_writeWord (im := im) hge hlt1024 (getSReg st rs2)
                  have hload' := coreImemLoaded_of_agreeOutside c hload hag
                  exact mkMiniPure rfl hload' hnt hnt hnp hpc hpcAdd hng (fun sh env him => by
                    rw [hclean sh env him, hop,
                      stepCoreCleanOp_sw3 cid st sh env rs2 base ofs d.size hc2.1 hc2.2 hloc,
                      hnextEq, him]) hag
              | _ => cases hm
          | _ => rw [hop] at hm; cases hm

public section

/-! ## 5. Exported `CoreIoExec` Builders (Blocks, Control Flow, Special Ops, Halt, Park) -/

/-- Execute any straight-line block decoded by `decodeSLBlock` into a single `CoreIoExec`. -/
theorem coreIoExec_of_slBlock (c : Fin 3) (pc n : Nat) (blk : List (Nat × MiniOp × Nat))
    (st : BioCoreState) (im : Imem) (popVals : List (BitVec 32))
    (hblk : decodeSLBlock c pc n = some blk)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre c blk st im popVals) :
    let r := evalSLBlock blk st im popVals
    CoreIoExec (activeCoreId c) r.2.2.2
      (fun s m => s = st ∧ m = im)
      (fun s m => s = r.1 ∧ m = r.2.1 ∧ coreImemLoaded c m ∧
        s.trapped = false ∧ s.pendingWb = none) := by
  induction n generalizing pc blk st im popVals with
  | zero =>
    simp only [decodeSLBlock] at hblk; cases hblk
    exact .nil fun s m ⟨hs, hm⟩ => ⟨hs, hm, hm ▸ hload, hs ▸ hnt, hs ▸ hnp⟩
  | succ k ih =>
    unfold decodeSLBlock at hblk
    cases h1 : decodeMiniAt c pc with
    | none => rw [h1] at hblk; cases hblk
    | some p =>
      rcases p with ⟨op, sz⟩; rw [h1] at hblk; dsimp only at hblk
      cases h2 : decodeSLBlock c (pc + sz) k with
      | none => rw [h2] at hblk; cases hblk
      | some rest =>
        rw [h2] at hblk; dsimp only at hblk; cases hblk
        dsimp only [SLBlockPre, evalSLBlock] at hpre ⊢
        have hstep := step_of_decodeMiniAt c pc op sz st im popVals h1 hload hnt hnp hpc hpre.1
        dsimp only [MiniStepOk] at hstep
        rcases he : execMini op sz st im popVals with ⟨st1, im1, pv1, ioOp⟩
        simp only [he] at hstep hpre ⊢
        have hrest := ih (pc + sz) rest st1 im1 pv1 h2 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
          hstep.2.2.2.2 hpre.2
        exact .step (fun s m sh ⟨hs, hm⟩ him => by
          cases hs; cases hm; exact hstep.1 sh him) hrest

/-- One-step `JAL` (`j` / `jal ra, target`) into `CoreIoExec`. -/
theorem coreIoExec_jal (c : Fin 3) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat)
    (link tgt : BitVec 32) (st : BioCoreState) (im : Imem)
    (hchk : checkJalAt c pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) :
    CoreIoExec (activeCoreId c) [(BitVec.ofNat 32 pc, .pure)]
      (fun s m => s = st ∧ m = im)
      (fun s m => s = { setSReg st rd link with pc := tgt } ∧ m = im ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none) := by
  let cid := activeCoreId c
  unfold checkJalAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, hrd⟩, hmatch⟩
  cases hd : coreDecodeAt c pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hngB⟩, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | JAL rd' ce =>
      rw [hop] at hopm; cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hrdEq := reg_beq_eq hopm.1; subst rd'
        have hofsEq : ofs' = ofs := hopm.2; subst ofs'; subst hsz
        have htb := coreTextBytes_lt_0x1000 c
        have hsz24 := bioDecode_size_2_or_4 hd
        have hmask := bv32_even_and_not1 heven (by omega)
        have hlinkEven : ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
            (st.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size := by
          rw [hpc, pc_next_even c heven hsz24 hlt, hmask]
        have hset : (setSReg st rd link).trapped = false ∧
            (setSReg st rd link).pendingWb = none := by cases rd <;> exact ⟨hnt, hnp⟩
        refine .single fun s m sh ⟨hs, hm⟩ him => ?_
        cases hs
        cases hm
        have hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core c (him ▸ hload) heven hlt h16]; exact hd
        have hst : ∀ env, stepCore cid st sh env =
            ({ setSReg st rd link with pc := tgt }, { sh with imems := sh.imems.set cid im },
             .stepped) := fun env => by
          rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop,
            stepCoreCleanOp_jal cid st sh env rd ofs d.size hrd hlinkEven, hpc, hmask, hlink, htgt,
            ← him, vec4_set_get_same]
        exact ⟨hpc, hnt,
          noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
            (by rw [hst _]; simp) (by rw [hst _]; simp),
          noGpioAccess_of_bioNoGpio hnt hnp hbd hngB,
          fun env => ⟨_, im, hst env, fun _ _ _ _ => by rw [him], rfl, rfl, hload, hset.1, hset.2⟩⟩
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

/-- One-step `RET` (`jalr x0, ra, 0`) into `CoreIoExec`. -/
theorem coreIoExec_ret (c : Fin 3) (pc : Nat) (st : BioCoreState) (im : Imem)
    (hchk : checkRetAt c pc = true)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) :
    CoreIoExec (activeCoreId c) [(BitVec.ofNat 32 pc, .pure)]
      (fun s m => s = st ∧ m = im)
      (fun s m => s = { st with pc := st.regs.X1 &&& ~~~1#32 } ∧ m = im ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none) := by
  let cid := activeCoreId c
  unfold checkRetAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, h16⟩, hmatch⟩
  cases hd : coreDecodeAt c pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨⟨hwf, hngB⟩, hopm⟩
    cases hop : d.instr.op with
    | JALR rd rs1 ce =>
      rw [hop] at hopm
      cases rd <;> try (dsimp only at hopm; cases hopm)
      cases rs1 <;> try (dsimp only at hopm; cases hopm)
      cases ce with
      | int64 ofs' =>
        have ho0 : ofs' = 0 := by
          split at hopm
          · rename_i heq
            injection heq with _ _ hce
            injection hce
          · cases hopm
        subst ho0
        refine .single fun s m sh ⟨hs, hm⟩ him => ?_
        cases hs
        cases hm
        have hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core c (him ▸ hload) heven hlt h16]; exact hd
        have hst : ∀ env, stepCore cid st sh env =
            ({ st with pc := st.regs.X1 &&& ~~~1#32 }, { sh with imems := sh.imems.set cid im },
             .stepped) := fun env => by
          rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop,
            stepCoreCleanOp_ret cid st sh env d.size, ← him, vec4_set_get_same]
        exact ⟨hpc, hnt,
          noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
            (by rw [hst _]; simp) (by rw [hst _]; simp),
          noGpioAccess_of_bioNoGpio hnt hnp hbd hngB,
          fun env => ⟨_, im, hst env, fun _ _ _ _ => by rw [him], rfl, rfl, hload, hnt, hnp⟩⟩
      | _ => dsimp only at hopm; cases hopm
    | _ => rw [hop] at hopm; cases hopm

private theorem checkBranchAt_op_eq {kind : Nat} {rs1 rs2 : Reg} {ofs : Int64} {op : Operation} :
    (match kind, op with
      | 0, .BEQ r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
      | 1, .BNE r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
      | 2, .BLT r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
      | 3, .BGE r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
      | _ + 4, .BLTU r1 r2 (.int64 o) => (r1 == rs1) && (r2 == rs2) && (o == ofs)
      | _, _ => false) = true →
    match kind with
    | 0 => op = .BEQ rs1 rs2 (.int64 ofs)
    | 1 => op = .BNE rs1 rs2 (.int64 ofs)
    | 2 => op = .BLT rs1 rs2 (.int64 ofs)
    | 3 => op = .BGE rs1 rs2 (.int64 ofs)
    | _ => op = .BLTU rs1 rs2 (.int64 ofs) := by
  rcases kind with _ | _ | _ | _ | k <;>
    (intro hopm
     cases op <;> try cases hopm
     rename_i r1 r2 ce
     cases ce <;> try cases hopm
     simp only [Bool.and_eq_true, beq_iff_eq] at hopm
     rw [reg_beq_eq hopm.1.1, reg_beq_eq hopm.1.2, hopm.2]
     rfl)

/-- One-step conditional branch (`BEQ/BNE/BLT/BGE/BLTU`) into `CoreIoExec`. -/
theorem coreIoExec_branch (c : Fin 3) (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat)
    (tgt fall : BitVec 32) (st : BioCoreState) (im : Imem)
    (hchk : checkBranchAt c pc kind rs1 rs2 ofs sz = true)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) :
    CoreIoExec (activeCoreId c) [(BitVec.ofNat 32 pc, .pure)]
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        s = { st with pc :=
          if branchTaken kind (getSReg st rs1) (getSReg st rs2) then tgt else fall } ∧
        m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none) := by
  let cid := activeCoreId c
  unfold checkBranchAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h1⟩, h2⟩, hmatch⟩
  cases hd : coreDecodeAt c pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hngB⟩, hsz⟩, hopm⟩; subst hsz
    have htb := coreTextBytes_lt_0x1000 c
    have hsz24 := bioDecode_size_2_or_4 hd
    have hmask := bv32_even_and_not1 heven (by omega)
    have hfallEq :
        ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 = fall := by
      rw [pc_next_even c heven hsz24 (by omega), hfall]
    have hgoD := checkBranchAt_op_eq hopm
    refine .single fun s m sh ⟨hs, hm⟩ him => ?_
    cases hs
    cases hm
    have hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_core c (him ▸ hload) heven (by omega) (Or.inl hlt)]; exact hd
    have hst : ∀ env, stepCore cid st sh env =
        ({ st with pc := if branchTaken kind (getSReg st rs1) (getSReg st rs2) then tgt else fall },
         { sh with imems := sh.imems.set cid im }, .stepped) := fun env => by
      rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf,
        stepCoreCleanOp_branch cid st sh env kind rs1 rs2 ofs d.size d.instr.op h1 h2 hgoD,
        hpc, hfallEq, hmask, htgt, ← him, vec4_set_get_same]
    exact ⟨hpc, hnt,
      noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
        (by rw [hst _]; simp) (by rw [hst _]; simp),
      noGpioAccess_of_bioNoGpio hnt hnp hbd hngB,
      fun env => ⟨_, im, hst env, fun _ _ _ _ => by rw [him], rfl, rfl, hload, hnt, hnp⟩⟩

/-- One-step `evWait` (`mv rd, x30`) into `CoreIoExec` (abstracting over observed event value). -/
theorem coreIoExec_evWait (c : Fin 3) (pc : Nat) (rd : Reg) (sz : Nat)
    (st : BioCoreState) (im : Imem)
    (hchk : checkEvWaitAt c pc rd sz = true)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) (hmask : st.eventMask ≠ 0#32) :
    CoreIoExec (activeCoreId c) [(BitVec.ofNat 32 pc, .evWait st.eventMask)]
      (fun s m => s = st ∧ m = im)
      (fun s m => (∃ obs : BitVec 32,
        s = { setSReg st rd obs with pc := BitVec.ofNat 32 (pc + sz) }) ∧
        m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none) := by
  let cid := activeCoreId c
  unfold checkEvWaitAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, hwd⟩, hmatch⟩
  cases hd : coreDecodeAt c pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hngB⟩, hsz⟩, hopm⟩; subst hsz
    cases hop : d.instr.op with
    | ADD rd' rs1 rs2 =>
      rw [hop] at hopm
      cases rs1 <;> try cases hopm
      cases rs2 <;> try cases hopm
      have hrdEq := reg_beq_eq hopm; subst rd'
      have hsz24 := bioDecode_size_2_or_4 hd
      have hnextEq : ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
          BitVec.ofNat 32 (pc + d.size) := by
        rw [hpc, pc_next_even c heven hsz24 hlt]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have hset : ∀ v, (setSReg st rd v).trapped = false ∧ (setSReg st rd v).pendingWb = none :=
        fun v => by cases rd <;> exact ⟨hnt, hnp⟩
      refine .single fun s m sh ⟨hs, hm⟩ him => ?_
      cases hs
      cases hm
      have hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d := by
        rw [hpc, bioDecode_core c (him ▸ hload) heven hlt h16]; exact hd
      have hboth := fun env => stepCoreCleanOp_evWait cid st sh env rd d.size hwd hmask
      exact ⟨hpc, hnt,
        noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
          (by rw [stepCore_eq_clean_of_wellFormed cid st sh _ hnt hnp hbd hwf, hop]
              by_cases hz : (st.eventMask &&& sh.aggregatedEvents) = 0#32
              · rw [(hboth _).1 hz]; simp
              · rw [(hboth _).2 hz]; simp)
          (by rw [stepCore_eq_clean_of_wellFormed cid st sh _ hnt hnp hbd hwf, hop]
              by_cases hz : (st.eventMask &&& sh.aggregatedEvents) = 0#32
              · rw [(hboth _).1 hz]; simp
              · rw [(hboth _).2 hz]; simp),
        noGpioAccess_of_bioNoGpio hnt hnp hbd hngB,
        ⟨fun hz env => by
          rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop, (hboth env).1 hz],
         fun hnz env =>
          ⟨_, by rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop,
              (hboth env).2 hnz, hnextEq],
           ⟨sh.aggregatedEvents, rfl⟩, him, him ▸ hload, (hset _).1, (hset _).2⟩⟩⟩
    | _ => rw [hop] at hopm; cases hopm

/-- One-step `clkRd` (`mv rd, x31`) into `CoreIoExec` (abstracting over clock value). -/
theorem coreIoExec_clkRd (c : Fin 3) (pc : Nat) (rd : Reg) (sz : Nat)
    (st : BioCoreState) (im : Imem)
    (hchk : checkClkRdAt c pc rd sz = true)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) :
    CoreIoExec (activeCoreId c) [(BitVec.ofNat 32 pc, .readClk)]
      (fun s m => s = st ∧ m = im)
      (fun s m => (∃ clkVal : BitVec 32,
        s = { setSReg st rd clkVal with pc := BitVec.ofNat 32 (pc + sz) }) ∧
        m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none) := by
  let cid := activeCoreId c
  unfold checkClkRdAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, hwd⟩, hmatch⟩
  cases hd : coreDecodeAt c pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hngB⟩, hsz⟩, hopm⟩; subst hsz
    cases hop : d.instr.op with
    | ADD rd' rs1 rs2 =>
      rw [hop] at hopm
      cases rs1 <;> try cases hopm
      cases rs2 <;> try cases hopm
      have hrdEq := reg_beq_eq hopm; subst rd'
      have hsz24 := bioDecode_size_2_or_4 hd
      have hnextEq : ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
          BitVec.ofNat 32 (pc + d.size) := by
        rw [hpc, pc_next_even c heven hsz24 hlt]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have hset : ∀ v, (setSReg st rd v).trapped = false ∧ (setSReg st rd v).pendingWb = none :=
        fun v => by cases rd <;> exact ⟨hnt, hnp⟩
      refine .single fun s m sh ⟨hs, hm⟩ him => ?_
      cases hs
      cases hm
      have hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d := by
        rw [hpc, bioDecode_core c (him ▸ hload) heven hlt h16]; exact hd
      have hst : ∀ env, stepCore cid st sh env =
          ({ setSReg st rd ((BitVec.ofNat 2 cid.val) ++ env.clkCount) with
              pc := BitVec.ofNat 32 (pc + d.size) }, sh, .stepped) := fun env => by
        rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop,
          stepCoreCleanOp_clkRd cid st sh env rd d.size hwd, hnextEq]
      exact ⟨hpc, hnt,
        noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
          (by rw [hst _]; simp) (by rw [hst _]; simp),
        noGpioAccess_of_bioNoGpio hnt hnp hbd hngB,
        fun env => ⟨_, hst env, ⟨_, rfl⟩, him, him ▸ hload, (hset _).1, (hset _).2⟩⟩
    | _ => rw [hop] at hopm; cases hopm

/-- One-step `fifoPushAny` (used for pushing elapsed `x31` cycle count to `FIFO3`). -/
theorem coreIoExec_fifoPushAny (c : Fin 3) (pc : Nat) (fid : FifoId) (rs : Reg) (sz : Nat)
    (st : BioCoreState) (im : Imem)
    (hchk : checkFifoPushAt c pc fid rs sz = true)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) :
    CoreIoExec (activeCoreId c) [(BitVec.ofNat 32 pc, .fifoPushAny fid)]
      (fun s m => s = st ∧ m = im)
      (fun s m => s = { st with pc := BitVec.ofNat 32 (pc + sz) } ∧ m = im ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none) := by
  let cid := activeCoreId c
  unfold checkFifoPushAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, hrs⟩, hmatch⟩
  cases hd : coreDecodeAt c pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hngB⟩, hsz⟩, hopm⟩; subst hsz
    have hsz24 := bioDecode_size_2_or_4 hd
    have hnextEq : ((st.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
        BitVec.ofNat 32 (pc + d.size) := by
      rw [hpc, pc_next_even c heven hsz24 hlt]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    cases hop : d.instr.op with
    | ADD rd' rs1 rs2 =>
      rw [hop] at hopm; cases rs1 <;> try cases hopm
      simp only [Bool.and_eq_true] at hopm
      have hrdEq := reg_beq_eq hopm.1; subst rd'
      have hrsEq := reg_beq_eq hopm.2; subst rs2
      refine .single fun s m sh ⟨hs, hm⟩ him => ?_
      cases hs
      cases hm
      have hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d := by
        rw [hpc, bioDecode_core c (him ▸ hload) heven hlt h16]; exact hd
      have hboth := fun env => stepCoreCleanOp_fifoPush cid st sh env fid rs d.size hrs
      exact ⟨hpc, hnt,
        noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
          (by rw [stepCore_eq_clean_of_wellFormed cid st sh _ hnt hnp hbd hwf, hop]
              cases hw : (sh.fifos.get fid).writable
              · rw [(hboth _).1 hw]; simp
              · rw [(hboth _).2 hw]; simp)
          (by rw [stepCore_eq_clean_of_wellFormed cid st sh _ hnt hnp hbd hwf, hop]
              cases hw : (sh.fifos.get fid).writable
              · rw [(hboth _).1 hw]; simp
              · rw [(hboth _).2 hw]; simp),
        noGpioAccess_of_bioNoGpio hnt hnp hbd hngB,
        ⟨fun hnw env => by
          rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop,
            (hboth env).1 hnw],
         fun hw env => ⟨_, getSReg st rs, by
           rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop,
             (hboth env).2 hw, hnextEq],
           rfl, him, him ▸ hload, hnt, hnp⟩⟩⟩
    | ADDI rd' rs' ce =>
      rw [hop] at hopm; cases ce with
      | int64 imm =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have h0 : imm = 0 := hopm.1.1
        have hrdEq := reg_beq_eq hopm.1.2
        have hrsEq := reg_beq_eq hopm.2
        subst h0; subst rd'; subst rs'
        refine .single fun s m sh ⟨hs, hm⟩ him => ?_
        cases hs
        cases hm
        have hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core c (him ▸ hload) heven hlt h16]; exact hd
        have hboth := fun env => stepCoreCleanOp_addiFifoPush cid st sh env fid rs d.size hrs
        exact ⟨hpc, hnt,
          noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30
            (by rw [stepCore_eq_clean_of_wellFormed cid st sh _ hnt hnp hbd hwf, hop]
                cases hw : (sh.fifos.get fid).writable
                · rw [(hboth _).1 hw]; simp
                · rw [(hboth _).2 hw]; simp)
            (by rw [stepCore_eq_clean_of_wellFormed cid st sh _ hnt hnp hbd hwf, hop]
                cases hw : (sh.fifos.get fid).writable
                · rw [(hboth _).1 hw]; simp
                · rw [(hboth _).2 hw]; simp),
          noGpioAccess_of_bioNoGpio hnt hnp hbd hngB,
          ⟨fun hnw env => by
            rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop,
              (hboth env).1 hnw],
           fun hw env => ⟨_, getSReg st rs, by
             rw [stepCore_eq_clean_of_wellFormed cid st sh env hnt hnp hbd hwf, hop,
               (hboth env).2 hw, hnextEq],
             rfl, him, him ▸ hload, hnt, hnp⟩⟩⟩
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

/-- One-step Core-0 halt trap (`0x0000#16`) into `CoreIoExec`. -/
theorem coreIoExec_halt (c : Fin 3) (pc : Nat) (st : BioCoreState) (im : Imem)
    (hchk : checkHaltAt c pc = true)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) :
    CoreIoExec (activeCoreId c) [(BitVec.ofNat 32 pc, .halt)]
      (fun s m => s = st ∧ m = im)
      (fun s m => s = { st with trapped := true } ∧ m = im ∧ coreImemLoaded c m) := by
  let cid := activeCoreId c
  unfold checkHaltAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, h16⟩, hnone⟩
  refine .single fun s m sh ⟨hs, hm⟩ him => ?_
  cases hs; cases hm
  have hbd : bioDecode (bioFetchHalf cid sh (st.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (st.pc &&& ~~~1#32)) = none := by
    rw [hpc, bioDecode_core c (him ▸ hload) heven hlt h16]
    exact hnone
  have hst : ∀ env, stepCore cid st sh env = ({ st with trapped := true }, sh, .trapped) :=
    fun env => by unfold stepCore; simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hbd]
  exact ⟨hpc, hnt,
    noQuantumAccess_of_stepCore_nonQuantum cid st sh 0#30 (by simp [hst]) (by simp [hst]),
    by unfold NoGpioAccess; simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp]; rw [hbd]; trivial,
    fun env => ⟨hst env, rfl, him, him ▸ hload⟩⟩

/-- Permanent worker self-loop (`j .Lc{1,2}_done`) certificate for `CoreEndState`. -/
theorem coreEndState_park (c : Fin 3) (hne0 : c.val ≠ 0) (pc sz : Nat)
    (st : BioCoreState) (im : Imem) (hchk : checkJalAt c pc .x0 0 sz = true)
    (htgt : (BitVec.ofNat 32 pc + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pc)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) : CoreEndState c st im := by
  have hExec := coreIoExec_jal c pc .x0 0 sz (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz)
    (BitVec.ofNat 32 pc) st im hchk rfl htgt hload hnt hnp hpc
  cases hExec with
  | step hs hrest =>
    cases hrest with
    | nil hQ =>
      simp only [CoreEndState, hne0, ↓reduceIte]
      refine ⟨hnt, fun sh him => ?_⟩
      obtain ⟨_, _, hnq, hng, hio⟩ := hs st im sh ⟨rfl, rfl⟩ him
      refine ⟨hnq, hng, fun env => ?_⟩
      obtain ⟨st', im', hst, _, hm'⟩ := hio env
      obtain ⟨hstEq, himEq, _, _, _⟩ := hQ st' im' hm'
      have hce : ({ setSReg st .x0 (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) with
          pc := BitVec.ofNat 32 pc } : BioCoreState) = st := by cases st; simp_all [setSReg]
      rw [hstEq, hce, himEq, ← him, vec4_set_get_same] at hst
      exact hst

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
