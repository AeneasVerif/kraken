/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import Kraken.RISCV.Regs
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Straight-Line Micro-Op Stepping Core (`P256.Verify4Bio.StepEngineCore`)

Internal reflective stepping definitions and pure ALU/memory step lemmas for all 4 cores
of `p256_verify_4bio_mega` (`p256_verify_mega_c{0..3}`). Imported **privately** by
top-level verification theorems so ZERO `Kraken` types leak into public signatures.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne
   fifoReg regToFifoId? bv32_even_and_not1 imemAgreeOutside imemAgreeOutside_writeWord)
open Kraken.RISCV

@[expose] public section

theorem i64w (n : Int64) (v : W32) (h : n.toBitVec.setWidth 32 = v := by rfl) :
    n.toBitVec.setWidth 32 = v := h

theorem i64n (n : Int64) (k : Nat) (h : n.toBitVec.toNat = k := by rfl) :
    n.toBitVec.toNat = k := h

/-! ## 1. Straight-Line Micro-Operations (`MegaMiniOp`) & Block Decoder -/

inductive MegaBinOp where
  | add | sub | xor | and | or | sltu | sll | srl | mul | mulh | mulhsu | mulhu
  deriving DecidableEq, Repr

inductive MegaImmOp where
  | addi | andi | xori | ori | sltiu | slli | srli | srai | lui | auipc
  deriving DecidableEq, Repr

inductive MegaMiniOp where
  | nop
  | bin (op : MegaBinOp) (rd rs1 rs2 : Reg)
  | imm (op : MegaImmOp) (rd rs1 : Reg) (v : Int64)
  | lw (rd base : Reg) (ofs : Int64)
  | sw (rs2 base : Reg) (ofs : Int64)
  | lhu (rd base : Reg) (ofs : Int64)
  | sh (rs2 base : Reg) (ofs : Int64)
  | fifoPush (fid : FifoId) (rs : Reg)
  | fifoPushZero (fid : FifoId)
  | fifoPop (rd : Reg) (fid : FifoId)
  | fifoPopAdd (rd rs1 : Reg) (fid : FifoId)
  | lwFifo (fid : FifoId) (base : Reg) (ofs : Int64)
  | swFifo (fid : FifoId) (base : Reg) (ofs : Int64)
  | evSet (rs : Reg)
  | evClr (rs : Reg)
  deriving DecidableEq, Repr

def evalMegaBinOp : MegaBinOp → W32 → W32 → W32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .xor, a, b => a ^^^ b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .sltu, a, b => if a.ult b then 1#32 else 0#32
  | .sll, a, b => a <<< (b.toNat % 32)
  | .srl, a, b => a.ushiftRight (b.toNat % 32)
  | .mul, a, b => a * b
  | .mulh, a, b => rvMulh a b
  | .mulhsu, a, b => rvMulhsu a b
  | .mulhu, a, b => rvMulhu a b

def evalMegaImmOp (pc : W32) : MegaImmOp → W32 → Int64 → W32
  | .addi, a, v => a + v.toBitVec.setWidth 32
  | .andi, a, v => a &&& v.toBitVec.setWidth 32
  | .xori, a, v => a ^^^ v.toBitVec.setWidth 32
  | .ori, a, v => a ||| v.toBitVec.setWidth 32
  | .sltiu, a, v => if a.ult (v.toBitVec.setWidth 32) then 1#32 else 0#32
  | .slli, a, v => a <<< v.toBitVec.toNat
  | .srli, a, v => a.ushiftRight v.toBitVec.toNat
  | .srai, a, v => a.sshiftRight v.toBitVec.toNat
  | .lui, _, v => (v.toBitVec.setWidth 32) <<< 12
  | .auipc, _, v => pc + ((v.toBitVec.setWidth 32) <<< 12)

def imemReadHalf (im : Imem) (addr : W32) : BitVec 16 :=
  let w := im.readWord (addr.extractLsb' 2 10)
  if addr.getLsbD 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16

def imemWriteHalf (im : Imem) (addr : W32) (v : BitVec 16) : Imem :=
  im.writeMasked (addr.extractLsb' 2 10) (v ++ v)
    (if addr.getLsbD 1 then 0b1100#4 else 0b0011#4)

def noGpioReg (r : Reg) : Bool :=
  r != .x21 && r != .x22 && r != .x23 && r != .x24 && r != .x25

def noGpioDecoded (d : DecodedBioInstr) : Bool :=
  d.raddr1 != .x21 && d.raddr2 != .x21 &&
  match d.rd with
  | some rd => noGpioReg rd
  | none => true

def opToMegaMini? : Operation → Option MegaMiniOp
  | .ADD rd rs1 rs2 =>
    if rs1 == .x0 then
      if rd == .x28 then if isSReg rs2 then some (.evSet rs2) else none
      else if rd == .x29 then if isSReg rs2 then some (.evClr rs2) else none
      else match regToFifoId? rd, regToFifoId? rs2 with
      | some fid, none => if isSReg rs2 then some (.fifoPush fid rs2) else none
      | none, some fid => if isWritableSReg rd then some (.fifoPop rd fid) else none
      | none, none =>
        if isWritableSReg rd && isSReg rs2 then some (.bin .add rd rs1 rs2) else none
      | _, _ => none
    else match regToFifoId? rs2 with
    | some fid =>
      if isWritableSReg rd && isSReg rs1 then some (.fifoPopAdd rd rs1 fid) else none
    | none =>
      if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .add rd rs1 rs2)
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
  | .SLL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .sll rd rs1 rs2) else none
  | .SRL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .srl rd rs1 rs2) else none
  | .MUL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mul rd rs1 rs2) else none
  | .MULH rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulh rd rs1 rs2) else none
  | .MULHSU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhsu rd rs1 rs2)
    else none
  | .MULHU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhu rd rs1 rs2) else none
  | .ADDI rd rs1 (.int64 imm) =>
    if imm == 0 then
      if rd == .x0 && rs1 == .x0 then some .nop
      else match regToFifoId? rd, regToFifoId? rs1 with
      | some fid, none =>
        if rs1 == .x0 then some (.fifoPushZero fid)
        else if isSReg rs1 then some (.fifoPush fid rs1) else none
      | none, some fid => if isWritableSReg rd then some (.fifoPop rd fid) else none
      | none, none =>
        if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 0) else none
      | _, _ => none
    else if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 imm) else none
  | .ANDI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .andi rd rs1 imm) else none
  | .XORI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .xori rd rs1 imm) else none
  | .ORI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .ori rd rs1 imm) else none
  | .SLTIU rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .sltiu rd rs1 imm) else none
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
  | .AUIPC rd (.int64 imm) =>
    if isWritableSReg rd then some (.imm .auipc rd .x0 imm) else none
  | .LW rd ⟨base, .int64 ofs⟩ =>
    match regToFifoId? rd with
    | some fid => if isSReg base then some (.lwFifo fid base ofs) else none
    | none => if isWritableSReg rd && isSReg base then some (.lw rd base ofs) else none
  | .SW rs2 ⟨base, .int64 ofs⟩ =>
    match regToFifoId? rs2 with
    | some fid => if isSReg base then some (.swFifo fid base ofs) else none
    | none => if isSReg rs2 && isSReg base then some (.sw rs2 base ofs) else none
  | .LHU rd ⟨base, .int64 ofs⟩ =>
    if isWritableSReg rd && isSReg base then some (.lhu rd base ofs) else none
  | .SH rs2 ⟨base, .int64 ofs⟩ =>
    if isSReg rs2 && isSReg base then some (.sh rs2 base ofs) else none
  | _ => none

def decodeMegaMiniAt (cid : CoreId) (pc : Nat) : Option (MegaMiniOp × Nat) :=
  if pc % 2 == 0 && pc < megaTextBytes cid &&
      (pc + 2 < megaTextBytes cid || (megaHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) then
    match megaDecodeAt cid pc with
    | some d =>
      if bioWellFormedInstr d && noGpioDecoded d then
        match opToMegaMini? d.instr.op with
        | some op => some (op, d.size)
        | none => none
      else none
    | none => none
  else none

def decodeMegaBlock (cid : CoreId) : Nat → Nat → Option (List (Nat × MegaMiniOp × Nat))
  | _, 0 => some []
  | pc, n + 1 =>
    match decodeMegaMiniAt cid pc with
    | none => none
    | some (op, sz) =>
      match decodeMegaBlock cid (pc + sz) n with
      | none => none
      | some rest => some ((pc, op, sz) :: rest)

def MegaMiniPre (cid : CoreId) (op : MegaMiniOp) (c : CSt) (pops : L32) : Prop :=
  match op with
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .fifoPush _ _ | .fifoPushZero _
  | .evSet _ | .evClr _ => True
  | .lw _ base ofs | .lwFifo _ base ofs =>
    isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)
  | .sw _ base ofs =>
    isMegaStackWordAddr cid (getSReg c base + ofs.toBitVec.setWidth 32)
  | .lhu _ base ofs =>
    isLocalHalfAddr (getSReg c base + ofs.toBitVec.setWidth 32)
  | .sh _ base ofs =>
    isMegaStackHalfAddr cid (getSReg c base + ofs.toBitVec.setWidth 32)
  | .fifoPop _ _ | .fifoPopAdd _ _ _ => pops ≠ []
  | .swFifo _ base ofs =>
    pops ≠ [] ∧ isMegaStackWordAddr cid (getSReg c base + ofs.toBitVec.setWidth 32)

def execMegaMini (op : MegaMiniOp) (sz : Nat)
    (c : CSt) (im : Imem) (pops : L32) :
    CSt × Imem × L32 × BioIoOp :=
  let nextPc := c.pc + w32 sz
  match op with
  | .nop => ({ c with pc := nextPc }, im, pops, .pure)
  | .bin bop rd rs1 rs2 =>
    ({ setSReg c rd (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
     im, pops, .pure)
  | .imm iop rd rs1 v =>
    ({ setSReg c rd (evalMegaImmOp c.pc iop (getSReg c rs1) v) with pc := nextPc },
     im, pops, .pure)
  | .lw rd base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := im.readWord (addr.extractLsb' 2 10)
    ({ setSReg c rd v with pc := nextPc }, im, pops, .pure)
  | .sw rs2 base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := im.writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    ({ c with pc := nextPc }, im', pops, .pure)
  | .lhu rd base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := (imemReadHalf im addr).zeroExtend 32
    ({ setSReg c rd v with pc := nextPc }, im, pops, .pure)
  | .sh rs2 base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := imemWriteHalf im addr ((getSReg c rs2).setWidth 16)
    ({ c with pc := nextPc }, im', pops, .pure)
  | .fifoPush fid rs =>
    ({ c with pc := nextPc }, im, pops, .fifoPush fid (getSReg c rs))
  | .fifoPushZero fid =>
    ({ c with pc := nextPc }, im, pops, .fifoPush fid 0#32)
  | .fifoPop rd fid =>
    let v := pops.headD 0#32
    ({ setSReg c rd v with pc := nextPc }, im, pops.tail, .fifoPop fid v)
  | .fifoPopAdd rd rs1 fid =>
    let v := pops.headD 0#32
    ({ setSReg c rd (getSReg c rs1 + v) with pc := nextPc }, im, pops.tail, .fifoPop fid v)
  | .lwFifo fid base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := im.readWord (addr.extractLsb' 2 10)
    ({ c with pc := nextPc }, im, pops, .fifoPush fid v)
  | .swFifo fid base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := pops.headD 0#32
    let im' := im.writeWord (addr.extractLsb' 2 10) v
    ({ c with pc := nextPc }, im', pops.tail, .fifoPop fid v)
  | .evSet rs =>
    ({ c with pc := nextPc }, im, pops, .evSet ((getSReg c rs).extractLsb' 0 24))
  | .evClr rs =>
    ({ c with pc := nextPc }, im, pops, .evClr ((getSReg c rs).extractLsb' 0 24))

def MegaBlockPre (cid : CoreId) :
    List (Nat × MegaMiniOp × Nat) → CSt → Imem → L32 → Prop
  | [], _, _, _ => True
  | (_, op, sz) :: rest, c, im, pops =>
    MegaMiniPre cid op c pops ∧
    let (c', im', pops', _) := execMegaMini op sz c im pops
    MegaBlockPre cid rest c' im' pops'

def evalMegaBlock :
    List (Nat × MegaMiniOp × Nat) → CSt → Imem → L32 →
    CSt × Imem × L32 × IoTr
  | [], c, im, pops => (c, im, pops, [])
  | (pc, op, sz) :: rest, c, im, pops =>
    let (c1, im1, pops1, io1) := execMegaMini op sz c im pops
    let (c2, im2, pops2, ios) := evalMegaBlock rest c1 im1 pops1
    (c2, im2, pops2, (w32 pc, io1) :: ios)

/-! ## 2. Basic Register, Address, & Decode Helpers -/

theorem reg_beq_eq {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem reg_beq_false {a b : Reg} (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

theorem reg_bne_ne {a b : Reg} (h : (a != b) = true) : a ≠ b := by
  intro he
  subst he
  cases a <;> cases h

theorem noGpioAccess_of_decoded {cid : CoreId} {c : CSt} {sh : SSt}
    {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
                      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : noGpioDecoded d = true) :
    NoGpioAccess cid c sh := by
  unfold NoGpioAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  unfold noGpioDecoded noGpioReg at hng
  simp only [Bool.and_eq_true] at hng
  refine ⟨Or.inl ⟨reg_bne_ne hng.1.1, reg_bne_ne hng.1.2⟩, ?_⟩
  cases hrd : d.rd with
  | none => trivial
  | some rd =>
    rw [hrd] at hng
    have h2 := hng.2
    simp only [Bool.and_eq_true] at h2
    exact ⟨reg_bne_ne h2.1.1.1.1, reg_bne_ne h2.1.1.1.2, reg_bne_ne h2.1.1.2,
      reg_bne_ne h2.1.2, reg_bne_ne h2.2⟩

theorem bv32_mask_not1_idem (x : W32) : (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem pc_next_even (cid : CoreId) {pc sz : Nat} (heven : pc % 2 = 0)
    (hlt : pc < megaTextBytes cid) (hsz : sz = 2 ∨ sz = 4) :
    ((w32 pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32 = w32 pc + w32 sz ∧
    w32 pc + w32 sz = w32 (pc + sz) := by
  have htb := megaTextBytes_lt_0x1000 cid
  have hm1 := bv32_even_and_not1 heven (by lia)
  have hsum : w32 pc + w32 sz = w32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  have hm2 := bv32_even_and_not1 (pc := pc + sz) (by lia) (by lia)
  exact ⟨by rw [hm1, hsum, hm2], hsum⟩

theorem int64_setWidth32_zeroExtend (a : W32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

theorem sreg_no_fifo {r : Reg} (hr : isSReg r = true) : fifoMaskOfReg r = 0#4 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem sreg_no_event {r : Reg} (hr : isSReg r = true) : (some r == some .x30) = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem sreg_no_wb {r : Reg} (hr : isSReg r = true) (sh : SSt)
    (env : BioCoreEnv) : checkWriteBlock sh env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem sreg_applyDeviceWrite {r : Reg} (hr : isWritableSReg r = true)
    (c : CSt) (sh : SSt) (v : W32) :
    applyDeviceWrite c sh r v = (setSReg c r v, sh) := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem wsreg_ne_x0 {r : Reg} (hr : isWritableSReg r = true) : r ≠ .x0 := by
  cases r <;> first | exact absurd hr (by decide) | exact fun h => by cases h

theorem wsreg_beq_x0_false {r : Reg} (hr : isWritableSReg r = true) : (r == .x0) = false :=
  reg_beq_false (wsreg_ne_x0 hr)

theorem wsreg_isSReg {r : Reg} (hr : isWritableSReg r = true) : isSReg r = true := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem archEvalRegs_get_sreg_1 (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) {op : Operation} {r1 : Reg}
    (hs : opSrcRegs op = (some r1, none)) (h1 : isSReg r1 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  cases r1 <;> first
    | exact absurd h1 (by decide)
    | rfl
    | (dsimp only [Reg.toNat]; rw [if_pos (by decide), RegFile.get_set_same _ (by decide)]; rfl)

theorem archEvalRegs_get_sreg_2 (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) {op : Operation} {r1 r2 : Reg}
    (hs : opSrcRegs op = (some r1, some r2))
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 ∧
    (archEvalRegs cid c sh env op).get r2 = getSReg c r2 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  have hge_ne0 : ∀ r : Reg, r.toNat ≥ 16 → r ≠ .x0 := fun r h h0 => by
    subst h0
    exact absurd h (by decide)
  have hge_read : ∀ r : Reg, isSReg r = true → r.toNat ≥ 16 →
      readBioReg cid c sh env r = getSReg c r := fun r hr hge => by
    cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hge (by decide)
  have h1set : ∀ r : Reg, isSReg r = true →
      (if r.toNat ≥ 16 then c.regs.toRegFile.set r (readBioReg cid c sh env r)
        else c.regs.toRegFile).get r = getSReg c r := fun r hr => by
    cases r <;> first
      | exact absurd hr (by decide)
      | rfl
      | (dsimp only [Reg.toNat]; rw [if_pos (by decide), RegFile.get_set_same _ (by decide)]; rfl)
  have hlt16 : ∀ r : Reg, r.toNat < 16 → c.regs.toRegFile.get r = getSReg c r := fun r h => by
    cases r <;> first | rfl | exact absurd h (by decide)
  constructor
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      by_cases heq : r1 = r2
      · subst heq
        rw [RegFile.get_set_same _ (hge_ne0 r1 h2ge)]
        exact hge_read r1 h1 h2ge
      · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]
        exact h1set r1 h1
    · simp only [h2ge, ↓reduceIte]
      exact h1set r1 h1
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      rw [RegFile.get_set_same _ (hge_ne0 r2 h2ge)]
      exact hge_read r2 h2 h2ge
    · simp only [h2ge, ↓reduceIte]
      have hr2 : r2.toNat < 16 := by lia
      by_cases h1ge : r1.toNat ≥ 16
      · simp only [h1ge, ↓reduceIte]
        have hne : r1 ≠ r2 := fun h => by
          subst h
          lia
        rw [RegFile.get_set_of_ne _ hne, hlt16 r2 hr2]
      · simp only [h1ge, ↓reduceIte]
        exact hlt16 r2 hr2

theorem bioDecode_size_2_or_4 {lo : BitVec 16} {full : W32} {d : DecodedBioInstr}
    (h : bioDecode lo full = some d) : d.size = 2 ∨ d.size = 4 := by
  unfold bioDecode at h
  cases h3 : (lo.extractLsb' 0 2 == 3#2)
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
    cases h16 : decode16 .RV32 lo with
    | none => rw [h16] at h; cases h
    | some _ =>
      rw [h16] at h
      dsimp only at h
      split at h <;> cases h
      exact Or.inl rfl
  · simp only [h3, ↓reduceIte] at h
    cases h32 : decode32 .RV32 full with
    | none => rw [h32] at h; cases h
    | some _ =>
      rw [h32] at h
      dsimp only at h
      split at h <;> cases h
      exact Or.inr rfl

theorem bioReadHalf_of_local (cid : CoreId) {sh : SSt} {a : W32}
    (h : a.toNat < 0x1000) :
    bioReadHalf cid sh a = imemReadHalf (sh.imems.get cid) a := by
  unfold bioReadHalf imemReadHalf
  rw [bioReadWord32_of_local cid h]

theorem bioWriteHalf_of_local (cid : CoreId) (sh : SSt) {a : W32}
    (h : a.toNat < 0x1000) (v : BitVec 16) :
    bioWriteHalf cid sh a v =
      { sh with imems := sh.imems.set cid (imemWriteHalf (sh.imems.get cid) a v) } := by
  unfold bioWriteHalf bioWriteMasked imemWriteHalf
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]

theorem imemAgreeOutside_writeHalf {im : Imem} {a : W32} {v : BitVec 16} {lo hi : Nat}
    (hlo : lo ≤ (a.extractLsb' 2 10).toNat) (hhi : (a.extractLsb' 2 10).toNat < hi) :
    imemAgreeOutside im (imemWriteHalf im a v) lo hi := by
  unfold imemWriteHalf WordMem.writeMasked
  cases h1 : a.getLsbD 1
  · simp only [show (0b0011#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact imemAgreeOutside_writeWord hlo hhi _
  · simp only [show (0b1100#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact imemAgreeOutside_writeWord hlo hhi _

theorem megaImemLoaded_writeWord_stack {cid : CoreId} {im : Imem} {a v : W32}
    (hld : MegaImemLoaded cid im) (hst : isMegaStackWordAddr cid a) :
    MegaImemLoaded cid (im.writeWord (a.extractLsb' 2 10) v) :=
  megaImemLoaded_of_agreeOutside cid hld
    (imemAgreeOutside_writeWord (isMegaStackWordAddr_wordIdx_ge hst)
      (a.extractLsb' 2 10).isLt v)

theorem megaImemLoaded_writeHalf_stack {cid : CoreId} {im : Imem} {a : W32} {v : BitVec 16}
    (hld : MegaImemLoaded cid im) (hst : isMegaStackHalfAddr cid a) :
    MegaImemLoaded cid (imemWriteHalf im a v) :=
  megaImemLoaded_of_agreeOutside cid hld
    (imemAgreeOutside_writeHalf (isMegaStackHalfAddr_wordIdx_ge hst)
      (a.extractLsb' 2 10).isLt)

/-! ## 3. Clean-Op Step Lemmas for Pure ALU, Immediate, & Memory Ops -/

def mkMegaBinOp : MegaBinOp → Reg → Reg → Reg → Operation
  | .add, rd, r1, r2 => .ADD rd r1 r2
  | .sub, rd, r1, r2 => .SUB rd r1 r2
  | .xor, rd, r1, r2 => .XOR rd r1 r2
  | .and, rd, r1, r2 => .AND rd r1 r2
  | .or, rd, r1, r2 => .OR rd r1 r2
  | .sltu, rd, r1, r2 => .SLTU rd r1 r2
  | .sll, rd, r1, r2 => .SLL rd r1 r2
  | .srl, rd, r1, r2 => .SRL rd r1 r2
  | .mul, rd, r1, r2 => .MUL rd r1 r2
  | .mulh, rd, r1, r2 => .MULH rd r1 r2
  | .mulhsu, rd, r1, r2 => .MULHSU rd r1 r2
  | .mulhu, rd, r1, r2 => .MULHU rd r1 r2

theorem stepCoreCleanOp_sreg_bin (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (bop : MegaBinOp) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (mkMegaBinOp bop rd rs1 rs2) sz =
      ({ setSReg c rd (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1
  have he2 := sreg_no_event h2
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hs : opSrcRegs (mkMegaBinOp bop rd rs1 rs2) = (some rs1, some rs2) := by cases bop <;> rfl
  have hrb : checkArchReadBlock c sh (mkMegaBinOp bop rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    rw [hs]
    simp only [hm1, hm2, he1, he2]
    rfl
  have ham : archFifoRdMask (mkMegaBinOp bop rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask
    rw [hs]
    dsimp only
    rw [hm1, hm2]
    rfl
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 cid c sh env hs h1 h2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  cases bop <;> (
    unfold mkMegaBinOp at hg1 hg2 ⊢
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.hasM, Config.rv32imc, Config.bits, Xlen.bits, evalMegaBinOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hg2, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  )

theorem stepCoreCleanOp_nop (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (sz : Nat) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADDI .x0 .x0 (.int64 0)) sz =
      ({ c with pc := nextPc }, sh, .stepped) := by
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock c sh (.ADDI .x0 .x0 (.int64 0)) = none := rfl
  rw [hrb, show archFifoRdMask (.ADDI .x0 .x0 (.int64 0)) = 0#4 from rfl,
    show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, isFenceOp]
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, Option.map_none,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

private theorem sh_ofNat_toNat_eq {sh : Nat} (hsh : sh < 32) :
    (Int64.ofNat sh).toBitVec.toNat = sh := by
  grind [Int64.ofNat]

theorem mem_loadInt_empty_4 (addr : W32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

theorem mem_loadInt_empty_2 (addr : W32) :
    Mem.loadInt (∅ : Mem 32) addr 2 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

theorem evalBioEffects_require_r (cid : CoreId) {sh : SSt} {addr sz : W32} {k} :
    evalBioEffects cid sh (Kraken.require_access require_read_access addr sz k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

theorem evalBioEffects_require_w (cid : CoreId) {sh : SSt} {addr sz : W32} {k} :
    evalBioEffects cid sh (Kraken.require_access require_write_access addr sz k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

theorem stepCoreCleanOp_sreg_imm (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (iop : MegaImmOp) (rd rs1 : Reg) (v : Int64) (sz : Nat) (op : Operation)
    (hpcEven : c.pc &&& ~~~1#32 = c.pc)
    (hop : match iop with
      | .addi => op = .ADDI rd rs1 (.int64 v)
      | .andi => op = .ANDI rd rs1 (.int64 v)
      | .xori => op = .XORI rd rs1 (.int64 v)
      | .ori => op = .ORI rd rs1 (.int64 v)
      | .sltiu => op = .SLTIU rd rs1 (.int64 v)
      | .slli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SLLI rd rs1 n
      | .srli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRLI rd rs1 n
      | .srai => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRAI rd rs1 n
      | .lui => rs1 = .x0 ∧ op = .LUI rd (.int64 v)
      | .auipc => rs1 = .x0 ∧ op = .AUIPC rd (.int64 v))
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env op sz =
      ({ setSReg c rd (evalMegaImmOp c.pc iop (getSReg c rs1) v) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have he1 := sreg_no_event h1
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  cases iop with
  | addi | andi | xori | ori | sltiu =>
    have hg1 : (archEvalRegs cid c sh env op).get rs1 = getSReg c rs1 := by
      subst hop
      exact archEvalRegs_get_sreg_1 cid c sh env rfl h1
    subst hop
    unfold stepCoreCleanOp
    dsimp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs]
    simp only [hm1, he1, show (0#4 ||| 0#4) = 0#4 from rfl,
      show firstEmptyFifo sh 0#4 = none from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl, show (none == some Reg.x30) = false from rfl,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalMegaImmOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | slli | srli | srai =>
    rcases hop with ⟨n, hn, rfl, hEq⟩
    have hg1 : (archEvalRegs cid c sh env op).get rs1 = getSReg c rs1 := by
      subst hEq
      exact archEvalRegs_get_sreg_1 cid c sh env rfl h1
    subst hEq
    unfold stepCoreCleanOp
    dsimp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs]
    simp only [hm1, he1, show (0#4 ||| 0#4) = 0#4 from rfl,
      show firstEmptyFifo sh 0#4 = none from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl, show (none == some Reg.x30) = false from rfl,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalMegaImmOp, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | lui =>
    rcases hop with ⟨rfl, rfl⟩
    unfold stepCoreCleanOp
    dsimp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs]
    simp only [show (0#4 ||| 0#4) = 0#4 from rfl, show firstEmptyFifo sh 0#4 = none from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl, show (none == some Reg.x30) = false from rfl,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalMegaImmOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | auipc =>
    rcases hop with ⟨rfl, rfl⟩
    unfold stepCoreCleanOp
    dsimp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs]
    simp only [show (0#4 ||| 0#4) = 0#4 from rfl, show firstEmptyFifo sh 0#4 = none from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl, show (none == some Reg.x30) = false from rfl,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalMegaImmOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem, hpcEven]

theorem isAligned_W32_of_mod4 {a : W32} (hm : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  lia

theorem isAligned_W16_of_mod2 {a : W32} (hm : a.toNat % 2 = 0) :
    isAligned .W16 a = true := by
  unfold isAligned
  simp only [Bool.not_eq_true', BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero,
    Nat.one_and_eq_mod_two, hm]
  rfl

theorem stepCoreCleanOp_sreg_lw (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rd base : Reg) (ofs : Int64) (sz : Nat)
    (hrd : isWritableSReg rd = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := (sh.imems.get cid).readWord (addr.extractLsb' 2 10)
    stepCoreCleanOp cid c sh env (.LW rd ⟨base, .int64 ofs⟩) sz =
      ({ setSReg c rd v with pc := nextPc }, sh, .stepped) := by
  have hmb := sreg_no_fifo hb
  have heb := sreg_no_event hb
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hrb : checkArchReadBlock c sh (.LW rd ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmb, heb]
    rfl
  have ham : archFifoRdMask (.LW rd ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmb]
    rfl
  have hgb := archEvalRegs_get_sreg_1 cid c sh env (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.setReg,
    MachineData.load, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits,
    opArchRd, bioDestReg, isFenceOp]
  simp only [hgb, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_r cid, mem_loadInt_empty_4]
  dsimp only [evalBioEffects, MachineData.setReg]
  simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, ofBytes_toBytes_32, BitVec.signExtend_eq,
    bioReadWord32_of_local cid hloc.1, hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _,
    hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepCoreCleanOp_sreg_sw (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rs2 base : Reg) (ofs : Int64) (sz : Nat)
    (hr2 : isSReg rs2 = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := (sh.imems.get cid).writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    stepCoreCleanOp cid c sh env (.SW rs2 ⟨base, .int64 ofs⟩) sz =
      ({ c with pc := nextPc }, { sh with imems := sh.imems.set cid im' }, .stepped) := by
  have hmb := sreg_no_fifo hb
  have hm2 := sreg_no_fifo hr2
  have heb := sreg_no_event hb
  have he2 := sreg_no_event hr2
  have hrb : checkArchReadBlock c sh (.SW rs2 ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmb, hm2, heb, he2]
    rfl
  have ham : archFifoRdMask (.SW rs2 ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmb, hm2]
    rfl
  have ⟨hgb, hg2⟩ :=
    archEvalRegs_get_sreg_2 cid c sh env (op := .SW rs2 ⟨base, .int64 ofs⟩) rfl hb hr2
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
  simp only [hgb, hg2, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_w cid, mem_loadInt_empty_4]
  dsimp only [evalBioEffects]
  rw [Int.toBytes_length]
  simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, ofBytes_toBytes_32, BitVec.setWidth_eq,
    bioWriteWord32_of_local cid sh hloc.1, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepCoreCleanOp_sreg_lhu (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rd base : Reg) (ofs : Int64) (sz : Nat)
    (hrd : isWritableSReg rd = true) (hb : isSReg base = true)
    (hloc : isLocalHalfAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := (imemReadHalf (sh.imems.get cid) addr).zeroExtend 32
    stepCoreCleanOp cid c sh env (.LHU rd ⟨base, .int64 ofs⟩) sz =
      ({ setSReg c rd v with pc := nextPc }, sh, .stepped) := by
  have hmb := sreg_no_fifo hb
  have heb := sreg_no_event hb
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hrb : checkArchReadBlock c sh (.LHU rd ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmb, heb]
    rfl
  have ham : archFifoRdMask (.LHU rd ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmb]
    rfl
  have hgb := archEvalRegs_get_sreg_1 cid c sh env (op := .LHU rd ⟨base, .int64 ofs⟩) rfl hb
  have hal := isAligned_W16_of_mod2 hloc.2
  have hsw16 : ∀ x : BitVec 16, (x.zeroExtend 32).setWidth 16 = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.zeroExtend, hi]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.setReg,
    MachineData.load, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits,
    opArchRd, bioDestReg, isFenceOp]
  simp only [hgb, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_r cid, mem_loadInt_empty_2]
  dsimp only [evalBioEffects, MachineData.setReg]
  simp only [show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, ofBytes_toBytes_16, bioReadHalf_of_local cid hloc.1, hsw16,
    hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hcw, hdw,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepCoreCleanOp_sreg_sh (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rs2 base : Reg) (ofs : Int64) (sz : Nat)
    (hr2 : isSReg rs2 = true) (hb : isSReg base = true)
    (hloc : isLocalHalfAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := imemWriteHalf (sh.imems.get cid) addr ((getSReg c rs2).setWidth 16)
    stepCoreCleanOp cid c sh env (.SH rs2 ⟨base, .int64 ofs⟩) sz =
      ({ c with pc := nextPc }, { sh with imems := sh.imems.set cid im' }, .stepped) := by
  have hmb := sreg_no_fifo hb
  have hm2 := sreg_no_fifo hr2
  have heb := sreg_no_event hb
  have he2 := sreg_no_event hr2
  have hrb : checkArchReadBlock c sh (.SH rs2 ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmb, hm2, heb, he2]
    rfl
  have ham : archFifoRdMask (.SH rs2 ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmb, hm2]
    rfl
  have ⟨hgb, hg2⟩ :=
    archEvalRegs_get_sreg_2 cid c sh env (op := .SH rs2 ⟨base, .int64 ofs⟩) rfl hb hr2
  have hal := isAligned_W16_of_mod2 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
  simp only [hgb, hg2, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_w cid, mem_loadInt_empty_2]
  dsimp only [evalBioEffects]
  rw [Int.toBytes_length]
  simp only [show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, ofBytes_toBytes_16,
    bioWriteHalf_of_local cid sh hloc.1, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
