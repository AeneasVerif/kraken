/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import Kraken.RISCV.Regs
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne
   fifoReg regToFifoId? bv32_even_and_not1 bv32_mul_mulhu_eq bv32_mul_mulhsu_eq bv32_mul_mulh_eq
   imemAgreeOutside imemAgreeOutside_writeWord)
open Kraken.RISCV

@[expose] public section

theorem i64w4 (n : Int64) (v : W32) (h : n.toBitVec.setWidth 32 = v := by rfl) :
    n.toBitVec.setWidth 32 = v := h

theorem i64n4 (n : Int64) (k : Nat) (h : n.toBitVec.toNat = k := by rfl) :
    n.toBitVec.toNat = k := h

/-! ## 1. Extended Micro-Operations (`MiniOp4`) & Parametric Block Decoder -/

inductive BinOp4 where
  | add | sub | xor | and | or | sltu | sll | mul | mulh | mulhsu | mulhu
  deriving DecidableEq, Repr

inductive ImmOp4 where
  | addi | andi | xori | slli | srli | srai | lui | auipc
  deriving DecidableEq, Repr

inductive MiniOp4 where
  | nop
  | bin (op : BinOp4) (rd rs1 rs2 : Reg)
  | imm (op : ImmOp4) (rd rs1 : Reg) (v : Int64)
  | lw (rd base : Reg) (ofs : Int64)
  | sw (rs2 base : Reg) (ofs : Int64)
  | fifoPush (fid : FifoId) (rs : Reg)
  | fifoPushZero (fid : FifoId)
  | fifoPop (rd : Reg) (fid : FifoId)
  | evSet (rs : Reg)
  | evClr (rs : Reg)
  deriving DecidableEq, Repr

def evalBinOp4 : BinOp4 → W32 → W32 → W32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .xor, a, b => a ^^^ b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .sltu, a, b => if a.ult b then 1#32 else 0#32
  | .sll, a, b => a <<< (b.toNat % 32)
  | .mul, a, b => a * b
  | .mulh, a, b => rvMulh a b
  | .mulhsu, a, b => rvMulhsu a b
  | .mulhu, a, b => rvMulhu a b

def evalImmOp4 (pc : W32) : ImmOp4 → W32 → Int64 → W32
  | .addi, a, v => a + v.toBitVec.setWidth 32
  | .andi, a, v => a &&& v.toBitVec.setWidth 32
  | .xori, a, v => a ^^^ v.toBitVec.setWidth 32
  | .slli, a, v => a <<< v.toBitVec.toNat
  | .srli, a, v => a.ushiftRight v.toBitVec.toNat
  | .srai, a, v => a.sshiftRight v.toBitVec.toNat
  | .lui, _, v => (v.toBitVec.setWidth 32) <<< 12
  | .auipc, _, v => pc + ((v.toBitVec.setWidth 32) <<< 12)

def noGpioReg (r : Reg) : Bool :=
  r != .x21 && r != .x22 && r != .x23 && r != .x24 && r != .x25

def noGpioDecoded (d : DecodedBioInstr) : Bool :=
  d.raddr1 != .x21 && d.raddr2 != .x21 &&
  match d.rd with
  | some rd => noGpioReg rd
  | none => true

def opToMini4? : Operation → Option MiniOp4
  | .ADD rd rs1 rs2 =>
    if rs1 == .x0 then
      if rd == .x28 then if isSReg rs2 then some (.evSet rs2) else none
      else if rd == .x29 then if isSReg rs2 then some (.evClr rs2) else none
      else match regToFifoId? rd, regToFifoId? rs2 with
      | some fid, none => if isSReg rs2 then some (.fifoPush fid rs2) else none
      | none, some fid => if isWritableSReg rd then some (.fifoPop rd fid) else none
      | none, none => if isWritableSReg rd && isSReg rs2 then some (.bin .add rd rs1 rs2) else none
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
  | .SLL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .sll rd rs1 rs2) else none
  | .MUL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mul rd rs1 rs2) else none
  | .MULH rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulh rd rs1 rs2) else none
  | .MULHSU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhsu rd rs1 rs2) else none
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
      | none, none => if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 0) else none
      | _, _ => none
    else if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 imm) else none
  | .ANDI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .andi rd rs1 imm) else none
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
  | .AUIPC rd (.int64 imm) =>
    if isWritableSReg rd then some (.imm .auipc rd .x0 imm) else none
  | .LW rd ⟨base, .int64 ofs⟩ =>
    if isWritableSReg rd && isSReg base then some (.lw rd base ofs) else none
  | .SW rs2 ⟨base, .int64 ofs⟩ =>
    if isSReg rs2 && isSReg base then some (.sw rs2 base ofs) else none
  | _ => none

def decodeMini4At (cid : CoreId) (pc : Nat) : Option (MiniOp4 × Nat) :=
  if pc % 2 == 0 && pc < coreTextBytes cid &&
      (pc + 2 < coreTextBytes cid || (coreHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) then
    match coreDecodeAt cid pc with
    | some d =>
      if bioWellFormedInstr d && noGpioDecoded d then
        match opToMini4? d.instr.op with
        | some op => some (op, d.size)
        | none => none
      else none
    | none => none
  else none

def decodeSLBlock4 (cid : CoreId) : Nat → Nat → Option (List (Nat × MiniOp4 × Nat))
  | _, 0 => some []
  | pc, n + 1 =>
    match decodeMini4At cid pc with
    | none => none
    | some (op, sz) =>
      match decodeSLBlock4 cid (pc + sz) n with
      | none => none
      | some rest => some ((pc, op, sz) :: rest)

def Mini4Pre (cid : CoreId) (op : MiniOp4) (c : BioCoreState) (pops : List W32) : Prop :=
  match op with
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .fifoPush _ _ | .fifoPushZero _
  | .evSet _ | .evClr _ => True
  | .lw _ base ofs => isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)
  | .sw _ base ofs => isCoreStackAddr cid (getSReg c base + ofs.toBitVec.setWidth 32)
  | .fifoPop _ _ => pops ≠ []

def execMini4 (op : MiniOp4) (sz : Nat)
    (c : BioCoreState) (im : Imem) (pops : List W32) :
    BioCoreState × Imem × List W32 × BioIoOp :=
  let nextPc := c.pc + BitVec.ofNat 32 sz
  match op with
  | .nop => ({ c with pc := nextPc }, im, pops, .pure)
  | .bin bop rd rs1 rs2 =>
    ({ setSReg c rd (evalBinOp4 bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
     im, pops, .pure)
  | .imm iop rd rs1 v =>
    ({ setSReg c rd (evalImmOp4 c.pc iop (getSReg c rs1) v) with pc := nextPc },
     im, pops, .pure)
  | .lw rd base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := im.readWord (addr.extractLsb' 2 10)
    ({ setSReg c rd v with pc := nextPc }, im, pops, .pure)
  | .sw rs2 base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := im.writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    ({ c with pc := nextPc }, im', pops, .pure)
  | .fifoPush fid rs =>
    ({ c with pc := nextPc }, im, pops, .fifoPush fid (getSReg c rs))
  | .fifoPushZero fid =>
    ({ c with pc := nextPc }, im, pops, .fifoPush fid 0#32)
  | .fifoPop rd fid =>
    let v := pops.headD 0#32
    ({ setSReg c rd v with pc := nextPc }, im, pops.tail, .fifoPop fid v)
  | .evSet rs =>
    ({ c with pc := nextPc }, im, pops, .evSet ((getSReg c rs).extractLsb' 0 24))
  | .evClr rs =>
    ({ c with pc := nextPc }, im, pops, .evClr ((getSReg c rs).extractLsb' 0 24))

def SLBlock4Pre (cid : CoreId) :
    List (Nat × MiniOp4 × Nat) → BioCoreState → Imem → List W32 → Prop
  | [], _, _, _ => True
  | (_, op, sz) :: rest, c, im, pops =>
    Mini4Pre cid op c pops ∧
    let (c', im', pops', _) := execMini4 op sz c im pops
    SLBlock4Pre cid rest c' im' pops'

def evalSLBlock4 :
    List (Nat × MiniOp4 × Nat) → BioCoreState → Imem → List W32 →
    BioCoreState × Imem × List W32 × List (W32 × BioIoOp)
  | [], c, im, pops => (c, im, pops, [])
  | (pc, op, sz) :: rest, c, im, pops =>
    let (c1, im1, pops1, io1) := execMini4 op sz c im pops
    let (c2, im2, pops2, ios) := evalSLBlock4 rest c1 im1 pops1
    (c2, im2, pops2, (BitVec.ofNat 32 pc, io1) :: ios)

end

/-! ## 2. Private `stepCoreCleanOp` Proof Helpers (Parametric in `cid`) -/

private theorem reg_beq_eq4 {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem reg_bne_ne4 {a b : Reg} (h : (a != b) = true) : a ≠ b := by
  cases a <;> cases b <;> first | exact absurd h (by decide) | decide

private theorem reg_beq_false4 {a b : Reg} (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

private theorem noGpioAccess_of_decoded {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : noGpioDecoded d = true) : NoGpioAccess cid c sh := by
  unfold NoGpioAccess
  simp_ite [hnt, hnp, hdec]
  unfold noGpioDecoded at hng
  simp only [Bool.and_eq_true] at hng
  refine ⟨Or.inl ⟨reg_bne_ne4 hng.1.1, reg_bne_ne4 hng.1.2⟩, ?_⟩
  cases hrd : d.rd with
  | none => trivial
  | some rd =>
    rw [hrd] at hng
    unfold noGpioReg at hng
    simp only [Bool.and_eq_true] at hng
    exact ⟨reg_bne_ne4 hng.2.1.1.1.1, reg_bne_ne4 hng.2.1.1.1.2,
      reg_bne_ne4 hng.2.1.1.2, reg_bne_ne4 hng.2.1.2, reg_bne_ne4 hng.2.2⟩

private theorem bv32_mask_not1_idem (x : W32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases (~~~1#32).getLsbD i <;> rfl

private theorem pc_next_even (cid : CoreId) {pc sz : Nat} (heven : pc % 2 = 0)
    (hsz : sz = 2 ∨ sz = 4) (hlt : pc < coreTextBytes cid) :
    ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 sz := by
  have htb := coreTextBytes_lt_0x1000 cid
  rw [bv32_even_and_not1 heven (by omega)]
  have hadd : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [hadd]
  exact bv32_even_and_not1 (by rcases hsz with rfl | rfl <;> omega)
    (by rcases hsz with rfl | rfl <;> omega)

private theorem int64_setWidth32_zeroExtend (a : W32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem sreg_no_fifo {r : Reg} (hr : isSReg r = true) : fifoMaskOfReg r = 0#4 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_no_event {r : Reg} (hr : isSReg r = true) : (some r == some .x30) = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_no_wb {r : Reg} (hr : isSReg r = true) (sh : BioSharedState)
    (env : BioCoreEnv) : checkWriteBlock sh env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_applyDeviceWrite {r : Reg} (hr : isWritableSReg r = true)
    (c : BioCoreState) (sh : BioSharedState) (v : W32) :
    applyDeviceWrite c sh r v = (setSReg c r v, sh) := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem wsreg_ne_x0 {r : Reg} (hr : isWritableSReg r = true) : r ≠ .x0 := by
  cases r <;> first | exact absurd hr (by decide) | decide

private theorem wsreg_beq_x0_false {r : Reg} (hr : isWritableSReg r = true) :
    (r == .x0) = false := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem wsreg_isSReg {r : Reg} (hr : isWritableSReg r = true) : isSReg r = true := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem set_sreg_get_same (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {r : Reg} (hr : isSReg r = true) :
    (if r.toNat ≥ 16 then c.regs.toRegFile.set r (readBioReg cid c sh env r)
      else c.regs.toRegFile).get r = getSReg c r := by
  cases r <;> first
    | exact absurd hr (by decide)
    | rfl
    | (dsimp only [Reg.toNat]; rw [if_pos (by decide), RegFile.get_set_same _ (by decide)]; rfl)

private theorem toRegFile_get_sreg_lt16 (c : BioCoreState) {r : Reg} (h : r.toNat < 16) :
    c.regs.toRegFile.get r = getSReg c r := by
  cases r <;> first | rfl | exact absurd h (by decide)

private theorem archEvalRegs_get_sreg_1 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {op : Operation} {r1 : Reg}
    (hs : opSrcRegs op = (some r1, none)) (h1 : isSReg r1 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  exact set_sreg_get_same cid c sh env h1

private theorem archEvalRegs_get_sreg_2 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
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
  constructor
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      by_cases heq : r1 = r2
      · subst heq
        rw [RegFile.get_set_same _ (hge_ne0 r1 h2ge)]
        exact hge_read r1 h1 h2ge
      · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]
        exact set_sreg_get_same cid c sh env h1
    · simp only [h2ge, ↓reduceIte]
      exact set_sreg_get_same cid c sh env h1
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      rw [RegFile.get_set_same _ (hge_ne0 r2 h2ge)]
      exact hge_read r2 h2 h2ge
    · simp only [h2ge, ↓reduceIte]
      have hr2_16 : r2.toNat < 16 := by omega
      by_cases h1ge : r1.toNat ≥ 16
      · simp only [h1ge, ↓reduceIte]
        have hne : r1 ≠ r2 := fun h => by
          subst h
          omega
        rw [RegFile.get_set_of_ne _ hne, toRegFile_get_sreg_lt16 c hr2_16]
      · simp only [h1ge, ↓reduceIte]
        exact toRegFile_get_sreg_lt16 c hr2_16

private theorem bioDecode_size_2_or_4 {lo : BitVec 16} {full : W32} {d : DecodedBioInstr}
    (h : bioDecode lo full = some d) : d.size = 2 ∨ d.size = 4 := by
  unfold bioDecode at h
  cases h3 : (lo.extractLsb' 0 2 == 3#2) <;> simp_ite [h3] at h
  · cases h16 : decode16 .RV32 lo with
    | none => rw [h16] at h; cases h
    | some _ =>
      rw [h16] at h
      dsimp only at h
      split at h <;> cases h
      exact .inl rfl
  · cases h32 : decode32 .RV32 full with
    | none => rw [h32] at h; cases h
    | some _ =>
      rw [h32] at h
      dsimp only at h
      split at h <;> cases h
      exact .inr rfl

private theorem sh_ofNat_toNat_eq {sh : Nat} (hsh : sh < 32) :
    (Int64.ofNat sh).toBitVec.toNat = sh := by
  grind [Int64.ofNat]

private def mkBinOp4 : BinOp4 → Reg → Reg → Reg → Operation
  | .add, rd, r1, r2 => .ADD rd r1 r2
  | .sub, rd, r1, r2 => .SUB rd r1 r2
  | .xor, rd, r1, r2 => .XOR rd r1 r2
  | .and, rd, r1, r2 => .AND rd r1 r2
  | .or, rd, r1, r2 => .OR rd r1 r2
  | .sltu, rd, r1, r2 => .SLTU rd r1 r2
  | .sll, rd, r1, r2 => .SLL rd r1 r2
  | .mul, rd, r1, r2 => .MUL rd r1 r2
  | .mulh, rd, r1, r2 => .MULH rd r1 r2
  | .mulhsu, rd, r1, r2 => .MULHSU rd r1 r2
  | .mulhu, rd, r1, r2 => .MULHU rd r1 r2

private theorem stepCoreCleanOp_sreg_bin (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (bop : BinOp4) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (mkBinOp4 bop rd rs1 rs2) sz =
      ({ setSReg c rd (evalBinOp4 bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1
  have he2 := sreg_no_event h2
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hs : opSrcRegs (mkBinOp4 bop rd rs1 rs2) = (some rs1, some rs2) := by cases bop <;> rfl
  have hrb : checkArchReadBlock c sh (mkBinOp4 bop rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    rw [hs]
    simp only [hm1, hm2, he1, he2]
    rfl
  have ham : archFifoRdMask (mkBinOp4 bop rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask
    rw [hs]
    dsimp only
    rw [hm1, hm2]
    rfl
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 cid c sh env hs h1 h2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  cases bop <;> (
    unfold mkBinOp4 at hg1 hg2 ⊢
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.hasM, Config.rv32imc, Config.bits, Xlen.bits, evalBinOp4, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg1, hg2, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  )

private theorem stepCoreCleanOp_sreg_imm (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (iop : ImmOp4) (rd rs1 : Reg) (v : Int64) (sz : Nat) (op : Operation)
    (hpcEven : c.pc &&& ~~~1#32 = c.pc)
    (hop : match iop with
      | .addi => op = .ADDI rd rs1 (.int64 v)
      | .andi => op = .ANDI rd rs1 (.int64 v)
      | .xori => op = .XORI rd rs1 (.int64 v)
      | .slli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SLLI rd rs1 n
      | .srli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRLI rd rs1 n
      | .srai => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRAI rd rs1 n
      | .lui => rs1 = .x0 ∧ op = .LUI rd (.int64 v)
      | .auipc => rs1 = .x0 ∧ op = .AUIPC rd (.int64 v))
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env op sz =
      ({ setSReg c rd (evalImmOp4 c.pc iop (getSReg c rs1) v) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have he1 := sreg_no_event h1
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  cases iop with
  | addi =>
    subst hop
    have hrb : checkArchReadBlock c sh (.ADDI rd rs1 (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [hm1, he1]
      rfl
    have ham : archFifoRdMask (.ADDI rd rs1 (.int64 v)) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hm1]
      rfl
    have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .ADDI rd rs1 (.int64 v)) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, evalImmOp4, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  | andi =>
    subst hop
    have hrb : checkArchReadBlock c sh (.ANDI rd rs1 (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [hm1, he1]
      rfl
    have ham : archFifoRdMask (.ANDI rd rs1 (.int64 v)) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hm1]
      rfl
    have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .ANDI rd rs1 (.int64 v)) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, evalImmOp4, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  | xori =>
    subst hop
    have hrb : checkArchReadBlock c sh (.XORI rd rs1 (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [hm1, he1]
      rfl
    have ham : archFifoRdMask (.XORI rd rs1 (.int64 v)) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hm1]
      rfl
    have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .XORI rd rs1 (.int64 v)) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, evalImmOp4, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  | slli =>
    rcases hop with ⟨n, hn, rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.SLLI rd rs1 n) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [hm1, he1]
      rfl
    have ham : archFifoRdMask (.SLLI rd rs1 n) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hm1]
      rfl
    have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .SLLI rd rs1 n) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp4, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  | srli =>
    rcases hop with ⟨n, hn, rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.SRLI rd rs1 n) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [hm1, he1]
      rfl
    have ham : archFifoRdMask (.SRLI rd rs1 n) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hm1]
      rfl
    have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .SRLI rd rs1 n) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp4, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  | srai =>
    rcases hop with ⟨n, hn, rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.SRAI rd rs1 n) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [hm1, he1]
      rfl
    have ham : archFifoRdMask (.SRAI rd rs1 n) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hm1]
      rfl
    have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .SRAI rd rs1 n) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp4, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  | lui =>
    rcases hop with ⟨rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.LUI rd (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      rfl
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.LUI rd (.int64 v)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, evalImmOp4, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw,
      hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  | auipc =>
    rcases hop with ⟨rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.AUIPC rd (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      rfl
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.AUIPC rd (.int64 v)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalImmOp4, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw,
      hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem, hpcEven]

private theorem isAligned_W32_of_mod4 {a : W32} (hm : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

private theorem mem_loadInt_empty_4 (addr : W32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEffects_require_r (cid : CoreId) {sh : BioSharedState} {addr : W32}
    {k} :
    evalBioEffects cid sh (Kraken.require_access require_read_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem evalBioEffects_require_w (cid : CoreId) {sh : BioSharedState} {addr : W32}
    {k} :
    evalBioEffects cid sh (Kraken.require_access require_write_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem stepCoreCleanOp_sreg_lw (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd base : Reg) (ofs : Int64) (sz : Nat)
    (hrd : isWritableSReg rd = true) (hb : isSReg base = true)
    (haddr : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := (sh.imems.get cid).readWord (addr.extractLsb' 2 10)
    stepCoreCleanOp cid c sh env (.LW rd ⟨base, .int64 ofs⟩) sz =
      ({ setSReg c rd v with pc := nextPc }, sh, .stepped) := by
  have hm1 := sreg_no_fifo hb
  have he1 := sreg_no_event hb
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hrb : checkArchReadBlock c sh (.LW rd ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm1, he1]
    rfl
  have ham : archFifoRdMask (.LW rd ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm1]
    rfl
  have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
  have hal := isAligned_W32_of_mod4 haddr.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.load,
    MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, Config.bits, Xlen.bits,
    MemWidth.bytes, MemWidth.bits, isFenceOp]
  simp_ite [hg1, hal, Bool.not_true]
  rw [evalBioEffects_require_r cid, mem_loadInt_empty_4]
  dsimp only [evalBioEffects, MachineData.setReg]
  simp_ite [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl, BitVec.setWidth_eq,
    ofBytes_toBytes_32, BitVec.signExtend_eq, hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _,
    bioReadWord32_of_local cid haddr.1, hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_sreg_sw (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs2 base : Reg) (ofs : Int64) (sz : Nat)
    (h2 : isSReg rs2 = true) (hb : isSReg base = true)
    (haddr : isCoreStackAddr cid (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := (sh.imems.get cid).writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    stepCoreCleanOp cid c sh env (.SW rs2 ⟨base, .int64 ofs⟩) sz =
      ({ c with pc := nextPc }, { sh with imems := sh.imems.set cid im' }, .stepped) := by
  have hm1 := sreg_no_fifo hb
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event hb
  have he2 := sreg_no_event h2
  have hrb : checkArchReadBlock c sh (.SW rs2 ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm1, hm2, he1, he2]
    rfl
  have ham : archFifoRdMask (.SW rs2 ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm1, hm2]
    rfl
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 cid c sh env
    (op := .SW rs2 ⟨base, .int64 ofs⟩) rfl hb h2
  have hal := isAligned_W32_of_mod4 haddr.2.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
    show opArchRd (.SW rs2 ⟨base, .int64 ofs⟩) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    evalBioEffects, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits]
  simp_ite [hg1, hg2, hal, Bool.not_true]
  rw [evalBioEffects_require_w cid, mem_loadInt_empty_4]
  dsimp only [evalBioEffects]; rw [Int.toBytes_length]
  simp_ite [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl, ofBytes_toBytes_32,
    BitVec.setWidth_eq, bioWriteWord32_of_local cid sh haddr.2.1, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem]

private theorem regToFifoId_eq {r : Reg} {fid : FifoId} (h : regToFifoId? r = some fid) :
    r = fifoReg fid := by
  cases r <;> try cases h
  all_goals rfl

private theorem fifoReg_checkWriteBlock (fid : FifoId) (sh : BioSharedState) (env : BioCoreEnv) :
    checkWriteBlock sh env (fifoReg fid) =
      if (sh.fifos.get fid).writable then none else some (.fifoFull fid) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem fifoReg_applyDeviceWrite (fid : FifoId) (c : BioCoreState) (sh : BioSharedState)
    (v : W32) :
    applyDeviceWrite c sh (fifoReg fid) v =
      (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem fifoReg_mask (fid : FifoId) :
    fifoMaskOfReg (fifoReg fid) = (1#4 <<< fid.val) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem fifoReg_readBlock (fid : FifoId) (c : BioCoreState) (sh : BioSharedState)
    (rd : Reg) :
    checkArchReadBlock c sh (.ADD rd .x0 (fifoReg fid)) =
      if (sh.fifos.get fid).readable then none else some (.fifoEmpty fid) := by
  match fid with
  | ⟨0, _⟩ =>
    unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
    dsimp only [opSrcRegs, fifoMaskOfReg]
    cases hr : (sh.fifos.get 0).readable <;> simp [show (0#4 ||| 1#4 : BitVec 4) = 1#4 from rfl, hr]
    intro h
    exact absurd h (by decide)
  | ⟨1, _⟩ =>
    unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
    dsimp only [opSrcRegs, fifoMaskOfReg]
    cases hr : (sh.fifos.get 1).readable <;> simp [show (0#4 ||| 2#4 : BitVec 4) = 2#4 from rfl, hr]
    intro h
    exact absurd h (by decide)
  | ⟨2, _⟩ =>
    unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
    dsimp only [opSrcRegs, fifoMaskOfReg]
    cases hr : (sh.fifos.get 2).readable <;> simp [show (0#4 ||| 4#4 : BitVec 4) = 4#4 from rfl, hr]
    intro h
    exact absurd h (by decide)
  | ⟨3, _⟩ =>
    unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
    dsimp only [opSrcRegs, fifoMaskOfReg]
    cases hr : (sh.fifos.get 3).readable <;> simp [show (0#4 ||| 8#4 : BitVec 4) = 8#4 from rfl, hr]
    intro h
    exact absurd h (by decide)

private theorem popMaskedFifos_single (fid : FifoId) (sh : BioSharedState) :
    popMaskedFifos sh (archFifoRdMask (.ADD .x0 .x0 (fifoReg fid))) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    unfold popMaskedFifos archFifoRdMask fifoReg
    dsimp only [opSrcRegs, fifoMaskOfReg]
    simp [show (0#4 ||| 1#4 : BitVec 4) = 1#4 from rfl,
      show (0#4 ||| 2#4 : BitVec 4) = 2#4 from rfl,
      show (0#4 ||| 4#4 : BitVec 4) = 4#4 from rfl,
      show (0#4 ||| 8#4 : BitVec 4) = 8#4 from rfl]

private theorem archEvalRegs_fifoPop (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (fid : FifoId) :
    (archEvalRegs cid c sh env (.ADD rd .x0 (fifoReg fid))).get .x0 = 0#32 ∧
    (archEvalRegs cid c sh env (.ADD rd .x0 (fifoReg fid))).get (fifoReg fid) =
      (sh.fifos.get fid).peek := by
  match fid with
  | ⟨0, _⟩ =>
    dsimp only [archEvalRegs, opSrcRegs, fifoReg]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x16 ≥ 16 by decide, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide)]
      rfl
    · rw [RegFile.get_set_same _ (by decide)]
      rfl
  | ⟨1, _⟩ =>
    dsimp only [archEvalRegs, opSrcRegs, fifoReg]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x17 ≥ 16 by decide, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide)]
      rfl
    · rw [RegFile.get_set_same _ (by decide)]
      rfl
  | ⟨2, _⟩ =>
    dsimp only [archEvalRegs, opSrcRegs, fifoReg]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x18 ≥ 16 by decide, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide)]
      rfl
    · rw [RegFile.get_set_same _ (by decide)]
      rfl
  | ⟨3, _⟩ =>
    dsimp only [archEvalRegs, opSrcRegs, fifoReg]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x19 ≥ 16 by decide, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide)]
      rfl
    · rw [RegFile.get_set_same _ (by decide)]
      rfl

private theorem stepCoreCleanOp_nop (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sz : Nat) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADDI .x0 .x0 (.int64 0)) sz =
      ({ c with pc := nextPc }, sh, .stepped) := by
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock c sh (.ADDI .x0 .x0 (.int64 0)) = none from rfl,
    show archFifoRdMask (.ADDI .x0 .x0 (.int64 0)) = 0#4 from rfl,
    show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
    opArchRd, bioDestReg, isFenceOp]
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, Option.map_none,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_addi_fifoPush (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f := sh.fifos.get fid
    stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) rs (.int64 0)) sz =
      if f.writable then
        ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid (f.push (getSReg c rs)) },
         .stepped)
      else (c, sh, .blocked (.fifoFull fid)) := by
  have hm := sreg_no_fifo hrs
  have he := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADDI (fifoReg fid) rs (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.ADDI (fifoReg fid) rs (.int64 0)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have hgr := archEvalRegs_get_sreg_1 cid c sh env (op := .ADDI (fifoReg fid) rs (.int64 0)) rfl hrs
  have hfNe0 : fifoReg fid ≠ .x0 := by
    match fid with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => intro h; cases h
  have hfBeq0 : (fifoReg fid == .x0) = false := reg_beq_false4 hfNe0
  have hse : archHasSideEffectOrVolatileRead (.ADDI (fifoReg fid) rs (.int64 0)) = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
    opArchRd, bioDestReg, isFenceOp]
  simp_ite [hfBeq0, Option.map_some, RegFile.get_set_same _ hfNe0 _, hgr,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem, i64w4 0 0#32, BitVec.add_zero,
    fifoReg_checkWriteBlock, fifoReg_applyDeviceWrite, hse]
  cases (sh.fifos.get fid).writable <;> rfl

private theorem stepCoreCleanOp_addi_fifoPop (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat)
    (hrd : isWritableSReg rd = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f := sh.fifos.get fid
    stepCoreCleanOp cid c sh env (.ADDI rd (fifoReg fid) (.int64 0)) sz =
      if f.readable then
        ({ setSReg c rd f.peek with pc := nextPc },
         { sh with fifos := sh.fifos.set fid f.pop.2 }, .stepped)
      else (c, sh, .blocked (.fifoEmpty fid)) := by
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hcw := sreg_no_wb (wsreg_isSReg hrd)
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } env
  have hdw := sreg_applyDeviceWrite hrd c
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  have hrb : checkArchReadBlock c sh (.ADDI rd (fifoReg fid) (.int64 0)) =
      if (sh.fifos.get fid).readable then none else some (.fifoEmpty fid) := by
    match fid with
    | ⟨0, _⟩ =>
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      cases hr : (sh.fifos.get 0).readable <;> simp [hr, show (Reg.x16 == Reg.x30) = false from rfl]
    | ⟨1, _⟩ =>
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      cases hr : (sh.fifos.get 1).readable <;> simp [hr, show (Reg.x17 == Reg.x30) = false from rfl]
    | ⟨2, _⟩ =>
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      cases hr : (sh.fifos.get 2).readable <;> simp [hr, show (Reg.x18 == Reg.x30) = false from rfl]
    | ⟨3, _⟩ =>
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      cases hr : (sh.fifos.get 3).readable <;> simp [hr, show (Reg.x19 == Reg.x30) = false from rfl]
  have hpop := popMaskedFifos_single fid sh
  have hget : (archEvalRegs cid c sh env (.ADDI rd (fifoReg fid) (.int64 0))).get (fifoReg fid) =
      (sh.fifos.get fid).peek := by
    match fid with
    | ⟨0, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show Reg.toNat .x16 ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    | ⟨1, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show Reg.toNat .x17 ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    | ⟨2, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show Reg.toNat .x18 ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    | ⟨3, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show Reg.toNat .x19 ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
  unfold stepCoreCleanOp
  rw [hrb]
  dsimp only
  cases hr : (sh.fifos.get fid).readable with
  | false => simp_ite
  | true =>
    simp only [↓reduceIte]
    rw [show archFifoRdMask (.ADDI rd (fifoReg fid) (.int64 0)) =
        archFifoRdMask (.ADD .x0 .x0 (fifoReg fid)) from by
          match fid with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
            unfold archFifoRdMask
            dsimp only [opSrcRegs, fifoReg, fifoMaskOfReg]
            decide,
      hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
      opArchRd, bioDestReg, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hget,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem, i64w4 0 0#32, BitVec.add_zero, hcw, hdw]

private theorem stepCoreCleanOp_fifoPush (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f := sh.fifos.get fid
    stepCoreCleanOp cid c sh env (.ADD (fifoReg fid) .x0 rs) sz =
      if f.writable then
        ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid (f.push (getSReg c rs)) },
         .stepped)
      else (c, sh, .blocked (.fifoFull fid)) := by
  have hm := sreg_no_fifo hrs
  have he := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADD (fifoReg fid) .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have ⟨hg0, hgr⟩ := archEvalRegs_get_sreg_2 cid c sh env
    (op := .ADD (fifoReg fid) .x0 rs) rfl (by decide) hrs
  have hfNe0 : fifoReg fid ≠ .x0 := by
    match fid with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      intro h
      cases h
  have hfBeq0 : (fifoReg fid == .x0) = false := reg_beq_false4 hfNe0
  have hse : archHasSideEffectOrVolatileRead (.ADD (fifoReg fid) .x0 rs) = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp_ite [hfBeq0, Option.map_some, RegFile.get_set_same _ hfNe0 _, hg0, hgr,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem, show getSReg c .x0 = 0#32 from rfl,
    BitVec.zero_add, fifoReg_checkWriteBlock, fifoReg_applyDeviceWrite, hse]
  cases (sh.fifos.get fid).writable <;> rfl

private theorem stepCoreCleanOp_fifoPushZero (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fid : FifoId) (sz : Nat) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f := sh.fifos.get fid
    stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) .x0 (.int64 0)) sz =
      if f.writable then
        ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid (f.push 0#32) }, .stepped)
      else (c, sh, .blocked (.fifoFull fid)) := by
  have hfNe0 : fifoReg fid ≠ .x0 := by
    match fid with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      intro h
      cases h
  have hfBeq0 : (fifoReg fid == .x0) = false := reg_beq_false4 hfNe0
  have hrb0 : checkArchReadBlock c sh (.ADDI (fifoReg fid) .x0 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    rfl
  unfold stepCoreCleanOp
  rw [hrb0, show archFifoRdMask (.ADDI (fifoReg fid) .x0 (.int64 0)) = 0#4 from rfl,
    show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, isFenceOp]
  simp_ite [hfBeq0, Option.map_some, RegFile.get_set_same _ hfNe0 _, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem, fifoReg_checkWriteBlock, fifoReg_applyDeviceWrite,
    show (archEvalRegs cid c sh env (.ADDI (fifoReg fid) .x0 (.int64 0))).get .x0 = 0#32 from rfl,
    i64w4 0 0#32, BitVec.zero_add,
    show archHasSideEffectOrVolatileRead (.ADDI (fifoReg fid) .x0 (.int64 0)) = false from rfl]
  cases (sh.fifos.get fid).writable <;> rfl

private theorem stepCoreCleanOp_fifoPop (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat) (hrd : isWritableSReg rd = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f := sh.fifos.get fid
    stepCoreCleanOp cid c sh env (.ADD rd .x0 (fifoReg fid)) sz =
      if f.readable then
        ({ setSReg c rd f.peek with pc := nextPc },
         { sh with fifos := sh.fifos.set fid f.pop.2 }, .stepped)
      else (c, sh, .blocked (.fifoEmpty fid)) := by
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hrb := fifoReg_readBlock fid c sh rd
  have hpop := popMaskedFifos_single fid sh
  have ⟨hg0, hgf⟩ := archEvalRegs_fifoPop cid c sh env rd fid
  have hcw := sreg_no_wb (wsreg_isSReg hrd)
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } env
  have hdw := sreg_applyDeviceWrite hrd c
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  unfold stepCoreCleanOp
  rw [hrb]
  dsimp only
  cases hr : (sh.fifos.get fid).readable with
  | false =>
    simp_ite
  | true =>
    simp only [↓reduceIte]
    rw [show archFifoRdMask (.ADD rd .x0 (fifoReg fid)) =
        archFifoRdMask (.ADD .x0 .x0 (fifoReg fid)) from rfl, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg0, hgf,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem, BitVec.zero_add, hcw, hdw]

private theorem stepCoreCleanOp_evSet (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let m : BitVec 24 := (getSReg c rs).extractLsb' 0 24
    stepCoreCleanOp cid c sh env (.ADD .x28 .x0 rs) sz =
      ({ c with pc := nextPc }, { sh with eventBits := sh.eventBits ||| m }, .stepped) := by
  have hm := sreg_no_fifo hrs
  have he := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADD .x28 .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.ADD .x28 .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have ⟨hg0, hgr⟩ := archEvalRegs_get_sreg_2 cid c sh env (op := .ADD .x28 .x0 rs) rfl
    (by decide) hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp_ite [show (Reg.x28 == Reg.x0) = false from rfl, Option.map_some,
    RegFile.get_set_same _ (by decide : Reg.x28 ≠ .x0) _, hg0, hgr, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem, show getSReg c .x0 = 0#32 from rfl, BitVec.zero_add,
    show checkWriteBlock sh env .x28 = none from rfl]
  rfl

private theorem stepCoreCleanOp_evClr (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let m : BitVec 24 := (getSReg c rs).extractLsb' 0 24
    stepCoreCleanOp cid c sh env (.ADD .x29 .x0 rs) sz =
      ({ c with pc := nextPc }, { sh with eventBits := sh.eventBits &&& ~~~m }, .stepped) := by
  have hm := sreg_no_fifo hrs
  have he := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADD .x29 .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.ADD .x29 .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have ⟨hg0, hgr⟩ := archEvalRegs_get_sreg_2 cid c sh env (op := .ADD .x29 .x0 rs) rfl
    (by decide) hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp_ite [show (Reg.x29 == Reg.x0) = false from rfl, Option.map_some,
    RegFile.get_set_same _ (by decide : Reg.x29 ≠ .x0) _, hg0, hgr, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem, show getSReg c .x0 = 0#32 from rfl, BitVec.zero_add,
    show checkWriteBlock sh env .x29 = none from rfl]
  rfl

/-! ## 3. Straight-Line Block Soundness → `CoreIoExec cid` -/

private theorem opToMini4_sound {op : Operation} {m : MiniOp4} (h : opToMini4? op = some m)
    (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) (pops : List W32)
    {pc sz : Nat} (heven : pc % 2 = 0) (hsz : sz = 2 ∨ sz = 4) (hlt : pc < coreTextBytes cid)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hpre : Mini4Pre cid m c pops)
    (hStep : ∀ env : BioCoreEnv, stepCore cid c sh env = stepCoreCleanOp cid c sh env op sz) :
    let (c', im', _, io) := execMini4 m sz c (sh.imems.get cid) pops
    NoQuantumAccess cid c sh ∧
    IoStepMatches cid io c sh (fun c1 im1 => c1 = c' ∧ im1 = im') := by
  have htb := coreTextBytes_lt_0x1000 cid
  have hpcEven : c.pc &&& ~~~1#32 = c.pc := hpc ▸ bv32_even_and_not1 heven (by omega)
  have hnext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := hpc ▸ pc_next_even cid heven hsz hlt
  have hnqOf : (∀ env, (stepCore cid c sh env).2.2 ≠ .blocked .quantum ∧
      (stepCore cid c sh env).2.2 ≠ .blockedWriteback .quantum) → NoQuantumAccess cid c sh :=
    fun hq => noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30 (hq _).1 (hq _).2
  have hnqStep : ∀ {c' sh'}, (∀ env, stepCore cid c sh env = (c', sh', .stepped)) →
      NoQuantumAccess cid c sh :=
    fun hst => hnqOf fun env => by
      rw [hst env]
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  have hBin : ∀ (bop : BinOp4) (rd rs1 rs2 : Reg),
      (∀ env, stepCore cid c sh env = stepCoreCleanOp cid c sh env (mkBinOp4 bop rd rs1 rs2) sz) →
      (if isWritableSReg rd && isSReg rs1 && isSReg rs2 then
        some (.bin bop rd rs1 rs2) else none) = some m →
      let (c', im', _, io) := execMini4 m sz c (sh.imems.get cid) pops
      NoQuantumAccess cid c sh ∧
      IoStepMatches cid io c sh (fun c1 im1 => c1 = c' ∧ im1 = im') := by
    intro bop rd rs1 rs2 hSt hm
    by_cases hok : (isWritableSReg rd && isSReg rs1 && isSReg rs2) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true] at hok
      have hst : ∀ env, stepCore cid c sh env =
          ({ setSReg c rd (evalBinOp4 bop (getSReg c rs1) (getSReg c rs2)) with
            pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
        rw [hSt env, stepCoreCleanOp_sreg_bin cid c sh env bop rd rs1 rs2 sz hok.1.1 hok.1.2 hok.2,
          hnext]
      refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
      simpa [vec4_set_get_same] using hst env
    · simp only [hok] at hm
      cases hm
  have hShift : ∀ (iop : ImmOp4) (rd rs1 : Reg) (n : Nat) (op' : Operation),
      (∀ env, stepCore cid c sh env = stepCoreCleanOp cid c sh env op' sz) →
      (match iop with
        | .slli => n < 32 → op' = .SLLI rd rs1 n
        | .srli => n < 32 → op' = .SRLI rd rs1 n
        | .srai => n < 32 → op' = .SRAI rd rs1 n
        | _ => False) →
      (if n < 32 && isWritableSReg rd && isSReg rs1 then
        some (.imm iop rd rs1 (Int64.ofNat n)) else none) = some m →
      let (c', im', _, io) := execMini4 m sz c (sh.imems.get cid) pops
      NoQuantumAccess cid c sh ∧
      IoStepMatches cid io c sh (fun c1 im1 => c1 = c' ∧ im1 = im') := by
    intro iop rd rs1 n op' hSt hop' hm
    by_cases hok : (n < 32 && isWritableSReg rd && isSReg rs1) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hst : ∀ env, stepCore cid c sh env =
          ({ setSReg c rd (evalImmOp4 c.pc iop (getSReg c rs1) (Int64.ofNat n)) with
            pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
        cases iop <;> try exact hop'.elim
        · rw [hSt env, stepCoreCleanOp_sreg_imm cid c sh env .slli rd rs1 (Int64.ofNat n) sz op'
            hpcEven ⟨n, hok.1.1, rfl, hop' hok.1.1⟩ hok.1.2 hok.2, hnext]
        · rw [hSt env, stepCoreCleanOp_sreg_imm cid c sh env .srli rd rs1 (Int64.ofNat n) sz op'
            hpcEven ⟨n, hok.1.1, rfl, hop' hok.1.1⟩ hok.1.2 hok.2, hnext]
        · rw [hSt env, stepCoreCleanOp_sreg_imm cid c sh env .srai rd rs1 (Int64.ofNat n) sz op'
            hpcEven ⟨n, hok.1.1, rfl, hop' hok.1.1⟩ hok.1.2 hok.2, hnext]
      refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
      simpa [vec4_set_get_same] using hst env
    · simp only [hok] at hm
      cases hm
  cases op <;> try (unfold opToMini4? at h; cases h)
  case ADD rd rs1 rs2 =>
    unfold opToMini4? at h
    by_cases h1 : rs1 = .x0
    · subst h1
      simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte] at h
      by_cases h28 : rd = .x28
      · subst h28
        simp only [show (Reg.x28 == Reg.x28) = true from rfl, ↓reduceIte] at h
        by_cases hrs2 : isSReg rs2 = true
        · simp only [hrs2, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hst : ∀ env, stepCore cid c sh env =
              ({ c with pc := c.pc + BitVec.ofNat 32 sz },
               { sh with eventBits := sh.eventBits ||| (getSReg c rs2).extractLsb' 0 24 },
               .stepped) := fun env => by
            rw [hStep env, stepCoreCleanOp_evSet cid c sh env rs2 sz hrs2, hnext]
          exact ⟨hnqStep hst, fun env => ⟨_, hst env, rfl, rfl⟩⟩
        · simp only [hrs2] at h
          cases h
      · have h28f : (rd == .x28) = false := reg_beq_false4 h28
        simp_ite [h28f] at h
        by_cases h29 : rd = .x29
        · subst h29
          simp only [show (Reg.x29 == Reg.x29) = true from rfl, ↓reduceIte] at h
          by_cases hrs2 : isSReg rs2 = true
          · simp only [hrs2, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hst : ∀ env, stepCore cid c sh env =
                ({ c with pc := c.pc + BitVec.ofNat 32 sz },
                 { sh with eventBits := sh.eventBits &&& ~~~(getSReg c rs2).extractLsb' 0 24 },
                 .stepped) := fun env => by
              rw [hStep env, stepCoreCleanOp_evClr cid c sh env rs2 sz hrs2, hnext]
            exact ⟨hnqStep hst, fun env => ⟨_, hst env, rfl, rfl⟩⟩
          · simp only [hrs2] at h
            cases h
        · have h29f : (rd == .x29) = false := reg_beq_false4 h29
          simp_ite [h29f] at h
          cases hrf1 : regToFifoId? rd <;> cases hrf2 : regToFifoId? rs2 <;>
            simp only [hrf1, hrf2] at h <;> try cases h
          · by_cases hok : (isWritableSReg rd && isSReg rs2) = true
            · simp only [hok, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true] at hok
              have hst : ∀ env, stepCore cid c sh env =
                  ({ setSReg c rd (evalBinOp4 .add (getSReg c .x0) (getSReg c rs2)) with
                    pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
                have hb := stepCoreCleanOp_sreg_bin cid c sh env .add rd .x0 rs2 sz hok.1
                  (by decide) hok.2
                dsimp only [mkBinOp4] at hb
                rw [hStep env, hb, hnext]
              refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
              simpa [vec4_set_get_same] using hst env
            · simp only [hok] at h
              cases h
          · rename_i fid
            by_cases hrd : isWritableSReg rd = true
            · simp only [hrd, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hEq2 := regToFifoId_eq hrf2
              subst hEq2
              have hst : ∀ env, stepCore cid c sh env =
                  if (sh.fifos.get fid).readable then
                    ({ setSReg c rd (sh.fifos.get fid).peek with pc := c.pc + BitVec.ofNat 32 sz },
                     { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)
                  else (c, sh, .blocked (.fifoEmpty fid)) := fun env => by
                rw [hStep env, stepCoreCleanOp_fifoPop cid c sh env rd fid sz hrd, hnext]
              refine ⟨hnqOf fun env => by
                  rw [hst env]
                  cases (sh.fifos.get fid).readable <;>
                    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩,
                fun hr env => by rw [hst env, hr]; rfl,
                fun rest hent env => ?_⟩
              have hpopNe : pops ≠ [] := hpre
              rcases pops with _ | ⟨v, vp⟩
              · exact absurd rfl hpopNe
              · have hrb : (sh.fifos.get fid).readable = true := by
                  simp [BioFifo.readable, hent]
                have hpk : (sh.fifos.get fid).peek = v := by
                  simp [BioFifo.peek, hent]
                exact ⟨_, by rw [hst env, hrb, hpk]; rfl, rfl, rfl⟩
            · simp only [hrd] at h
              cases h
          · rename_i fid
            by_cases hrs2 : isSReg rs2 = true
            · simp only [hrs2, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hEq1 := regToFifoId_eq hrf1
              subst hEq1
              have hst : ∀ env, stepCore cid c sh env =
                  if (sh.fifos.get fid).writable then
                    ({ c with pc := c.pc + BitVec.ofNat 32 sz },
                     { sh with fifos :=
                       sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs2)) },
                     .stepped)
                  else (c, sh, .blocked (.fifoFull fid)) := fun env => by
                rw [hStep env, stepCoreCleanOp_fifoPush cid c sh env fid rs2 sz hrs2, hnext]
              exact ⟨hnqOf fun env => by
                  rw [hst env]
                  cases (sh.fifos.get fid).writable <;>
                    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩,
                fun hw env => by rw [hst env, hw]; rfl,
                fun hw env => ⟨_, by rw [hst env, hw]; rfl, rfl, rfl⟩⟩
            · simp only [hrs2] at h
              cases h
    · have h1f : (rs1 == .x0) = false := reg_beq_false4 h1
      simp_ite [h1f] at h
      exact hBin .add rd rs1 rs2 hStep h
  case LUI rd ce =>
    cases ce <;> try (unfold opToMini4? at h; cases h)
    rename_i imm
    unfold opToMini4? at h
    by_cases hrd : isWritableSReg rd = true
    · simp only [hrd, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hst : ∀ env, stepCore cid c sh env =
          ({ setSReg c rd (evalImmOp4 c.pc .lui (getSReg c .x0) imm) with
            pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
        rw [hStep env, stepCoreCleanOp_sreg_imm cid c sh env .lui rd .x0 imm sz _ hpcEven ⟨rfl, rfl⟩
          hrd (by decide), hnext]
      refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
      simpa [vec4_set_get_same] using hst env
    · simp only [hrd] at h
      cases h
  case AUIPC rd ce =>
    cases ce <;> try (unfold opToMini4? at h; cases h)
    rename_i imm
    unfold opToMini4? at h
    by_cases hrd : isWritableSReg rd = true
    · simp only [hrd, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hst : ∀ env, stepCore cid c sh env =
          ({ setSReg c rd (evalImmOp4 c.pc .auipc (getSReg c .x0) imm) with
            pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
        rw [hStep env, stepCoreCleanOp_sreg_imm cid c sh env .auipc rd .x0 imm sz _ hpcEven
          ⟨rfl, rfl⟩ hrd (by decide), hnext]
      refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
      simpa [vec4_set_get_same] using hst env
    · simp only [hrd] at h
      cases h
  case LW rd ma =>
    rcases ma with ⟨base, ce⟩
    cases ce <;> try (unfold opToMini4? at h; cases h)
    rename_i ofs
    unfold opToMini4? at h
    by_cases hok : (isWritableSReg rd && isSReg base) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      have hst : ∀ env, stepCore cid c sh env =
          ({ setSReg c rd ((sh.imems.get cid).readWord
              ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)) with
            pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
        rw [hStep env, stepCoreCleanOp_sreg_lw cid c sh env rd base ofs sz hok.1 hok.2 hpre, hnext]
      refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
      simpa [vec4_set_get_same] using hst env
    · simp only [hok] at h
      cases h
  case SW rs2 ma =>
    rcases ma with ⟨base, ce⟩
    cases ce <;> try (unfold opToMini4? at h; cases h)
    rename_i ofs
    unfold opToMini4? at h
    by_cases hok : (isSReg rs2 && isSReg base) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      have hst : ∀ env, stepCore cid c sh env =
          ({ c with pc := c.pc + BitVec.ofNat 32 sz },
           { sh with imems := sh.imems.set cid ((sh.imems.get cid).writeWord
               ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10) (getSReg c rs2)) },
           .stepped) := fun env => by
        rw [hStep env, stepCoreCleanOp_sreg_sw cid c sh env rs2 base ofs sz hok.1 hok.2 hpre, hnext]
      exact ⟨hnqStep hst, fun env => ⟨_, _, hst env,
        imemAgreeOutside_writeWord (isCoreStackAddr_wordIdx_ge hpre) ((_ : BitVec 10).isLt) _,
        rfl, rfl⟩⟩
    · simp only [hok] at h
      cases h
  case ADDI rd rs1 ce =>
    cases ce <;> try (unfold opToMini4? at h; cases h)
    rename_i imm
    unfold opToMini4? at h
    by_cases himm0 : (imm == 0) = true
    · simp only [himm0, ↓reduceIte] at h
      have himm : imm = 0 := beq_iff_eq.mp himm0
      subst himm
      by_cases hnop : (rd == .x0 && rs1 == .x0) = true
      · simp only [hnop, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hnop
        have hrd0 := reg_beq_eq4 hnop.1
        have hrs0 := reg_beq_eq4 hnop.2
        subst hrd0 hrs0
        have hst : ∀ env, stepCore cid c sh env =
            ({ c with pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
          rw [hStep env, stepCoreCleanOp_nop cid c sh env sz, hnext]
        refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
        simpa [vec4_set_get_same] using hst env
      · simp_ite [hnop] at h
        cases hrf1 : regToFifoId? rd <;> cases hrf2 : regToFifoId? rs1 <;>
          simp only [hrf1, hrf2] at h <;> try cases h
        · by_cases hok : (isWritableSReg rd && isSReg rs1) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hok
            have hst : ∀ env, stepCore cid c sh env =
                ({ setSReg c rd (evalImmOp4 c.pc .addi (getSReg c rs1) 0) with
                  pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
              rw [hStep env, stepCoreCleanOp_sreg_imm cid c sh env .addi rd rs1 0 sz _ hpcEven rfl
                hok.1 hok.2, hnext]
            refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
            simpa [vec4_set_get_same] using hst env
          · simp only [hok] at h; cases h
        · rename_i fid
          by_cases hrd : isWritableSReg rd = true
          · simp only [hrd, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hEq2 := regToFifoId_eq hrf2
            subst hEq2
            have hst : ∀ env, stepCore cid c sh env =
                if (sh.fifos.get fid).readable then
                  ({ setSReg c rd (sh.fifos.get fid).peek with pc := c.pc + BitVec.ofNat 32 sz },
                   { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)
                else (c, sh, .blocked (.fifoEmpty fid)) := fun env => by
              rw [hStep env, stepCoreCleanOp_addi_fifoPop cid c sh env rd fid sz hrd, hnext]
            refine ⟨hnqOf fun env => by
                rw [hst env]
                cases (sh.fifos.get fid).readable <;>
                  exact ⟨(fun h => by cases h), (fun h => by cases h)⟩,
              fun hr env => by rw [hst env, hr]; rfl,
              fun rest hent env => ?_⟩
            have hpopNe : pops ≠ [] := hpre
            rcases pops with _ | ⟨v, vp⟩
            · exact absurd rfl hpopNe
            · have hrb : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
              have hpk : (sh.fifos.get fid).peek = v := by simp [BioFifo.peek, hent]
              exact ⟨_, by rw [hst env, hrb, hpk]; rfl, rfl, rfl⟩
          · simp only [hrd] at h; cases h
        · rename_i fid
          by_cases hrs0 : (rs1 == .x0) = true
          · simp only [hrs0, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hrs0' := reg_beq_eq4 hrs0
            subst hrs0'
            have hEq1 := regToFifoId_eq hrf1
            subst hEq1
            have hst : ∀ env, stepCore cid c sh env =
                if (sh.fifos.get fid).writable then
                  ({ c with pc := c.pc + BitVec.ofNat 32 sz },
                   { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push 0#32) }, .stepped)
                else (c, sh, .blocked (.fifoFull fid)) := fun env => by
              rw [hStep env, stepCoreCleanOp_fifoPushZero cid c sh env fid sz, hnext]
            exact ⟨hnqOf fun env => by
                rw [hst env]
                cases (sh.fifos.get fid).writable <;>
                  exact ⟨(fun h => by cases h), (fun h => by cases h)⟩,
              fun hw env => by rw [hst env, hw]; rfl,
              fun hw env => ⟨_, by rw [hst env, hw]; rfl, rfl, rfl⟩⟩
          · simp_ite [hrs0] at h
            by_cases hrs1 : isSReg rs1 = true
            · simp only [hrs1, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hEq1 := regToFifoId_eq hrf1
              subst hEq1
              have hst : ∀ env, stepCore cid c sh env =
                  if (sh.fifos.get fid).writable then
                    ({ c with pc := c.pc + BitVec.ofNat 32 sz },
                     { sh with fifos :=
                       sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs1)) },
                     .stepped)
                  else (c, sh, .blocked (.fifoFull fid)) := fun env => by
                rw [hStep env, stepCoreCleanOp_addi_fifoPush cid c sh env fid rs1 sz hrs1, hnext]
              exact ⟨hnqOf fun env => by
                  rw [hst env]
                  cases (sh.fifos.get fid).writable <;>
                    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩,
                fun hw env => by rw [hst env, hw]; rfl,
                fun hw env => ⟨_, by rw [hst env, hw]; rfl, rfl, rfl⟩⟩
            · simp only [hrs1] at h; cases h
    · simp_ite [himm0] at h
      by_cases hok : (isWritableSReg rd && isSReg rs1) = true
      · simp only [hok, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hok
        have hst : ∀ env, stepCore cid c sh env =
            ({ setSReg c rd (evalImmOp4 c.pc .addi (getSReg c rs1) imm) with
              pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
          rw [hStep env, stepCoreCleanOp_sreg_imm cid c sh env .addi rd rs1 imm sz _ hpcEven rfl
            hok.1 hok.2, hnext]
        refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
        simpa [vec4_set_get_same] using hst env
      · simp only [hok] at h
        cases h
  case XORI rd rs1 ce =>
    cases ce <;> try (unfold opToMini4? at h; cases h)
    rename_i imm
    unfold opToMini4? at h
    by_cases hok : (isWritableSReg rd && isSReg rs1) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      have hst : ∀ env, stepCore cid c sh env =
          ({ setSReg c rd (evalImmOp4 c.pc .xori (getSReg c rs1) imm) with
            pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
        rw [hStep env, stepCoreCleanOp_sreg_imm cid c sh env .xori rd rs1 imm sz _ hpcEven rfl
          hok.1 hok.2, hnext]
      refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
      simpa [vec4_set_get_same] using hst env
    · simp only [hok] at h
      cases h
  case ANDI rd rs1 ce =>
    cases ce <;> try (unfold opToMini4? at h; cases h)
    rename_i imm
    unfold opToMini4? at h
    by_cases hok : (isWritableSReg rd && isSReg rs1) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      have hst : ∀ env, stepCore cid c sh env =
          ({ setSReg c rd (evalImmOp4 c.pc .andi (getSReg c rs1) imm) with
            pc := c.pc + BitVec.ofNat 32 sz }, sh, .stepped) := fun env => by
        rw [hStep env, stepCoreCleanOp_sreg_imm cid c sh env .andi rd rs1 imm sz _ hpcEven rfl
          hok.1 hok.2, hnext]
      refine ⟨hnqStep hst, fun env => ⟨_, sh.imems.get cid, ?_, .refl _ _ _, rfl, rfl⟩⟩
      simpa [vec4_set_get_same] using hst env
    · simp only [hok] at h
      cases h
  case SLLI => exact hShift .slli _ _ _ _ hStep (fun _ => rfl) h
  case SRLI => exact hShift .srli _ _ _ _ hStep (fun _ => rfl) h
  case SRAI => exact hShift .srai _ _ _ _ hStep (fun _ => rfl) h
  case SUB => exact hBin .sub _ _ _ hStep h
  case SLL => exact hBin .sll _ _ _ hStep h
  case SLTU => exact hBin .sltu _ _ _ hStep h
  case XOR => exact hBin .xor _ _ _ hStep h
  case OR => exact hBin .or _ _ _ hStep h
  case AND => exact hBin .and _ _ _ hStep h
  case MUL => exact hBin .mul _ _ _ hStep h
  case MULH => exact hBin .mulh _ _ _ hStep h
  case MULHSU => exact hBin .mulhsu _ _ _ hStep h
  case MULHU => exact hBin .mulhu _ _ _ hStep h

private theorem execMini4_preserves_meta (cid : CoreId) (op : MiniOp4) (sz : Nat)
    (c : BioCoreState) (im : Imem) (pops : List W32)
    (hload : coreImemLoaded cid im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpre : Mini4Pre cid op c pops) :
    let (c', im', _, _) := execMini4 op sz c im pops
    coreImemLoaded cid im' ∧ imemAgreeOutside im im' (coreStackWord cid) 1024 ∧
    c'.trapped = false ∧ c'.pendingWb = none := by
  cases op with
  | bin _ rd _ _ | imm _ rd _ _ | lw rd _ _ | fifoPop rd _ =>
    refine ⟨hload, .refl _ _ _, ?_, ?_⟩
    · cases rd <;> exact hnt
    · cases rd <;> exact hnp
  | sw rs2 base ofs =>
    have hge := isCoreStackAddr_wordIdx_ge hpre
    have hag : imemAgreeOutside im
        (im.writeWord ((getSReg c base +
          ofs.toBitVec.setWidth 32).extractLsb' 2 10) (getSReg c rs2))
        (coreStackWord cid) 1024 :=
      imemAgreeOutside_writeWord hge ((_ : BitVec 10).isLt) (getSReg c rs2)
    exact ⟨coreImemLoaded_of_agreeOutside cid hload hag, hag, hnt, hnp⟩
  | nop | fifoPush _ _ | fifoPushZero _ | evSet _ | evClr _ =>
    exact ⟨hload, .refl _ _ _, hnt, hnp⟩

@[expose] public section

theorem coreIoExec_of_slBlock4 (cid : CoreId) (n pc0 : Nat) (ops : List (Nat × MiniOp4 × Nat))
    (c0 : BioCoreState) (im0 : Imem) (pops0 : List W32)
    (hdec : decodeSLBlock4 cid pc0 n = some ops)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc0)
    (hpre : SLBlock4Pre cid ops c0 im0 pops0) :
    let (c1, im1, _, ios) := evalSLBlock4 ops c0 im0 pops0
    CoreIoExec cid ios
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c1 ∧ im = im1) ∧
    coreImemLoaded cid im1 ∧ imemAgreeOutside im0 im1 (coreStackWord cid) 1024 ∧
    c1.trapped = false ∧ c1.pendingWb = none := by
  induction n generalizing pc0 ops c0 im0 pops0 with
  | zero =>
    unfold decodeSLBlock4 at hdec
    cases hdec
    exact ⟨.nil fun _ _ h => h, hload, .refl _ _ _, hnt, hnp⟩
  | succ k ih =>
    unfold decodeSLBlock4 at hdec
    cases hm : decodeMini4At cid pc0 with
    | none => rw [hm] at hdec; cases hdec
    | some p =>
      rcases p with ⟨op, sz⟩
      rw [hm] at hdec
      dsimp only at hdec
      cases hr : decodeSLBlock4 cid (pc0 + sz) k with
      | none => rw [hr] at hdec; cases hdec
      | some rest =>
        rw [hr] at hdec
        cases hdec
        unfold decodeMini4At at hm
        cases hbounds : (pc0 % 2 == 0 && pc0 < coreTextBytes cid &&
            (pc0 + 2 < coreTextBytes cid || (coreHwAt cid (pc0 / 2)).extractLsb' 0 2 != 3#2)) with
        | false =>
          rw [hbounds] at hm
          simp_ite at hm
          cases hm
        | true =>
          rw [hbounds] at hm
          simp only [↓reduceIte] at hm
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
            decide_eq_true_eq] at hbounds
          rcases hbounds with ⟨⟨heven, hlt⟩, h16⟩
          cases hd : coreDecodeAt cid pc0 with
          | none => rw [hd] at hm; cases hm
          | some d =>
            rw [hd] at hm
            dsimp only at hm
            cases hwfng : (bioWellFormedInstr d && noGpioDecoded d) with
            | false =>
              rw [hwfng] at hm
              simp_ite at hm
              cases hm
            | true =>
              rw [hwfng] at hm
              simp only [↓reduceIte] at hm
              simp only [Bool.and_eq_true] at hwfng
              cases hopm : opToMini4? d.instr.op with
              | none => rw [hopm] at hm; cases hm
              | some op' =>
                rw [hopm] at hm
                cases hm
                have hsz := bioDecode_size_2_or_4 hd
                rcases hpre with ⟨hpre1, hpreRest⟩
                rcases hev1 : execMini4 op d.size c0 im0 pops0 with ⟨c1, im1, pops1, io1⟩
                have hmeta1 := execMini4_preserves_meta cid op d.size c0 im0 pops0 hload hnt hnp
                  hpre1
                rw [hev1] at hmeta1 hpreRest
                have hpc1 : c1.pc = BitVec.ofNat 32 (pc0 + d.size) := by
                  have hpcOf : (execMini4 op d.size c0 im0 pops0).1.pc =
                      c0.pc + BitVec.ofNat 32 d.size := by cases op <;> rfl
                  rw [hev1] at hpcOf
                  rw [hpcOf, hpc]
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_add]
                have ⟨hrest, hload2, hag2, hnt2, hnp2⟩ :=
                  ih (pc0 + d.size) rest c1 im1 pops1 hr hmeta1.1 hmeta1.2.2.1 hmeta1.2.2.2 hpc1
                    hpreRest
                dsimp only [evalSLBlock4]
                rw [hev1]
                refine ⟨.step ?_ hrest, hload2, hmeta1.2.1.trans hag2, hnt2, hnp2⟩
                rintro c im sh ⟨hce, hime⟩ him
                rw [hime] at him
                rw [hce]
                have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
                    (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
                  rw [hpc, bioDecode_core cid (him ▸ hload) heven hlt h16, hd]
                have hStep : ∀ env : BioCoreEnv,
                    stepCore cid c0 sh env = stepCoreCleanOp cid c0 sh env d.instr.op d.size :=
                  fun env => stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwfng.1
                have hng := noGpioAccess_of_decoded hnt hnp hdecReal hwfng.2
                have hs1 := opToMini4_sound hopm cid c0 sh pops0 heven hsz hlt hpc hpre1 hStep
                rw [him, hev1] at hs1
                exact ⟨hpc, hnt, hs1.1, hng, hs1.2⟩

def checkJal4At (cid : CoreId) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc < coreTextBytes cid &&
  (pc + 2 < coreTextBytes cid || (coreHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isSReg rd &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && !d.ren1 && !d.ren2 &&
      (d.rd == if rd == .x0 then none else some rd) &&
      (match d.rd with | some r => noGpioReg r | none => true) && (d.size == sz) &&
      match d.instr.op with
      | .JAL rd' (.int64 ofs') => rd' == rd && ofs' == ofs
      | _ => false
  | none => false

def checkJalr4At (cid : CoreId) (pc : Nat) (rs1 : Reg) : Bool :=
  pc % 2 == 0 && pc < coreTextBytes cid &&
  (pc + 2 < coreTextBytes cid || (coreHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isSReg rs1 &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d &&
      match d.instr.op with
      | .JALR .x0 r1 (.int64 ofs') => r1 == rs1 && ofs' == 0
      | _ => false
  | none => false

def checkBranch4At (cid : CoreId) (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < coreTextBytes cid && isSReg rs1 && isSReg rs2 &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match kind, d.instr.op with
      | 0, .BEQ r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 1, .BNE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 2, .BLT r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _ + 3, .BGE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _, _ => false
  | none => false

def checkEvWait4At (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < coreTextBytes cid && isWritableSReg rd &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .ADD r .x0 s => r == rd && s == .x30
      | .ADDI r s (.int64 imm) => r == rd && s == .x30 && imm == 0
      | _ => false
  | none => false

def checkReadClk4At (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < coreTextBytes cid && isWritableSReg rd &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .ADD r .x0 s => r == rd && s == .x31
      | _ => false
  | none => false

def checkHalt4At (cid : CoreId) (pc : Nat) : Bool :=
  pc % 2 == 0 && pc < coreTextBytes cid &&
  (coreHwAt cid (pc / 2) == 0#16)

end

private theorem int64_add_setWidth32 (a : W32) (ofs : Int64) :
    (Int64.ofBitVec (a.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      a + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.zeroExtend]
  have ha := a.isLt
  have ho := ofs.toBitVec.isLt
  omega

private theorem stepCoreCleanOp_jal4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (ofs : Int64) (sz : Nat) (hrd : isSReg rd = true) :
    let pc32 := c.pc &&& ~~~1#32
    let link := (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32
    let tgt := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.JAL rd (.int64 ofs)) sz =
      ({ setSReg c rd link with pc := tgt }, sh, .stepped) := by
  have hcw := sreg_no_wb hrd sh env
  have hrb : checkArchReadBlock c sh (.JAL rd (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JAL rd (.int64 ofs)) = 0#4 from rfl,
    show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, setSReg,
      int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · have hrdW : isWritableSReg rd = true := by
      unfold isWritableSReg
      simp [bne, reg_beq_false4 h0, hrd]
    have hdw := sreg_applyDeviceWrite hrdW c sh
    simp_ite [reg_beq_false4 h0, Option.map_some, RegFile.get_set_same _ h0 _, hcw, hdw,
      int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_jalr4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs1 : Reg) (sz : Nat) (h1 : isSReg rs1 = true) :
    stepCoreCleanOp cid c sh env (.JALR .x0 rs1 (.int64 0)) sz =
      ({ c with pc := getSReg c rs1 &&& ~~~1#32 }, sh, .stepped) := by
  have hm := sreg_no_fifo h1
  have he := sreg_no_event h1
  have hrb : checkArchReadBlock c sh (.JALR .x0 rs1 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.JALR .x0 rs1 (.int64 0)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .JALR .x0 rs1 (.int64 0)) rfl h1
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, Config.bits, Xlen.bits, isFenceOp]
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, hg1,
    int64_setWidth32_zeroExtend, i64w4 0 0#32,
    BitVec.add_zero, bv32_mask_not1_idem]

private def branchOpOfKind (kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) : Operation :=
  match kind with
  | 0 => .BEQ rs1 rs2 (.int64 ofs)
  | 1 => .BNE rs1 rs2 (.int64 ofs)
  | 2 => .BLT rs1 rs2 (.int64 ofs)
  | _ + 3 => .BGE rs1 rs2 (.int64 ofs)

private theorem stepCoreCleanOp_branch4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) (op : Operation)
    (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true)
    (hop : op = branchOpOfKind kind rs1 rs2 ofs) :
    let pc32 := c.pc &&& ~~~1#32
    let taken : Bool := match kind with
      | 0 => getSReg c rs1 == getSReg c rs2
      | 1 => getSReg c rs1 != getSReg c rs2
      | 2 => (getSReg c rs1).slt (getSReg c rs2)
      | _ + 3 => !((getSReg c rs1).slt (getSReg c rs2))
    let tgt := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    let fall := (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env op sz = ({ c with pc :=
      if taken then tgt else fall }, sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1
  have he2 := sreg_no_event h2
  have hFinish : ∀ (op' : Operation) (hs : opSrcRegs op' = (some rs1, some rs2)),
      checkArchReadBlock c sh op' = none ∧ archFifoRdMask op' = 0#4 ∧
      (archEvalRegs cid c sh env op').get rs1 = getSReg c rs1 ∧
      (archEvalRegs cid c sh env op').get rs2 = getSReg c rs2 := fun op' hs =>
    ⟨by unfold checkArchReadBlock archFifoRdMask archEventRd; rw [hs]; simp only [hm1, hm2, he1,
      he2]; rfl,
     by unfold archFifoRdMask; rw [hs]; dsimp only; rw [hm1, hm2]; rfl,
     archEvalRegs_get_sreg_2 cid c sh env hs h1 h2⟩
  rcases kind with _ | _ | _ | k
  · subst hop
    obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BEQ rs1 rs2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchOpOfKind
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c rs1 == getSReg c rs2) <;>
      simp_ite [evalBioEffects, Option.map_none, int64_setWidth32_zeroExtend, int64_add_setWidth32,
        bv32_mask_not1_idem]
  · subst hop
    obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BNE rs1 rs2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchOpOfKind
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp, bne]
    simp only [hg1, hg2]
    cases (getSReg c rs1 == getSReg c rs2) <;>
      simp_ite [Bool.not_false, Bool.not_true, evalBioEffects, Option.map_none,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · subst hop
    obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BLT rs1 rs2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchOpOfKind
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c rs1).slt (getSReg c rs2) <;>
      simp_ite [evalBioEffects, Option.map_none, int64_setWidth32_zeroExtend, int64_add_setWidth32,
        bv32_mask_not1_idem]
  · subst hop
    obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BGE rs1 rs2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchOpOfKind
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c rs1).slt (getSReg c rs2) <;>
      simp_ite [Bool.not_false, Bool.not_true, evalBioEffects, Option.map_none,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]

private theorem op_add_x0_of_eq {op : Operation} {rd r2 : Reg}
    (h : (match op with | .ADD r .x0 s => r == rd && s == r2 | _ => false) = true) :
    op = .ADD rd .x0 r2 := by
  cases op <;> try cases h
  rename_i r s1 s2
  cases s1 <;> try cases h
  simp only [Bool.and_eq_true] at h
  rw [reg_beq_eq4 h.1, reg_beq_eq4 h.2]

public section

theorem coreIoExec_jal4_tgt (cid : CoreId) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat)
    (link tgt : W32) (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkJal4At cid pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { setSReg c0 rd link with pc := tgt } ∧ im = im0) := by
  unfold checkJal4At at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, hrd⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨⟨⟨⟨hwf, hr1⟩, hr2⟩, hrdMatch⟩, hrdNg⟩, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | JAL rd' ce =>
      rw [hop] at hopm
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hrdEq := reg_beq_eq4 hopm.1
        subst hrdEq
        have hofsEq : ofs' = ofs := hopm.2
        subst hofsEq
        have htb := coreTextBytes_lt_0x1000 cid
        refine CoreIoExec.single ?_
        rintro c im sh ⟨hce, hime⟩ him
        rw [hime] at him
        rw [hce]
        have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core cid (him ▸ hload) heven hlt h16, hd]
        have hpcE : c0.pc &&& ~~~1#32 = BitVec.ofNat 32 pc :=
          hpc ▸ bv32_even_and_not1 heven (by omega)
        have hsz24 := bioDecode_size_2_or_4 hd
        rw [hsz] at hsz24
        have hlinkE : ((c0.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = link := by
          rw [hpc, pc_next_even cid heven hsz24 hlt, hlink]
        have hst : ∀ env : BioCoreEnv,
            stepCore cid c0 sh env = ({ setSReg c0 rd' link with pc := tgt }, sh, .stepped) := by
          intro env
          rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hop, hsz,
            stepCoreCleanOp_jal4 cid c0 sh env rd' ofs' sz hrd, hlinkE, hpcE, htgt]
        refine ⟨hpc, hnt,
          noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
            (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
          (by
            unfold NoGpioAccess
            simp_ite [hnt, hnp, hdecReal]
            refine ⟨Or.inr ⟨by simpa using hr1, by simpa using hr2, rd', ofs', hop, ?_⟩, ?_⟩
            · cases h0 : (rd' == .x0) <;> cases hd' : d.rd <;>
                simp_ite [h0, hd'] at hrdMatch ⊢
              · cases hrdMatch
              · exact congrArg some (reg_beq_eq4 hrdMatch)
              · cases hrdMatch
            cases hrd' : d.rd with
            | none => trivial
            | some r =>
              rw [hrd'] at hrdNg
              unfold noGpioReg at hrdNg
              simp only [Bool.and_eq_true] at hrdNg
              exact ⟨reg_bne_ne4 hrdNg.1.1.1.1, reg_bne_ne4 hrdNg.1.1.1.2,
                reg_bne_ne4 hrdNg.1.1.2, reg_bne_ne4 hrdNg.1.2, reg_bne_ne4 hrdNg.2⟩),
          fun env => ⟨_, im0, ?_, by rw [him]; exact .refl _ _ _, rfl, rfl⟩⟩
        rw [hst env, ← him, vec4_set_get_same]
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem coreIoExec_jalr4 (cid : CoreId) (pc : Nat) (rs1 : Reg) (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkJalr4At cid pc rs1 = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with pc := getSReg c0 rs1 &&& ~~~1#32 } ∧ im = im0) := by
  unfold checkJalr4At at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, h1⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨⟨hwf, hng⟩, hopm⟩
    cases hop : d.instr.op with
    | JALR rd r1 ce =>
      rw [hop] at hopm
      cases rd <;> try cases hopm
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hr1 := reg_beq_eq4 hopm.1
        subst hr1
        have ho0 : ofs' = 0 := hopm.2
        subst ho0
        refine CoreIoExec.single ?_
        rintro c im sh ⟨hce, hime⟩ him
        rw [hime] at him
        rw [hce]
        have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core cid (him ▸ hload) heven hlt h16, hd]
        have hst : ∀ env : BioCoreEnv,
            stepCore cid c0 sh env =
              ({ c0 with pc := getSReg c0 r1 &&& ~~~1#32 }, sh, .stepped) := fun env => by
          rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hop,
            stepCoreCleanOp_jalr4 cid c0 sh env r1 d.size h1]
        refine ⟨hpc, hnt,
          noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
            (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
          noGpioAccess_of_decoded hnt hnp hdecReal hng,
          fun env => ⟨_, im0, ?_, by rw [him]; exact .refl _ _ _, rfl, rfl⟩⟩
        rw [hst env, ← him, vec4_set_get_same]
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem coreIoExec_branch4_tgt (cid : CoreId) (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64)
    (sz : Nat) (tgt fall : W32) (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkBranch4At cid pc kind rs1 rs2 ofs sz = true)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let taken : Bool := match kind with
      | 0 => getSReg c0 rs1 == getSReg c0 rs2
      | 1 => getSReg c0 rs1 != getSReg c0 rs2
      | 2 => (getSReg c0 rs1).slt (getSReg c0 rs2)
      | _ + 3 => !((getSReg c0 rs1).slt (getSReg c0 rs2))
    CoreIoExec cid [(BitVec.ofNat 32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with pc := if taken then tgt else fall } ∧ im = im0) := by
  unfold checkBranch4At at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h1⟩, h2⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hopm⟩
    have hsz24 := bioDecode_size_2_or_4 hd
    rw [hsz] at hsz24
    have htb := coreTextBytes_lt_0x1000 cid
    have hpcE : c0.pc &&& ~~~1#32 = BitVec.ofNat 32 pc :=
      hpc ▸ bv32_even_and_not1 heven (by omega)
    have hfallE : ((c0.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = fall := by
      rw [hpc, pc_next_even cid heven hsz24 (by omega), hfall]
    have hgo : d.instr.op = branchOpOfKind kind rs1 rs2 ofs →
        CoreIoExec cid [(BitVec.ofNat 32 pc, .pure)]
          (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = { c0 with pc := if (match kind with
            | 0 => getSReg c0 rs1 == getSReg c0 rs2
            | 1 => getSReg c0 rs1 != getSReg c0 rs2
            | 2 => (getSReg c0 rs1).slt (getSReg c0 rs2)
            | _ + 3 => !((getSReg c0 rs1).slt (getSReg c0 rs2))) then tgt else fall } ∧
            im = im0) := by
      intro hop
      refine CoreIoExec.single ?_
      rintro c im sh ⟨hce, hime⟩ him
      rw [hime] at him
      rw [hce]
      have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
        rw [hpc, bioDecode_core cid (him ▸ hload) heven (by omega) (.inl hlt), hd]
      have hst : ∀ env : BioCoreEnv,
          stepCore cid c0 sh env =
            ({ c0 with pc := if (match kind with
              | 0 => getSReg c0 rs1 == getSReg c0 rs2
              | 1 => getSReg c0 rs1 != getSReg c0 rs2
              | 2 => (getSReg c0 rs1).slt (getSReg c0 rs2)
              | _ + 3 => !((getSReg c0 rs1).slt (getSReg c0 rs2))) then tgt else fall },
             sh, .stepped) := fun env => by
        rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hsz,
          stepCoreCleanOp_branch4 cid c0 sh env kind rs1 rs2 ofs sz d.instr.op h1 h2 hop,
          hfallE, hpcE, htgt]
        rcases kind with _ | _ | _ | k <;> rfl
      refine ⟨hpc, hnt,
        noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
          (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
        noGpioAccess_of_decoded hnt hnp hdecReal hng,
        fun env => ⟨_, im0, ?_, by rw [him]; exact .refl _ _ _, rfl, rfl⟩⟩
      rw [hst env, ← him, vec4_set_get_same]
    rcases kind with _ | _ | _ | k
    · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i ce
      cases ce <;> try cases hopm
      simp only [Bool.and_eq_true, beq_iff_eq] at hopm
      rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2] at hop
      exact hgo hop
    · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i ce
      cases ce <;> try cases hopm
      simp only [Bool.and_eq_true, beq_iff_eq] at hopm
      rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2] at hop
      exact hgo hop
    · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i ce
      cases ce <;> try cases hopm
      simp only [Bool.and_eq_true, beq_iff_eq] at hopm
      rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2] at hop
      exact hgo hop
    · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i ce
      cases ce <;> try cases hopm
      simp only [Bool.and_eq_true, beq_iff_eq] at hopm
      rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2] at hop
      exact hgo hop

theorem coreIoExec_evWait4 (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) (nextPc : W32)
    (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkEvWait4At cid pc rd sz = true)
    (hnext : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = nextPc)
    (hmask : c0.eventMask ≠ 0#32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .evWait c0.eventMask)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => (∃ aggVal : W32, c = { setSReg c0 rd aggVal with pc := nextPc }) ∧
        im = im0) := by
  unfold checkEvWait4At at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, hrd⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hopm⟩
    have hsz24 := bioDecode_size_2_or_4 hd
    rw [hsz] at hsz24
    have hopEv : d.instr.op = .ADD rd .x0 .x30 ∨ d.instr.op = .ADDI rd .x30 (.int64 0) := by
      cases hop : d.instr.op with
      | ADD r1 r2 r3 =>
        rw [hop] at hopm
        cases r2 <;> try cases hopm
        simp only [Bool.and_eq_true] at hopm
        left
        rw [reg_beq_eq4 hopm.1, reg_beq_eq4 hopm.2]
      | ADDI r1 r2 ce =>
        rw [hop] at hopm
        cases ce <;> try cases hopm
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        right
        rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2]
      | _ => rw [hop] at hopm; cases hopm
    refine CoreIoExec.single ?_
    rintro c im sh ⟨hce, hime⟩ him
    rw [hime] at him
    rw [hce]
    have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_core cid (him ▸ hload) heven (by omega) (.inl hlt), hd]
    have hnextE : ((c0.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = nextPc := by
      rw [hpc, pc_next_even cid heven hsz24 (by omega), hnext]
    have hrd0 := wsreg_ne_x0 hrd
    have hrdne := wsreg_beq_x0_false hrd
    have hcw := sreg_no_wb (wsreg_isSReg hrd) sh
    have hdw := sreg_applyDeviceWrite hrd c0 sh
    have hst : ∀ env : BioCoreEnv,
        stepCore cid c0 sh env =
          if (c0.eventMask &&& sh.aggregatedEvents) == 0#32 then
            (c0, sh, .blocked .event)
          else
            ({ setSReg c0 rd sh.aggregatedEvents with pc := nextPc }, sh, .stepped) := by
      intro env
      rcases hopEv with hadd | haddi
      · rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hadd, hsz]
        unfold stepCoreCleanOp
        have hrb : checkArchReadBlock c0 sh (.ADD rd .x0 .x30) =
            if (c0.eventMask &&& sh.aggregatedEvents) == 0#32 then some .event else none := by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
          simp [bne_iff_ne, hmask, show (Reg.x30 == Reg.x30) = true from rfl]
        rw [hrb]
        cases hcond : ((c0.eventMask &&& sh.aggregatedEvents) == 0#32) with
        | true => simp only [↓reduceIte]
        | false =>
          simp_ite
          have ham : archFifoRdMask (.ADD rd .x0 .x30) = 0#4 := by
            unfold archFifoRdMask
            dsimp only [opSrcRegs]
            rfl
          rw [ham, show popMaskedFifos sh 0#4 = sh from rfl]
          unfold execBioDatapathOp
          dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
            isFenceOp]
          have hg0 : (archEvalRegs cid c0 sh env (.ADD rd .x0 .x30)).get .x0 = 0#32 := by
            dsimp only [archEvalRegs, opSrcRegs]
            simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x30 ≥ 16 by decide,
              ↓reduceIte]
            rw [RegFile.get_set_of_ne _ (by decide)]; rfl
          have hg30 : (archEvalRegs cid c0 sh env (.ADD rd .x0 .x30)).get .x30 =
              sh.aggregatedEvents := by
            dsimp only [archEvalRegs, opSrcRegs]
            simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x30 ≥ 16 by decide,
              ↓reduceIte]
            rw [RegFile.get_set_same _ (by decide)]; rfl
          simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg0, hg30,
            int64_setWidth32_zeroExtend, bv32_mask_not1_idem, BitVec.zero_add, hcw env, hdw]
          rw [hnextE]
      · rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, haddi, hsz]
        unfold stepCoreCleanOp
        have hrb : checkArchReadBlock c0 sh (.ADDI rd .x30 (.int64 0)) =
            if (c0.eventMask &&& sh.aggregatedEvents) == 0#32 then some .event else none := by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
          simp [bne_iff_ne, hmask, show (Reg.x30 == Reg.x30) = true from rfl]
        rw [hrb]
        cases hcond : ((c0.eventMask &&& sh.aggregatedEvents) == 0#32) with
        | true => simp only [↓reduceIte]
        | false =>
          simp_ite
          have ham : archFifoRdMask (.ADDI rd .x30 (.int64 0)) = 0#4 := by
            unfold archFifoRdMask
            dsimp only [opSrcRegs]
            rfl
          rw [ham, show popMaskedFifos sh 0#4 = sh from rfl]
          unfold execBioDatapathOp
          dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
            opArchRd, bioDestReg, isFenceOp]
          have hg30 : (archEvalRegs cid c0 sh env (.ADDI rd .x30 (.int64 0))).get .x30 =
              sh.aggregatedEvents := by
            dsimp only [archEvalRegs, opSrcRegs]
            simp only [show Reg.toNat .x30 ≥ 16 by decide, ↓reduceIte]
            rw [RegFile.get_set_same _ (by decide)]; rfl
          simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg30,
            int64_setWidth32_zeroExtend, i64w4 0 0#32, BitVec.add_zero, bv32_mask_not1_idem,
            hcw env, hdw]
          rw [hnextE]
    refine ⟨hpc, hnt,
      noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
        (by rw [hst]; cases (c0.eventMask &&& sh.aggregatedEvents == 0#32) <;> (intro h; cases h))
        (by rw [hst]; cases (c0.eventMask &&& sh.aggregatedEvents == 0#32) <;> (intro h; cases h)),
      noGpioAccess_of_decoded hnt hnp hdecReal hng,
      fun hz env => by rw [hst env, beq_iff_eq.mpr hz]; rfl,
      fun hnz env => ⟨_, by rw [hst env, beq_false_of_ne hnz]; rfl,
        ⟨sh.aggregatedEvents, rfl⟩, him⟩⟩

theorem coreIoExec_readClk4 (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) (nextPc : W32)
    (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkReadClk4At cid pc rd sz = true)
    (hnext : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = nextPc)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .readClk)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => (∃ clkVal : W32, c = { setSReg c0 rd clkVal with pc := nextPc }) ∧
        im = im0) := by
  unfold checkReadClk4At at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, hrd⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hopm⟩
    have hsz24 := bioDecode_size_2_or_4 hd
    rw [hsz] at hsz24
    have hadd : d.instr.op = .ADD rd .x0 .x31 := op_add_x0_of_eq hopm
    refine CoreIoExec.single ?_
    rintro c im sh ⟨hce, hime⟩ him
    rw [hime] at him
    rw [hce]
    have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_core cid (him ▸ hload) heven (by omega) (.inl hlt), hd]
    have hnextE : ((c0.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = nextPc := by
      rw [hpc, pc_next_even cid heven hsz24 (by omega), hnext]
    have hrd0 := wsreg_ne_x0 hrd
    have hrdne := wsreg_beq_x0_false hrd
    have hcw := sreg_no_wb (wsreg_isSReg hrd) sh
    have hdw := sreg_applyDeviceWrite hrd c0 sh
    have hst : ∀ env : BioCoreEnv,
        stepCore cid c0 sh env =
          ({ setSReg c0 rd (readBioReg cid c0 sh env .x31) with pc := nextPc }, sh, .stepped) := by
      intro env
      rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hadd, hsz]
      unfold stepCoreCleanOp
      have hrb : checkArchReadBlock c0 sh (.ADD rd .x0 .x31) = none := by
        unfold checkArchReadBlock archFifoRdMask archEventRd
        dsimp only [opSrcRegs]
        rfl
      have ham : archFifoRdMask (.ADD rd .x0 .x31) = 0#4 := by
        unfold archFifoRdMask
        dsimp only [opSrcRegs]
        rfl
      rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
        isFenceOp]
      have hg0 : (archEvalRegs cid c0 sh env (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
        dsimp only [archEvalRegs, opSrcRegs]
        simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide,
          ↓reduceIte]
        rw [RegFile.get_set_of_ne _ (by decide)]
        rfl
      have hg31 : (archEvalRegs cid c0 sh env (.ADD rd .x0 .x31)).get .x31 =
          readBioReg cid c0 sh env .x31 := by
        dsimp only [archEvalRegs, opSrcRegs]
        simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide,
          ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]
      simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg0, hg31,
        int64_setWidth32_zeroExtend, bv32_mask_not1_idem, BitVec.zero_add, hcw env, hdw]
      rw [hnextE]
    exact ⟨hpc, hnt,
      noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
        (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
      noGpioAccess_of_decoded hnt hnp hdecReal hng,
      fun env => ⟨_, hst env, ⟨readBioReg cid c0 sh env .x31, rfl⟩, him⟩⟩

theorem coreIoExec_fifoPush_to_any {cid : CoreId} {pc : W32} {fid : FifoId} {v : W32}
    {P Q : BioCoreState → Imem → Prop}
    (h : CoreIoExec cid [(pc, .fifoPush fid v)] P Q) :
    CoreIoExec cid [(pc, .fifoPushAny fid)] P Q := by
  cases h with
  | step hs hrest =>
    cases hrest with
    | nil hMQ =>
      exact CoreIoExec.single fun c im sh hp him =>
        let ⟨hpc, hnt, hnq, hng, hio⟩ := hs c im sh hp him
        ⟨hpc, hnt, hnq, hng, hio.1, fun hw env =>
          let ⟨c', hst, hm⟩ := hio.2 hw env
          ⟨c', v, hst, hMQ c' _ hm⟩⟩

theorem coreIoExec_halt4 (cid : CoreId) (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkHalt4At cid pc = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .halt)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with trapped := true } ∧ im = im0) := by
  unfold checkHalt4At at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨heven, hlt⟩, hhw0⟩
  refine CoreIoExec.single ?_
  rintro c im sh ⟨hce, hime⟩ him
  rw [hime] at him
  rw [hce]
  have hlo : bioFetchHalf cid sh (c0.pc &&& ~~~1#32) = 0#16 := by
    rw [hpc, bioFetchHalf_core cid (him ▸ hload) heven hlt, hhw0]
  have hdecNone : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = none := by
    rw [hlo]
    rfl
  have hst : ∀ env : BioCoreEnv,
      stepCore cid c0 sh env = ({ c0 with trapped := true }, sh, .trapped) := fun env => by
    unfold stepCore
    simp_ite [hnt, hnp, hdecNone]
  refine ⟨hpc, hnt,
    noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
      (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h), ?_,
    fun env => ⟨hst env, rfl, him⟩⟩
  unfold NoGpioAccess
  simp_ite [hnt, hnp, hdecNone]

theorem coreEndState_selfLoop (cid : CoreId) (hne0 : cid ≠ 0) (pc : Nat) (sz : Nat)
    (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkJal4At cid pc .x0 0 sz = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreEndState cid c0 im0 := by
  unfold CoreEndState
  simp only [hne0, ↓reduceIte]
  refine ⟨hnt, fun sh him => ?_⟩
  unfold checkJal4At at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, _⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨⟨⟨⟨hwf, hr1⟩, hr2⟩, hrdMatch⟩, hrdNg⟩, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | JAL rd' ce =>
      rw [hop] at hopm
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hrdEq := reg_beq_eq4 hopm.1
        subst hrdEq
        have hofsEq : ofs' = 0 := hopm.2
        subst hofsEq
        have htb := coreTextBytes_lt_0x1000 cid
        have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core cid (him ▸ hload) heven hlt h16, hd]
        have hpcE : c0.pc &&& ~~~1#32 = c0.pc := hpc ▸ bv32_even_and_not1 heven (by omega)
        have hst : ∀ env : BioCoreEnv, stepCore cid c0 sh env = (c0, sh, .stepped) := fun env => by
          rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hop, hsz,
            stepCoreCleanOp_jal4 cid c0 sh env .x0 0 sz (by decide)]
          simp only [setSReg, hpcE, i64w4 0 0#32,
            BitVec.add_zero]
        exact ⟨noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
            (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
          (by
            unfold NoGpioAccess
            simp_ite [hnt, hnp, hdecReal]
            refine ⟨Or.inr ⟨by simpa using hr1, by simpa using hr2, .x0, 0, hop, ?_⟩, ?_⟩
            · cases hd' : d.rd <;>
                simp only [hd', show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte] at hrdMatch ⊢
              cases hrdMatch
            cases hrd' : d.rd with
            | none => trivial
            | some r =>
              rw [hrd'] at hrdNg
              unfold noGpioReg at hrdNg
              simp only [Bool.and_eq_true] at hrdNg
              exact ⟨reg_bne_ne4 hrdNg.1.1.1.1, reg_bne_ne4 hrdNg.1.1.1.2,
                reg_bne_ne4 hrdNg.1.1.2, reg_bne_ne4 hrdNg.1.2, reg_bne_ne4 hrdNg.2⟩), hst⟩
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem readWord_writeWord_ite (im : Imem) (i j : BitVec 10) (v : W32) :
    (im.writeWord i v).readWord j = if j == i then v else im.readWord j := by
  by_cases h : j = i
  · subst h; simp [WordMem.readWord, WordMem.writeWord]
  · simp [beq_false_of_ne h, WordMem.readWord, WordMem.writeWord, List.lookup]

/-! ## 5. Shared Assembly Helpers & Tactic Macros (Deduplicated Across All 4Bio Cores) -/

theorem bv32_add_ofNat4 (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem isCoreStackAddr_ofs4 (cid : CoreId) (base : W32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega⟩

theorem isLocalWordAddr_ofs4 (base : W32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

theorem bv32_idx_ofs4 (base : W32) (k : Nat)
    (hhi : base.toNat + 4 * k + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  have htoNat : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.extractLsb'_toNat, htoNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv32_idx_zero4 (base : W32) (hhi : base.toNat + 4 ≤ 0x1000) :
    (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

theorem bv32_sub_frame4 (sp : W32) (fs : Nat) (negFs : W32)
    (hfs : fs ≤ sp.toNat) (hsp : sp.toNat ≤ 0x1000)
    (hneg : negFs + BitVec.ofNat 32 fs = 0#32) :
    (sp + negFs).toNat = sp.toNat - fs ∧ (sp + negFs) + BitVec.ofNat 32 fs = sp := by
  have hadd : (sp + negFs) + BitVec.ofNat 32 fs = sp := by
    rw [BitVec.add_assoc, hneg, BitVec.add_zero]
  have hsub : sp + negFs = BitVec.ofNat 32 (sp.toNat - fs) := by
    have h1 : BitVec.ofNat 32 (sp.toNat - fs) + BitVec.ofNat 32 fs = sp := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 := congrArg (· + negFs) h1
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 32 fs), hneg, BitVec.add_zero] at h2
    exact h2.symm
  exact ⟨by rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hadd⟩

theorem imemAgreeOutside_mono4 {im0 im1 : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (h : imemAgreeOutside im0 im1 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    imemAgreeOutside im0 im1 lo2 hi2 :=
  fun idx hidx => h idx (by
    rcases hidx with h1 | h2
    · exact .inl (by omega)
    · exact .inr (by omega))

macro "dsimp_sl4" "[" xs:term,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp only [$[$xs:term],*, evalSLBlock4, SLBlock4Pre, Mini4Pre, execMini4,
    evalImmOp4, evalBinOp4, setSReg, getSReg, BioRegs.set, BioRegs.get, List.headD,
    List.tail] $[$loc]?)

macro "dsimp_sl4" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp only [evalSLBlock4, SLBlock4Pre, Mini4Pre, execMini4,
    evalImmOp4, evalBinOp4, setSReg, getSReg, BioRegs.set, BioRegs.get, List.headD,
    List.tail] $[$loc]?)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
