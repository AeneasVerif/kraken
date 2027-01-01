/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import Kraken.RISCV.Regs
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open Kraken.RISCV

@[expose] public section

theorem i64w3 (n : Int64) (v : W32) (h : n.toBitVec.setWidth 32 = v := by rfl) :
    n.toBitVec.setWidth 32 = v := h

theorem i64n3 (n : Int64) (k : Nat) (h : n.toBitVec.toNat = k := by rfl) :
    n.toBitVec.toNat = k := h

/-! ## 1. Extended Straight-Line Micro-Operations (`MiniOp3`) & Decoder -/

inductive ImmOp3 where
  | addi | andi | ori | xori | slli | srli | srai | lui
  deriving DecidableEq, Repr

inductive MiniOp3 where
  | nop
  | bin (op : BinOp) (rd rs1 rs2 : Reg)
  | imm (op : ImmOp3) (rd rs1 : Reg) (v : Int64)
  | lw (rd base : Reg) (ofs : Int64)
  | sw (rs2 base : Reg) (ofs : Int64)
  | fifoPush (fid : FifoId) (rs : Reg)
  | fifoPushZero (fid : FifoId)
  | fifoPop (rd : Reg) (fid : FifoId)
  | evSet (rs : Reg)
  | evClr (rs : Reg)
  | evWait (rd : Reg)
  | clkRd (rd : Reg)
  deriving DecidableEq, Repr

def evalImmOp3 : ImmOp3 → W32 → Int64 → W32
  | .addi, a, v => a + v.toBitVec.setWidth 32
  | .andi, a, v => a &&& v.toBitVec.setWidth 32
  | .ori,  a, v => a ||| v.toBitVec.setWidth 32
  | .xori, a, v => a ^^^ v.toBitVec.setWidth 32
  | .slli, a, v => a <<< v.toBitVec.toNat
  | .srli, a, v => a.ushiftRight v.toBitVec.toNat
  | .srai, a, v => a.sshiftRight v.toBitVec.toNat
  | .lui,  _, v => (v.toBitVec.setWidth 32) <<< 12

def opToMini3? : Operation → Option MiniOp3
  | .ADD rd rs1 rs2 =>
    if rs1 == .x0 then
      if rd == .x28 && isSReg rs2 then some (.evSet rs2)
      else if rd == .x29 && isSReg rs2 then some (.evClr rs2)
      else if rs2 == .x30 && isWritableSReg rd then some (.evWait rd)
      else if rs2 == .x31 && isWritableSReg rd then some (.clkRd rd)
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

def CoreImg.decodeMiniAt (ci : CoreImg) (pc : Nat) : Option (MiniOp3 × Nat) :=
  if pc % 2 == 0 && pc < ci.textBytes &&
      (pc + 2 < ci.textBytes || (ci.hwAt (pc / 2)).extractLsb' 0 2 != 3#2) then
    match ci.decodeAt pc with
    | some d =>
      if bioWellFormedInstr d then
        match opToMini3? d.instr.op with
        | some op => some (op, d.size)
        | none => none
      else none
    | none => none
  else none

def CoreImg.decodeSLBlock (ci : CoreImg) : Nat → Nat → Option (List (Nat × MiniOp3 × Nat))
  | _, 0 => some []
  | pc, n + 1 =>
    match ci.decodeMiniAt pc with
    | none => none
    | some (op, sz) =>
      match ci.decodeSLBlock (pc + sz) n with
      | none => none
      | some rest => some ((pc, op, sz) :: rest)

def MiniPre3 (ci : CoreImg) (op : MiniOp3) (c : BioCoreState) (inVals : List W32) : Prop :=
  match op with
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .fifoPush _ _ | .fifoPushZero _
  | .evSet _ | .evClr _ => True
  | .lw _ base ofs => isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)
  | .sw _ base ofs => ci.isStackAddr (getSReg c base + ofs.toBitVec.setWidth 32)
  | .fifoPop _ _ | .clkRd _ => inVals ≠ []
  | .evWait _ => inVals ≠ [] ∧ c.eventMask ≠ 0#32

def execMini3 (cid : CoreId) (op : MiniOp3) (sz : Nat)
    (c : BioCoreState) (im : Imem) (inVals : List W32) :
    BioCoreState × Imem × List W32 × CommEvent :=
  let nextPc := c.pc + BitVec.ofNat 32 sz
  match op with
  | .nop => ({ c with pc := nextPc }, im, inVals, .local)
  | .bin bop rd rs1 rs2 =>
    ({ setSReg c rd (evalBinOp bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
     im, inVals, .local)
  | .imm iop rd rs1 v =>
    ({ setSReg c rd (evalImmOp3 iop (getSReg c rs1) v) with pc := nextPc },
     im, inVals, .local)
  | .lw rd base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := im.readWord (addr.extractLsb' 2 10)
    ({ setSReg c rd v with pc := nextPc }, im, inVals, .local)
  | .sw rs2 base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := im.writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    ({ c with pc := nextPc }, im', inVals, .local)
  | .fifoPush fid rs =>
    ({ c with pc := nextPc }, im, inVals, .push fid (getSReg c rs))
  | .fifoPushZero fid =>
    ({ c with pc := nextPc }, im, inVals, .push fid 0#32)
  | .fifoPop rd fid =>
    let v := inVals.headD 0#32
    ({ setSReg c rd v with pc := nextPc }, im, inVals.tail, .pop fid v)
  | .evSet rs =>
    ({ c with pc := nextPc }, im, inVals, .setEv ((getSReg c rs).extractLsb' 0 24))
  | .evClr rs =>
    ({ c with pc := nextPc }, im, inVals, .clrEv ((getSReg c rs).extractLsb' 0 24))
  | .evWait rd =>
    let obs := inVals.headD 0#32
    ({ setSReg c rd obs with pc := nextPc }, im, inVals.tail, .waitEv c.eventMask obs)
  | .clkRd rd =>
    let raw := inVals.headD 0#32
    let clk := raw.extractLsb' 0 30
    let val := (BitVec.ofNat 2 cid.val) ++ clk
    ({ setSReg c rd val with pc := nextPc }, im, inVals.tail, .readClk clk)

def SLBlockPre3 (ci : CoreImg) (cid : CoreId) :
    List (Nat × MiniOp3 × Nat) → BioCoreState → Imem → List W32 → Prop
  | [], _, _, _ => True
  | (_, op, sz) :: rest, c, im, inVals =>
    let (c', im', inVals', _) := execMini3 cid op sz c im inVals
    MiniPre3 ci op c inVals ∧ SLBlockPre3 ci cid rest c' im' inVals'

def evalSLBlock3 (cid : CoreId) :
    List (Nat × MiniOp3 × Nat) → BioCoreState → Imem → List W32 →
    BioCoreState × Imem × List W32 × List (W32 × CommEvent)
  | [], c, im, inVals => (c, im, inVals, [])
  | (pc, op, sz) :: rest, c, im, inVals =>
    let (c1, im1, inVals1, ev) := execMini3 cid op sz c im inVals
    let (c2, im2, inVals2, evs) := evalSLBlock3 cid rest c1 im1 inVals1
    (c2, im2, inVals2, (BitVec.ofNat 32 pc, ev) :: evs)

/-! ## 2. Private `cid`-Parametric `stepCoreCleanOp` Helpers -/

private theorem bv32_mask_not1_idem3 (x : W32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases (~~~1#32).getLsbD i <;> rfl

private theorem pc_next_even3 (ci : CoreImg) {pc sz : Nat} (heven : pc % 2 = 0)
    (hsz : sz = 2 ∨ sz = 4) (hlt : pc < ci.textBytes) :
    ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 sz := by
  have hTB := ci.hTextBytes; have hStk := ci.hStackGe; have hLe := ci.hStackLe; have hW := ci.hWords
  rw [bv32_even_and_not1 heven (by omega)]
  have hadd : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [hadd]
  exact bv32_even_and_not1 (by rcases hsz with rfl | rfl <;> omega)
    (by rcases hsz with rfl | rfl <;> omega)

private theorem int64_setWidth32_zext3 (a : W32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem sreg_no_fifo3 {r : Reg} (hr : isSReg r = true) : fifoMaskOfReg r = 0#4 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_no_event3 {r : Reg} (hr : isSReg r = true) :
    (some r == some .x30) = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_no_wb3 {r : Reg} (hr : isSReg r = true) (sh : BioSharedState)
    (env : BioCoreEnv) : checkWriteBlock sh env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_applyDeviceWrite3 {r : Reg} (hr : isWritableSReg r = true)
    (c : BioCoreState) (sh : BioSharedState) (v : W32) :
    applyDeviceWrite c sh r v = (setSReg c r v, sh) := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem wsreg_ne_x0_3 {r : Reg} (hr : isWritableSReg r = true) : r ≠ .x0 := by
  cases r <;> first | exact absurd hr (by decide) | decide

private theorem wsreg_beq_x0_false3 {r : Reg} (hr : isWritableSReg r = true) :
    (r == .x0) = false := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem wsreg_isSReg3 {r : Reg} (hr : isWritableSReg r = true) : isSReg r = true := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem reg_beq_eq3 {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem regToFifoId?_some_eq3 {r : Reg} {fid : FifoId} (h : regToFifoId? r = some fid) :
    r = fifoReg fid := by
  cases r <;> cases h <;> rfl

private theorem bioDecode_size_2_or_4_3 {lo : BitVec 16} {full : W32} {d : DecodedBioInstr}
    (h : bioDecode lo full = some d) : d.size = 2 ∨ d.size = 4 := by
  unfold bioDecode at h
  cases h3 : (lo.extractLsb' 0 2 == 3#2) <;> simp_ite [h3] at h
  · cases h16 : decode16 .RV32 lo with
    | none => rw [h16] at h; cases h
    | some _ => rw [h16] at h; dsimp only at h; split at h <;> cases h; exact .inl rfl
  · cases h32 : decode32 .RV32 full with
    | none => rw [h32] at h; cases h
    | some _ => rw [h32] at h; dsimp only at h; split at h <;> cases h; exact .inr rfl

private theorem set_sreg_get_same3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {r : Reg} (hr : isSReg r = true) :
    (if r.toNat ≥ 16 then c.regs.toRegFile.set r (readBioReg cid c sh env r)
      else c.regs.toRegFile).get r = getSReg c r := by
  cases r <;> first
    | exact absurd hr (by decide)
    | rfl
    | (dsimp only [Reg.toNat]; rw [if_pos (by decide), RegFile.get_set_same _ (by decide)]; rfl)

private theorem toRegFile_get_sreg_lt16_3 (c : BioCoreState) {r : Reg} (h : r.toNat < 16) :
    c.regs.toRegFile.get r = getSReg c r := by
  cases r <;> first | rfl | exact absurd h (by decide)

private theorem archEvalRegs_get_sreg_1_3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {op : Operation} {r1 : Reg} (hs : opSrcRegs op = (some r1, none))
    (h1 : isSReg r1 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  exact set_sreg_get_same3 cid c sh env h1

private theorem archEvalRegs_get_sreg_2_3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {op : Operation} {r1 r2 : Reg} (hs : opSrcRegs op = (some r1, some r2))
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 ∧
    (archEvalRegs cid c sh env op).get r2 = getSReg c r2 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  have hge_ne0 : ∀ r : Reg, r.toNat ≥ 16 → r ≠ .x0 :=
    fun r h h0 => by subst h0; exact absurd h (by decide)
  have hge_read : ∀ r : Reg, isSReg r = true → r.toNat ≥ 16 →
      readBioReg cid c sh env r = getSReg c r := fun r hr hge => by
    cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hge (by decide)
  constructor
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      by_cases heq : r1 = r2
      · subst heq; rw [RegFile.get_set_same _ (hge_ne0 r1 h2ge)]; exact hge_read r1 h1 h2ge
      · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]; exact set_sreg_get_same3 cid c sh env h1
    · simp only [h2ge, ↓reduceIte]; exact set_sreg_get_same3 cid c sh env h1
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      rw [RegFile.get_set_same _ (hge_ne0 r2 h2ge)]; exact hge_read r2 h2 h2ge
    · simp only [h2ge, ↓reduceIte]
      have hr2_16 : r2.toNat < 16 := by omega
      by_cases h1ge : r1.toNat ≥ 16
      · simp only [h1ge, ↓reduceIte]
        have hne : r1 ≠ r2 := fun h => by subst h; omega
        rw [RegFile.get_set_of_ne _ hne, toRegFile_get_sreg_lt16_3 c hr2_16]
      · simp only [h1ge, ↓reduceIte]; exact toRegFile_get_sreg_lt16_3 c hr2_16

private theorem sreg_not_volatile {r : Reg} (hr : isSReg r = true) :
    isVolatileOrSideEffectReg r = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private def mkBinOp3 : BinOp → Reg → Reg → Reg → Operation
  | .add, rd, r1, r2 => .ADD rd r1 r2
  | .sub, rd, r1, r2 => .SUB rd r1 r2
  | .xor, rd, r1, r2 => .XOR rd r1 r2
  | .and, rd, r1, r2 => .AND rd r1 r2
  | .or,  rd, r1, r2 => .OR rd r1 r2
  | .sltu, rd, r1, r2 => .SLTU rd r1 r2
  | .mul, rd, r1, r2 => .MUL rd r1 r2
  | .mulh, rd, r1, r2 => .MULH rd r1 r2
  | .mulhsu, rd, r1, r2 => .MULHSU rd r1 r2
  | .mulhu, rd, r1, r2 => .MULHU rd r1 r2

private theorem stepCoreCleanOp_bin3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (bop : BinOp) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (mkBinOp3 bop rd rs1 rs2) sz =
      ({ setSReg c rd (evalBinOp bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo3 h1; have hm2 := sreg_no_fifo3 h2
  have he1 := sreg_no_event3 h1; have he2 := sreg_no_event3 h2
  have hcw := sreg_no_wb3 (wsreg_isSReg3 hrd) sh env
  have hdw := sreg_applyDeviceWrite3 hrd c sh
  have hrd0 := wsreg_ne_x0_3 hrd; have hrdne := wsreg_beq_x0_false3 hrd
  have hs : opSrcRegs (mkBinOp3 bop rd rs1 rs2) = (some rs1, some rs2) := by cases bop <;> rfl
  have hrb : checkArchReadBlock c sh (mkBinOp3 bop rd rs1 rs2) = none := by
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
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2_3 cid c sh env hs h1 h2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  cases bop <;> (
    unfold mkBinOp3 at hg1 hg2 ⊢
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.hasM, Config.rv32imc, evalBinOp, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hg1, hg2, hcw, hdw,
      int64_setWidth32_zext3, bv32_mask_not1_idem3]
  )

private theorem sh_ofNat_toNat_eq3 {sh : Nat} (hsh : sh < 32) :
    (Int64.ofNat sh).toBitVec.toNat = sh := by
  grind [Int64.ofNat]

private theorem stepCoreCleanOp_imm3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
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
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env op sz =
      ({ setSReg c rd (evalImmOp3 iop (getSReg c rs1) v) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo3 h1; have he1 := sreg_no_event3 h1
  have hcw := sreg_no_wb3 (wsreg_isSReg3 hrd) sh env
  have hdw := sreg_applyDeviceWrite3 hrd c sh
  have hrd0 := wsreg_ne_x0_3 hrd; have hrdne := wsreg_beq_x0_false3 hrd
  cases iop with
  | addi | andi | ori | xori =>
    subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh _ = none by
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
    rw [show (archEvalRegs cid c sh env _).get rs1 = getSReg c rs1 by
          unfold archEvalRegs; dsimp only [opSrcRegs]; exact set_sreg_get_same3 cid c sh env h1]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hcw, hdw,
      int64_setWidth32_zext3, bv32_mask_not1_idem3]
  | slli | srli | srai =>
    rcases hop with ⟨n, hn, rfl, rfl⟩
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh _ = none by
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
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq3 hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    rw [show (archEvalRegs cid c sh env _).get rs1 = getSReg c rs1 by
          unfold archEvalRegs; dsimp only [opSrcRegs]; exact set_sreg_get_same3 cid c sh env h1]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, hcw, hdw,
      int64_setWidth32_zext3, bv32_mask_not1_idem3]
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
      ConstExpr.interp!, Config.bits, Xlen.bits, evalImmOp3, isFenceOp]
    simp_ite [hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw,
      hdw, int64_setWidth32_zext3, bv32_mask_not1_idem3]

private theorem stepCoreCleanOp_nop3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sz : Nat) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADDI .x0 .x0 (.int64 0)) sz =
      ({ c with pc := nextPc }, sh, .stepped) := by
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock c sh (.ADDI .x0 .x0 (.int64 0)) = none from rfl,
      show archFifoRdMask (.ADDI .x0 .x0 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, isFenceOp]
  simp only [int64_setWidth32_zext3, bv32_mask_not1_idem3]
  rfl

private theorem isAligned_W32_of_mod4_3 {a : W32} (hm : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

private theorem mem_loadInt_empty_4_3 (addr : W32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEffects_require_r3 {cid : CoreId} {sh : BioSharedState} {addr : W32}
    {k} : evalBioEffects cid sh (Kraken.require_access require_read_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem evalBioEffects_require_w3 {cid : CoreId} {sh : BioSharedState} {addr : W32}
    {k} : evalBioEffects cid sh (Kraken.require_access require_write_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem stepCoreCleanOp_lw3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd base : Reg) (ofs : Int64) (sz : Nat)
    (hrd : isWritableSReg rd = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    stepCoreCleanOp cid c sh env (.LW rd ⟨base, .int64 ofs⟩) sz =
      ({ setSReg c rd ((sh.imems.get cid).readWord (addr.extractLsb' 2 10)) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo3 hb; have he1 := sreg_no_event3 hb
  have hcw := sreg_no_wb3 (wsreg_isSReg3 hrd) sh env
  have hdw := sreg_applyDeviceWrite3 hrd c sh
  have hrd0 := wsreg_ne_x0_3 hrd; have hrdne := wsreg_beq_x0_false3 hrd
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
  have hg1 := archEvalRegs_get_sreg_1_3 cid c sh env (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
  have hal := isAligned_W32_of_mod4_3 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
    MachineData.load, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, isFenceOp]
  simp_ite [hg1, hal, Bool.not_true]
  rw [evalBioEffects_require_r3, mem_loadInt_empty_4_3]
  dsimp only [evalBioEffects, MachineData.setReg]
  simp_ite [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl, BitVec.setWidth_eq,
    ofBytes_toBytes_32, BitVec.signExtend_eq, hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _,
    bioReadWord32_of_local_cid cid hloc.1, hcw, hdw, int64_setWidth32_zext3, bv32_mask_not1_idem3]

private theorem stepCoreCleanOp_sw3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs2 base : Reg) (ofs : Int64) (sz : Nat)
    (h2 : isSReg rs2 = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := (sh.imems.get cid).writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    stepCoreCleanOp cid c sh env (.SW rs2 ⟨base, .int64 ofs⟩) sz =
      ({ c with pc := nextPc }, { sh with imems := sh.imems.set cid im' }, .stepped) := by
  have hm1 := sreg_no_fifo3 hb; have hm2 := sreg_no_fifo3 h2
  have he1 := sreg_no_event3 hb; have he2 := sreg_no_event3 h2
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
  have ⟨hgb, hg2⟩ :=
    archEvalRegs_get_sreg_2_3 cid c sh env (op := .SW rs2 ⟨base, .int64 ofs⟩) rfl hb h2
  have hal := isAligned_W32_of_mod4_3 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.SW rs2 ⟨base, .int64 ofs⟩) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
    MachineData.store, evalBioEffects, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits]
  simp_ite [hgb, hg2, hal, Bool.not_true]
  rw [evalBioEffects_require_w3, mem_loadInt_empty_4_3]
  dsimp only [evalBioEffects]
  rw [Int.toBytes_length]
  simp_ite [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl, ofBytes_toBytes_32,
    BitVec.setWidth_eq, bioWriteWord32_of_local_cid cid sh hloc.1, int64_setWidth32_zext3,
    bv32_mask_not1_idem3]

private theorem fifo_checkWriteBlock_none3 (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId)
    (hw : (sh.fifos.get fid).writable = true) :
    checkWriteBlock sh env (fifoReg fid) = none := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [fifoReg, checkWriteBlock, hw]; rfl

private theorem fifo_checkWriteBlock_full3 (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId)
    (hw : (sh.fifos.get fid).writable = false) :
    checkWriteBlock sh env (fifoReg fid) = some (.fifoFull fid) := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [fifoReg, checkWriteBlock, hw]; rfl

private theorem fifo_applyDeviceWrite3 (c : BioCoreState) (sh : BioSharedState) (fid : FifoId)
    (w : W32) :
    applyDeviceWrite c sh (fifoReg fid) w =
      (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w) }) := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem fifoReg_ne_x0_3 (fid : FifoId) : fifoReg fid ≠ .x0 := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => intro h; cases h

private theorem fifoReg_beq_x0_3 (fid : FifoId) : (fifoReg fid == .x0) = false := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem stepCoreCleanOp_fifoPush3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).writable = false →
      stepCoreCleanOp cid c sh env (.ADD (fifoReg fid) .x0 rs) sz =
        (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      stepCoreCleanOp cid c sh env (.ADD (fifoReg fid) .x0 rs) sz =
        ({ c with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs)) },
         .stepped)) := by
  have hm := sreg_no_fifo3 hrs; have he := sreg_no_event3 hrs; have hv := sreg_not_volatile hrs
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
  have ⟨hg0, hgrs⟩ :=
    archEvalRegs_get_sreg_2_3 cid c sh env (op := .ADD (fifoReg fid) .x0 rs) rfl rfl hrs
  have hrd0 := fifoReg_ne_x0_3 fid; have hrdne := fifoReg_beq_x0_3 fid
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
    simp_ite [hrdne, Option.map_some, show isFenceOp (.ADD (fifoReg fid) .x0 rs) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add,
      fifo_checkWriteBlock_full3 sh env fid hnw, hse]
  · intro hw
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp_ite [hrdne, Option.map_some, show isFenceOp (.ADD (fifoReg fid) .x0 rs) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add,
      fifo_checkWriteBlock_none3 sh env fid hw, fifo_applyDeviceWrite3, int64_setWidth32_zext3,
      bv32_mask_not1_idem3]

private theorem stepCoreCleanOp_fifoPushZero3 (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (sz : Nat) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).writable = false →
      stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) .x0 (.int64 0)) sz =
        (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) .x0 (.int64 0)) sz =
        ({ c with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push 0#32) }, .stepped)) := by
  have hrb : checkArchReadBlock c sh (.ADDI (fifoReg fid) .x0 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    rfl
  have hrd0 := fifoReg_ne_x0_3 fid; have hrdne := fifoReg_beq_x0_3 fid
  have hg0 : (archEvalRegs cid c sh env (.ADDI (fifoReg fid) .x0 (.int64 0))).get .x0 = 0#32 := by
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
    simp_ite [hrdne, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) .x0 (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hg0, BitVec.zero_add,
      fifo_checkWriteBlock_full3 sh env fid hnw, hse]
  · intro hw
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.ADDI (fifoReg fid) .x0 (.int64 0)) = 0#4 from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp_ite [hrdne, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) .x0 (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hg0, BitVec.zero_add,
      fifo_checkWriteBlock_none3 sh env fid hw, fifo_applyDeviceWrite3, int64_setWidth32_zext3,
      bv32_mask_not1_idem3]
    rfl

private theorem stepCoreCleanOp_fifoPop3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat) (hrd : isWritableSReg rd = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).readable = false →
      stepCoreCleanOp cid c sh env (.ADD rd .x0 (fifoReg fid)) sz =
        (c, sh, .blocked (.fifoEmpty fid))) ∧
    (∀ val rest, (sh.fifos.get fid).entries = val :: rest →
      stepCoreCleanOp cid c sh env (.ADD rd .x0 (fifoReg fid)) sz =
        ({ setSReg c rd val with pc := nextPc },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 },
         .stepped)) := by
  have hrd0 := wsreg_ne_x0_3 hrd; have hrdne := wsreg_beq_x0_false3 hrd
  have go : ∀ (f : FifoId) (h : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3),
      ((sh.fifos.get f).readable = false →
        stepCoreCleanOp cid c sh env (.ADD rd .x0 (fifoReg f)) sz =
          (c, sh, .blocked (.fifoEmpty f))) ∧
      (∀ val rest, (sh.fifos.get f).entries = val :: rest →
        stepCoreCleanOp cid c sh env (.ADD rd .x0 (fifoReg f)) sz =
          ({ setSReg c rd val with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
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
      have hcw := sreg_no_wb3 (wsreg_isSReg3 hrd)
        { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 } env
      have hdw := sreg_applyDeviceWrite3 hrd c
        { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 }
      have hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 (fifoReg f))) =
          { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 } := by
        rcases hf with rfl | rfl | rfl | rfl <;> (
          unfold popMaskedFifos archFifoRdMask fifoReg
          simp [opSrcRegs, fifoMaskOfReg])
      have hrb : checkArchReadBlock c sh (.ADD rd .x0 (fifoReg f)) = none := by
        rcases hf with rfl | rfl | rfl | rfl <;> (
          unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
          dsimp only [opSrcRegs, fifoMaskOfReg]
          simp [hr]
          try (intro h; exact absurd h (by decide)))
      have hgf : (archEvalRegs cid c sh env (.ADD rd .x0 (fifoReg f))).get (fifoReg f) = val := by
        rcases hf with rfl | rfl | rfl | rfl
        · rw [show fifoReg 0 = .x16 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x16 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 1 = .x17 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x17 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 2 = .x18 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x18 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 3 = .x19 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x19 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
      have hg0 : (archEvalRegs cid c sh env (.ADD rd .x0 (fifoReg f))).get .x0 = 0#32 := by
        rcases hf with rfl | rfl | rfl | rfl
        · rw [show fifoReg 0 = .x16 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x16 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
        · rw [show fifoReg 1 = .x17 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x17 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
        · rw [show fifoReg 2 = .x18 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x18 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
        · rw [show fifoReg 3 = .x19 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x19 ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
      unfold stepCoreCleanOp
      rw [hrb, hpop]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
      simp_ite [hrdne, Option.map_some, show isFenceOp (.ADD rd .x0 (fifoReg f)) = false from rfl,
        RegFile.get_set_same _ hrd0 _, hg0, hgf, BitVec.zero_add, hcw, hdw, int64_setWidth32_zext3,
        bv32_mask_not1_idem3]
  exact go fid (by rcases fid with ⟨n, hn⟩; match n, hn with
    | 0, _ => exact .inl rfl | 1, _ => exact .inr (Or.inl rfl)
    | 2, _ => exact .inr (Or.inr (Or.inl rfl)) | 3, _ => exact .inr (Or.inr (Or.inr rfl)))

private theorem stepCoreCleanOp_addiFifoPush3 (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).writable = false →
      stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) rs (.int64 0)) sz =
        (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) rs (.int64 0)) sz =
        ({ c with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs)) },
         .stepped)) := by
  have hm := sreg_no_fifo3 hrs; have he := sreg_no_event3 hrs; have hv := sreg_not_volatile hrs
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
  have hgrs := archEvalRegs_get_sreg_1_3 cid c sh env (op := .ADDI (fifoReg fid) rs (.int64 0))
    rfl hrs
  have hrd0 := fifoReg_ne_x0_3 fid; have hrdne := fifoReg_beq_x0_3 fid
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
    simp_ite [hrdne, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) rs (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hgrs,
      show BitVec.setWidth Config.rv32imc.bits (Int64.toBitVec 0) = 0#32 from rfl, BitVec.add_zero,
      fifo_checkWriteBlock_full3 sh env fid hnw, hse]
  · intro hw
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp_ite [hrdne, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) rs (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hgrs,
      show BitVec.setWidth Config.rv32imc.bits (Int64.toBitVec 0) = 0#32 from rfl, BitVec.add_zero,
      fifo_checkWriteBlock_none3 sh env fid hw, fifo_applyDeviceWrite3, int64_setWidth32_zext3,
      bv32_mask_not1_idem3]

private theorem stepCoreCleanOp_addiFifoPop3 (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat)
    (hrd : isWritableSReg rd = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((sh.fifos.get fid).readable = false →
      stepCoreCleanOp cid c sh env (.ADDI rd (fifoReg fid) (.int64 0)) sz =
        (c, sh, .blocked (.fifoEmpty fid))) ∧
    (∀ val rest, (sh.fifos.get fid).entries = val :: rest →
      stepCoreCleanOp cid c sh env (.ADDI rd (fifoReg fid) (.int64 0)) sz =
        ({ setSReg c rd val with pc := nextPc },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 },
         .stepped)) := by
  have hrd0 := wsreg_ne_x0_3 hrd; have hrdne := wsreg_beq_x0_false3 hrd
  have go : ∀ (f : FifoId) (h : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3),
      ((sh.fifos.get f).readable = false →
        stepCoreCleanOp cid c sh env (.ADDI rd (fifoReg f) (.int64 0)) sz =
          (c, sh, .blocked (.fifoEmpty f))) ∧
      (∀ val rest, (sh.fifos.get f).entries = val :: rest →
        stepCoreCleanOp cid c sh env (.ADDI rd (fifoReg f) (.int64 0)) sz =
          ({ setSReg c rd val with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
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
      have hcw := sreg_no_wb3 (wsreg_isSReg3 hrd)
        { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 } env
      have hdw := sreg_applyDeviceWrite3 hrd c
        { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 }
      have hpop : popMaskedFifos sh (archFifoRdMask (.ADDI rd (fifoReg f) (.int64 0))) =
          { sh with fifos := sh.fifos.set f (sh.fifos.get f).pop.2 } := by
        rcases hf with rfl | rfl | rfl | rfl <;> (
          unfold popMaskedFifos archFifoRdMask fifoReg
          simp [opSrcRegs, fifoMaskOfReg])
      have hrb : checkArchReadBlock c sh (.ADDI rd (fifoReg f) (.int64 0)) = none := by
        rcases hf with rfl | rfl | rfl | rfl <;> (
          unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
          dsimp only [opSrcRegs, fifoMaskOfReg]
          simp [hr]
          try (intro h; exact absurd h (by decide)))
      have hgf :
          (archEvalRegs cid c sh env (.ADDI rd (fifoReg f) (.int64 0))).get (fifoReg f) = val := by
        rcases hf with rfl | rfl | rfl | rfl
        · rw [show fifoReg 0 = .x16 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x16 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 1 = .x17 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x17 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 2 = .x18 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x18 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
        · rw [show fifoReg 3 = .x19 from rfl]; dsimp only [archEvalRegs, opSrcRegs]
          rw [ite_eq_left (by decide : Reg.toNat .x19 ≥ 16), RegFile.get_set_same _ (by decide)]
          exact hpeek
      unfold stepCoreCleanOp
      rw [hrb, hpop]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
        ConstExpr.interp!]
      simp_ite [hrdne, Option.map_some,
        show isFenceOp (.ADDI rd (fifoReg f) (.int64 0)) = false from rfl,
        RegFile.get_set_same _ hrd0 _, hgf,
        show BitVec.setWidth Config.rv32imc.bits (Int64.toBitVec 0) = 0#32 from rfl,
        BitVec.add_zero, hcw, hdw, int64_setWidth32_zext3, bv32_mask_not1_idem3]
  exact go fid (by rcases fid with ⟨n, hn⟩; match n, hn with
    | 0, _ => exact .inl rfl | 1, _ => exact .inr (Or.inl rfl)
    | 2, _ => exact .inr (Or.inr (Or.inl rfl)) | 3, _ => exact .inr (Or.inr (Or.inr rfl)))

private theorem stepCoreCleanOp_evSet3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADD .x28 .x0 rs) sz =
      ({ c with pc := nextPc },
       { sh with eventBits := sh.eventBits ||| (getSReg c rs).extractLsb' 0 24 }, .stepped) := by
  have hm := sreg_no_fifo3 hrs; have he := sreg_no_event3 hrs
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
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2_3 cid c sh env (op := .ADD .x28 .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    checkWriteBlock, applyDeviceWrite]
  simp_ite [show (.x28 == .x0) = false from rfl,
    show isFenceOp (.ADD .x28 .x0 rs) = false from rfl, hg0, hgrs, getSReg, BioRegs.get_x0,
    BitVec.zero_add, int64_setWidth32_zext3, bv32_mask_not1_idem3]
  rfl

private theorem stepCoreCleanOp_evClr3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADD .x29 .x0 rs) sz =
      ({ c with pc := nextPc },
       { sh with eventBits := sh.eventBits &&& ~~~((getSReg c rs).extractLsb' 0 24) },
       .stepped) := by
  have hm := sreg_no_fifo3 hrs; have he := sreg_no_event3 hrs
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
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2_3 cid c sh env (op := .ADD .x29 .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    checkWriteBlock, applyDeviceWrite]
  simp_ite [show (.x29 == .x0) = false from rfl,
    show isFenceOp (.ADD .x29 .x0 rs) = false from rfl, hg0, hgrs, getSReg, BioRegs.get_x0,
    BitVec.zero_add, int64_setWidth32_zext3, bv32_mask_not1_idem3]
  rfl

private theorem stepCoreCleanOp_evWait3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (sz : Nat) (hrd : isWritableSReg rd = true)
    (hmaskNz : c.eventMask ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    ((c.eventMask &&& sh.aggregatedEvents) = 0#32 →
      stepCoreCleanOp cid c sh env (.ADD rd .x0 .x30) sz = (c, sh, .blocked .event)) ∧
    ((c.eventMask &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCoreCleanOp cid c sh env (.ADD rd .x0 .x30) sz =
        ({ setSReg c rd sh.aggregatedEvents with pc := nextPc }, sh, .stepped)) := by
  have hcw := sreg_no_wb3 (wsreg_isSReg3 hrd) sh env
  have hdw := sreg_applyDeviceWrite3 hrd c sh
  have hrd0 := wsreg_ne_x0_3 hrd; have hrdne := wsreg_beq_x0_false3 hrd
  constructor
  · intro h0
    unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
    rw [show (0#4 ||| 0#4 : BitVec 4) = 0#4 from rfl]
    simp_ite [show ((0#4 : BitVec 4).getLsbD 0) = false from rfl,
      show ((0#4 : BitVec 4).getLsbD 1) = false from rfl,
      show ((0#4 : BitVec 4).getLsbD 2) = false from rfl,
      show ((0#4 : BitVec 4).getLsbD 3) = false from rfl, Bool.false_and,
      show (some Reg.x0 == some .x30) = false from rfl,
      show (some Reg.x30 == some .x30) = true from rfl, Bool.false_or,
      show (c.eventMask != 0#32) = true from bne_iff_ne.mpr hmaskNz,
      show (c.eventMask &&& sh.aggregatedEvents == 0#32) = true from beq_iff_eq.mpr h0]
    rfl
  · intro hne
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
      simp [hne]
    have hg0 : (archEvalRegs cid c sh env (.ADD rd .x0 .x30)).get .x0 = 0#32 := by
      dsimp only [archEvalRegs, opSrcRegs]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x30 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_of_ne _ (by decide)]; rfl
    have hg30 : (archEvalRegs cid c sh env (.ADD rd .x0 .x30)).get .x30 = sh.aggregatedEvents := by
      dsimp only [archEvalRegs, opSrcRegs]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x30 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp_ite [hrdne, Option.map_some, show isFenceOp (.ADD rd .x0 .x30) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hg0, hg30, BitVec.zero_add, hcw, hdw, int64_setWidth32_zext3,
      bv32_mask_not1_idem3]

private theorem stepCoreCleanOp_clkRd3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (sz : Nat) (hrd : isWritableSReg rd = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADD rd .x0 .x31) sz =
      ({ setSReg c rd ((BitVec.ofNat 2 cid.val) ++ env.clkCount) with pc := nextPc },
       sh, .stepped) := by
  have hcw := sreg_no_wb3 (wsreg_isSReg3 hrd) sh env
  have hdw := sreg_applyDeviceWrite3 hrd c sh
  have hrd0 := wsreg_ne_x0_3 hrd; have hrdne := wsreg_beq_x0_false3 hrd
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x31) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
    rfl
  have hg0 : (archEvalRegs cid c sh env (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide, ↓reduceIte]
    rw [RegFile.get_set_of_ne _ (by decide)]; rfl
  have hg31 : (archEvalRegs cid c sh env (.ADD rd .x0 .x31)).get .x31 =
      (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide, ↓reduceIte]
    rw [RegFile.get_set_same _ (by decide)]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp_ite [hrdne, Option.map_some, show isFenceOp (.ADD rd .x0 .x31) = false from rfl,
    RegFile.get_set_same _ hrd0 _, hg0, hg31, BitVec.zero_add, hcw, hdw, int64_setWidth32_zext3,
    bv32_mask_not1_idem3]

/-! ## 3. Straight-Line Block Soundness (`coreExec_of_sl`) -/
/-! ## 3. Straight-Line Block Soundness (`coreExec_of_sl`) -/

private theorem mkLocalStep {ci : CoreImg} {cid : CoreId} {c c' : BioCoreState} {im im' : Imem}
    (hld : ci.Loaded im) (hld' : ci.Loaded im')
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hnt' : c'.trapped = false) (hnp' : c'.pendingWb = none)
    (hst : ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      stepCore cid c sh { quantum := false, clkCount := clk } =
        (c', { sh with imems := sh.imems.set cid im' }, .stepped)) :
    StepMatchesComm ci cid c im c' im' .local :=
  ⟨hld, hld', hnt, hnp, fun sh him => noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30
    (by rw [hst sh 0#30 him]; simp) (by rw [hst sh 0#30 him]; simp), hnt', hnp', hst⟩

private theorem stepMatchesComm_bin_case {ci : CoreImg} {cid : CoreId}
    {c : BioCoreState} {im : Imem} {pc : Nat} {d : DecodedBioInstr}
    (bop : BinOp) {rd rs1 rs2 : Reg}
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hclean : ∀ sh env, sh.imems.get cid = im →
      stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size)
    (hop : d.instr.op = mkBinOp3 bop rd rs1 rs2)
    (hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 d.size)
    (hpcAdd : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (pc + d.size))
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true) :
    let c' := { setSReg c rd (evalBinOp bop (getSReg c rs1) (getSReg c rs2)) with
      pc := c.pc + BitVec.ofNat 32 d.size }
    StepMatchesComm ci cid c im c' im .local ∧
    ci.Loaded im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    c'.pc = BitVec.ofNat 32 (pc + d.size) := by
  have hp : (setSReg c rd (evalBinOp bop (getSReg c rs1) (getSReg c rs2))).trapped = false ∧
      (setSReg c rd (evalBinOp bop (getSReg c rs1) (getSReg c rs2))).pendingWb = none := by
    cases rd <;> exact ⟨hnt, hnp⟩
  refine ⟨mkLocalStep hload hload hnt hnp hp.1 hp.2 fun sh clk him => ?_,
    hload, hp.1, hp.2, hpcAdd⟩
  rw [hclean sh _ him, hop,
    stepCoreCleanOp_bin3 cid c sh { clkCount := clk } bop rd rs1 rs2 d.size hrd h1 h2,
    hnextEq, ← him, vec4_set_get_same]

private def immOpMatches3 (iop : ImmOp3) (rd rs1 : Reg) (v : Int64) (op : Operation) : Prop :=
  match iop with
  | .addi => op = .ADDI rd rs1 (.int64 v)
  | .andi => op = .ANDI rd rs1 (.int64 v)
  | .ori  => op = .ORI rd rs1 (.int64 v)
  | .xori => op = .XORI rd rs1 (.int64 v)
  | .slli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SLLI rd rs1 n
  | .srli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRLI rd rs1 n
  | .srai => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRAI rd rs1 n
  | .lui  => rs1 = .x0 ∧ op = .LUI rd (.int64 v)

private theorem stepMatchesComm_imm_case {ci : CoreImg} {cid : CoreId}
    {c : BioCoreState} {im : Imem} {pc : Nat} {d : DecodedBioInstr}
    (iop : ImmOp3) {rd rs1 : Reg} {v : Int64}
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hclean : ∀ sh env, sh.imems.get cid = im →
      stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size)
    (hop : immOpMatches3 iop rd rs1 v d.instr.op)
    (hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 d.size)
    (hpcAdd : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (pc + d.size))
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) :
    let c' := { setSReg c rd (evalImmOp3 iop (getSReg c rs1) v) with
      pc := c.pc + BitVec.ofNat 32 d.size }
    StepMatchesComm ci cid c im c' im .local ∧
    ci.Loaded im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    c'.pc = BitVec.ofNat 32 (pc + d.size) := by
  have hp : (setSReg c rd (evalImmOp3 iop (getSReg c rs1) v)).trapped = false ∧
      (setSReg c rd (evalImmOp3 iop (getSReg c rs1) v)).pendingWb = none := by
    cases rd <;> exact ⟨hnt, hnp⟩
  refine ⟨mkLocalStep hload hload hnt hnp hp.1 hp.2 fun sh clk him => ?_,
    hload, hp.1, hp.2, hpcAdd⟩
  rw [hclean sh _ him,
    stepCoreCleanOp_imm3 cid c sh { clkCount := clk } iop rd rs1 v d.size d.instr.op hop hrd h1,
    hnextEq, ← him, vec4_set_get_same]

private theorem stepMatchesComm_addi_case {ci : CoreImg} {cid : CoreId}
    {c : BioCoreState} {im : Imem} {inVals : List W32} {pc : Nat}
    {d : DecodedBioInstr} {op : MiniOp3} {rd rs1 : Reg} {ce : ConstExpr}
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hclean : ∀ sh env, sh.imems.get cid = im →
      stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size)
    (hop : d.instr.op = .ADDI rd rs1 ce)
    (hm : opToMini3? (.ADDI rd rs1 ce) = some op)
    (hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 d.size)
    (hpcAdd : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (pc + d.size)) :
    let (c', im', _, ev) := execMini3 cid op d.size c im inVals
    StepMatchesComm ci cid c im c' im' ev ∧
    ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    c'.pc = BitVec.ofNat 32 (pc + d.size) := by
  have hsetPres : ∀ r v, (setSReg c r v).trapped = false ∧
      (setSReg c r v).pendingWb = none := fun r v => by cases r <;> exact ⟨hnt, hnp⟩
  have hNoQ_of : ∀ (sh : BioSharedState),
      ((stepCore cid c sh { quantum := false, clkCount := 0#30 }).2.2 ≠ .blocked .quantum ∧
       (stepCore cid c sh { quantum := false, clkCount := 0#30 }).2.2 ≠
         .blockedWriteback .quantum) → NoQuantumAccess cid c sh :=
    fun sh ⟨h1, h2⟩ => noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30 h1 h2
  cases ce with
  | int64 imm =>
    unfold opToMini3? at hm
    by_cases hnop : (rd == .x0 && rs1 == .x0 && imm == 0) = true
    · simp only [hnop, ↓reduceIte] at hm; cases hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hnop
      have h1 := reg_beq_eq3 hnop.1.1; have h2 := reg_beq_eq3 hnop.1.2
      subst h1
      subst h2
      rw [hnop.2] at hop
      refine ⟨mkLocalStep hload hload hnt hnp hnt hnp fun sh clk him => ?_,
        hload, hnt, hnp, hpcAdd⟩
      rw [hclean sh _ him, hop, stepCoreCleanOp_nop3 cid c sh _ d.size, hnextEq,
        ← him, vec4_set_get_same]
    · simp_ite [hnop] at hm
      by_cases h0z : (rs1 == .x0 && imm == 0) = true
      · simp only [h0z, ↓reduceIte] at hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h0z
        have h2 := reg_beq_eq3 h0z.1; subst h2; rw [h0z.2] at hop
        cases hfrd : regToFifoId? rd with
        | some fid =>
          rw [hfrd] at hm; cases hm; have hrdEq := regToFifoId?_some_eq3 hfrd; subst hrdEq
          have hboth := fun sh clk =>
            stepCoreCleanOp_fifoPushZero3 cid c sh { clkCount := clk } fid d.size
          exact ⟨⟨hload, hload, hnt, hnp, fun sh him => hNoQ_of sh (by
              rw [hclean sh _ him, hop]
              cases hwr : (sh.fifos.get fid).writable
              · rw [(hboth sh 0#30).1 hwr]; simp
              · rw [(hboth sh 0#30).2 hwr]; simp),
            rfl, hnt, hnp, fun sh clk him =>
              ⟨fun hnw => by rw [hclean sh _ him, hop, (hboth sh clk).1 hnw],
               fun hw => by rw [hclean sh _ him, hop, (hboth sh clk).2 hw, hnextEq]⟩⟩,
            hload, hnt, hnp, hpcAdd⟩
        | none =>
          rw [hfrd] at hm
          cases hwd : isWritableSReg rd <;>
            simp_ite [hwd] at hm
          · cases hm
          · cases hm
            rw [h0z.2]
            exact stepMatchesComm_imm_case .addi hload hnt hnp hclean hop hnextEq hpcAdd hwd rfl
      · simp_ite [h0z] at hm
        by_cases himm0 : (imm == 0) = true
        · simp only [himm0, ↓reduceIte] at hm
          have himmEq : imm = 0 := beq_iff_eq.mp himm0
          subst himmEq
          cases hfrd : regToFifoId? rd <;> cases hfrs : regToFifoId? rs1 <;>
            rw [hfrd, hfrs] at hm
          · cases hcond2 : (isWritableSReg rd && isSReg rs1) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_imm_case .addi hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1 hcond2.2
          · rename_i fid
            cases hwd : isWritableSReg rd <;>
              simp_ite [hwd] at hm
            · cases hm
            · cases hm; have hrsEq := regToFifoId?_some_eq3 hfrs; subst hrsEq
              have hboth := fun sh clk =>
                stepCoreCleanOp_addiFifoPop3 cid c sh { clkCount := clk } rd fid d.size hwd
              exact ⟨⟨hload, hload, hnt, hnp, fun sh him => hNoQ_of sh (by
                  rw [hclean sh _ him, hop]
                  cases hE : (sh.fifos.get fid).entries with
                  | nil =>
                    rw [(hboth sh 0#30).1 (by simp [BioFifo.readable, hE])]; simp
                  | cons v rest => rw [(hboth sh 0#30).2 v rest hE]; simp),
                rfl, (hsetPres _ _).1, (hsetPres _ _).2, fun sh clk him =>
                  ⟨fun hnr => by rw [hclean sh _ him, hop, (hboth sh clk).1 hnr],
                   fun rest hent => by
                    rw [hclean sh _ him, hop, (hboth sh clk).2 _ rest hent, hnextEq]⟩⟩,
                hload, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
          · rename_i fid
            cases hrs : isSReg rs1 <;>
              simp_ite [hrs] at hm
            · cases hm
            · cases hm; have hrdEq := regToFifoId?_some_eq3 hfrd; subst hrdEq
              have hboth := fun sh clk =>
                stepCoreCleanOp_addiFifoPush3 cid c sh { clkCount := clk } fid rs1 d.size hrs
              exact ⟨⟨hload, hload, hnt, hnp, fun sh him => hNoQ_of sh (by
                  rw [hclean sh _ him, hop]
                  cases hwr : (sh.fifos.get fid).writable
                  · rw [(hboth sh 0#30).1 hwr]; simp
                  · rw [(hboth sh 0#30).2 hwr]; simp),
                rfl, hnt, hnp, fun sh clk him =>
                  ⟨fun hnw => by rw [hclean sh _ him, hop, (hboth sh clk).1 hnw],
                   fun hw => by rw [hclean sh _ him, hop, (hboth sh clk).2 hw, hnextEq]⟩⟩,
                hload, hnt, hnp, hpcAdd⟩
          · cases hm
        · simp_ite [himm0] at hm
          cases hcond2 : (isWritableSReg rd && isSReg rs1) <;>
            simp_ite [hcond2] at hm
          · cases hm
          · cases hm; simp only [Bool.and_eq_true] at hcond2
            exact stepMatchesComm_imm_case .addi hload hnt hnp hclean hop hnextEq hpcAdd
              hcond2.1 hcond2.2
  | _ => unfold opToMini3? at hm; cases hm

private theorem stepMatchesComm_of_decodeMiniAt (ci : CoreImg) (cid : CoreId)
    {c : BioCoreState} {im : Imem} {inVals : List W32}
    {pc : Nat} {op : MiniOp3} {sz : Nat}
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hdec : ci.decodeMiniAt pc = some (op, sz))
    (hpre : MiniPre3 ci op c inVals) :
    let (c', im', _, ev) := execMini3 cid op sz c im inVals
    StepMatchesComm ci cid c im c' im' ev ∧
    ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    c'.pc = BitVec.ofNat 32 (pc + sz) := by
  unfold CoreImg.decodeMiniAt at hdec
  split at hdec
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨heven, hlt⟩, h16⟩
    cases hd : ci.decodeAt pc with
    | none => rw [hd] at hdec; cases hdec
    | some d =>
      rw [hd] at hdec
      dsimp only at hdec
      cases hwf : bioWellFormedInstr d
      · rw [hwf] at hdec; cases hdec
      · rw [hwf] at hdec; simp only [↓reduceIte] at hdec
        cases hm : opToMini3? d.instr.op with
        | none => rw [hm] at hdec; cases hdec
        | some op' =>
          rw [hm] at hdec
          cases hdec
          have hsz24 := bioDecode_size_2_or_4_3 hd
          have hclean : ∀ sh env, sh.imems.get cid = im →
              stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size :=
            fun sh env him => stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp
              (by rw [hpc, ci.bioDecode_eq cid (him ▸ hload) heven hlt h16]; exact hd) hwf
          have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
              c.pc + BitVec.ofNat 32 d.size := by
            rw [hpc]; exact pc_next_even3 ci heven hsz24 hlt
          have hpcAdd : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (pc + d.size) := by
            rw [hpc]
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add]
          have hsetPres : ∀ r v, (setSReg c r v).trapped = false ∧
              (setSReg c r v).pendingWb = none := fun r v => by cases r <;> exact ⟨hnt, hnp⟩
          have hNoQ_of : ∀ (sh : BioSharedState),
              ((stepCore cid c sh { quantum := false, clkCount := 0#30 }).2.2 ≠ .blocked .quantum ∧
               (stepCore cid c sh { quantum := false, clkCount := 0#30 }).2.2 ≠
                 .blockedWriteback .quantum) → NoQuantumAccess cid c sh :=
            fun sh ⟨h1, h2⟩ => noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30 h1 h2
          cases hop : d.instr.op with
          | ADD rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            by_cases hrs1 : (rs1 == .x0) = true
            · simp only [hrs1, ↓reduceIte] at hm
              have hrs1Eq : rs1 = .x0 := reg_beq_eq3 hrs1; subst hrs1Eq
              by_cases h28 : (rd == .x28 && isSReg rs2) = true
              · simp only [h28, ↓reduceIte] at hm; cases hm
                simp only [Bool.and_eq_true] at h28
                have hrdEq := reg_beq_eq3 h28.1; subst hrdEq
                have hst : ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
                    stepCore cid c sh { quantum := false, clkCount := clk } =
                      ({ c with pc := c.pc + BitVec.ofNat 32 d.size },
                       { sh with eventBits := sh.eventBits ||| (getSReg c rs2).extractLsb' 0 24 },
                       .stepped) := fun sh clk him => by
                  rw [hclean sh _ him, hop, stepCoreCleanOp_evSet3 cid c sh _ rs2 d.size h28.2,
                    hnextEq]
                exact ⟨⟨hload, hload, hnt, hnp,
                  fun sh him => hNoQ_of sh (by rw [hst sh 0#30 him]; simp),
                  rfl, hnt, hnp, hst⟩, hload, hnt, hnp, hpcAdd⟩
              · simp_ite [h28] at hm
                by_cases h29 : (rd == .x29 && isSReg rs2) = true
                · simp only [h29, ↓reduceIte] at hm; cases hm
                  simp only [Bool.and_eq_true] at h29
                  have hrdEq := reg_beq_eq3 h29.1; subst hrdEq
                  have hst : ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
                      stepCore cid c sh { quantum := false, clkCount := clk } =
                        ({ c with pc := c.pc + BitVec.ofNat 32 d.size },
                         { sh with eventBits :=
                           sh.eventBits &&& ~~~((getSReg c rs2).extractLsb' 0 24) },
                         .stepped) := fun sh clk him => by
                    rw [hclean sh _ him, hop, stepCoreCleanOp_evClr3 cid c sh _ rs2 d.size h29.2,
                      hnextEq]
                  exact ⟨⟨hload, hload, hnt, hnp,
                    fun sh him => hNoQ_of sh (by rw [hst sh 0#30 him]; simp),
                    rfl, hnt, hnp, hst⟩, hload, hnt, hnp, hpcAdd⟩
                · simp_ite [h29] at hm
                  by_cases h30 : (rs2 == .x30 && isWritableSReg rd) = true
                  · simp only [h30, ↓reduceIte] at hm; cases hm
                    simp only [Bool.and_eq_true] at h30
                    have hr2Eq := reg_beq_eq3 h30.1; subst hr2Eq
                    have hboth := fun sh clk =>
                      stepCoreCleanOp_evWait3 cid c sh { quantum := false, clkCount := clk } rd
                        d.size h30.2 hpre.2
                    exact ⟨⟨hload, hload, hnt, hnp, fun sh him => hNoQ_of sh (by
                        rw [hclean sh _ him, hop]
                        by_cases hz : (c.eventMask &&& sh.aggregatedEvents) = 0#32
                        · rw [(hboth sh 0#30).1 hz]; simp
                        · rw [(hboth sh 0#30).2 hz]; simp),
                      rfl, (hsetPres _ _).1, (hsetPres _ _).2, hpre.2, fun sh clk him =>
                        ⟨fun hz => by rw [hclean sh _ him, hop, (hboth sh clk).1 hz],
                         fun hnz hobs => by
                           rw [hclean sh _ him, hop, (hboth sh clk).2 hnz, hobs, hnextEq]⟩⟩,
                      hload, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
                  · simp_ite [h30] at hm
                    by_cases h31 : (rs2 == .x31 && isWritableSReg rd) = true
                    · simp only [h31, ↓reduceIte] at hm; cases hm
                      simp only [Bool.and_eq_true] at h31
                      have hr2Eq := reg_beq_eq3 h31.1; subst hr2Eq
                      have hst : ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
                          stepCore cid c sh { quantum := false, clkCount := clk } =
                            ({ setSReg c rd ((BitVec.ofNat 2 cid.val) ++ clk) with
                                pc := c.pc + BitVec.ofNat 32 d.size }, sh, .stepped) :=
                        fun sh clk him => by
                          rw [hclean sh _ him, hop,
                            stepCoreCleanOp_clkRd3 cid c sh { quantum := false, clkCount := clk }
                              rd d.size h31.2, hnextEq]
                      exact ⟨⟨hload, hload, hnt, hnp,
                        fun sh him => hNoQ_of sh (by rw [hst sh 0#30 him]; simp),
                        rfl, (hsetPres _ _).1, (hsetPres _ _).2, fun sh him => hst sh _ him⟩,
                        hload, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
                    · simp_ite [h31] at hm
                      cases hfrd : regToFifoId? rd with
                      | some fid =>
                        rw [hfrd] at hm
                        cases hfr2 : regToFifoId? rs2 with
                        | none =>
                          rw [hfr2] at hm
                          cases hs2 : isSReg rs2 <;>
                            simp_ite [hs2] at hm
                          · cases hm
                          · cases hm; have hrdEq := regToFifoId?_some_eq3 hfrd; subst hrdEq
                            have hboth := fun sh clk =>
                              stepCoreCleanOp_fifoPush3 cid c sh { clkCount := clk } fid rs2 d.size
                                hs2
                            exact ⟨⟨hload, hload, hnt, hnp, fun sh him => hNoQ_of sh (by
                                rw [hclean sh _ him, hop]
                                cases hwr : (sh.fifos.get fid).writable
                                · rw [(hboth sh 0#30).1 hwr]; simp
                                · rw [(hboth sh 0#30).2 hwr]; simp),
                              rfl, hnt, hnp, fun sh clk him =>
                                ⟨fun hnw => by rw [hclean sh _ him, hop, (hboth sh clk).1 hnw],
                                 fun hw => by
                                   rw [hclean sh _ him, hop, (hboth sh clk).2 hw, hnextEq]⟩⟩,
                              hload, hnt, hnp, hpcAdd⟩
                        | some _ => rw [hfr2] at hm; cases hm
                      | none =>
                        rw [hfrd] at hm
                        cases hfr2 : regToFifoId? rs2 with
                        | some fid =>
                          rw [hfr2] at hm
                          cases hwd : isWritableSReg rd <;>
                            simp_ite [hwd] at hm
                          · cases hm
                          · cases hm; have hr2Eq := regToFifoId?_some_eq3 hfr2; subst hr2Eq
                            have hboth := fun sh clk =>
                              stepCoreCleanOp_fifoPop3 cid c sh { clkCount := clk } rd fid d.size
                                hwd
                            exact ⟨⟨hload, hload, hnt, hnp, fun sh him => hNoQ_of sh (by
                                rw [hclean sh _ him, hop]
                                cases hent : (sh.fifos.get fid).entries with
                                | nil =>
                                  rw [(hboth sh 0#30).1 (by simp [BioFifo.readable, hent])]; simp
                                | cons v rs => rw [(hboth sh 0#30).2 v rs hent]; simp),
                              rfl, (hsetPres _ _).1, (hsetPres _ _).2, fun sh clk him =>
                                ⟨fun hnr => by rw [hclean sh _ him, hop, (hboth sh clk).1 hnr],
                                 fun rest hent => by
                                   rw [hclean sh _ him, hop, (hboth sh clk).2 _ rest hent,
                                     hnextEq]⟩⟩,
                              hload, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
                        | none =>
                          rw [hfr2] at hm
                          cases hcond2 : (isWritableSReg rd && isSReg rs2) <;>
                            simp_ite [hcond2] at hm
                          · cases hm
                          · cases hm
                            simp only [Bool.and_eq_true] at hcond2
                            exact stepMatchesComm_bin_case .add hload hnt hnp hclean hop hnextEq
                              hpcAdd hcond2.1 rfl hcond2.2
            · simp_ite [hrs1] at hm
              cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
                simp_ite [hcond2] at hm
              · cases hm
              · cases hm
                simp only [Bool.and_eq_true] at hcond2
                exact stepMatchesComm_bin_case .add hload hnt hnp hclean hop hnextEq hpcAdd
                  hcond2.1.1 hcond2.1.2 hcond2.2
          | SUB rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .sub hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | XOR rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .xor hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | AND rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .and hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | OR rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .or hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | SLTU rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .sltu hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | MUL rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .mul hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | MULH rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .mulh hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | MULHSU rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .mulhsu hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | MULHU rd rs1 rs2 =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true] at hcond2
              exact stepMatchesComm_bin_case .mulhu hload hnt hnp hclean hop hnextEq hpcAdd
                hcond2.1.1 hcond2.1.2 hcond2.2
          | ADDI rd rs1 ce =>
            rw [hop] at hm
            exact stepMatchesComm_addi_case hload hnt hnp hclean hop hm hnextEq hpcAdd
          | ANDI rd rs1 ce =>
            rw [hop] at hm
            cases ce with
            | int64 imm =>
              unfold opToMini3? at hm
              cases hcond2 : (isWritableSReg rd && isSReg rs1) <;>
                simp_ite [hcond2] at hm
              · cases hm
              · cases hm
                simp only [Bool.and_eq_true] at hcond2
                exact stepMatchesComm_imm_case .andi hload hnt hnp hclean hop hnextEq hpcAdd
                  hcond2.1 hcond2.2
            | _ => unfold opToMini3? at hm; cases hm
          | ORI rd rs1 ce =>
            rw [hop] at hm
            cases ce with
            | int64 imm =>
              unfold opToMini3? at hm
              cases hcond2 : (isWritableSReg rd && isSReg rs1) <;>
                simp_ite [hcond2] at hm
              · cases hm
              · cases hm
                simp only [Bool.and_eq_true] at hcond2
                exact stepMatchesComm_imm_case .ori hload hnt hnp hclean hop hnextEq hpcAdd
                  hcond2.1 hcond2.2
            | _ => unfold opToMini3? at hm; cases hm
          | XORI rd rs1 ce =>
            rw [hop] at hm
            cases ce with
            | int64 imm =>
              unfold opToMini3? at hm
              cases hcond2 : (isWritableSReg rd && isSReg rs1) <;>
                simp_ite [hcond2] at hm
              · cases hm
              · cases hm
                simp only [Bool.and_eq_true] at hcond2
                exact stepMatchesComm_imm_case .xori hload hnt hnp hclean hop hnextEq hpcAdd
                  hcond2.1 hcond2.2
            | _ => unfold opToMini3? at hm; cases hm
          | SLLI rd rs1 shn =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (shn < 32 && isWritableSReg rd && isSReg rs1) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
              exact stepMatchesComm_imm_case .slli hload hnt hnp hclean
                ⟨shn, hcond2.1.1, rfl, hop⟩ hnextEq hpcAdd hcond2.1.2 hcond2.2
          | SRLI rd rs1 shn =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (shn < 32 && isWritableSReg rd && isSReg rs1) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
              exact stepMatchesComm_imm_case .srli hload hnt hnp hclean
                ⟨shn, hcond2.1.1, rfl, hop⟩ hnextEq hpcAdd hcond2.1.2 hcond2.2
          | SRAI rd rs1 shn =>
            rw [hop] at hm
            unfold opToMini3? at hm
            cases hcond2 : (shn < 32 && isWritableSReg rd && isSReg rs1) <;>
              simp_ite [hcond2] at hm
            · cases hm
            · cases hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
              exact stepMatchesComm_imm_case .srai hload hnt hnp hclean
                ⟨shn, hcond2.1.1, rfl, hop⟩ hnextEq hpcAdd hcond2.1.2 hcond2.2
          | LUI rd ce =>
            rw [hop] at hm
            cases ce with
            | int64 imm =>
              unfold opToMini3? at hm
              cases hwd : isWritableSReg rd <;>
                simp_ite [hwd] at hm
              · cases hm
              · cases hm
                exact stepMatchesComm_imm_case .lui hload hnt hnp hclean ⟨rfl, hop⟩ hnextEq hpcAdd
                  hwd rfl
            | _ => unfold opToMini3? at hm; cases hm
          | LW rd mem =>
            rw [hop] at hm
            rcases mem with ⟨base, ce⟩
            cases ce with
            | int64 ofs =>
              unfold opToMini3? at hm
              cases hcond2 : (isWritableSReg rd && isSReg base) <;>
                simp_ite [hcond2] at hm
              · cases hm
              · cases hm; simp only [Bool.and_eq_true] at hcond2
                refine ⟨mkLocalStep hload hload hnt hnp (hsetPres _ _).1 (hsetPres _ _).2
                  fun sh clk him => ?_, hload, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
                rw [hclean sh _ him, hop,
                  stepCoreCleanOp_lw3 cid c sh { clkCount := clk } rd base ofs d.size
                    hcond2.1 hcond2.2 hpre, him, hnextEq, ← him, vec4_set_get_same]
            | _ => unfold opToMini3? at hm; cases hm
          | SW rs2 mem =>
            rw [hop] at hm
            rcases mem with ⟨base, ce⟩
            cases ce with
            | int64 ofs =>
              unfold opToMini3? at hm
              cases hcond2 : (isSReg rs2 && isSReg base) <;>
                simp_ite [hcond2] at hm
              · cases hm
              · cases hm; simp only [Bool.and_eq_true] at hcond2
                have hld' := ci.loaded_writeWord_stack hload (ci.isStackAddr_wordIdx_ge hpre)
                  (getSReg c rs2)
                refine ⟨mkLocalStep hload hld' hnt hnp hnt hnp fun sh clk him => ?_,
                  hld', hnt, hnp, hpcAdd⟩
                rw [hclean sh _ him, hop,
                  stepCoreCleanOp_sw3 cid c sh { clkCount := clk } rs2 base ofs d.size
                    hcond2.1 hcond2.2 (ci.isStackAddr_to_local hpre), him, hnextEq]
            | _ => unfold opToMini3? at hm; cases hm
          | _ => rw [hop] at hm; unfold opToMini3? at hm; cases hm
  · cases hdec

private theorem coreExec_of_slBlock (ci : CoreImg) (cid : CoreId) :
    ∀ (n pc : Nat) (ops : List (Nat × MiniOp3 × Nat))
      (c : BioCoreState) (im : Imem) (inVals : List W32),
      ci.decodeSLBlock pc n = some ops →
      ci.Loaded im → c.trapped = false → c.pendingWb = none →
      c.pc = BitVec.ofNat 32 pc → SLBlockPre3 ci cid ops c im inVals →
      let (c', im', _, evs) := evalSLBlock3 cid ops c im inVals
      CoreExec ci cid evs c im c' im' ∧ ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none
  | 0, _, ops, c, im, _, hdec, hld, hnt, hnp, _, _ => by
    cases hdec; exact ⟨.nil c im, hld, hnt, hnp⟩
  | n + 1, pc, ops, c, im, inVals, hdec, hld, hnt, hnp, hpc, hpre => by
    unfold CoreImg.decodeSLBlock at hdec
    cases hm : ci.decodeMiniAt pc with
    | none => rw [hm] at hdec; cases hdec
    | some p =>
      rcases p with ⟨op, sz⟩
      rw [hm] at hdec
      dsimp only at hdec
      cases hrest : ci.decodeSLBlock (pc + sz) n with
      | none => rw [hrest] at hdec; cases hdec
      | some rest =>
        rw [hrest] at hdec
        cases hdec
        rcases hex : execMini3 cid op sz c im inVals with ⟨c1, im1, inVals1, ev1⟩
        simp only [SLBlockPre3, hex] at hpre
        rcases hpre with ⟨hp1, hpr⟩
        have h1 := stepMatchesComm_of_decodeMiniAt ci cid hld hnt hnp hpc hm hp1
        dsimp only at h1
        rw [hex] at h1
        rcases h1 with ⟨hstep, hld1, hnt1, hnp1, hpc1⟩
        have ⟨hExec2, hld2, hnt2, hnp2⟩ :=
          coreExec_of_slBlock ci cid n (pc + sz) rest c1 im1 inVals1 hrest hld1 hnt1 hnp1 hpc1 hpr
        simp only [evalSLBlock3, hex]
        exact ⟨hpc ▸ CoreExec.cons hstep hExec2, hld2, hnt2, hnp2⟩

theorem coreExec_of_sl (ci : CoreImg) (cid : CoreId) (pc n : Nat)
    {c : BioCoreState} {im : Imem} {inVals : List W32}
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hdec : (ci.decodeSLBlock pc n).isSome = true)
    (hpre : SLBlockPre3 ci cid ((ci.decodeSLBlock pc n).get hdec) c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 cid ((ci.decodeSLBlock pc n).get hdec) c im inVals
    CoreExec ci cid evs c im c' im' ∧ ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none :=
  coreExec_of_slBlock ci cid n pc ((ci.decodeSLBlock pc n).get hdec) c im inVals
    (Option.some_get hdec).symm hload hnt hnp hpc hpre

/-! ## 4. Control-Flow (`JAL`, `RET`, `BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`), Halt & Park -/

def CoreImg.checkJalAt (ci : CoreImg) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc < ci.textBytes &&
  (pc + 2 < ci.textBytes || (ci.hwAt (pc / 2)).extractLsb' 0 2 != 3#2) && isSReg rd &&
  match ci.decodeAt pc with
  | some d => bioWellFormedInstr d && (d.size == sz) &&
      match d.instr.op with
      | .JAL rd' (.int64 ofs') => rd' == rd && ofs' == ofs
      | _ => false
  | none => false

def CoreImg.checkRetAt (ci : CoreImg) (pc : Nat) : Bool :=
  pc % 2 == 0 && pc < ci.textBytes &&
  (pc + 2 < ci.textBytes || (ci.hwAt (pc / 2)).extractLsb' 0 2 != 3#2) &&
  match ci.decodeAt pc with
  | some d => bioWellFormedInstr d &&
      match d.instr.op with
      | .JALR .x0 .x1 (.int64 ofs') => ofs' == 0
      | _ => false
  | none => false

def CoreImg.checkBranchAt (ci : CoreImg) (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64)
    (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < ci.textBytes && isSReg rs1 && isSReg rs2 &&
  match ci.decodeAt pc with
  | some d => bioWellFormedInstr d && (d.size == sz) &&
      match kind, d.instr.op with
      | 0, .BEQ r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 1, .BNE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 2, .BLT r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 3, .BGE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _ + 4, .BLTU r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _, _ => false
  | none => false

def CoreImg.checkHaltAt (ci : CoreImg) (pc : Nat) : Bool :=
  pc % 2 == 0 && pc < ci.textBytes &&
  (pc + 2 < ci.textBytes || (ci.hwAt (pc / 2)).extractLsb' 0 2 != 3#2) &&
  (ci.decodeAt pc).isNone

private theorem int64_add_setWidth32_3 (a : W32) (ofs : Int64) :
    (Int64.ofBitVec (a.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      a + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Int64.toBitVec_add, Int64.toBitVec_ofBitVec,
    BitVec.toNat_add, BitVec.zeroExtend]
  have ha := a.isLt
  omega

private theorem stepCoreCleanOp_jal3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (ofs : Int64) (sz : Nat) (hrd : isSReg rd = true)
    (hlinkEven : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      (c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) :
    let link := (c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz
    let tgt := ((c.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.JAL rd (.int64 ofs)) sz =
      ({ setSReg c rd link with pc := tgt }, sh, .stepped) := by
  have hrb : checkArchReadBlock c sh (.JAL rd (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JAL rd (.int64 ofs)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget,
    MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, Config.bits, Xlen.bits]
  simp only [int64_add_setWidth32_3, int64_setWidth32_zext3, bv32_mask_not1_idem3, hlinkEven]
  by_cases hr0 : rd = .x0
  · subst hr0; rfl
  · have hrdw : isWritableSReg rd = true := by
      cases rd <;> first | exact absurd rfl hr0 | exact absurd hrd (by decide) | rfl
    have hrdne := wsreg_beq_x0_false3 hrdw
    have hcw := sreg_no_wb3 hrd sh env
    have hdw := sreg_applyDeviceWrite3 hrdw c sh
    simp_ite [hrdne, Option.map_some, show isFenceOp (.JAL rd (.int64 ofs)) = false from rfl,
      RegFile.get_set_same _ hr0 _, hcw, hdw]

private theorem stepCoreCleanOp_ret3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sz : Nat) :
    stepCoreCleanOp cid c sh env (.JALR .x0 .x1 (.int64 0)) sz =
      ({ c with pc := c.regs.X1 &&& ~~~1#32 }, sh, .stepped) := by
  have hrb : checkArchReadBlock c sh (.JALR .x0 .x1 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs, fifoMaskOfReg]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JALR .x0 .x1 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, archEvalRegs, opSrcRegs, isFenceOp, Config.bits, Xlen.bits]
  simp only [show ¬(Reg.toNat .x1 ≥ 16) by decide, ↓reduceIte,
    show (Reg.x0 == .x0) = true from rfl,
    i64w3 0 0#32, BitVec.add_zero, int64_setWidth32_zext3,
    bv32_mask_not1_idem3]
  rfl

def branchTaken (kind : Nat) (a b : W32) : Bool :=
  match kind with
  | 0 => a == b
  | 1 => a != b
  | 2 => a.slt b
  | 3 => !a.slt b
  | _ => a.ult b

private theorem stepCoreCleanOp_branch3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) (op : Operation)
    (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true)
    (hop : match kind with
      | 0 => op = .BEQ rs1 rs2 (.int64 ofs)
      | 1 => op = .BNE rs1 rs2 (.int64 ofs)
      | 2 => op = .BLT rs1 rs2 (.int64 ofs)
      | 3 => op = .BGE rs1 rs2 (.int64 ofs)
      | _ => op = .BLTU rs1 rs2 (.int64 ofs)) :
    let tgt := ((c.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    let fall := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env op sz =
      ({ c with pc := if branchTaken kind (getSReg c rs1) (getSReg c rs2) then tgt else fall },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo3 h1; have hm2 := sreg_no_fifo3 h2
  have he1 := sreg_no_event3 h1; have he2 := sreg_no_event3 h2
  rcases kind with _ | _ | _ | _ | k
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          simp only [hm1, hm2, he1, he2]
          rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask
          dsimp only [opSrcRegs]
          rw [hm1, hm2]
          rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken 0 (getSReg c rs1) (getSReg c rs2) =
          (getSReg c rs1 == getSReg c rs2) from rfl,
        show (archEvalRegs cid c sh env _).get rs1 = getSReg c rs1 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).1,
        show (archEvalRegs cid c sh env _).get rs2 = getSReg c rs2 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).2]
    cases (getSReg c rs1 == getSReg c rs2) <;>
      simp_ite [evalBioEffects, int64_add_setWidth32_3, int64_setWidth32_zext3,
        bv32_mask_not1_idem3]
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          simp only [hm1, hm2, he1, he2]
          rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask
          dsimp only [opSrcRegs]
          rw [hm1, hm2]
          rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken (0 + 1) (getSReg c rs1) (getSReg c rs2) =
          (getSReg c rs1 != getSReg c rs2) from rfl,
        show (archEvalRegs cid c sh env _).get rs1 = getSReg c rs1 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).1,
        show (archEvalRegs cid c sh env _).get rs2 = getSReg c rs2 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).2]
    cases (getSReg c rs1 != getSReg c rs2) <;>
      simp_ite [evalBioEffects, int64_add_setWidth32_3, int64_setWidth32_zext3,
        bv32_mask_not1_idem3]
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          simp only [hm1, hm2, he1, he2]
          rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask
          dsimp only [opSrcRegs]
          rw [hm1, hm2]
          rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken (0 + 1 + 1) (getSReg c rs1) (getSReg c rs2) =
          (getSReg c rs1).slt (getSReg c rs2) from rfl,
        show (archEvalRegs cid c sh env _).get rs1 = getSReg c rs1 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).1,
        show (archEvalRegs cid c sh env _).get rs2 = getSReg c rs2 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).2]
    cases (getSReg c rs1).slt (getSReg c rs2) <;>
      simp_ite [evalBioEffects, int64_add_setWidth32_3, int64_setWidth32_zext3,
        bv32_mask_not1_idem3]
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          simp only [hm1, hm2, he1, he2]
          rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask
          dsimp only [opSrcRegs]
          rw [hm1, hm2]
          rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken (0 + 1 + 1 + 1) (getSReg c rs1) (getSReg c rs2) =
          !(getSReg c rs1).slt (getSReg c rs2) from rfl,
        show (archEvalRegs cid c sh env _).get rs1 = getSReg c rs1 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).1,
        show (archEvalRegs cid c sh env _).get rs2 = getSReg c rs2 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).2]
    cases (getSReg c rs1).slt (getSReg c rs2) <;>
      simp_ite [Bool.not_true, Bool.not_false, evalBioEffects, int64_add_setWidth32_3,
        int64_setWidth32_zext3, bv32_mask_not1_idem3]
  · subst hop
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh _ = none by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          simp only [hm1, hm2, he1, he2]
          rfl,
        show archFifoRdMask _ = 0#4 by
          unfold archFifoRdMask
          dsimp only [opSrcRegs]
          rw [hm1, hm2]
          rfl,
        show popMaskedFifos sh 0#4 = sh from rfl, show opArchRd _ = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [show branchTaken (k + 1 + 1 + 1 + 1) (getSReg c rs1) (getSReg c rs2) =
          (getSReg c rs1).ult (getSReg c rs2) from rfl,
        show (archEvalRegs cid c sh env _).get rs1 = getSReg c rs1 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).1,
        show (archEvalRegs cid c sh env _).get rs2 = getSReg c rs2 from
          (archEvalRegs_get_sreg_2_3 cid c sh env rfl h1 h2).2]
    cases (getSReg c rs1).ult (getSReg c rs2) <;>
      simp_ite [evalBioEffects, int64_add_setWidth32_3, int64_setWidth32_zext3,
        bv32_mask_not1_idem3]

theorem coreExec_jal_tgt (ci : CoreImg) (cid : CoreId) {c : BioCoreState} {im : Imem}
    (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) (link tgt : W32)
    (hchk : ci.checkJalAt pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    CoreExec ci cid [(BitVec.ofNat 32 pc, .local)] c im
      ({ setSReg c rd link with pc := tgt }) im := by
  unfold CoreImg.checkJalAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, hrd⟩, hmatch⟩
  cases hd : ci.decodeAt pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hwf, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | JAL rd' ce =>
      rw [hop] at hopm
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hrdEq : rd' = rd := reg_beq_eq3 hopm.1; subst rd'
        have hofsEq : ofs' = ofs := hopm.2; subst ofs'; subst hsz
        have hTB := ci.hTextBytes; have hStk := ci.hStackGe; have hLe := ci.hStackLe
        have hW := ci.hWords; have hsz24 := bioDecode_size_2_or_4_3 hd
        have hmask := bv32_even_and_not1 heven (by omega)
        have hlinkEven : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
            (c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size := by
          rw [hpc, pc_next_even3 ci heven hsz24 hlt, hmask]
        have hset : (setSReg c rd link).trapped = false ∧ (setSReg c rd link).pendingWb = none := by
          cases rd <;> exact ⟨hnt, hnp⟩
        rw [← hpc]
        refine .single (mkLocalStep hload hload hnt hnp hset.1 hset.2 fun sh clk him => ?_)
        have hbd : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
          rw [hpc, ci.bioDecode_eq cid (him ▸ hload) heven hlt h16]; exact hd
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hbd hwf, hop,
          stepCoreCleanOp_jal3 cid c sh _ rd ofs d.size hrd hlinkEven, hpc, hmask, hlink, htgt,
          ← him, vec4_set_get_same]
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem coreExec_ret_at (ci : CoreImg) (cid : CoreId) {c : BioCoreState} {im : Imem}
    (pc : Nat) (hchk : ci.checkRetAt pc = true)
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    CoreExec ci cid [(BitVec.ofNat 32 pc, .local)] c im
      ({ c with pc := c.regs.X1 &&& ~~~1#32 }) im := by
  unfold CoreImg.checkRetAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, h16⟩, hmatch⟩
  cases hd : ci.decodeAt pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨hwf, hopm⟩
    cases hop : d.instr.op with
    | JALR rd rs1 ce =>
      rw [hop] at hopm
      cases rd <;> try (dsimp only at hopm; cases hopm)
      cases rs1 <;> try (dsimp only at hopm; cases hopm)
      cases ce with
      | int64 ofs' =>
        have ho0 : ofs' = 0 := beq_iff_eq.mp hopm; subst ho0
        rw [← hpc]
        refine .single (mkLocalStep hload hload hnt hnp hnt hnp fun sh clk him => ?_)
        have hbd : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
          rw [hpc, ci.bioDecode_eq cid (him ▸ hload) heven hlt h16]; exact hd
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hbd hwf, hop,
          stepCoreCleanOp_ret3 cid c sh _ d.size, ← him, vec4_set_get_same]
      | _ => dsimp only at hopm; cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem coreExec_branch_tgt (ci : CoreImg) (cid : CoreId) {c : BioCoreState} {im : Imem}
    (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) (tgt fall : W32)
    (hchk : ci.checkBranchAt pc kind rs1 rs2 ofs sz = true)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    CoreExec ci cid [(BitVec.ofNat 32 pc, .local)] c im
      ({ c with pc := if branchTaken kind (getSReg c rs1) (getSReg c rs2) then tgt else fall })
      im := by
  unfold CoreImg.checkBranchAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h1⟩, h2⟩, hmatch⟩
  cases hd : ci.decodeAt pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hwf, hsz⟩, hopm⟩; subst hsz
    have hTB := ci.hTextBytes; have hStk := ci.hStackGe; have hLe := ci.hStackLe
    have hW := ci.hWords; have hsz24 := bioDecode_size_2_or_4_3 hd
    have hmask := bv32_even_and_not1 heven (by omega)
    have hfallEq : ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
        fall := by
      rw [pc_next_even3 ci heven hsz24 (by omega), hfall]
    have hbd : ∀ sh : BioSharedState, sh.imems.get cid = im →
        bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := fun sh him => by
      rw [hpc, ci.bioDecode_eq cid (him ▸ hload) heven (by omega) (Or.inl hlt)]; exact hd
    have hOpMatch : match (generalizing := false) kind with
        | 0 => d.instr.op = .BEQ rs1 rs2 (.int64 ofs)
        | 1 => d.instr.op = .BNE rs1 rs2 (.int64 ofs)
        | 2 => d.instr.op = .BLT rs1 rs2 (.int64 ofs)
        | 3 => d.instr.op = .BGE rs1 rs2 (.int64 ofs)
        | _ => d.instr.op = .BLTU rs1 rs2 (.int64 ofs) := by
      rcases kind with _ | _ | _ | _ | k <;>
      · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
        rename_i r1 r2 ce
        cases ce with
        | int64 o =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hopm
          have hr1 := reg_beq_eq3 hopm.1.1; have hr2 := reg_beq_eq3 hopm.1.2
          have ho : o = ofs := hopm.2; subst r1; subst r2; subst o; rfl
        | _ => cases hopm
    rw [← hpc]
    refine .single (mkLocalStep hload hload hnt hnp hnt hnp fun sh clk him => ?_)
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp (hbd sh him) hwf,
      stepCoreCleanOp_branch3 cid c sh _ kind rs1 rs2 ofs d.size d.instr.op h1 h2 hOpMatch,
      hpc, hfallEq, hmask, htgt, ← him, vec4_set_get_same]

theorem coreExec_halt_at (ci : CoreImg) (cid : CoreId) {c : BioCoreState} {im : Imem}
    (pc : Nat) (hchk : ci.checkHaltAt pc = true)
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    CoreExec ci cid [(BitVec.ofNat 32 pc, .halt)] c im ({ c with trapped := true }) im := by
  unfold CoreImg.checkHaltAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, h16⟩, hnone⟩
  have hst : ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      stepCore cid c sh { quantum := false, clkCount := clk } =
        ({ c with trapped := true }, sh, .trapped) := fun sh clk him => by
    have hbd : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
      rw [hpc, ci.bioDecode_eq cid (him ▸ hload) heven hlt h16]; exact hnone
    unfold stepCore
    simp_ite [hnt, hnp, hbd]
  rw [← hpc]
  exact .single ⟨hload, hload, hnt, hnp,
    fun sh him => noQuantumAccess_of_stepCore_nonQuantum cid c sh
      0#30 (by rw [hst sh 0#30 him]; simp) (by rw [hst sh 0#30 him]; simp), rfl, rfl, hst⟩

theorem corePark_jal_self (ci : CoreImg) (cid : CoreId) {c : BioCoreState} {im : Imem}
    (pc : Nat) (sz : Nat)
    (hchk : ci.checkJalAt pc .x0 0 sz = true)
    (htgt : (BitVec.ofNat 32 pc + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pc)
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    CorePark cid c im := by
  have hStep := (coreExec_jal_tgt ci cid pc .x0 0 sz (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz)
    (BitVec.ofNat 32 pc) hchk rfl htgt hload hnt hnp hpc).single_inv
  refine ⟨hnt, hnp, fun sh clk him => ?_⟩
  have hq := hStep.2.2.2.2.1 sh him
  have hs := hStep.2.2.2.2.2.2.2 sh clk him
  have hce : ({ setSReg c .x0 (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) with
      pc := BitVec.ofNat 32 pc } : BioCoreState) = c := by
    cases c
    simp_all [setSReg]
  rw [hce, ← him, vec4_set_get_same] at hs
  exact ⟨hq, hs⟩

/-! ## 5. Shared Assembly Helpers & Tactic Macros (Deduplicated Across All 3Bio Cores) -/

theorem coreExec_of_sl_eq3 (ci : CoreImg) (cid : CoreId) (pc n : Nat)
    (ops : List (Nat × MiniOp3 × Nat))
    {c : BioCoreState} {im : Imem} {inVals : List W32}
    (hdec : ci.decodeSLBlock pc n = some ops)
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre3 ci cid ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 cid ops c im inVals
    CoreExec ci cid evs c im c' im' ∧ ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (ci.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (ci.decodeSLBlock pc n).get hs = ops := by simp only [hdec, Option.get_some]
  simpa only [hg] using coreExec_of_sl ci cid pc n hload hnt hnp hpc hs (hg.symm ▸ hpre)

theorem coreExec_castEvs3 {ci : CoreImg} {cid : CoreId}
    {e1 e2 : List (W32 × CommEvent)} {c1 c2 : BioCoreState} {im1 im2 : Imem}
    (h : CoreExec ci cid e1 c1 im1 c2 im2) (heq : e1 = e2) :
    CoreExec ci cid e2 c1 im1 c2 im2 := heq ▸ h

theorem addr_add_toNat3 {a : W32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp_bv
  omega

theorem addr_wordIdx_toNat3 {a : W32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem bv32_add_assoc_const3 (a b c : W32) : a + b + c = a + (b + c) := by grind

theorem bv32_sub_one_eq_ofNat3 {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  have hsum : n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv32_ofNat_bne_zero3 {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

theorem bv32_srli31_toNat3 (x : W32) : (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv32_strip_top_toNat3 (x : W32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  have h1 : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h2 : ((x <<< 1).ushiftRight 1).toNat = (x <<< 1).toNat / 2 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h2, h1]
  omega

theorem bv32_or_hi31_toNat3 (x : W32) :
    (0x80000000#32 ||| x).toNat = 2 ^ 31 + x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toNat_or, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl]
  have h1 : 2 ^ 31 ||| x.toNat = 2 ^ 31 ||| (x.toNat % 2 ^ 31) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : i < 31
    · simp [h, show 31 ≠ i by omega]
    · by_cases h31 : i = 31
      · subst h31; simp
      · have h2 : x.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow h2, show ¬(i < 31) by omega, show 31 ≠ i by omega]
  rw [h1]
  simpa [Nat.mul_one] using
    (Nat.two_pow_add_eq_or_of_lt (i := 31) (b := x.toNat % 2 ^ 31)
      (Nat.mod_lt x.toNat (by decide)) 1).symm

theorem ite_bv1_toNat3 (c : Bool) :
    (if c then (1#32 : W32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

theorem int64_ofNat_setWidth3 (n : Nat) (hn : n < 2 ^ 32) :
    (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : (Int64.ofNat n).toBitVec.toNat = n := by
    change (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h1]

theorem append_head_eq3 {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) :
    a ++ b = c ++ d := by rw [h1, h2]

def isPureMiniOp3 : MiniOp3 → Bool
  | .nop | .bin .. | .imm .. | .fifoPush .. | .fifoPushZero .. | .evSet .. | .evClr .. => true
  | _ => false

theorem slBlockPre3_of_pure3 (ci : CoreImg) (cid : CoreId) :
    ∀ (ops : List (Nat × MiniOp3 × Nat)),
      (ops.all fun e => isPureMiniOp3 e.2.1) = true →
      ∀ c im inVals, SLBlockPre3 ci cid ops c im inVals
  | [], _, _, _, _ => trivial
  | (_, op, _) :: rest, hall, c, im, inVals => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    refine ⟨?_, slBlockPre3_of_pure3 ci cid rest hall.2 _ _ _⟩
    cases op <;> simp [isPureMiniOp3] at hall
    all_goals trivial

theorem setSReg_with_pc3 (c : BioCoreState) (r : Reg) (v pc : W32) :
    setSReg { c with pc := pc } r v = { setSReg c r v with pc := pc } := by
  cases r <;> rfl

theorem setSReg_x5_3 (c : BioCoreState) (v : W32) :
    setSReg c .x5 v = { c with regs := { c.regs with X5 := v } } := rfl

theorem setSReg_x13_3 (c : BioCoreState) (v : W32) :
    setSReg c .x13 v = { c with regs := { c.regs with X13 := v } } := rfl

theorem readWords8_of_sp3 (im : Imem) (base : W32) :
    readWords im base 8 =
      [im.readWord (base.extractLsb' 2 10),
       im.readWord ((base + 4#32).extractLsb' 2 10),
       im.readWord ((base + 8#32).extractLsb' 2 10),
       im.readWord ((base + 12#32).extractLsb' 2 10),
       im.readWord ((base + 16#32).extractLsb' 2 10),
       im.readWord ((base + 20#32).extractLsb' 2 10),
       im.readWord ((base + 24#32).extractLsb' 2 10),
       im.readWord ((base + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const3]
  rfl

theorem readWords_12_split3 (im : Imem) (sp : W32) :
    readWords im sp 12 = readWords im sp 4 ++ readWords im (sp + 16#32) 8 := by
  simp only [readWords, bv32_add_assoc_const3, List.cons_append, List.nil_append]
  rfl

theorem imemAgreeOutside_readWords3 {im₁ im₂ : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im₁ im₂ lo hi) {base : W32} {n : Nat}
    (hHi : base.toNat + 4 * n ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (hDisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWords im₂ base n = readWords im₁ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : im₂.readWord (base.extractLsb' 2 10) = im₁.readWord (base.extractLsb' 2 10) := by
      have hi0 := addr_wordIdx_toNat3 (a := base) (by omega)
      exact hag (base.extractLsb' 2 10) (by omega)
    have h4 : (base + 4#32).toNat = base.toNat + 4 := addr_add_toNat3 (by omega)
    rw [h0, ih (by omega) (by omega) (by omega)]

theorem sl_then3 (ci : CoreImg) (cid : CoreId) (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : ci.decodeSLBlock pc n = some ops)
    {evs0 : List (W32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {inVals : List W32}
    (he0 : CoreExec ci cid evs0 c0 im0 c1 im1)
    (hload : ci.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre3 ci cid ops c1 im1 inVals) :
    let res := evalSLBlock3 cid ops c1 im1 inVals
    CoreExec ci cid (evs0 ++ res.2.2.2) c0 im0 res.1 res.2.1 ∧ ci.Loaded res.2.1 := by
  obtain ⟨he1, hld1, _⟩ := coreExec_of_sl_eq3 ci cid pc n ops hdec hload hnt hnp hpc hpre
  exact ⟨he0.trans he1, hld1⟩

theorem jal_call3 (ci : CoreImg) (cid : CoreId) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat)
    (link tgt : W32) (hchk : ci.checkJalAt pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    {evs0 : List (W32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (he0 : CoreExec ci cid evs0 c0 im0 c1 im1)
    (hload : ci.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc) :
    ∃ c2, c2 = { setSReg c1 rd link with pc := tgt } ∧
      CoreExec ci cid (evs0 ++ [(BitVec.ofNat 32 pc, CommEvent.local)]) c0 im0 c2 im1 :=
  ⟨_, rfl,
    he0.trans (coreExec_jal_tgt ci cid pc rd ofs sz link tgt hchk hlink htgt hload hnt hnp hpc)⟩

theorem branch_then3 (ci : CoreImg) (cid : CoreId) (pc funct3 : Nat) (rs1 rs2 : Reg)
    (imm : Int64) (sz : Nat) (tgt fall : W32)
    (hchk : ci.checkBranchAt pc funct3 rs1 rs2 imm sz = true)
    (htgt : (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    {evs0 : List (W32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (he0 : CoreExec ci cid evs0 c0 im0 c1 im1)
    (hload : ci.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc) :
    CoreExec ci cid (evs0 ++ [(BitVec.ofNat 32 pc, CommEvent.local)]) c0 im0
      { c1 with pc := if branchTaken funct3 (getSReg c1 rs1) (getSReg c1 rs2) then tgt else
        fall } im1 :=
  he0.trans (coreExec_branch_tgt ci cid pc funct3 rs1 rs2 imm sz tgt fall hchk htgt hfall
    hload hnt hnp hpc)

theorem imem_write_base_ne3 (im : Imem) {base : W32} {off1 off2 : Nat} (v : W32)
    (h1 : base.toNat + off1 < 0x1000) (h2 : base.toNat + off2 < 0x1000)
    (hAl : base.toNat % 4 = 0) (hm1 : off1 % 4 = 0) (hm2 : off2 % 4 = 0) (hne : off1 ≠ off2) :
    (im.writeWord ((base + BitVec.ofNat 32 off1).extractLsb' 2 10) v).readWord
      ((base + BitVec.ofNat 32 off2).extractLsb' 2 10) =
      im.readWord ((base + BitVec.ofNat 32 off2).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  have ha := addr_add_toNat3 (a := base) (k := off1) (by omega)
  have hb := addr_add_toNat3 (a := base) (k := off2) (by omega)
  rw [addr_wordIdx_toNat3 (by omega), addr_wordIdx_toNat3 (by omega), ha, hb] at h; omega

macro "dsimp_sl3" "[" xs:term,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp only [$[$xs:term],*, evalSLBlock3, SLBlockPre3, MiniPre3, execMini3, evalImmOp3,
    evalBinOp, setSReg, getSReg, BioRegs.set, BioRegs.get] $[$loc]?)

macro "dsimp_sl3" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp only [evalSLBlock3, SLBlockPre3, MiniPre3, execMini3, evalImmOp3,
    evalBinOp, setSReg, getSReg, BioRegs.set, BioRegs.get] $[$loc]?)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
