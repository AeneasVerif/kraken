/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import Kraken.RISCV.Regs
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Internal Reflective Machine-Code Stepping Engine (`X25519_1Bio.StepEngine`)

Private/internal stepping engine for proving subroutine and full-program theorems of
`x25519_tput_1core_sg` directly over `BioIsa.stepCore`. Imported **privately** (`import`, never
`public import`) by verification modules so ZERO `Kraken` types leak into exported theorem
signatures.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open Kraken.RISCV

@[expose] public section

/-! ## 1. Scratch-GPR Accessors (`x0..x15, x26, x27`) -/

def getSReg (c : BioCoreState) (r : Reg) : BitVec 32 :=
  match r with
  | .x26 => c.gpioMask
  | .x27 => c.eventMask
  | _ => c.regs.get r

def setSReg (c : BioCoreState) (r : Reg) (v : BitVec 32) : BioCoreState :=
  match r with
  | .x0 => c
  | .x26 => { c with gpioMask := v }
  | .x27 => { c with eventMask := v }
  | _ => { c with regs := c.regs.set r v }

def isSReg (r : Reg) : Bool :=
  r.toNat < 16 || r == .x26 || r == .x27

def isWritableSReg (r : Reg) : Bool :=
  r != .x0 && isSReg r

theorem getSReg_setSReg_same (c : BioCoreState) {r : Reg} (hw : isWritableSReg r = true)
    (v : BitVec 32) : getSReg (setSReg c r v) r = v := by
  cases r <;> first | rfl | exact absurd hw (by decide)

theorem getSReg_setSReg_ne (c : BioCoreState) {r₁ r₂ : Reg} (hne : r₁ ≠ r₂)
    (v : BitVec 32) : getSReg (setSReg c r₁ v) r₂ = getSReg c r₂ := by
  cases r₁ <;> cases r₂ <;> first | exact absurd rfl hne | rfl

/-! ## 2. Straight-Line Micro-Operations (`MiniOp`) & Block Decoder -/

inductive BinOp where
  | add | sub | xor | and | or | sltu | mul | mulh | mulhsu | mulhu
  deriving DecidableEq, Repr

inductive ImmOp where
  | addi | andi | slli | srli | srai | lui
  deriving DecidableEq, Repr

inductive MiniOp where
  | bin (op : BinOp) (rd rs1 rs2 : Reg)
  | imm (op : ImmOp) (rd rs1 : Reg) (v : Int64)
  | lw (rd base : Reg) (ofs : Int64)
  | sw (rs2 base : Reg) (ofs : Int64)
  | fifoPush (fid : FifoId) (rs : Reg)
  | fifoPushZero (fid : FifoId)
  | fifoPop (rd : Reg) (fid : FifoId)
  deriving DecidableEq, Repr

def evalBinOp : BinOp → BitVec 32 → BitVec 32 → BitVec 32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .xor, a, b => a ^^^ b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .sltu, a, b => if a.ult b then 1#32 else 0#32
  | .mul, a, b => a * b
  | .mulh, a, b => rvMulh a b
  | .mulhsu, a, b => rvMulhsu a b
  | .mulhu, a, b => rvMulhu a b

def evalImmOp : ImmOp → BitVec 32 → Int64 → BitVec 32
  | .addi, a, v => a + v.toBitVec.setWidth 32
  | .andi, a, v => a &&& v.toBitVec.setWidth 32
  | .slli, a, v => a <<< v.toBitVec.toNat
  | .srli, a, v => a.ushiftRight v.toBitVec.toNat
  | .srai, a, v => a.sshiftRight v.toBitVec.toNat
  | .lui, _, v => (v.toBitVec.setWidth 32) <<< 12

def fifoReg (fid : FifoId) : Reg :=
  match fid.val with
  | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19

def regToFifoId? : Reg → Option FifoId
  | .x16 => some 0
  | .x17 => some 1
  | .x18 => some 2
  | .x19 => some 3
  | _ => none

def opToMini? : Operation → Option MiniOp
  | .ADD rd rs1 rs2 =>
    if rs1 == .x0 then
      match regToFifoId? rd, regToFifoId? rs2 with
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
  | .MUL rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mul rd rs1 rs2) else none
  | .MULH rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulh rd rs1 rs2) else none
  | .MULHSU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhsu rd rs1 rs2) else none
  | .MULHU rd rs1 rs2 =>
    if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin .mulhu rd rs1 rs2) else none
  | .ADDI rd rs1 (.int64 imm) =>
    if rs1 == .x0 && imm == 0 then
      match regToFifoId? rd with
      | some fid => some (.fifoPushZero fid)
      | none => if isWritableSReg rd then some (.imm .addi rd rs1 imm) else none
    else if isWritableSReg rd && isSReg rs1 then some (.imm .addi rd rs1 imm) else none
  | .ANDI rd rs1 (.int64 imm) =>
    if isWritableSReg rd && isSReg rs1 then some (.imm .andi rd rs1 imm) else none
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

def decodeMiniAt (pc : Nat) : Option (MiniOp × Nat) :=
  if pc % 2 == 0 && pc < 3856 &&
      (pc + 2 < 3856 || (x25519HwAt (pc / 2)).extractLsb' 0 2 != 3#2) then
    match x25519DecodeAt pc with
    | some d =>
      if bioWellFormedInstr d then
        match opToMini? d.instr.op with
        | some op => some (op, d.size)
        | none => none
      else none
    | none => none
  else none

def decodeSLBlock : Nat → Nat → Option (List (Nat × MiniOp × Nat))
  | _, 0 => some []
  | pc, n + 1 =>
    match decodeMiniAt pc with
    | none => none
    | some (op, sz) =>
      match decodeSLBlock (pc + sz) n with
      | none => none
      | some rest => some ((pc, op, sz) :: rest)

def MiniPre (op : MiniOp) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  match op with
  | .bin _ _ _ _ | .imm _ _ _ _ => True
  | .lw _ base ofs => isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)
  | .sw _ base ofs => isStackAddr (getSReg c base + ofs.toBitVec.setWidth 32)
  | .fifoPush fid _ | .fifoPushZero fid => (sh.fifos.get fid).writable = true
  | .fifoPop _ fid => (sh.fifos.get fid).readable = true

def execMini (op : MiniOp) (sz : Nat)
    (c : BioCoreState) (sh : BioSharedState) : BioCoreState × BioSharedState :=
  let nextPc := c.pc + BitVec.ofNat 32 sz
  match op with
  | .bin bop rd rs1 rs2 =>
    ({ setSReg c rd (evalBinOp bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc }, sh)
  | .imm iop rd rs1 v =>
    ({ setSReg c rd (evalImmOp iop (getSReg c rs1) v) with pc := nextPc }, sh)
  | .lw rd base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := (sh.imems.get 0).readWord (addr.extractLsb' 2 10)
    ({ setSReg c rd v with pc := nextPc }, sh)
  | .sw rs2 base ofs =>
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := (sh.imems.get 0).writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    ({ c with pc := nextPc }, { sh with imems := sh.imems.set 0 im' })
  | .fifoPush fid rs =>
    let f' := (sh.fifos.get fid).push (getSReg c rs)
    ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' })
  | .fifoPushZero fid =>
    let f' := (sh.fifos.get fid).push 0#32
    ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' })
  | .fifoPop rd fid =>
    let (v, f') := (sh.fifos.get fid).pop
    ({ setSReg c rd v with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' })

/-! ## 3. Private `stepCoreCleanOp` Proof Helpers (Zero Simp Bombs) -/

private theorem bv32_mask_not1_idem (x : BitVec 32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases (~~~1#32).getLsbD i <;> rfl

private theorem pc_next_even {pc sz : Nat} (heven : pc % 2 = 0) (hsz : sz = 2 ∨ sz = 4)
    (hlt : pc < 3856) :
    ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 sz := by
  rw [bv32_even_and_not1 heven (by omega)]
  have hadd : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd]
  exact bv32_even_and_not1 (by rcases hsz with rfl | rfl <;> omega)
    (by rcases hsz with rfl | rfl <;> omega)

private theorem int64_setWidth32_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem sreg_no_fifo {r : Reg} (hr : isSReg r = true) : fifoMaskOfReg r = 0#4 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_no_event {r : Reg} (hr : isSReg r = true) : (some r == some .x30) = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_no_wb {r : Reg} (hr : isSReg r =
  true) (sh : BioSharedState) (env : BioCoreEnv) :
    checkWriteBlock sh env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem sreg_applyDeviceWrite {r : Reg} (hr : isWritableSReg r = true)
    (c : BioCoreState) (sh : BioSharedState) (v : BitVec 32) :
    applyDeviceWrite c sh r v = (setSReg c r v, sh) := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem wsreg_ne_x0 {r : Reg} (hr : isWritableSReg r = true) : r ≠ .x0 := by
  cases r <;> first | exact absurd hr (by decide) | decide

private theorem wsreg_beq_x0_false {r : Reg} (hr : isWritableSReg r = true) : (r == .x0) = false :=
  by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem wsreg_isSReg {r : Reg} (hr : isWritableSReg r = true) : isSReg r = true := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem set_sreg_get_same (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    {r : Reg} (hr : isSReg r = true) :
    (if r.toNat ≥ 16 then c.regs.toRegFile.set r (readBioReg 0 c sh env r)
      else c.regs.toRegFile).get r =
      getSReg c r := by
  cases r <;> first
    | exact absurd hr (by decide)
    | rfl
    | (dsimp only [Reg.toNat]; rw [if_pos (by decide), RegFile.get_set_same _ (by decide)]; rfl)

private theorem toRegFile_get_sreg_lt16 (c : BioCoreState) {r : Reg} (h : r.toNat < 16) :
    c.regs.toRegFile.get r = getSReg c r := by
  cases r <;> first | rfl | exact absurd h (by decide)

private theorem archEvalRegs_get_sreg_1 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    {op : Operation} {r1 : Reg} (hs : opSrcRegs op = (some r1, none)) (h1 : isSReg r1 = true) :
    (archEvalRegs 0 c sh env op).get r1 = getSReg c r1 := by
  unfold archEvalRegs; rw [hs]; dsimp only
  exact set_sreg_get_same c sh env h1

private theorem archEvalRegs_get_sreg_2 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    {op : Operation} {r1 r2 : Reg} (hs : opSrcRegs op = (some r1, some r2))
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    (archEvalRegs 0 c sh env op).get r1 = getSReg c r1 ∧
    (archEvalRegs 0 c sh env op).get r2 = getSReg c r2 := by
  unfold archEvalRegs; rw [hs]; dsimp only
  have hge_ne0 : ∀ r : Reg,
    r.toNat ≥ 16 → r ≠ .x0 := fun r h h0 => by subst h0; exact absurd h (by decide)
  have hge_read : ∀ r : Reg, isSReg r = true → r.toNat ≥ 16 →
      readBioReg 0 c sh env r = getSReg c r := fun r hr hge => by
    cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hge (by decide)
  constructor
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      by_cases heq : r1 = r2
      · subst heq; rw [RegFile.get_set_same _ (hge_ne0 r1 h2ge)]; exact hge_read r1 h1 h2ge
      · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]; exact set_sreg_get_same c sh env h1
    · simp only [h2ge, ↓reduceIte]; exact set_sreg_get_same c sh env h1
  · by_cases h2ge : r2.toNat ≥ 16
    · simp only [h2ge, ↓reduceIte]
      rw [RegFile.get_set_same _ (hge_ne0 r2 h2ge)]; exact hge_read r2 h2 h2ge
    · simp only [h2ge, ↓reduceIte]
      have hr2_16 : r2.toNat < 16 := by omega
      by_cases h1ge : r1.toNat ≥ 16
      · simp only [h1ge, ↓reduceIte]
        have hne : r1 ≠ r2 := fun h => by subst h; omega
        rw [RegFile.get_set_of_ne _ hne, toRegFile_get_sreg_lt16 c hr2_16]
      · simp only [h1ge, ↓reduceIte]; exact toRegFile_get_sreg_lt16 c hr2_16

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

private def mkBinOp : BinOp → Reg → Reg → Reg → Operation
  | .add, rd, r1, r2 => .ADD rd r1 r2
  | .sub, rd, r1, r2 => .SUB rd r1 r2
  | .xor, rd, r1, r2 => .XOR rd r1 r2
  | .and, rd, r1, r2 => .AND rd r1 r2
  | .or, rd, r1, r2 => .OR rd r1 r2
  | .sltu, rd, r1, r2 => .SLTU rd r1 r2
  | .mul, rd, r1, r2 => .MUL rd r1 r2
  | .mulh, rd, r1, r2 => .MULH rd r1 r2
  | .mulhsu, rd, r1, r2 => .MULHSU rd r1 r2
  | .mulhu, rd, r1, r2 => .MULHU rd r1 r2

private theorem stepCoreCleanOp_sreg_bin (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (bop : BinOp) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp 0 c sh env (mkBinOp bop rd rs1 rs2) sz =
      ({ setSReg c rd (evalBinOp bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1; have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1; have he2 := sreg_no_event h2
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd; have hrdne := wsreg_beq_x0_false hrd
  have hs : opSrcRegs (mkBinOp bop rd rs1 rs2) = (some rs1, some rs2) := by cases bop <;> rfl
  have hrb : checkArchReadBlock c sh (mkBinOp bop rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    rw [hs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (mkBinOp bop rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask; rw [hs]; dsimp only; rw [hm1, hm2]; rfl
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 c sh env hs h1 h2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  cases bop <;> (
    unfold mkBinOp at hg1 hg2 ⊢
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.hasM, Config.rv32imc, evalBinOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hg2, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  )

private theorem sh_ofNat_toNat_eq {sh : Nat} (hsh : sh < 32) :
    (Int64.ofNat sh).toBitVec.toNat = sh := by
  grind [Int64.ofNat]

private theorem stepCoreCleanOp_sreg_imm (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (iop : ImmOp) (rd rs1 : Reg) (v : Int64) (sz : Nat) (op : Operation)
    (hop : match iop with
      | .addi => op = .ADDI rd rs1 (.int64 v)
      | .andi => op = .ANDI rd rs1 (.int64 v)
      | .slli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SLLI rd rs1 n
      | .srli => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRLI rd rs1 n
      | .srai => ∃ n, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRAI rd rs1 n
      | .lui => rs1 = .x0 ∧ op = .LUI rd (.int64 v))
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp 0 c sh env op sz =
      ({ setSReg c rd (evalImmOp iop (getSReg c rs1) v) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1; have he1 := sreg_no_event h1
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd; have hrdne := wsreg_beq_x0_false hrd
  cases iop with
  | addi =>
    subst hop
    have hrb : checkArchReadBlock c sh (.ADDI rd rs1 (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
    have ham : archFifoRdMask (.ADDI rd rs1 (.int64 v)) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
    have hg1 := archEvalRegs_get_sreg_1 c sh env (op := .ADDI rd rs1 (.int64 v)) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, evalImmOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | andi =>
    subst hop
    have hrb : checkArchReadBlock c sh (.ANDI rd rs1 (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
    have ham : archFifoRdMask (.ANDI rd rs1 (.int64 v)) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
    have hg1 := archEvalRegs_get_sreg_1 c sh env (op := .ANDI rd rs1 (.int64 v)) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, evalImmOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | slli =>
    rcases hop with ⟨n, hn, rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.SLLI rd rs1 n) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
    have ham : archFifoRdMask (.SLLI rd rs1 n) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
    have hg1 := archEvalRegs_get_sreg_1 c sh env (op := .SLLI rd rs1 n) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | srli =>
    rcases hop with ⟨n, hn, rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.SRLI rd rs1 n) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
    have ham : archFifoRdMask (.SRLI rd rs1 n) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
    have hg1 := archEvalRegs_get_sreg_1 c sh env (op := .SRLI rd rs1 n) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | srai =>
    rcases hop with ⟨n, hn, rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.SRAI rd rs1 n) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
    have ham : archFifoRdMask (.SRAI rd rs1 n) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
    have hg1 := archEvalRegs_get_sreg_1 c sh env (op := .SRAI rd rs1 n) rfl h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn, sh_ofNat_toNat_eq hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | lui =>
    rcases hop with ⟨rfl, rfl⟩
    have hrb : checkArchReadBlock c sh (.LUI rd (.int64 v)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
    unfold stepCoreCleanOp
    rw [hrb, show archFifoRdMask (.LUI rd (.int64 v)) = 0#4 from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalImmOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]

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

private theorem evalBioEffects_require_r {sh : BioSharedState} {addr : BitVec 32} {k} :
    evalBioEffects 0 sh (Kraken.require_access require_read_access addr 4#32 k) =
      evalBioEffects 0 sh (k ()) := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem evalBioEffects_require_w {sh : BioSharedState} {addr : BitVec 32} {k} :
    evalBioEffects 0 sh (Kraken.require_access require_write_access addr 4#32 k) =
      evalBioEffects 0 sh (k ()) := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem stepCoreCleanOp_sreg_lw (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd base : Reg) (ofs : Int64) (sz : Nat)
    (hrd : isWritableSReg rd = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    stepCoreCleanOp 0 c sh env (.LW rd ⟨base, .int64 ofs⟩) sz =
      ({ setSReg c rd ((sh.imems.get 0).readWord (addr.extractLsb' 2 10)) with pc := nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo hb; have he1 := sreg_no_event hb
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd; have hrdne := wsreg_beq_x0_false hrd
  have hrb : checkArchReadBlock c sh (.LW rd ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have ham : archFifoRdMask (.LW rd ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have hg1 := archEvalRegs_get_sreg_1 c sh env (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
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
    hrdne, Option.map_some, RegFile.get_set_same _ hrd0 _, bioReadWord32_of_local hloc.1,
    hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_sreg_sw (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs2 base : Reg) (ofs : Int64) (sz : Nat)
    (h2 : isSReg rs2 = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := (sh.imems.get 0).writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    stepCoreCleanOp 0 c sh env (.SW rs2 ⟨base, .int64 ofs⟩) sz =
      ({ c with pc := nextPc }, { sh with imems := sh.imems.set 0 im' }, .stepped) := by
  have hm1 := sreg_no_fifo hb; have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event hb; have he2 := sreg_no_event h2
  have hrb : checkArchReadBlock c sh (.SW rs2 ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (.SW rs2 ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have ⟨hgb, hg2⟩ := archEvalRegs_get_sreg_2 c sh env (op := .SW rs2 ⟨base, .int64 ofs⟩) rfl hb h2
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
    bioWriteWord32_of_local sh hloc.1, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

private theorem fifo_checkWriteBlock_none (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId)
    (hw : (sh.fifos.get fid).writable = true) :
    checkWriteBlock sh env (fifoReg fid) = none := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [fifoReg, checkWriteBlock, hw]; rfl

private theorem fifo_applyDeviceWrite (c : BioCoreState) (sh : BioSharedState) (fid : FifoId)
    (w : BitVec 32) :
    applyDeviceWrite c sh (fifoReg fid) w =
      (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w) }) := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem fifoReg_ne_x0 (fid : FifoId) : fifoReg fid ≠ .x0 := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => intro h; cases h

private theorem fifoReg_beq_x0 (fid : FifoId) : (fifoReg fid == .x0) = false := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem stepCoreCleanOp_fifoPush (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : isSReg rs = true) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f' := (sh.fifos.get fid).push (getSReg c rs)
    stepCoreCleanOp 0 c sh env (.ADD (fifoReg fid) .x0 rs) sz =
      ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  have hm := sreg_no_fifo hrs; have he := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADD (fifoReg fid) .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm, he]; rfl
  have ham : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm]; rfl
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2 c sh env (op := .ADD (fifoReg fid) .x0 rs) rfl rfl hrs
  have hcw := fifo_checkWriteBlock_none sh env fid hw
  have hdw := fifo_applyDeviceWrite c sh fid
  have hrd0 := fifoReg_ne_x0 fid; have hrdne := fifoReg_beq_x0 fid
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADD (fifoReg fid) .x0 rs) = false from rfl, RegFile.get_set_same _ hrd0 _,
    hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add, hcw, hdw, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem]

private theorem stepCoreCleanOp_fifoPushZero (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fid : FifoId) (sz : Nat)
    (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f' := (sh.fifos.get fid).push 0#32
    stepCoreCleanOp 0 c sh env (.ADDI (fifoReg fid) .x0 (.int64 0)) sz =
      ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  have hrb : checkArchReadBlock c sh (.ADDI (fifoReg fid) .x0 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  have hcw := fifo_checkWriteBlock_none sh env fid hw
  have hdw := fifo_applyDeviceWrite c sh fid
  have hrd0 := fifoReg_ne_x0 fid; have hrdne := fifoReg_beq_x0 fid
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADDI (fifoReg fid) .x0 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!]
  have hg0 : (archEvalRegs 0 c sh env (.ADDI (fifoReg fid) .x0 (.int64 0))).get .x0 = 0#32 := by
    dsimp only [archEvalRegs, opSrcRegs]; rfl
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADDI (fifoReg fid) .x0 (.int64 0)) = false from rfl,
    RegFile.get_set_same _ hrd0 _, hg0, BitVec.zero_add, hcw, hdw, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem]
  rfl

private theorem stepCoreCleanOp_fifoPop (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat)
    (hrd : isWritableSReg rd = true) (hr : (sh.fifos.get fid).readable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (v, f') := (sh.fifos.get fid).pop
    stepCoreCleanOp 0 c sh env (.ADD rd .x0 (fifoReg fid)) sz =
      ({ setSReg c rd v with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' },
        .stepped) := by
  have hcw := sreg_no_wb (wsreg_isSReg hrd)
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } env
  have hdw := sreg_applyDeviceWrite hrd c
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  have hrd0 := wsreg_ne_x0 hrd; have hrdne := wsreg_beq_x0_false hrd
  have hpeek : (sh.fifos.get fid).peek = (sh.fifos.get fid).pop.1 := by
    cases h : (sh.fifos.get fid).entries <;> simp [BioFifo.peek, BioFifo.pop, h]
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 (fifoReg fid)) = none := by
    match fid with
    | ⟨0, _⟩ =>
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      have hr' : (sh.fifos.get 0).readable = true := hr
      simp [show (0#4 ||| 1#4 : BitVec 4) = 1#4 from rfl, hr']
      intro h; exact absurd h (by decide)
    | ⟨1, _⟩ =>
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      have hr' : (sh.fifos.get 1).readable = true := hr
      simp [show (0#4 ||| 2#4 : BitVec 4) = 2#4 from rfl, hr']
      intro h; exact absurd h (by decide)
    | ⟨2, _⟩ =>
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      have hr' : (sh.fifos.get 2).readable = true := hr
      simp [show (0#4 ||| 4#4 : BitVec 4) = 4#4 from rfl, hr']
      intro h; exact absurd h (by decide)
    | ⟨3, _⟩ =>
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      have hr' : (sh.fifos.get 3).readable = true := hr
      simp [show (0#4 ||| 8#4 : BitVec 4) = 8#4 from rfl, hr']
      intro h; exact absurd h (by decide)
  have hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 (fifoReg fid))) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
    match fid with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      unfold popMaskedFifos archFifoRdMask fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      simp [show (0#4 ||| 1#4 : BitVec 4) = 1#4 from rfl,
        show (0#4 ||| 2#4 : BitVec 4) = 2#4 from rfl,
        show (0#4 ||| 4#4 : BitVec 4) = 4#4 from rfl,
        show (0#4 ||| 8#4 : BitVec 4) = 8#4 from rfl]
  have hgf : (archEvalRegs 0 c sh env (.ADD rd .x0 (fifoReg fid))).get (fifoReg fid) =
      (sh.fifos.get fid).peek := by
    match fid with
    | ⟨0, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x16 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    | ⟨1, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x17 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    | ⟨2, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x18 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    | ⟨3, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x19 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
  have hg0 : (archEvalRegs 0 c sh env (.ADD rd .x0 (fifoReg fid))).get .x0 = 0#32 := by
    match fid with
    | ⟨0, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x16 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_of_ne _ (by decide)]; rfl
    | ⟨1, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x17 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_of_ne _ (by decide)]; rfl
    | ⟨2, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x18 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_of_ne _ (by decide)]; rfl
    | ⟨3, _⟩ =>
      dsimp only [archEvalRegs, opSrcRegs, fifoReg]
      simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x19 ≥ 16 by decide,
        ↓reduceIte]
      rw [RegFile.get_set_of_ne _ (by decide)]; rfl
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADD rd .x0 (fifoReg fid)) = false from rfl, RegFile.get_set_same _ hrd0 _,
    hg0, hgf, hpeek, BitVec.zero_add, hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

/-! ## 4. Main Straight-Line & Block Soundness Theorems -/

private theorem regToFifoId?_some_eq {r : Reg} {fid : FifoId} (h : regToFifoId? r = some fid) :
    r = fifoReg fid := by
  cases r <;> cases h <;> rfl

private theorem reg_beq_x0_eq {r : Reg} (h : (r == .x0) = true) : r = .x0 := by
  cases r <;> first | rfl | cases h

theorem stepCore_of_decodeMiniAt {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {op : MiniOp} {sz : Nat}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hdec : decodeMiniAt pc = some (op, sz))
    (hpre : MiniPre op c sh) :
    (∀ env : BioCoreEnv, stepCore 0 c sh env =
      ((execMini op sz c sh).1, (execMini op sz c sh).2, .stepped)) ∧
    x25519Loaded (execMini op sz c sh).2 ∧
    BioNonFifoFrame sh (execMini op sz c sh).2 ∧
    (execMini op sz c sh).1.trapped = false ∧
    (execMini op sz c sh).1.pendingWb = none ∧
    (execMini op sz c sh).1.pc = BitVec.ofNat 32 (pc + sz) := by
  unfold decodeMiniAt at hdec
  split at hdec
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨heven, hlt⟩, h16⟩
    cases hd : x25519DecodeAt pc with
    | none => rw [hd] at hdec; cases hdec
    | some d =>
      rw [hd] at hdec; dsimp only at hdec
      cases hwf : bioWellFormedInstr d
      · rw [hwf] at hdec; cases hdec
      · rw [hwf] at hdec; simp only [↓reduceIte] at hdec
        cases hm : opToMini? d.instr.op with
        | none => rw [hm] at hdec; cases hdec
        | some op' =>
          rw [hm] at hdec; cases hdec
          have hsz24 := bioDecode_size_2_or_4 hd
          have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
              (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
            rw [hpc, bioDecode_x25519 hload heven hlt h16]; exact hd
          have hclean : ∀ env, stepCore 0 c sh env =
              stepCoreCleanOp 0 c sh env d.instr.op d.size := fun env =>
            stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf
          have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
              c.pc + BitVec.ofNat 32 d.size := by
            rw [hpc]; exact pc_next_even heven hsz24 hlt
          have hpcAdd : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (pc + d.size) := by
            rw [hpc]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          have hsetPres : ∀ r v, (setSReg c r v).trapped = false ∧
            (setSReg c r v).pendingWb = none := by
            intro r v; cases r <;> exact ⟨hnt, hnp⟩
          cases hop : d.instr.op with
          | ADD rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            by_cases hrs1 : (rs1 == .x0) = true
            · simp only [hrs1, ↓reduceIte] at hm
              have hrs1Eq := reg_beq_x0_eq hrs1; subst hrs1Eq
              cases hfrd : regToFifoId? rd with
              | some fid =>
                rw [hfrd] at hm; cases hfr2 : regToFifoId? rs2 with
                | none =>
                  rw [hfr2] at hm
                  cases hs2 : isSReg rs2 <;> simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hm
                  · cases hm
                  · cases hm; have hrdEq := regToFifoId?_some_eq hfrd; subst hrdEq
                    refine ⟨fun env => ?_, hload, .refl sh, hnt, hnp, hpcAdd⟩
                    rw [hclean env, hop, stepCoreCleanOp_fifoPush c sh env fid rs2 d.size hs2 hpre,
                      hnextEq]; rfl
                | some _ => rw [hfr2] at hm; cases hm
              | none =>
                rw [hfrd] at hm; cases hfr2 : regToFifoId? rs2 with
                | some fid =>
                  rw [hfr2] at hm
                  cases hwd : isWritableSReg rd <;>
                    simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hm
                  · cases hm
                  · cases hm; have hr2Eq := regToFifoId?_some_eq hfr2; subst hr2Eq
                    refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2,
                      hpcAdd⟩
                    rw [hclean env, hop, stepCoreCleanOp_fifoPop c sh env rd fid d.size hwd hpre,
                      hnextEq]; rfl
                | none =>
                  rw [hfr2] at hm
                  cases hcond2 : (isWritableSReg rd && isSReg rs2) <;>
                    simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
                  · cases hm
                  · cases hm; simp only [Bool.and_eq_true] at hcond2
                    refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2,
                      hpcAdd⟩
                    have hbin := stepCoreCleanOp_sreg_bin c sh env .add rd .x0 rs2 d.size
                      hcond2.1 rfl hcond2.2
                    dsimp only [mkBinOp] at hbin
                    rw [hclean env, hop, hbin, hnextEq]; rfl
            · simp only [hrs1, Bool.false_eq_true, ↓reduceIte] at hm
              cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
                simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
              · cases hm
              · cases hm; simp only [Bool.and_eq_true] at hcond2
                refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
                have hbin := stepCoreCleanOp_sreg_bin c sh env .add rd rs1 rs2 d.size
                  hcond2.1.1 hcond2.1.2 hcond2.2
                dsimp only [mkBinOp] at hbin
                rw [hclean env, hop, hbin, hnextEq]; rfl
          | SUB rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .sub rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | XOR rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .xor rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | AND rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .and rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | OR rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .or rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | SLTU rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .sltu rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | MUL rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .mul rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | MULH rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .mulh rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | MULHSU rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .mulhsu rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | MULHU rd rs1 rs2 =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (isWritableSReg rd && isSReg rs1 && isSReg rs2) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              have hbin := stepCoreCleanOp_sreg_bin c sh env .mulhu rd rs1 rs2 d.size
                hcond2.1.1 hcond2.1.2 hcond2.2
              dsimp only [mkBinOp] at hbin
              rw [hclean env, hop, hbin, hnextEq]; rfl
          | ADDI rd rs1 ce =>
            cases ce with
            | int64 imm =>
              rw [hop] at hm; unfold opToMini? at hm
              by_cases hz : (rs1 == .x0 && imm == 0) = true
              · simp only [hz, ↓reduceIte] at hm
                simp only [Bool.and_eq_true] at hz
                have hrs1Eq := reg_beq_x0_eq hz.1; subst hrs1Eq
                have himm0 : imm = 0 := beq_iff_eq.mp hz.2; subst himm0
                cases hfrd : regToFifoId? rd with
                | some fid =>
                  rw [hfrd] at hm; cases hm
                  have hrdEq := regToFifoId?_some_eq hfrd; subst hrdEq
                  refine ⟨fun env => ?_, hload, .refl sh, hnt, hnp, hpcAdd⟩
                  rw [hclean env, hop, stepCoreCleanOp_fifoPushZero c sh env fid d.size hpre,
                    hnextEq]; rfl
                | none =>
                  rw [hfrd] at hm
                  cases hwd : isWritableSReg rd <;>
                    simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hm
                  · cases hm
                  · cases hm
                    refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2,
                      hpcAdd⟩
                    rw [hclean env, hop,
                      stepCoreCleanOp_sreg_imm c sh env .addi rd .x0 0 d.size _ rfl hwd rfl,
                      hnextEq]; rfl
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hm
                cases hcond2 : (isWritableSReg rd && isSReg rs1) <;>
                  simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
                · cases hm
                · cases hm; simp only [Bool.and_eq_true] at hcond2
                  refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2,
                    hpcAdd⟩
                  rw [hclean env, hop,
                    stepCoreCleanOp_sreg_imm c sh env .addi rd rs1 imm d.size _ rfl
                      hcond2.1 hcond2.2, hnextEq]; rfl
            | _ => rw [hop] at hm; cases hm
          | ANDI rd rs1 ce =>
            cases ce with
            | int64 imm =>
              rw [hop] at hm; unfold opToMini? at hm
              cases hcond2 : (isWritableSReg rd && isSReg rs1) <;>
                simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
              · cases hm
              · cases hm; simp only [Bool.and_eq_true] at hcond2
                refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
                rw [hclean env, hop,
                  stepCoreCleanOp_sreg_imm c sh env .andi rd rs1 imm d.size _ rfl
                    hcond2.1 hcond2.2, hnextEq]; rfl
            | _ => rw [hop] at hm; cases hm
          | SLLI rd rs1 n =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (decide (n < 32) && isWritableSReg rd && isSReg rs1) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              rw [hclean env, hop,
                stepCoreCleanOp_sreg_imm c sh env .slli rd rs1 (Int64.ofNat n) d.size _
                  ⟨n, hcond2.1.1, rfl, rfl⟩ hcond2.1.2 hcond2.2, hnextEq]; rfl
          | SRLI rd rs1 n =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (decide (n < 32) && isWritableSReg rd && isSReg rs1) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              rw [hclean env, hop,
                stepCoreCleanOp_sreg_imm c sh env .srli rd rs1 (Int64.ofNat n) d.size _
                  ⟨n, hcond2.1.1, rfl, rfl⟩ hcond2.1.2 hcond2.2, hnextEq]; rfl
          | SRAI rd rs1 n =>
            rw [hop] at hm; unfold opToMini? at hm
            cases hcond2 : (decide (n < 32) && isWritableSReg rd && isSReg rs1) <;>
              simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
              rw [hclean env, hop,
                stepCoreCleanOp_sreg_imm c sh env .srai rd rs1 (Int64.ofNat n) d.size _
                  ⟨n, hcond2.1.1, rfl, rfl⟩ hcond2.1.2 hcond2.2, hnextEq]; rfl
          | LUI rd ce =>
            cases ce with
            | int64 imm =>
              rw [hop] at hm; unfold opToMini? at hm
              cases hwd : isWritableSReg rd <;>
                simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hm
              · cases hm
              · cases hm
                refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcAdd⟩
                rw [hclean env, hop,
                  stepCoreCleanOp_sreg_imm c sh env .lui rd .x0 imm d.size _ ⟨rfl, rfl⟩ hwd rfl,
                  hnextEq]; rfl
            | _ => rw [hop] at hm; cases hm
          | LW rd src =>
            cases src with
            | mk base ce =>
              cases ce with
              | int64 ofs =>
                rw [hop] at hm; unfold opToMini? at hm
                cases hcond2 : (isWritableSReg rd && isSReg base) <;>
                  simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
                · cases hm
                · cases hm; simp only [Bool.and_eq_true] at hcond2
                  refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2,
                    hpcAdd⟩
                  rw [hclean env, hop,
                    stepCoreCleanOp_sreg_lw c sh env rd base ofs d.size hcond2.1 hcond2.2 hpre,
                    hnextEq]; rfl
              | _ => rw [hop] at hm; cases hm
          | SW rs2 dst =>
            cases dst with
            | mk base ce =>
              cases ce with
              | int64 ofs =>
                rw [hop] at hm; unfold opToMini? at hm
                cases hcond2 : (isSReg rs2 && isSReg base) <;>
                  simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hm
                · cases hm
                · cases hm; simp only [Bool.and_eq_true] at hcond2
                  have hloc := isStackAddr_to_local hpre
                  have hge := isStackAddr_wordIdx_ge hpre
                  refine ⟨fun env => ?_, ?_, ?_, hnt, hnp, hpcAdd⟩
                  · rw [hclean env, hop,
                      stepCoreCleanOp_sreg_sw c sh env rs2 base ofs d.size hcond2.1 hcond2.2 hloc,
                      hnextEq]; rfl
                  · dsimp only [execMini, x25519Loaded]; rw [Vec4.get_set_same]
                    exact x25519ImemLoaded_writeWord_stack hload hge _
                  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
                      fun c' hne => Vec4.get_set_of_ne _ hne.symm _⟩
              | _ => rw [hop] at hm; cases hm
          | _ => rw [hop] at hm; cases hm
  · cases hdec

def evalSLBlock : List (Nat × MiniOp × Nat) → BioCoreState → BioSharedState →
    BioCoreState × BioSharedState
  | [], c, sh => (c, sh)
  | (_, op, sz) :: rest, c, sh =>
    let (c1, sh1) := execMini op sz c sh
    evalSLBlock rest c1 sh1

def SLBlockPre : List (Nat × MiniOp × Nat) → BioCoreState → BioSharedState → Prop
  | [], _, _ => True
  | (_, op, sz) :: rest, c, sh =>
    MiniPre op c sh ∧
    let (c1, sh1) := execMini op sz c sh
    SLBlockPre rest c1 sh1

theorem bioExecPCs_of_slBlock :
    ∀ (n pc : Nat) (ops : List (Nat × MiniOp × Nat)) (c : BioCoreState) (sh : BioSharedState),
      decodeSLBlock pc n = some ops →
      x25519Loaded sh → c.trapped = false → c.pendingWb = none →
      c.pc = BitVec.ofNat 32 pc →
      SLBlockPre ops c sh →
      let (c', sh') := evalSLBlock ops c sh
      BioExecPCs (ops.map fun t => BitVec.ofNat 32 t.1) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none
  | 0, _, ops, c, sh, hdec, hload, hnt, hnp, _, _ => by
    cases hdec
    exact ⟨.nil c sh, hload, .refl sh, hnt, hnp⟩
  | n + 1, pc, ops, c, sh, hdec, hload, hnt, hnp, hpc, hpre => by
    unfold decodeSLBlock at hdec
    cases hd1 : decodeMiniAt pc with
    | none => rw [hd1] at hdec; cases hdec
    | some p =>
      rcases p with ⟨op, sz⟩; rw [hd1] at hdec; dsimp only at hdec
      cases hd2 : decodeSLBlock (pc + sz) n with
      | none => rw [hd2] at hdec; cases hdec
      | some rest =>
        rw [hd2] at hdec; cases hdec
        rcases hpre with ⟨hpre1, hpre2⟩
        obtain ⟨hstep1, hload1, hfr1, hnt1, hnp1, hpc1⟩ :=
          stepCore_of_decodeMiniAt hload hnt hnp hpc hd1 hpre1
        obtain ⟨hex2, hload2, hfr2, hnt2, hnp2⟩ :=
          bioExecPCs_of_slBlock n (pc + sz) rest (execMini op sz c sh).1 (execMini op sz c sh).2
            hd2 hload1 hnt1 hnp1 hpc1 hpre2
        refine ⟨?_, hload2, hfr1.trans hfr2, hnt2, hnp2⟩
        have hs1 : BioExecPCs [BitVec.ofNat 32 pc] c sh
            (execMini op sz c sh).1 (execMini op sz c sh).2 := by
          rw [← hpc]; exact .single hstep1
        exact hs1.trans hex2

/-! ## 5. Control-Flow, `x31` Clock Read, & Halt-Trap Lemmas -/

private theorem int64_add_setWidth32 (pc32 : BitVec 32) (ofs : Int64) :
    (Int64.ofBitVec (pc32.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      pc32 + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 : pc32.toNat % 2 ^ 64 = pc32.toNat := Nat.mod_eq_of_lt (by have := pc32.isLt; omega)
  rw [h1, Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩, Nat.add_mod,
    Nat.mod_eq_of_lt pc32.isLt]

theorem stepCore_jal {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {d : DecodedBioInstr} {rd : Reg} {ofs : Int64}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (heven : pc % 2 = 0) (hlt : pc + 2 < 3856)
    (hd : x25519DecodeAt pc = some d) (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JAL rd (.int64 ofs)) (hrd : isSReg rd = true) :
    let link := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size
    let tgt := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    ∀ env : BioCoreEnv, stepCore 0 c sh env =
      ({ setSReg c rd link with pc := tgt }, sh, .stepped) := by
  intro link tgt env
  have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, bioDecode_x25519 hload heven (by omega) (Or.inl hlt)]; exact hd
  have hsz24 := bioDecode_size_2_or_4 hd
  have hpcAddEven : (BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size := by
    have := pc_next_even heven hsz24 (by omega)
    rwa [bv32_even_and_not1 heven (by omega)] at this
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf, hop]
  have hrb : checkArchReadBlock c sh (.JAL rd (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JAL rd (.int64 ofs)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget,
    MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, Config.bits, Xlen.bits]
  simp only [hpc, bv32_even_and_not1 heven (by omega), int64_add_setWidth32,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem, hpcAddEven]
  by_cases hr0 : rd = .x0
  · subst hr0; rfl
  · have hrdw : isWritableSReg rd = true := by
      cases rd <;> first | exact absurd rfl hr0 | exact absurd hrd (by decide) | rfl
    have hrdne := wsreg_beq_x0_false hrdw
    have hcw := sreg_no_wb hrd sh env
    have hdw := sreg_applyDeviceWrite hrdw c sh
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.JAL rd (.int64 ofs)) = false from rfl, RegFile.get_set_same _ hr0 _,
      hcw, hdw]
    rfl

theorem stepCore_ret {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {d : DecodedBioInstr}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (heven : pc % 2 = 0) (hlt : pc < 3856)
    (h16 : pc + 2 < 3856 ∨ (x25519HwAt (pc / 2)).extractLsb' 0 2 ≠ 3#2)
    (hd : x25519DecodeAt pc = some d) (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JALR .x0 .x1 (.int64 0)) :
    ∀ env : BioCoreEnv, stepCore 0 c sh env =
      ({ c with pc := c.regs.X1 &&& ~~~1#32 }, sh, .stepped) := by
  intro env
  have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, bioDecode_x25519 hload heven hlt h16]; exact hd
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf, hop]
  have hrb : checkArchReadBlock c sh (.JALR .x0 .x1 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JALR .x0 .x1 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.JALR .x0 .x1 (.int64 0)) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
    Config.bits, Xlen.bits]
  have hg1 : (archEvalRegs 0 c sh env (.JALR .x0 .x1 (.int64 0))).get .x1 = c.regs.X1 := by
    dsimp only [archEvalRegs, opSrcRegs]; rfl
  simp only [hg1, show ((0 : Int64).toBitVec.setWidth 32) = 0#32 from rfl, BitVec.add_zero,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepCore_branch {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {d : DecodedBioInstr} {kind : Nat} {rs1 rs2 : Reg} {ofs : Int64}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (heven : pc % 2 = 0) (hlt : pc + 2 < 3856)
    (hd : x25519DecodeAt pc = some d) (hwf : bioWellFormedInstr d = true)
    (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true)
    (hop : match kind with
      | 0 => d.instr.op = .BEQ rs1 rs2 (.int64 ofs)
      | 1 => d.instr.op = .BNE rs1 rs2 (.int64 ofs)
      | _ => d.instr.op = .BLT rs1 rs2 (.int64 ofs)) :
    let taken : Bool := match kind with
      | 0 => getSReg c rs1 == getSReg c rs2
      | 1 => getSReg c rs1 != getSReg c rs2
      | _ => (getSReg c rs1).slt (getSReg c rs2)
    let tgt := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    let fall := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size
    ∀ env : BioCoreEnv, stepCore 0 c sh env =
      ({ c with pc := if taken then tgt else fall }, sh, .stepped) := by
  intro taken tgt fall env
  have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, bioDecode_x25519 hload heven (by omega) (Or.inl hlt)]; exact hd
  have hsz24 := bioDecode_size_2_or_4 hd
  have hpcAddEven : (BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size := by
    have := pc_next_even heven hsz24 (by omega)
    rwa [bv32_even_and_not1 heven (by omega)] at this
  have hm1 := sreg_no_fifo h1; have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1; have he2 := sreg_no_event h2
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf]
  rcases kind with _ | _ | k
  · rw [hop]
    have hrb : checkArchReadBlock c sh (.BEQ rs1 rs2 (.int64 ofs)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
    have ham : archFifoRdMask (.BEQ rs1 rs2 (.int64 ofs)) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
    have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 c sh env (op := .BEQ rs1 rs2 (.int64 ofs)) rfl h1 h2
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
        show opArchRd (.BEQ rs1 rs2 (.int64 ofs)) = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [hg1, hg2, hpc]
    cases htk : (getSReg c rs1 == getSReg c rs2)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        bv32_even_and_not1 heven (by omega),
        int64_setWidth32_zeroExtend, hpcAddEven, taken, htk, fall]
    · simp only [↓reduceIte, evalBioEffects, bv32_even_and_not1 heven (by omega),
        int64_add_setWidth32, int64_setWidth32_zeroExtend, bv32_mask_not1_idem, taken, htk, tgt]
  · rw [hop]
    have hrb : checkArchReadBlock c sh (.BNE rs1 rs2 (.int64 ofs)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
    have ham : archFifoRdMask (.BNE rs1 rs2 (.int64 ofs)) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
    have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 c sh env (op := .BNE rs1 rs2 (.int64 ofs)) rfl h1 h2
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
        show opArchRd (.BNE rs1 rs2 (.int64 ofs)) = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [hg1, hg2, hpc]
    cases htk : (getSReg c rs1 != getSReg c rs2)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        bv32_even_and_not1 heven (by omega),
        int64_setWidth32_zeroExtend, hpcAddEven, taken, htk, fall]
    · simp only [↓reduceIte, evalBioEffects, bv32_even_and_not1 heven (by omega),
        int64_add_setWidth32, int64_setWidth32_zeroExtend, bv32_mask_not1_idem, taken, htk, tgt]
  · rw [hop]
    have hrb : checkArchReadBlock c sh (.BLT rs1 rs2 (.int64 ofs)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
    have ham : archFifoRdMask (.BLT rs1 rs2 (.int64 ofs)) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
    have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 c sh env (op := .BLT rs1 rs2 (.int64 ofs)) rfl h1 h2
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
        show opArchRd (.BLT rs1 rs2 (.int64 ofs)) = none from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    rw [hg1, hg2, hpc]
    cases htk : (getSReg c rs1).slt (getSReg c rs2)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        bv32_even_and_not1 heven (by omega),
        int64_setWidth32_zeroExtend, hpcAddEven, taken, htk, fall]
    · simp only [↓reduceIte, evalBioEffects, bv32_even_and_not1 heven (by omega),
        int64_add_setWidth32, int64_setWidth32_zeroExtend, bv32_mask_not1_idem, taken, htk, tgt]

theorem stepCore_readClkId {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {d : DecodedBioInstr} {rd : Reg}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (heven : pc % 2 = 0) (hlt : pc + 2 < 3856)
    (hd : x25519DecodeAt pc = some d) (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31) (hrd : isWritableSReg rd = true) :
    ∀ env : BioCoreEnv, stepCore 0 c sh env =
      ({ setSReg c rd (0#2 ++ env.clkCount) with
          pc := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size },
       sh, .stepped) := by
  intro env
  have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, bioDecode_x25519 hload heven (by omega) (Or.inl hlt)]; exact hd
  have hsz24 := bioDecode_size_2_or_4 hd
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf, hop]
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd; have hrdne := wsreg_beq_x0_false hrd
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x31) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  have hg31 : (archEvalRegs 0 c sh env (.ADD rd .x0 .x31)).get .x31 = 0#2 ++ env.clkCount := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide, ↓reduceIte]
    rw [RegFile.get_set_same _ (by decide)]; rfl
  have hg0 : (archEvalRegs 0 c sh env (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide, ↓reduceIte]
    rw [RegFile.get_set_of_ne _ (by decide)]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADD rd .x0 .x31) = false from rfl, RegFile.get_set_same _ hrd0 _,
    hg0, hg31, BitVec.zero_add, hcw, hdw, int64_setWidth32_zeroExtend]
  rw [hpc, bv32_mask_not1_idem, pc_next_even heven hsz24 (by omega)]

theorem stepCore_haltTrap {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x089c#32) :
    ∀ env : BioCoreEnv, stepCore 0 c sh env = ({ c with trapped := true }, sh, .trapped) := by
  intro env
  have hdec0 : x25519DecodeAt 0x089c = none := by rfl
  have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
    rw [hpc, bioDecode_x25519 (pc := 0x089c) hload (by decide) (by decide) (Or.inl (by decide))]
    exact hdec0
  unfold stepCore
  simp only [hnt, hnp, Bool.false_eq_true, ↓reduceIte, hbd]

/-! ## 6. 32-Bit Multiply-High Lemmas (`rvMulhu`, `rvMulhsu`, `rvMulh`) -/

theorem bv32_mul_mulhu_eq (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  have hhu : (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold rvMulhu
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.zeroExtend,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    have ha := a.isLt; have hb := b.isLt
    have hlt : a.toNat * b.toNat < 2 ^ 64 := by
      calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
        _ = 2 ^ 64 := by decide
    have hdiv : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hlt
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hdiv]
  rw [hhu, BitVec.toNat_mul]
  omega

private theorem int_mul_bounds {x y a b c d : Int}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d)
    (h1 : -(2 ^ 63 : Int) ≤ a * c) (h2 : -(2 ^ 63 : Int) ≤ a * d)
    (h3 : -(2 ^ 63 : Int) ≤ b * c) (h4 : -(2 ^ 63 : Int) ≤ b * d)
    (h5 : a * c < 2 ^ 63) (h6 : a * d < 2 ^ 63) (h7 : b * c < 2 ^ 63) (h8 : b * d < 2 ^ 63) :
    -(2 ^ 63 : Int) ≤ x * y ∧ x * y < 2 ^ 63 := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · constructor
    · have : 0 ≤ x * y := Int.mul_nonneg hx hy; omega
    · have : x * y ≤ b * d := Int.mul_le_mul hx2 hy2 hy (by omega); omega
  · constructor
    · have : b * c ≤ x * y := by
        have := Int.mul_le_mul hx2 (show -y ≤ -c by omega) (by omega) (by omega)
        have : -(b * c) = b * (-c) := by grind
        have : -(x * y) = x * (-y) := by grind
        omega
      omega
    · have : x * y ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx (by omega); omega
  · constructor
    · have : a * d ≤ x * y := by
        have := Int.mul_le_mul (show -x ≤ -a by omega) hy2 hy (by omega)
        have : -(a * d) = (-a) * d := by grind
        have : -(x * y) = (-x) * y := by grind
        omega
      omega
    · have : x * y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hy; omega
  · constructor
    · have : 0 ≤ x * y := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega); omega
    · have : x * y ≤ a * c := by
        have := Int.mul_le_mul (show -x ≤ -a by omega) (show -y ≤ -c by omega) (by omega) (by omega)
        have : (-x) * (-y) = x * y := by grind
        have : (-a) * (-c) = a * c := by grind
        omega
      omega

private theorem bv64_zeroExtend_toInt (b : BitVec 32) :
    (b.zeroExtend 64).toInt = (b.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hb := b.isLt
  have htn : (b.zeroExtend 64).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  rw [htn]
  split <;> omega

private theorem bv64_signExtend_mod32 (a : BitVec 32) :
    (a.signExtend 64).toNat % 2 ^ 32 = a.toNat := by
  have h : (a.signExtend 64).setWidth 32 = a := by grind
  have := congrArg BitVec.toNat h
  simpa [BitVec.toNat_setWidth] using this

private theorem bv64_hi_lo_eq (p : BitVec 64) :
    ((p.toNat % 2 ^ 32 : Nat) : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt = p.toInt := by
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have hp := p.isLt
  have hdiv : p.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hp
  rw [Nat.mod_eq_of_lt hdiv]
  split <;> split <;> omega

theorem bv32_mul_mulhsu_eq (a b : BitVec 32) :
    ((a * b).toNat : Int) + 2 ^ 32 * (rvMulhsu a b).toInt = a.toInt * (b.toNat : Int) := by
  unfold rvMulhsu
  have hb := b.isLt
  have haI := a.toInt_lt; have haLe := a.le_toInt
  have hmul : ((a.signExtend 64 * b.zeroExtend 64) : BitVec 64).toInt = a.toInt * (b.toNat : Int) :=
    by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega : 32 ≤ 64),
      bv64_zeroExtend_toInt]
    have ⟨hlo, hhi⟩ := int_mul_bounds (x := a.toInt) (y := (b.toNat : Int))
      (a := -(2 ^ 31 : Int)) (b := 2 ^ 31 - 1) (c := 0) (d := 2 ^ 32 - 1)
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  have hlo : (a * b).toNat = (a.signExtend 64 * b.zeroExtend 64).toNat % 2 ^ 32 := by
    simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩,
      Nat.mul_mod (a.signExtend 64).toNat _ (2 ^ 32), bv64_signExtend_mod32,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hb]
  rw [hlo, bv64_hi_lo_eq, hmul]

theorem bv32_mul_mulh_eq (a b : BitVec 32) :
    ((a * b).toNat : Int) + 2 ^ 32 * (rvMulh a b).toInt = a.toInt * b.toInt := by
  unfold rvMulh
  have haI := a.toInt_lt; have haLe := a.le_toInt
  have hbI := b.toInt_lt; have hbLe := b.le_toInt
  have hmul : ((a.signExtend 64 * b.signExtend 64) : BitVec 64).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega : 32 ≤ 64),
      BitVec.toInt_signExtend_of_le (by omega : 32 ≤ 64)]
    have ⟨hlo, hhi⟩ := int_mul_bounds (x := a.toInt) (y := b.toInt)
      (a := -(2 ^ 31 : Int)) (b := 2 ^ 31 - 1) (c := -(2 ^ 31 : Int)) (d := 2 ^ 31 - 1)
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  have hlo : (a * b).toNat = (a.signExtend 64 * b.signExtend 64).toNat % 2 ^ 32 := by
    simp only [BitVec.toNat_mul]
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩,
      Nat.mul_mod (a.signExtend 64).toNat _ (2 ^ 32),
      bv64_signExtend_mod32 a, bv64_signExtend_mod32 b]
  rw [hlo, bv64_hi_lo_eq, hmul]

/-! ## 7. Compact `BioExecPCs` Dispatch Wrappers -/

/-- Execute `n` consecutive decoded straight-line instructions starting at `pc` as `BioExecPCs`. -/
theorem bioExecPCs_of_sl (pc n : Nat) {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hdec : (decodeSLBlock pc n).isSome = true)
    (hpre : SLBlockPre ((decodeSLBlock pc n).get hdec) c sh) :
    let ops := (decodeSLBlock pc n).get hdec
    let (c', sh') := evalSLBlock ops c sh
    BioExecPCs (ops.map fun t => BitVec.ofNat 32 t.1) c sh c' sh' ∧
    x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
    c'.trapped = false ∧ c'.pendingWb = none := by
  exact bioExecPCs_of_slBlock n pc ((decodeSLBlock pc n).get hdec) c sh
    (Option.some_get hdec).symm hload hnt hnp hpc hpre

/-- Execute a `JAL` at `pc` as a 1-step `BioExecPCs`. -/
theorem bioExecPCs_jal {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {d : DecodedBioInstr} {rd : Reg} {ofs : Int64}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (heven : pc % 2 = 0) (hlt : pc + 2 < 3856)
    (hd : x25519DecodeAt pc = some d) (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JAL rd (.int64 ofs)) (hrd : isSReg rd = true) :
    let link := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size
    let tgt := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ setSReg c rd link with pc := tgt }) sh := by
  have h := BioExecPCs.single (stepCore_jal hload hnt hnp hpc heven hlt hd hwf hop hrd)
  rwa [hpc] at h

/-- Execute a `RET` (`JALR x0, ra, 0`) at `pc` as a 1-step `BioExecPCs`. -/
theorem bioExecPCs_ret {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {d : DecodedBioInstr}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (heven : pc % 2 = 0) (hlt : pc < 3856)
    (h16 : pc + 2 < 3856 ∨ (x25519HwAt (pc / 2)).extractLsb' 0 2 ≠ 3#2)
    (hd : x25519DecodeAt pc = some d) (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JALR .x0 .x1 (.int64 0)) :
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ c with pc := c.regs.X1 &&& ~~~1#32 }) sh := by
  have h := BioExecPCs.single (stepCore_ret hload hnt hnp hpc heven hlt h16 hd hwf hop)
  rwa [hpc] at h

/-- Execute a `BEQ`/`BNE`/`BLT` branch at `pc` as a 1-step `BioExecPCs`. -/
theorem bioExecPCs_branch {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {d : DecodedBioInstr} {kind : Nat} {rs1 rs2 : Reg} {ofs : Int64}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (heven : pc % 2 = 0) (hlt : pc + 2 < 3856)
    (hd : x25519DecodeAt pc = some d) (hwf : bioWellFormedInstr d = true)
    (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true)
    (hop : match kind with
      | 0 => d.instr.op = .BEQ rs1 rs2 (.int64 ofs)
      | 1 => d.instr.op = .BNE rs1 rs2 (.int64 ofs)
      | _ => d.instr.op = .BLT rs1 rs2 (.int64 ofs)) :
    let taken : Bool := match kind with
      | 0 => getSReg c rs1 == getSReg c rs2
      | 1 => getSReg c rs1 != getSReg c rs2
      | _ => (getSReg c rs1).slt (getSReg c rs2)
    let tgt := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    let fall := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ c with pc := if taken then tgt else fall }) sh := by
  have h := BioExecPCs.single (stepCore_branch hload hnt hnp hpc heven hlt hd hwf h1 h2 hop)
  rwa [hpc] at h

/-- Kernel-decidable check that `pc` holds a well-formed `JAL rd, ofs` of byte size `sz`. -/
def checkJalAt (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < 3856 && isSReg rd &&
  match x25519DecodeAt pc with
  | some d => bioWellFormedInstr d && (d.size == sz) &&
      match d.instr.op with
      | .JAL rd' (.int64 ofs') => rd' == rd && ofs' == ofs
      | _ => false
  | none => false

/-- Kernel-decidable check that `pc` holds a well-formed `RET` (`JALR x0, x1, 0`). -/
def checkRetAt (pc : Nat) : Bool :=
  pc % 2 == 0 && pc < 3856 &&
  (pc + 2 < 3856 || (x25519HwAt (pc / 2)).extractLsb' 0 2 != 3#2) &&
  match x25519DecodeAt pc with
  | some d => bioWellFormedInstr d &&
      match d.instr.op with
      | .JALR .x0 .x1 (.int64 ofs') => ofs' == 0
      | _ => false
  | none => false

/-- Kernel-decidable check that `pc` holds a well-formed branch (`0=BEQ, 1=BNE, 2=BLT`). -/
def checkBranchAt (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < 3856 && isSReg rs1 && isSReg rs2 &&
  match x25519DecodeAt pc with
  | some d => bioWellFormedInstr d && (d.size == sz) &&
      match kind, d.instr.op with
      | 0, .BEQ r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 1, .BNE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _ + 2, .BLT r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _, _ => false
  | none => false

private theorem reg_beq_eq {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem bioExecPCs_jal_at {c : BioCoreState} {sh : BioSharedState}
    (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat)
    (hchk : checkJalAt pc rd ofs sz = true)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    let link := BitVec.ofNat 32 pc + BitVec.ofNat 32 sz
    let tgt := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ setSReg c rd link with pc := tgt }) sh := by
  unfold checkJalAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, hrd⟩, hmatch⟩
  cases hd : x25519DecodeAt pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hwf, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | JAL rd' ce =>
      rw [hop] at hopm
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hrdEq := reg_beq_eq hopm.1; subst hrdEq
        have hofsEq : ofs' = ofs := hopm.2; subst hofsEq
        have h := bioExecPCs_jal hload hnt hnp hpc heven hlt hd hwf hop hrd
        rwa [hsz] at h
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem bioExecPCs_ret_at {c : BioCoreState} {sh : BioSharedState}
    (pc : Nat) (hchk : checkRetAt pc = true)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ c with pc := c.regs.X1 &&& ~~~1#32 }) sh := by
  unfold checkRetAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, h16⟩, hmatch⟩
  cases hd : x25519DecodeAt pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨hwf, hopm⟩
    cases hop : d.instr.op with
    | JALR rd rs1 ce =>
      rw [hop] at hopm
      cases rd <;> try cases hopm
      cases rs1 <;> try cases hopm
      cases ce with
      | int64 ofs' =>
        have ho0 : ofs' = 0 := beq_iff_eq.mp hopm; subst ho0
        exact bioExecPCs_ret hload hnt hnp hpc heven hlt h16 hd hwf hop
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem bioExecPCs_branch_at {c : BioCoreState} {sh : BioSharedState}
    (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat)
    (hchk : checkBranchAt pc kind rs1 rs2 ofs sz = true)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    let taken : Bool := match kind with
      | 0 => getSReg c rs1 == getSReg c rs2
      | 1 => getSReg c rs1 != getSReg c rs2
      | _ => (getSReg c rs1).slt (getSReg c rs2)
    let tgt := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    let fall := BitVec.ofNat 32 pc + BitVec.ofNat 32 sz
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ c with pc := if taken then tgt else fall }) sh := by
  unfold checkBranchAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h1⟩, h2⟩, hmatch⟩
  cases hd : x25519DecodeAt pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hwf, hsz⟩, hopm⟩
    rcases kind with _ | _ | k
    · cases hop : d.instr.op with
      | BEQ r1 r2 ce =>
        rw [hop] at hopm
        cases ce with
        | int64 o =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hopm
          have hr1 := reg_beq_eq hopm.1.1; subst hr1
          have hr2 := reg_beq_eq hopm.1.2; subst hr2
          have ho : o = ofs := hopm.2; subst ho
          have h := bioExecPCs_branch (kind := 0) hload hnt hnp hpc heven hlt hd hwf h1 h2 hop
          rwa [hsz] at h
        | _ => cases hopm
      | _ => rw [hop] at hopm; cases hopm
    · cases hop : d.instr.op with
      | BNE r1 r2 ce =>
        rw [hop] at hopm
        cases ce with
        | int64 o =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hopm
          have hr1 := reg_beq_eq hopm.1.1; subst hr1
          have hr2 := reg_beq_eq hopm.1.2; subst hr2
          have ho : o = ofs := hopm.2; subst ho
          have h := bioExecPCs_branch (kind := 1) hload hnt hnp hpc heven hlt hd hwf h1 h2 hop
          rwa [hsz] at h
        | _ => cases hopm
      | _ => rw [hop] at hopm; cases hopm
    · cases hop : d.instr.op with
      | BLT r1 r2 ce =>
        rw [hop] at hopm
        cases ce with
        | int64 o =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hopm
          have hr1 := reg_beq_eq hopm.1.1; subst hr1
          have hr2 := reg_beq_eq hopm.1.2; subst hr2
          have ho : o = ofs := hopm.2; subst ho
          have h := bioExecPCs_branch (kind := k + 2) hload hnt hnp hpc heven hlt hd hwf h1 h2 hop
          rwa [hsz] at h
        | _ => cases hopm
      | _ => rw [hop] at hopm; cases hopm

/-- `JAL` wrapper with pre-evaluated `link` and `tgt` `BitVec 32` constants
(zero `Int64` in goal). -/
theorem bioExecPCs_jal_tgt {c : BioCoreState} {sh : BioSharedState}
    (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) (link tgt : BitVec 32)
    (hchk : checkJalAt pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ setSReg c rd link with pc := tgt }) sh := by
  have h := bioExecPCs_jal_at pc rd ofs sz hchk hload hnt hnp hpc
  simpa only [hlink, htgt] using h

/-- `BEQ`/`BNE`/`BLT` wrapper with pre-evaluated `tgt` and `fall` `BitVec 32` constants. -/
theorem bioExecPCs_branch_tgt {c : BioCoreState} {sh : BioSharedState}
    (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) (tgt fall : BitVec 32)
    (hchk : checkBranchAt pc kind rs1 rs2 ofs sz = true)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) :
    let taken : Bool := match kind with
      | 0 => getSReg c rs1 == getSReg c rs2
      | 1 => getSReg c rs1 != getSReg c rs2
      | _ => (getSReg c rs1).slt (getSReg c rs2)
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ c with pc := if taken then tgt else fall }) sh := by
  have h := bioExecPCs_branch_at pc kind rs1 rs2 ofs sz hchk hload hnt hnp hpc
  simpa only [htgt, hfall] using h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
