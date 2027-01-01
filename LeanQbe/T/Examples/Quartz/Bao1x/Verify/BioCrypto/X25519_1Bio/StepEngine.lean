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

def mkBinMini? (bop : BinOp) (rd rs1 rs2 : Reg) : Option MiniOp :=
  if isWritableSReg rd && isSReg rs1 && isSReg rs2 then some (.bin bop rd rs1 rs2) else none

def opToMini? : Operation → Option MiniOp
  | .ADD rd rs1 rs2 =>
    if rs1 == .x0 then
      match regToFifoId? rd, regToFifoId? rs2 with
      | some fid, none => if isSReg rs2 then some (.fifoPush fid rs2) else none
      | none, some fid => if isWritableSReg rd then some (.fifoPop rd fid) else none
      | none, none => if isWritableSReg rd && isSReg rs2 then some (.bin .add rd rs1 rs2) else none
      | _, _ => none
    else mkBinMini? .add rd rs1 rs2
  | .SUB rd r1 r2 => mkBinMini? .sub rd r1 r2
  | .XOR rd r1 r2 => mkBinMini? .xor rd r1 r2
  | .AND rd r1 r2 => mkBinMini? .and rd r1 r2
  | .OR rd r1 r2 => mkBinMini? .or rd r1 r2
  | .SLTU rd r1 r2 => mkBinMini? .sltu rd r1 r2
  | .MUL rd r1 r2 => mkBinMini? .mul rd r1 r2
  | .MULH rd r1 r2 => mkBinMini? .mulh rd r1 r2
  | .MULHSU rd r1 r2 => mkBinMini? .mulhsu rd r1 r2
  | .MULHU rd r1 r2 => mkBinMini? .mulhu rd r1 r2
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
      if bioWellFormedInstr d then (opToMini? d.instr.op).map (·, d.size) else none
    | none => none
  else none

def decodeSLBlock : Nat → Nat → Option (List (Nat × MiniOp × Nat))
  | _, 0 => some []
  | pc, n + 1 =>
    match decodeMiniAt pc with
    | none => none
    | some (op, sz) => (decodeSLBlock (pc + sz) n).map ((pc, op, sz) :: ·)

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
    ({ c with pc := nextPc },
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs)) })
  | .fifoPushZero fid =>
    ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push 0#32) })
  | .fifoPop rd fid =>
    let (v, f') := (sh.fifos.get fid).pop
    ({ setSReg c rd v with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' })

/-! ## 3. Private `stepCoreCleanOp` Proof Helpers -/

private theorem bv32_mask_not1_idem (x : BitVec 32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  grind

private theorem pc_next_even {pc sz : Nat} (heven : pc % 2 = 0) (hsz : sz = 2 ∨ sz = 4)
    (hlt : pc < 3856) :
    ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 sz := by
  rw [bv32_even_and_not1 heven (by omega)]
  have hadd : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [hadd]
  exact bv32_even_and_not1 (by rcases hsz with rfl | rfl <;> omega)
    (by rcases hsz with rfl | rfl <;> omega)

private theorem int64_setWidth32_zeroExtend (a : BitVec 32) :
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
    (c : BioCoreState) (sh : BioSharedState) (v : BitVec 32) :
    applyDeviceWrite c sh r v = (setSReg c r v, sh) := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem wsreg_ne_x0 {r : Reg} (hr : isWritableSReg r = true) : r ≠ .x0 := by
  cases r <;> first | exact absurd hr (by decide) | decide

private theorem wsreg_beq_x0_false {r : Reg} (hr : isWritableSReg r = true) :
    (r == .x0) = false := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem wsreg_isSReg {r : Reg} (hr : isWritableSReg r = true) : isSReg r = true := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem sreg_readBlock_0 (c : BioCoreState) (sh : BioSharedState) {op : Operation}
    (hs : opSrcRegs op = (none, none) ∨ opSrcRegs op = (some .x0, none) ∨
      opSrcRegs op = (some .x0, some .x31)) :
    checkArchReadBlock c sh op = none ∧ archFifoRdMask op = 0#4 := by
  rcases hs with hs | hs | hs <;> (
    constructor
    · unfold checkArchReadBlock archFifoRdMask archEventRd
      rw [hs]
      rfl
    · unfold archFifoRdMask
      rw [hs]
      rfl)

private theorem sreg_readBlock_1 (c : BioCoreState) (sh : BioSharedState) {op : Operation}
    {r1 : Reg} (hs : opSrcRegs op = (some r1, none)) (h1 : isSReg r1 = true) :
    checkArchReadBlock c sh op = none ∧ archFifoRdMask op = 0#4 := by
  have hm := sreg_no_fifo h1
  have he := sreg_no_event h1
  constructor
  · unfold checkArchReadBlock archFifoRdMask archEventRd
    rw [hs]
    simp only [hm, he]
    rfl
  · unfold archFifoRdMask
    rw [hs]
    dsimp only
    rw [hm]
    rfl

private theorem sreg_readBlock_2 (c : BioCoreState) (sh : BioSharedState) {op : Operation}
    {r1 r2 : Reg} (hs : opSrcRegs op = (some r1, some r2))
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    checkArchReadBlock c sh op = none ∧ archFifoRdMask op = 0#4 := by
  have hm1 := sreg_no_fifo h1
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1
  have he2 := sreg_no_event h2
  constructor
  · unfold checkArchReadBlock archFifoRdMask archEventRd
    rw [hs]
    simp only [hm1, hm2, he1, he2]
    rfl
  · unfold archFifoRdMask
    rw [hs]
    dsimp only
    rw [hm1, hm2]
    rfl

private theorem set_sreg_get_same (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    {r : Reg} (hr : isSReg r = true) :
    (if r.toNat ≥ 16 then c.regs.toRegFile.set r (readBioReg 0 c sh env r)
      else c.regs.toRegFile).get r = getSReg c r := by
  cases r <;> first
    | exact absurd hr (by decide)
    | rfl
    | (dsimp only [Reg.toNat]
       rw [ite_eq_left (by decide), RegFile.get_set_same _ (by decide)]
       rfl)

private theorem toRegFile_get_sreg_lt16 (c : BioCoreState) {r : Reg} (h : r.toNat < 16) :
    c.regs.toRegFile.get r = getSReg c r := by
  cases r <;> first | rfl | exact absurd h (by decide)

private theorem archEvalRegs_get_sreg_1 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    {op : Operation} {r1 : Reg} (hs : opSrcRegs op = (some r1, none)) (h1 : isSReg r1 = true) :
    (archEvalRegs 0 c sh env op).get r1 = getSReg c r1 := by
  unfold archEvalRegs
  rw [hs]
  exact set_sreg_get_same c sh env h1

private theorem archEvalRegs_get_sreg_2 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    {op : Operation} {r1 r2 : Reg} (hs : opSrcRegs op = (some r1, some r2))
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    (archEvalRegs 0 c sh env op).get r1 = getSReg c r1 ∧
    (archEvalRegs 0 c sh env op).get r2 = getSReg c r2 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  have hge0 : ∀ r : Reg, r.toNat ≥ 16 → r ≠ .x0 := fun r h h0 => by
    subst h0
    exact absurd h (by decide)
  have hgeR : ∀ r : Reg, isSReg r = true → r.toNat ≥ 16 →
      readBioReg 0 c sh env r = getSReg c r := fun r hr hg => by
    cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hg (by decide)
  by_cases h2ge : r2.toNat ≥ 16
  · simp only [h2ge, ↓reduceIte]
    refine ⟨?_, by rw [RegFile.get_set_same _ (hge0 r2 h2ge)]; exact hgeR r2 h2 h2ge⟩
    by_cases heq : r1 = r2
    · subst heq
      rw [RegFile.get_set_same _ (hge0 r1 h2ge)]
      exact hgeR r1 h1 h2ge
    · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]
      exact set_sreg_get_same c sh env h1
  · simp only [h2ge, ↓reduceIte]
    refine ⟨set_sreg_get_same c sh env h1, ?_⟩
    by_cases h1ge : r1.toNat ≥ 16
    · simp only [h1ge, ↓reduceIte]
      rw [RegFile.get_set_of_ne _ (fun h => by subst h; omega),
        toRegFile_get_sreg_lt16 c (by omega)]
    · simp only [h1ge, ↓reduceIte]
      exact toRegFile_get_sreg_lt16 c (by omega)

private theorem bioDecode_size_2_or_4 {lo : BitVec 16} {full : BitVec 32} {d : DecodedBioInstr}
    (h : bioDecode lo full = some d) : d.size = 2 ∨ d.size = 4 := by
  unfold bioDecode at h
  split at h
  · cases h32 : decode32 .RV32 full <;> rw [h32] at h <;> dsimp only at h
    · cases h
    · split at h <;> cases h
      exact Or.inr rfl
  · cases h16 : decode16 .RV32 lo <;> rw [h16] at h <;> dsimp only at h
    · cases h
    · split at h <;> cases h
      exact Or.inl rfl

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
  have hs : opSrcRegs (mkBinOp bop rd rs1 rs2) = (some rs1, some rs2) := by cases bop <;> rfl
  have ⟨hrb, ham⟩ := sreg_readBlock_2 c sh hs h1 h2
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 c sh env hs h1 h2
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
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

private theorem stepCoreCleanOp_sreg_imm (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (iop : ImmOp) (rd rs1 : Reg) (v : Int64) (sz : Nat) (op : Operation)
    (hop : match iop with
      | .addi => op = .ADDI rd rs1 (.int64 v)
      | .andi => op = .ANDI rd rs1 (.int64 v)
      | .slli => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SLLI rd rs1 n
      | .srli => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRLI rd rs1 n
      | .srai => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRAI rd rs1 n
      | .lui => rs1 = .x0 ∧ op = .LUI rd (.int64 v))
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp 0 c sh env op sz =
      ({ setSReg c rd (evalImmOp iop (getSReg c rs1) v) with pc := nextPc },
       sh, .stepped) := by
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  cases iop with
  | addi | andi =>
    have ⟨hrb, ham⟩ := sreg_readBlock_1 c sh (op := op) (by rw [hop]; rfl) h1
    have hg1 := archEvalRegs_get_sreg_1 c sh env (op := op) (by rw [hop]; rfl) h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    subst hop
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, evalImmOp, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | slli | srli | srai =>
    rcases hop with ⟨n, hn, rfl, hop'⟩
    have hnat : (Int64.ofNat n).toBitVec.toNat = n := by
      simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    have ⟨hrb, ham⟩ := sreg_readBlock_1 c sh (op := op) (by rw [hop']; rfl) h1
    have hg1 := archEvalRegs_get_sreg_1 c sh env (op := op) (by rw [hop']; rfl) h1
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    subst hop'
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hnat, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | lui =>
    rcases hop with ⟨rfl, rfl⟩
    have ⟨hrb, ham⟩ := sreg_readBlock_0 c sh (op := .LUI rd (.int64 v)) (Or.inl rfl)
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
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
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem evalBioEffects_require_w {sh : BioSharedState} {addr : BitVec 32} {k} :
    evalBioEffects 0 sh (Kraken.require_access require_write_access addr 4#32 k) =
      evalBioEffects 0 sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem stepCoreCleanOp_sreg_lw (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd base : Reg) (ofs : Int64) (sz : Nat)
    (hrd : isWritableSReg rd = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    stepCoreCleanOp 0 c sh env (.LW rd ⟨base, .int64 ofs⟩) sz =
      ({ setSReg c rd ((sh.imems.get 0).readWord (addr.extractLsb' 2 10)) with pc := nextPc },
       sh, .stepped) := by
  have ⟨hrb, ham⟩ := sreg_readBlock_1 c sh (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
  have hg1 := archEvalRegs_get_sreg_1 c sh env (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.load,
    MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, Config.bits, Xlen.bits,
    MemWidth.bytes, MemWidth.bits, isFenceOp]
  simp only [hg1, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_r, mem_loadInt_empty_4]
  dsimp only [evalBioEffects, MachineData.setReg]
  simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, ofBytes_toBytes_32, BitVec.signExtend_eq,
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
  have ⟨hrb, ham⟩ := sreg_readBlock_2 c sh (op := .SW rs2 ⟨base, .int64 ofs⟩) rfl hb h2
  have ⟨hgb, hg2⟩ := archEvalRegs_get_sreg_2 c sh env (op := .SW rs2 ⟨base, .int64 ofs⟩) rfl hb h2
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
    show opArchRd (.SW rs2 ⟨base, .int64 ofs⟩) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    evalBioEffects, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits]
  simp only [hgb, hg2, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_w, mem_loadInt_empty_4]
  dsimp only [evalBioEffects]
  rw [Int.toBytes_length]
  simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, ofBytes_toBytes_32, BitVec.setWidth_eq,
    bioWriteWord32_of_local sh hloc.1, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

private theorem fifo_checkWriteBlock_none (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId)
    (hw : (sh.fifos.get fid).writable = true) :
    checkWriteBlock sh env (fifoReg fid) = none := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp only [fifoReg, checkWriteBlock, hw]
    rfl

private theorem fifo_applyDeviceWrite (c : BioCoreState) (sh : BioSharedState) (fid : FifoId)
    (w : BitVec 32) :
    applyDeviceWrite c sh (fifoReg fid) w =
      (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w) }) := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem fifoReg_ne_x0 (fid : FifoId) : fifoReg fid ≠ .x0 := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    intro h
    cases h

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
  have ⟨hrb, ham⟩ := sreg_readBlock_2 c sh (op := .ADD (fifoReg fid) .x0 rs) rfl rfl hrs
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2 c sh env (op := .ADD (fifoReg fid) .x0 rs) rfl rfl hrs
  have hcw := fifo_checkWriteBlock_none sh env fid hw
  have hdw := fifo_applyDeviceWrite c sh fid
  have hrd0 := fifoReg_ne_x0 fid
  have hrdne := fifoReg_beq_x0 fid
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADD (fifoReg fid) .x0 rs) = false from rfl, RegFile.get_set_same _ hrd0 _,
    hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add, hcw, hdw, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem]

private theorem stepCoreCleanOp_fifoPushZero (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fid : FifoId) (sz : Nat) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f' := (sh.fifos.get fid).push 0#32
    stepCoreCleanOp 0 c sh env (.ADDI (fifoReg fid) .x0 (.int64 0)) sz =
      ({ c with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  have hcw := fifo_checkWriteBlock_none sh env fid hw
  have hdw := fifo_applyDeviceWrite c sh fid
  have hrd0 := fifoReg_ne_x0 fid
  have hrdne := fifoReg_beq_x0 fid
  have ⟨hrb, ham⟩ := sreg_readBlock_0 c sh (op := .ADDI (fifoReg fid) .x0 (.int64 0))
    (Or.inr (Or.inl rfl))
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!]
  have hg0 : (archEvalRegs 0 c sh env (.ADDI (fifoReg fid) .x0 (.int64 0))).get .x0 = 0#32 := rfl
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
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hpeek : (sh.fifos.get fid).peek = (sh.fifos.get fid).pop.1 := by
    cases h : (sh.fifos.get fid).entries <;> simp [BioFifo.peek, BioFifo.pop, h]
  rcases fid with ⟨v, hv⟩
  have hvc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hvc with rfl | rfl | rfl | rfl <;> (
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 (fifoReg ⟨_, hv⟩)) = none := by
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd fifoReg
      simp only [opSrcRegs, fifoMaskOfReg, Vec4.get] at hr ⊢
      simp [show (0#4 ||| 1#4 : BitVec 4) = 1#4 from rfl,
        show (0#4 ||| 2#4 : BitVec 4) = 2#4 from rfl,
        show (0#4 ||| 4#4 : BitVec 4) = 4#4 from rfl,
        show (0#4 ||| 8#4 : BitVec 4) = 8#4 from rfl, hr]
      intro h
      exact absurd h (by decide)
    have hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 (fifoReg ⟨_, hv⟩))) =
        { sh with fifos := sh.fifos.set ⟨_, hv⟩ (sh.fifos.get ⟨_, hv⟩).pop.2 } := by
      unfold popMaskedFifos archFifoRdMask fifoReg
      dsimp only [opSrcRegs, fifoMaskOfReg]
      simp [show (0#4 ||| 1#4 : BitVec 4) = 1#4 from rfl,
        show (0#4 ||| 2#4 : BitVec 4) = 2#4 from rfl,
        show (0#4 ||| 4#4 : BitVec 4) = 4#4 from rfl,
        show (0#4 ||| 8#4 : BitVec 4) = 8#4 from rfl]
    have hgf : (archEvalRegs 0 c sh env (.ADD rd .x0 (fifoReg ⟨_, hv⟩))).get (fifoReg ⟨_, hv⟩) =
        (sh.fifos.get ⟨_, hv⟩).peek := by
      dsimp only [archEvalRegs, opSrcRegs, fifoReg, Reg.toNat]
      simp only [show ¬(0 ≥ 16) by decide, show 16 ≥ 16 by decide, show 17 ≥ 16 by decide,
        show 18 ≥ 16 by decide, show 19 ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    have hg0 : (archEvalRegs 0 c sh env (.ADD rd .x0 (fifoReg ⟨_, hv⟩))).get .x0 = 0#32 := by
      dsimp only [archEvalRegs, opSrcRegs, fifoReg, Reg.toNat]
      simp only [show ¬(0 ≥ 16) by decide, show 16 ≥ 16 by decide, show 17 ≥ 16 by decide,
        show 18 ≥ 16 by decide, show 19 ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_of_ne _ (by decide)]; rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADD rd .x0 (fifoReg ⟨_, hv⟩)) = false from rfl,
      RegFile.get_set_same _ hrd0 _,
      hg0, hgf, hpeek, BitVec.zero_add, hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem])

/-! ## 4. Main Straight-Line & Block Soundness Theorems -/

private theorem regToFifoId?_some_eq {r : Reg} {fid : FifoId} (h : regToFifoId? r = some fid) :
    r = fifoReg fid := by
  cases r <;> cases h <;> rfl

private theorem reg_beq_eq {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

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
    | none => simp [hd] at hdec
    | some d =>
      rw [hd] at hdec
      dsimp only at hdec
      cases hwf : bioWellFormedInstr d
      · simp [hwf] at hdec
      · rw [hwf] at hdec
        simp only [↓reduceIte, Option.map_eq_some_iff] at hdec
        rcases hdec with ⟨op', hm, hpair⟩
        cases hpair
        have hsz24 := bioDecode_size_2_or_4 hd
        have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_x25519 hload heven hlt h16]
          exact hd
        have hclean : ∀ env, stepCore 0 c sh env =
            stepCoreCleanOp 0 c sh env d.instr.op d.size := fun env =>
          stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf
        have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
            c.pc + BitVec.ofNat 32 d.size := by
          rw [hpc, pc_next_even heven hsz24 hlt]
        have hpcNext : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (pc + d.size) := by
          rw [hpc]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add]
        have hsetPres : ∀ r v, (setSReg c r v).trapped = false ∧
            (setSReg c r v).pendingWb = none := fun r _ => by cases r <;> exact ⟨hnt, hnp⟩
        have mkBin (bop : BinOp) (rd rs1 rs2 : Reg) (hop' : d.instr.op = mkBinOp bop rd rs1 rs2)
            (hm' : mkBinMini? bop rd rs1 rs2 = some op) :
            (∀ env : BioCoreEnv, stepCore 0 c sh env =
              ((execMini op d.size c sh).1, (execMini op d.size c sh).2, .stepped)) ∧
            x25519Loaded (execMini op d.size c sh).2 ∧
            BioNonFifoFrame sh (execMini op d.size c sh).2 ∧
            (execMini op d.size c sh).1.trapped = false ∧
            (execMini op d.size c sh).1.pendingWb = none ∧
            (execMini op d.size c sh).1.pc = BitVec.ofNat 32 (pc + d.size) := by
          unfold mkBinMini? at hm'
          split at hm'
          · rename_i hc
            cases hm'
            simp only [Bool.and_eq_true] at hc
            refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcNext⟩
            have h := stepCoreCleanOp_sreg_bin c sh env bop rd rs1 rs2 d.size hc.1.1 hc.1.2 hc.2
            rw [hclean env, hop', h, hnextEq]
            rfl
          · cases hm'
        have mkImm (iop : ImmOp) (rd rs1 : Reg) (v : Int64)
            (hop' : match iop with
              | .addi => d.instr.op = .ADDI rd rs1 (.int64 v)
              | .andi => d.instr.op = .ANDI rd rs1 (.int64 v)
              | .slli => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ d.instr.op = .SLLI rd rs1 n
              | .srli => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ d.instr.op = .SRLI rd rs1 n
              | .srai => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ d.instr.op = .SRAI rd rs1 n
              | .lui => rs1 = .x0 ∧ d.instr.op = .LUI rd (.int64 v))
            (hwd : isWritableSReg rd = true) (h1 : isSReg rs1 = true)
            (hopEq : op = .imm iop rd rs1 v) :
            (∀ env : BioCoreEnv, stepCore 0 c sh env =
              ((execMini op d.size c sh).1, (execMini op d.size c sh).2, .stepped)) ∧
            x25519Loaded (execMini op d.size c sh).2 ∧
            BioNonFifoFrame sh (execMini op d.size c sh).2 ∧
            (execMini op d.size c sh).1.trapped = false ∧
            (execMini op d.size c sh).1.pendingWb = none ∧
            (execMini op d.size c sh).1.pc = BitVec.ofNat 32 (pc + d.size) := by
          subst hopEq
          refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcNext⟩
          rw [hclean env, stepCoreCleanOp_sreg_imm c sh env iop rd rs1 v d.size _ hop' hwd h1,
            hnextEq]
          rfl
        cases hop : d.instr.op with
        | ADD rd rs1 rs2 =>
          rw [hop] at hm
          dsimp only [opToMini?] at hm
          split at hm
          · rename_i hrs1
            obtain rfl := reg_beq_eq hrs1
            cases hfrd : regToFifoId? rd <;> cases hfr2 : regToFifoId? rs2 <;>
              simp only [hfrd, hfr2] at hm
            · split at hm
              · rename_i hc
                cases hm
                simp only [Bool.and_eq_true] at hc
                refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcNext⟩
                have h := stepCoreCleanOp_sreg_bin c sh env .add rd .x0 rs2 d.size hc.1 rfl hc.2
                dsimp only [mkBinOp] at h
                rw [hclean env, hop, h, hnextEq]
                rfl
              · cases hm
            · rename_i fid
              split at hm
              · rename_i hwd
                cases hm
                obtain rfl := regToFifoId?_some_eq hfr2
                refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcNext⟩
                rw [hclean env, hop, stepCoreCleanOp_fifoPop c sh env rd fid d.size hwd hpre,
                  hnextEq]
                rfl
              · cases hm
            · rename_i fid
              split at hm
              · rename_i hs2
                cases hm
                obtain rfl := regToFifoId?_some_eq hfrd
                refine ⟨fun env => ?_, hload, .refl sh, hnt, hnp, hpcNext⟩
                rw [hclean env, hop, stepCoreCleanOp_fifoPush c sh env fid rs2 d.size hs2 hpre,
                  hnextEq]
                rfl
              · cases hm
            · cases hm
          · exact mkBin .add rd rs1 rs2 hop hm
        | SUB rd r1 r2 => exact mkBin .sub rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | XOR rd r1 r2 => exact mkBin .xor rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | AND rd r1 r2 => exact mkBin .and rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | OR rd r1 r2 => exact mkBin .or rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | SLTU rd r1 r2 => exact mkBin .sltu rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | MUL rd r1 r2 => exact mkBin .mul rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | MULH rd r1 r2 => exact mkBin .mulh rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | MULHSU rd r1 r2 => exact mkBin .mulhsu rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | MULHU rd r1 r2 => exact mkBin .mulhu rd r1 r2 hop (by simpa [hop, opToMini?] using hm)
        | ADDI rd rs1 ce =>
          cases ce with
          | int64 imm =>
            rw [hop] at hm
            dsimp only [opToMini?] at hm
            split at hm
            · rename_i hz
              simp only [Bool.and_eq_true, beq_iff_eq] at hz
              obtain rfl := reg_beq_eq hz.1
              obtain rfl := hz.2
              cases hfrd : regToFifoId? rd with
              | some fid =>
                simp only [hfrd] at hm
                cases hm
                obtain rfl := regToFifoId?_some_eq hfrd
                refine ⟨fun env => ?_, hload, .refl sh, hnt, hnp, hpcNext⟩
                rw [hclean env, hop, stepCoreCleanOp_fifoPushZero c sh env fid d.size hpre,
                  hnextEq]
                rfl
              | none =>
                simp only [hfrd] at hm
                split at hm
                · rename_i hwd
                  exact mkImm .addi rd .x0 0 hop hwd rfl (Option.some.inj hm.symm)
                · cases hm
            · split at hm
              · rename_i hc
                simp only [Bool.and_eq_true] at hc
                exact mkImm .addi rd rs1 imm hop hc.1 hc.2 (Option.some.inj hm.symm)
              · cases hm
          | _ => cases hop ▸ hm
        | ANDI rd rs1 ce =>
          cases ce with
          | int64 imm =>
            rw [hop] at hm
            dsimp only [opToMini?] at hm
            split at hm
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              exact mkImm .andi rd rs1 imm hop hc.1 hc.2 (Option.some.inj hm.symm)
            · cases hm
          | _ => cases hop ▸ hm
        | SLLI rd rs1 n | SRLI rd rs1 n | SRAI rd rs1 n =>
          rw [hop] at hm
          dsimp only [opToMini?] at hm
          split at hm
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            first
              | exact mkImm .slli rd rs1 (Int64.ofNat n) ⟨n, hc.1.1, rfl, hop⟩ hc.1.2 hc.2
                  (Option.some.inj hm.symm)
              | exact mkImm .srli rd rs1 (Int64.ofNat n) ⟨n, hc.1.1, rfl, hop⟩ hc.1.2 hc.2
                  (Option.some.inj hm.symm)
              | exact mkImm .srai rd rs1 (Int64.ofNat n) ⟨n, hc.1.1, rfl, hop⟩ hc.1.2 hc.2
                  (Option.some.inj hm.symm)
          · cases hm
        | LUI rd ce =>
          cases ce with
          | int64 imm =>
            rw [hop] at hm
            dsimp only [opToMini?] at hm
            split at hm
            · rename_i hwd
              exact mkImm .lui rd .x0 imm ⟨rfl, hop⟩ hwd rfl (Option.some.inj hm.symm)
            · cases hm
          | _ => cases hop ▸ hm
        | LW rd src =>
          rcases src with ⟨base, ce⟩
          cases ce with
          | int64 ofs =>
            rw [hop] at hm
            dsimp only [opToMini?] at hm
            split at hm
            · rename_i hc
              cases hm
              simp only [Bool.and_eq_true] at hc
              refine ⟨fun env => ?_, hload, .refl sh, (hsetPres _ _).1, (hsetPres _ _).2, hpcNext⟩
              rw [hclean env, hop,
                stepCoreCleanOp_sreg_lw c sh env rd base ofs d.size hc.1 hc.2 hpre, hnextEq]
              rfl
            · cases hm
          | _ => cases hop ▸ hm
        | SW rs2 dst =>
          rcases dst with ⟨base, ce⟩
          cases ce with
          | int64 ofs =>
            rw [hop] at hm
            dsimp only [opToMini?] at hm
            split at hm
            · rename_i hc
              cases hm
              simp only [Bool.and_eq_true] at hc
              refine ⟨fun env => ?_, ?_, ?_, hnt, hnp, hpcNext⟩
              · rw [hclean env, hop,
                  stepCoreCleanOp_sreg_sw c sh env rs2 base ofs d.size hc.1 hc.2
                    (isStackAddr_to_local hpre), hnextEq]
                rfl
              · dsimp only [execMini, x25519Loaded]
                rw [Vec4.get_set_same]
                exact x25519ImemLoaded_writeWord_stack hload (isStackAddr_wordIdx_ge hpre) _
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
                  fun _ hne => Vec4.get_set_of_ne _ hne.symm _⟩
            · cases hm
          | _ => cases hop ▸ hm
        | _ => cases hop ▸ hm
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

def slBlockEndPc (pc : Nat) : List (Nat × MiniOp × Nat) → Nat
  | [] => pc
  | (_, _, sz) :: rest => slBlockEndPc (pc + sz) rest

theorem evalSLBlock_pc : ∀ (ops : List (Nat × MiniOp × Nat)) (c : BioCoreState)
    (sh : BioSharedState) (pc : Nat), c.pc = BitVec.ofNat 32 pc →
    (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 (slBlockEndPc pc ops)
  | [], _, _, _, hpc => hpc
  | (_, op, sz) :: rest, c, sh, pc, hpc =>
    evalSLBlock_pc rest (execMini op sz c sh).1 (execMini op sz c sh).2 (pc + sz) (by
      have hpc1 : (execMini op sz c sh).1.pc = c.pc + BitVec.ofNat 32 sz := by cases op <;> rfl
      rw [hpc1, hpc]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add])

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
    | none => simp [hd1] at hdec
    | some p =>
      rcases p with ⟨op, sz⟩
      simp only [hd1, Option.map_eq_some_iff] at hdec
      rcases hdec with ⟨rest, hd2, rfl⟩
      rcases hpre with ⟨hpre1, hpre2⟩
      obtain ⟨hstep1, hload1, hfr1, hnt1, hnp1, hpc1⟩ :=
        stepCore_of_decodeMiniAt hload hnt hnp hpc hd1 hpre1
      obtain ⟨hex2, hload2, hfr2, hnt2, hnp2⟩ :=
        bioExecPCs_of_slBlock n (pc + sz) rest
          (execMini op sz c sh).1 (execMini op sz c sh).2
          hd2 hload1 hnt1 hnp1 hpc1 hpre2
      refine ⟨?_, hload2, hfr1.trans hfr2, hnt2, hnp2⟩
      have hs1 : BioExecPCs [BitVec.ofNat 32 pc] c sh
          (execMini op sz c sh).1 (execMini op sz c sh).2 := by
        rw [← hpc]
        exact .single hstep1 (fun _ => hload1)
      exact hs1.trans hex2

/-! ## 5. Control-Flow, `x31` Clock Read, & Halt-Trap Lemmas -/

private theorem int64_add_setWidth32 (pc32 : BitVec 32) (ofs : Int64) :
    (Int64.ofBitVec (pc32.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      pc32 + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 : pc32.toNat % 2 ^ 64 = pc32.toNat := Nat.mod_eq_of_lt (by have := pc32.isLt; omega)
  rw [h1, Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩, Nat.add_mod, Nat.mod_eq_of_lt pc32.isLt]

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
    rw [hpc, bioDecode_x25519 hload heven (by omega) (Or.inl hlt)]
    exact hd
  have hpcAddEven : (BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size := by
    have := pc_next_even heven (bioDecode_size_2_or_4 hd) (by omega)
    rwa [bv32_even_and_not1 heven (by omega)] at this
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf, hop]
  have ⟨hrb, ham⟩ := sreg_readBlock_0 c sh (op := .JAL rd (.int64 ofs)) (Or.inl rfl)
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget,
    MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, Config.bits, Xlen.bits]
  simp only [hpc, bv32_even_and_not1 heven (by omega), int64_add_setWidth32,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem, hpcAddEven]
  by_cases hr0 : rd = .x0
  · subst hr0
    rfl
  · have hrdw : isWritableSReg rd = true := by
      cases rd <;> first | exact absurd rfl hr0 | exact absurd hrd (by decide) | rfl
    simp only [wsreg_beq_x0_false hrdw, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.JAL rd (.int64 ofs)) = false from rfl, RegFile.get_set_same _ hr0 _,
      sreg_no_wb hrd sh env, sreg_applyDeviceWrite hrdw c sh]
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
    rw [hpc, bioDecode_x25519 hload heven hlt h16]
    exact hd
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf, hop]
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock c sh (.JALR .x0 .x1 (.int64 0)) = none from rfl,
    show archFifoRdMask (.JALR .x0 .x1 (.int64 0)) = 0#4 from rfl,
    show popMaskedFifos sh 0#4 = sh from rfl,
    show opArchRd (.JALR .x0 .x1 (.int64 0)) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
    Config.bits, Xlen.bits]
  have hg1 : (archEvalRegs 0 c sh env (.JALR .x0 .x1 (.int64 0))).get .x1 = c.regs.X1 := rfl
  simp only [hg1, show ((0 : Int64).toBitVec.setWidth 32) = 0#32 from rfl, BitVec.add_zero,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

def brCond (kind : Nat) (c : BioCoreState) (rs1 rs2 : Reg) : Bool :=
  match kind with
  | 0 => getSReg c rs1 == getSReg c rs2
  | 1 => getSReg c rs1 != getSReg c rs2
  | _ => (getSReg c rs1).slt (getSReg c rs2)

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
    let tgt := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    let fall := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size
    ∀ env : BioCoreEnv, stepCore 0 c sh env =
      ({ c with pc := if brCond kind c rs1 rs2 then tgt else fall }, sh, .stepped) := by
  intro tgt fall env
  generalize htk : brCond kind c rs1 rs2 = taken
  rcases kind with _ | _ | k <;> (
    have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_x25519 hload heven (by omega) (Or.inl hlt)]
      exact hd
    have hpcAddEven : (BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
        BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size := by
      have := pc_next_even heven (bioDecode_size_2_or_4 hd) (by omega)
      rwa [bv32_even_and_not1 heven (by omega)] at this
    rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf]
    have ⟨hrb, ham⟩ := sreg_readBlock_2 c sh (op := d.instr.op) (by rw [hop]; rfl) h1 h2
    have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 c sh env (op := d.instr.op) (by rw [hop]; rfl) h1 h2
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd d.instr.op = none by rw [hop]; rfl]
    rw [hop] at hg1 hg2 ⊢
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    simp only [brCond] at htk
    rw [hg1, hg2, hpc, htk]
    cases taken <;> simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
      bv32_even_and_not1 heven (by omega), int64_add_setWidth32,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem, hpcAddEven, tgt, fall])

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
    rw [hpc, bioDecode_x25519 hload heven (by omega) (Or.inl hlt)]
    exact hd
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf, hop]
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hg31 : (archEvalRegs 0 c sh env (.ADD rd .x0 .x31)).get .x31 = 0#2 ++ env.clkCount := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide, ↓reduceIte]
    rw [RegFile.get_set_same _ (by decide)]
    rfl
  have hg0 : (archEvalRegs 0 c sh env (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide, ↓reduceIte]
    rw [RegFile.get_set_of_ne _ (by decide)]
    rfl
  have ⟨hrb, ham⟩ := sreg_readBlock_0 c sh (op := .ADD rd .x0 .x31) (Or.inr (Or.inr rfl))
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADD rd .x0 .x31) = false from rfl, RegFile.get_set_same _ hrd0 _,
    hg0, hg31, BitVec.zero_add, hcw, hdw, int64_setWidth32_zeroExtend]
  rw [hpc, bv32_mask_not1_idem, pc_next_even heven (bioDecode_size_2_or_4 hd) (by omega)]

theorem stepCore_haltTrap {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x089c#32) :
    ∀ env : BioCoreEnv, stepCore 0 c sh env = ({ c with trapped := true }, sh, .trapped) := by
  intro env
  have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
    rw [hpc, bioDecode_x25519 (pc := 0x089c) hload (by decide) (by decide) (Or.inl (by decide))]
    rfl
  unfold stepCore
  simp only [hnt, hnp, Bool.false_eq_true, ↓reduceIte, hbd]

/-! ## 6. 32-Bit Multiply-High Lemmas (`rvMulhu`, `rvMulhsu`, `rvMulh`) -/

theorem bv32_mul_mulhu_eq (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  have hhu : (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold rvMulhu
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.zeroExtend,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    have hlt : a.toNat * b.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt) (by decide)
    have ha : a.toNat < 2 ^ 64 := by
      have := a.isLt
      omega
    have hb : b.toNat < 2 ^ 64 := by
      have := b.isLt
      omega
    have hdiv : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hlt
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hdiv]
  rw [hhu, BitVec.toNat_mul]
  omega

private theorem int_mul_in_i64 {x y : Int}
    (hx : -(2 ^ 31 : Int) ≤ x ∧ x < 2 ^ 31) (hy : -(2 ^ 31 : Int) ≤ y ∧ y < 2 ^ 32) :
    -(2 ^ 63 : Int) ≤ x * y ∧ x * y < 2 ^ 63 := by
  have hxy : (x * y).natAbs ≤ 2 ^ 31 * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem bv64_zeroExtend_toInt (b : BitVec 32) :
    (b.zeroExtend 64).toInt = (b.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hb := b.isLt
  have htn : (b.zeroExtend 64).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  rw [htn]
  split <;> omega

private theorem bv64_signExtend_mod32 (a : BitVec 32) :
    (a.signExtend 64).toNat % 2 ^ 32 = a.toNat := by
  have := congrArg BitVec.toNat (show (a.signExtend 64).setWidth 32 = a by grind)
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
  have haI := a.toInt_lt
  have haLe := a.le_toInt
  have hmul : ((a.signExtend 64 * b.zeroExtend 64) : BitVec 64).toInt =
      a.toInt * (b.toNat : Int) := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega : 32 ≤ 64),
      bv64_zeroExtend_toInt]
    have ⟨hlo, hhi⟩ := int_mul_in_i64 (x := a.toInt) (y := (b.toNat : Int))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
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
  have haI := a.toInt_lt
  have haLe := a.le_toInt
  have hbI := b.toInt_lt
  have hbLe := b.le_toInt
  have hmul : ((a.signExtend 64 * b.signExtend 64) : BitVec 64).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega : 32 ≤ 64),
      BitVec.toInt_signExtend_of_le (by omega : 32 ≤ 64)]
    have ⟨hlo, hhi⟩ := int_mul_in_i64 (x := a.toInt) (y := b.toInt)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  have hlo : (a * b).toNat = (a.signExtend 64 * b.signExtend 64).toNat % 2 ^ 32 := by
    simp only [BitVec.toNat_mul]
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩,
      Nat.mul_mod (a.signExtend 64).toNat _ (2 ^ 32),
      bv64_signExtend_mod32 a, bv64_signExtend_mod32 b]
  rw [hlo, bv64_hi_lo_eq, hmul]

/-! ## 7. Compact `BioExecPCs` Dispatch Wrappers -/

def checkJalAt (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < 3856 && isSReg rd &&
  match x25519DecodeAt pc with
  | some d => bioWellFormedInstr d && (d.size == sz) &&
      match d.instr.op with
      | .JAL rd' (.int64 ofs') => rd' == rd && ofs' == ofs
      | _ => false
  | none => false

def checkRetAt (pc : Nat) : Bool :=
  pc % 2 == 0 && pc < 3856 &&
  (pc + 2 < 3856 || (x25519HwAt (pc / 2)).extractLsb' 0 2 != 3#2) &&
  match x25519DecodeAt pc with
  | some d => bioWellFormedInstr d &&
      match d.instr.op with
      | .JALR .x0 .x1 (.int64 ofs') => ofs' == 0
      | _ => false
  | none => false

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

theorem bioExecPCs_jal0 {c : BioCoreState} {sh : BioSharedState}
    (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) (link tgt : BitVec 32)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hchk : checkJalAt pc rd ofs sz = true := by decide)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link := by rfl)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt := by rfl) :
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ setSReg c rd link with pc := tgt }) sh := by
  unfold checkJalAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, hrd⟩, hmatch⟩
  cases hd : x25519DecodeAt pc with
  | none => simp [hd] at hmatch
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
        obtain rfl := reg_beq_eq hopm.1
        obtain rfl : ofs' = ofs := hopm.2
        have h := BioExecPCs.single (stepCore_jal hload hnt hnp hpc heven hlt hd hwf hop hrd)
        rwa [hpc, hsz, hlink, htgt] at h
      | _ => cases hopm
    | _ => cases hop ▸ hopm

theorem bioExecPCs_ret0 {c : BioCoreState} {sh : BioSharedState} (pc : Nat)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hchk : checkRetAt pc = true := by decide) :
    BioExecPCs [BitVec.ofNat 32 pc] c sh ({ c with pc := c.regs.X1 &&& ~~~1#32 }) sh := by
  unfold checkRetAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, h16⟩, hmatch⟩
  cases hd : x25519DecodeAt pc with
  | none => simp [hd] at hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨hwf, hopm⟩
    cases hop : d.instr.op with
    | JALR rd rs1 ce =>
      rw [hop] at hopm
      cases rd <;> try cases hopm
      cases rs1 <;> try cases hopm
      cases ce with
      | int64 ofs' =>
        obtain rfl : ofs' = 0 := beq_iff_eq.mp hopm
        have h := BioExecPCs.single (stepCore_ret hload hnt hnp hpc heven hlt h16 hd hwf hop)
        rwa [hpc] at h
      | _ => cases hopm
    | _ => cases hop ▸ hopm

theorem bioExecPCs_br {c : BioCoreState} {sh : BioSharedState}
    (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) (tgt fall : BitVec 32)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hchk : checkBranchAt pc kind rs1 rs2 ofs sz = true := by decide)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt := by decide)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall := by decide) :
    BioExecPCs [BitVec.ofNat 32 pc] c sh
      ({ c with
        pc := if (match kind with
          | 0 => getSReg c rs1 == getSReg c rs2
          | 1 => getSReg c rs1 != getSReg c rs2
          | _ => (getSReg c rs1).slt (getSReg c rs2)) then tgt else fall }) sh := by
  unfold checkBranchAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h1⟩, h2⟩, hmatch⟩
  cases hd : x25519DecodeAt pc with
  | none => simp [hd] at hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hwf, hsz⟩, hopm⟩
    rcases kind with _ | _ | k <;> (
      cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i r1 r2 ce
      cases ce with
      | int64 o =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        obtain rfl := reg_beq_eq hopm.1.1
        obtain rfl := reg_beq_eq hopm.1.2
        obtain rfl : o = ofs := hopm.2
        have h := BioExecPCs.single (by
          first
            | exact stepCore_branch (kind := 0) hload hnt hnp hpc heven hlt hd hwf h1 h2 hop
            | exact stepCore_branch (kind := 1) hload hnt hnp hpc heven hlt hd hwf h1 h2 hop
            | exact stepCore_branch (kind := k + 2) hload hnt hnp hpc heven hlt hd hwf h1 h2 hop)
        simpa only [hpc, hsz, htgt, hfall, brCond] using h
      | _ => cases hopm)

theorem bioExecPCs_sl_exec (n pc0 : Nat) (ops : List (Nat × MiniOp × Nat))
    {c : BioCoreState} {sh : BioSharedState}
    (hdec : decodeSLBlock pc0 n = some ops) (hld : x25519Loaded sh)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 pc0)
    (hpre : SLBlockPre ops c sh) :
    ∃ c' sh', (c', sh') = evalSLBlock ops c sh ∧
      BioExecPCs (ops.map fun t => BitVec.ofNat 32 t.1) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧ c'.trapped = false ∧ c'.pendingWb = none := by
  obtain ⟨a, b, d, e, f⟩ := bioExecPCs_of_slBlock n pc0 ops c sh hdec hld hnt hnp hpc hpre
  exact ⟨_, _, rfl, a, b, d, e, f⟩

theorem bioExecPCs_sl_call {c : BioCoreState} {sh : BioSharedState}
    (n pc pcJ : Nat) (ops : List (Nat × MiniOp × Nat)) (ofs : Int64) (sz : Nat)
    (link tgt : BitVec 32)
    (hdec : decodeSLBlock pc n = some ops)
    (hld : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh)
    (hchk : checkJalAt pcJ .x1 ofs sz = true := by decide)
    (hlink : BitVec.ofNat 32 pcJ + BitVec.ofNat 32 sz = link := by rfl)
    (htgt : (BitVec.ofNat 32 pcJ + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt := by rfl)
    (hend : slBlockEndPc pc ops = pcJ := by decide) :
    ∃ c' sh',
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 pcJ]) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = tgt ∧ c'.regs.X1 = link ∧
      c' = { setSReg (evalSLBlock ops c sh).1 .x1 link with pc := tgt } ∧
      sh' = (evalSLBlock ops c sh).2 := by
  obtain ⟨h1, hld1, hfr1, hnt1, hnp1⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hld hnt hnp hpc hpre
  have hpost : (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 pcJ := by
    rw [evalSLBlock_pc ops c sh pc hpc, hend]
  have hj := bioExecPCs_jal0 pcJ .x1 ofs sz link tgt hld1 hnt1 hnp1 hpost hchk hlink htgt
  refine ⟨_, _, h1.trans hj, hld1, hfr1, hnt1, hnp1, rfl, ?_, rfl, rfl⟩
  dsimp only [setSReg, BioRegs.set]

theorem bioExecPCs_sl_branch {c : BioCoreState} {sh : BioSharedState}
    (n pc pcB kind : Nat) (ops : List (Nat × MiniOp × Nat)) (rs1 rs2 : Reg)
    (ofs : Int64) (sz : Nat) (tgt fall : BitVec 32) (taken : Bool)
    (hdec : decodeSLBlock pc n = some ops)
    (hld : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh)
    (htaken : brCond kind (evalSLBlock ops c sh).1 rs1 rs2 = taken)
    (hchk : checkBranchAt pcB kind rs1 rs2 ofs sz = true := by decide)
    (htgt : (BitVec.ofNat 32 pcB + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt := by rfl)
    (hfall : BitVec.ofNat 32 pcB + BitVec.ofNat 32 sz = fall := by rfl)
    (hend : slBlockEndPc pc ops = pcB := by decide) :
    ∃ c' sh',
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 pcB]) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if taken then tgt else fall) ∧
      c' = { (evalSLBlock ops c sh).1 with pc := if taken then tgt else fall } ∧
      sh' = (evalSLBlock ops c sh).2 := by
  obtain ⟨h1, hld1, hfr1, hnt1, hnp1⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hld hnt hnp hpc hpre
  have hpost : (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 pcB := by
    rw [evalSLBlock_pc ops c sh pc hpc, hend]
  have hb := bioExecPCs_br pcB kind rs1 rs2 ofs sz tgt fall hld1 hnt1 hnp1 hpost hchk htgt hfall
  dsimp only [brCond] at htaken
  rw [htaken] at hb
  exact ⟨_, _, h1.trans hb, hld1, hfr1, hnt1, hnp1, rfl, rfl, rfl⟩

macro "sl_dsimp" "[" xs:term,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp only [$[$xs:term],*, evalSLBlock, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
    evalBinOp, evalImmOp, BioRegs.set, BioRegs.get, List.map] $(loc)?)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
