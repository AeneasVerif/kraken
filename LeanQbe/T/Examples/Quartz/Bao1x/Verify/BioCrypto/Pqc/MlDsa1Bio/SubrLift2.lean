/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.SubrLift
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA 1-BIO Straight-Line-Return Lifter & Direct ALU/Branch `CoreIoExec` Rules
(`BioCrypto.Pqc.MlDsa1Bio.SubrLift2`)

1. **Direct 1-Step BIO IO Rules (`coreIoExec_andi`, `coreIoExec_beq_not_taken`):**
   Pure register-only 1-step `CoreIoExec` rules avoiding mid-instruction upper-halfword false
   positives on 32-bit `ANDI`/`BEQ` instructions.
2. **Generic Straight-Line-Return `CoreIoExec` Lifter (`coreIoExec_of_straightLineRet`):**
   Restricts any `Eventually (byteStepCT ... img 0#32)` whose leak length matches a certified
   straight-line-return sub-image directly onto `subr` and lifts to `CoreIoExec` with exact
   deterministic PC trace.
3. **Direct `CoreIoExec c` Lifts of Landed ML-DSA Arithmetic Subroutines:**
   - `resident_1bio_v6_r4_ct3_coreIoExec` (`0x034c`, 25 steps, all 4 `resident_1bio_v6_c{0..3}`)
   - `resident_1bio_v6_r4_gs3_coreIoExec` (`0x03d4`, 25 steps, all 4 `resident_1bio_v6_c{0..3}`)
   - `w6_dz_1bio_batch6_check_coreIoExec` (`0x0190`, 24 steps, all 4 `w6_dz_1bio_c{0..3}`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Direct 1-Step `CoreIoExec` Rules for Pure `ANDI` and Untaken `BEQ` -/

private theorem nextPc_of_int64_sl2 (x : BitVec 32) :
    (Int64.ofBitVec ((x &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      x &&& ~~~1#32 := by wnf_omega

private theorem popMaskedFifos_zero_sl2 (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := by
  cases sh
  rfl

/-- 1-step BIO IO rule for pure **`ANDI rd, rs1, imm`** (`rd ≠ x0`, `rd, rs1 < 16`). -/
theorem coreIoExec_andi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ANDI rd rs1 (.int64 imm))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs1.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 &&& imm.toBitVec.setWidth 32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd (c.regs.get rs1 &&& imm.toBitVec.setWidth 32) },
         { sh with gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.ANDI rd rs1 (.int64 imm)) = 0#4 := by
      cases rs1 <;> first | exact absurd hrs16 (by decide) | rfl
    have hrb : checkArchReadBlock c shg (.ANDI rd rs1 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [hfm]
      cases rs1 <;> first | exact absurd hrs16 (by decide) | rfl
    have hopRd : opArchRd (.ANDI rd rs1 (.int64 imm)) = some rd := by
      dsimp only [opArchRd, bioDestReg]
      cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hcw : checkWriteBlock shg e rd = none := by
      cases rd <;> first | exact absurd hrd16 (by decide) | rfl
    have haw : ∀ v, applyDeviceWrite c shg rd v = ({ c with regs := c.regs.set rd v }, shg) := by
      intro v; cases rd <;> first | exact absurd hrd16 (by decide) | exact absurd rfl hrd0 | rfl
    have hget : (archEvalRegs cid c shg e (.ANDI rd rs1 (.int64 imm))).get rs1 = c.regs.get rs1 :=
      by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by omega)]
      exact BioRegs.toRegFile_get_lt16 c.regs hrs16
    have hex : execBioDatapathOp cid shg (archEvalRegs cid c shg e (.ANDI rd rs1 (.int64 imm)))
        (c.pc &&& ~~~1#32) (.ANDI rd rs1 (.int64 imm)) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some (c.regs.get rs1 &&& imm.toBitVec.setWidth 32), shg) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, evalBioEffects, Config.bits, Xlen.bits, MachineData.setReg,
        ConstExpr.interp!, Option.map, isFenceOp]
      rw [RegFile.get_set_same _ hrd0, nextPc_of_int64_sl2, hget]
      rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hfm, popMaskedFifos_zero_sl2, hopRd, hex]
    dsimp only [Option.map]
    rw [hcw]
    dsimp only
    rw [haw]
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for an untaken pure **`BEQ rs1, x0, imm`** (`rs1 < 16`, `rs1 ≠ 0`). -/
theorem coreIoExec_beq_x0_not_taken {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .BEQ rs1 .x0 (.int64 imm))
    (hrs16 : rs1.toNat < 16) (hne : c.regs.get rs1 ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh [] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.BEQ rs1 .x0 (.int64 imm)) = 0#4 := by
      cases rs1 <;> first | exact absurd hrs16 (by decide) | rfl
    have hrb : checkArchReadBlock c shg (.BEQ rs1 .x0 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [hfm]
      cases rs1 <;> first | exact absurd hrs16 (by decide) | rfl
    have hget : (archEvalRegs cid c shg e (.BEQ rs1 .x0 (.int64 imm))).get rs1 = c.regs.get rs1 :=
      by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_right (by omega)]
      exact BioRegs.toRegFile_get_lt16 c.regs hrs16
    have hbf : (c.regs.get rs1 == 0#32) = false := beq_false_of_ne hne
    have hex : execBioDatapathOp cid shg (archEvalRegs cid c shg e (.BEQ rs1 .x0 (.int64 imm)))
        (c.pc &&& ~~~1#32) (.BEQ rs1 .x0 (.int64 imm)) d.size none =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32, none, shg) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, evalBioEffects, Config.bits, Xlen.bits, RegFile.get_x0,
        Option.map, isFenceOp]
      simp only [hget, hbf, Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        nextPc_of_int64_sl2]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hfm, popMaskedFifos_zero_sl2, show opArchRd (.BEQ rs1 .x0 (.int64 imm)) =
      none from rfl,
      hex]
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-! ## 2. Generic Straight-Line-Return `CoreIoExec` Lifter -/

/-- Exact count of `LeakEvent` entries emitted by one straight-line instruction under
`CtProfile.bao1x`, returning `none` for branches/jumps other than `JALR x0, ra, 0`. -/
def straightLineOpLeakLen : Operation → Option (Nat × Bool)
  | .ADD _ _ _ | .SUB _ _ _ | .AND _ _ _ | .OR _ _ _ | .XOR _ _ _
  | .SLT _ _ _ | .SLTU _ _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .ORI _ _ _ | .XORI _ _ _
  | .LUI _ _ | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _ => some (1, false)
  | .LW _ _ | .SW _ _ => some (2, false)
  | .JALR rd rs1 (.int64 v) => if rd == .x0 && rs1 == .ra && v == 0 then some (2, true) else none
  | _ => none

/-- Walk a straight-line RV32IMC sub-image from offset `off` to its terminal `JALR x0, ra, 0`. -/
def checkStraightLineRetAux (subr : ByteArray) :
    Nat → Nat → Option (List (Nat × Nat) × Nat)
  | _, 0 => none
  | off, fuel + 1 =>
    match fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off) with
    | none => none
    | some (sz, ins) =>
      if off + sz ≤ subr.size then
        match straightLineOpLeakLen ins.op with
        | none => none
        | some (k, true) => some ([(off, sz)], k)
        | some (k, false) =>
          match checkStraightLineRetAux subr (off + sz) fuel with
          | none => none
          | some (rest, n) => some ((off, sz) :: rest, k + n)
      else none

/-- Top-level straight-line-return certificate checker for a sub-image `subr`. -/
def checkStraightLineRet (subr : ByteArray) : Option (List (Nat × Nat) × Nat) :=
  checkStraightLineRetAux subr 0 (subr.size + 1)

/-- Decidable check that `checkStraightLineRet subr` succeeds with leak length `n` and exact PC
list `pcs` at `base`. -/
def checkStraightLineRetPcs (subr : ByteArray) (base : BitVec 32) (n : Nat)
    (pcs : List (BitVec 32)) : Bool :=
  match checkStraightLineRet subr with
  | none => false
  | some (steps, m) => m == n && steps.map (fun p => base + BitVec.ofNat 32 p.1) == pcs

private theorem straightLineOpLeakLen_pos {op : Operation} {k : Nat} {isRet : Bool}
    (h : straightLineOpLeakLen op = some (k, isRet)) : 0 < k := by
  cases op with
  | JALR rd rs1 imm =>
    cases imm with
    | int64 v =>
      simp only [straightLineOpLeakLen] at h
      split at h <;> cases h <;> decide
    | _ => cases h
  | _ =>
    simp only [straightLineOpLeakLen] at h
    cases h <;> decide

private theorem straightLineOp_leakProps {op : Operation} {k : Nat} {isRet : Bool}
    (hop : straightLineOpLeakLen op = some (k, isRet))
    (p : Std.Rco Int64) (d : MachineData 32) (sz : Nat) (pcBv : BitVec 32) :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    ((LeakEvent.fetch pcBv sz ::
      op.leakEvents Config.rv32imc CtProfile.bao1x p d).length = k) ∧
    fetchPcsOfLeak (LeakEvent.fetch pcBv sz ::
      op.leakEvents Config.rv32imc CtProfile.bao1x p d) = [pcBv] := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  cases op with
  | JALR rd rs1 imm =>
    cases imm with
    | int64 v =>
      simp only [straightLineOpLeakLen] at hop
      split at hop
      · cases hop
        simp [Operation.leakEvents, Operation.ctClass, fetchPcsOfLeak]
      · cases hop
    | _ => cases hop
  | _ =>
    simp only [straightLineOpLeakLen] at hop
    cases hop <;> simp [Operation.leakEvents, Operation.ctClass, CtProfile.bao1x, fetchPcsOfLeak]

private theorem require_access_all {w : Nat}
    {ctor : Std.Rco (AddressBound w) → (Unit → Kraken.RISCV.Effects w) → Kraken.RISCV.Effects w}
    {a l : BitVec w} {ret : Unit → Kraken.RISCV.Effects w}
    {P Q : MachineState w → Prop}
    (hctor : ∀ {A : MachineState w → Prop} (r : Std.Rco (AddressBound w))
      (f : Unit → Kraken.RISCV.Effects w), (ctor r f).All A ↔ (f ()).All A)
    (hQ : (require_access ctor a l ret).All Q) (himp : (ret ()).All Q → (ret ()).All P) :
    (require_access ctor a l ret).All P := by
  unfold require_access at hQ ⊢
  dsimp only at hQ ⊢
  split at hQ
  · rename_i h
    simp only [h, ↓reduceDIte, hctor] at hQ ⊢
    exact himp hQ
  · rename_i h
    simp only [h, ↓reduceDIte, hctor] at hQ ⊢
    exact himp hQ

private theorem straightLineOp_nextPc {op : Operation} {k : Nat} {Q : MachineState 32 → Prop}
    (hop : straightLineOpLeakLen op = some (k, false))
    (ms : MachineState 32) (sz : Nat)
    (hQ : (execDecoded Config.rv32imc ms sz ⟨op⟩ .done).All Q) :
    (execDecoded Config.rv32imc ms sz ⟨op⟩ .done).All
      (fun ms' => ms'.pc =
        Int64.ofBitVec ((ms.pc.toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64)) := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold execDecoded at hQ ⊢
  dsimp only [Instr.interp, Directive.interp] at hQ ⊢
  cases op with
  | JALR rd rs1 imm =>
    cases imm with
    | int64 v =>
      simp only [straightLineOpLeakLen] at hop
      split at hop <;> cases hop
    | _ => cases hop
  | LW rd src =>
    dsimp only [Operation.interp, MemExpr.eval, Config.rv32imc, Config.bits, Xlen.bits] at hQ ⊢
    unfold MachineData.load at hQ ⊢
    let p : Std.Rco Int64 := ⟨ms.pc, Int64.ofBitVec ((ms.pc.toBitVec.setWidth 32 +
      BitVec.ofNat 32 sz).zeroExtend 64)⟩
    let addr : BitVec 32 :=
      ms.data.regs.get src.base + BitVec.setWidth 32 (src.offset.interp! p).toBitVec
    by_cases hal : isAligned .W32 addr
    · simp only [addr, p] at hal
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      refine require_access_all (fun _ _ => Iff.rfl) hQ fun hQ' => ?_
      cases h : Mem.loadInt ms.data.dmem addr (MemWidth.W32).bytes <;>
        simp only [addr, p] at h <;>
        simp only [h, Kraken.Effects.All, MachineData.setReg] at hQ' ⊢
    · simp only [addr, p] at hal
      simp only [hal, Bool.not_false, ↓reduceIte, Kraken.Effects.All] at hQ
  | SW rs2 dst =>
    dsimp only [Operation.interp, MemExpr.eval, Config.rv32imc, Config.bits, Xlen.bits] at hQ ⊢
    unfold MachineData.store at hQ ⊢
    let p : Std.Rco Int64 := ⟨ms.pc, Int64.ofBitVec ((ms.pc.toBitVec.setWidth 32 +
      BitVec.ofNat 32 sz).zeroExtend 64)⟩
    let addr : BitVec 32 :=
      ms.data.regs.get dst.base + BitVec.setWidth 32 (dst.offset.interp! p).toBitVec
    by_cases hal : isAligned .W32 addr
    · simp only [addr, p] at hal
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      refine require_access_all (fun _ _ => Iff.rfl) hQ fun hQ' => ?_
      cases h : Mem.loadInt ms.data.dmem addr (MemWidth.W32).bytes <;>
        simp only [addr, p] at h <;>
        simp only [h, Kraken.Effects.All] at hQ' ⊢
    · simp only [addr, p] at hal
      simp only [hal, Bool.not_false, ↓reduceIte, Kraken.Effects.All] at hQ
  | _ =>
    simp only [straightLineOpLeakLen] at hop
    cases hop <;> rfl

private theorem straightLine_step_props {img subr : ByteArray} {subrBase : BitVec 32}
    {off sz k : Nat} {ins : Instr} {isRet : Bool}
    (hsub : SubImageAt img subr 0#32 subrBase)
    (hfit : subrBase.toNat + subr.size < 2 ^ 32)
    (heven : subrBase.toNat % 2 = 0)
    (hoff : off + sz ≤ subr.size)
    (hfd0 : fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off) = some (sz, ins))
    (hop : straightLineOpLeakLen ins.op = some (k, isRet)) :
    ∀ (s : MachineStateCT 32) (Q : MachineStateCT 32 → Prop),
      s.ms.pc = Int64.ofNat (subrBase.toNat + off) →
      byteStepCT Config.rv32imc CtProfile.bao1x img 0#32 s Q →
      byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase s
        (fun s' => Q s' ∧
          s'.leak = s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms ∧
          (byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms).length = k ∧
          fetchPcsOfLeak (byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms) =
            [subrBase + BitVec.ofNat 32 off] ∧
          (isRet = false → s'.ms.pc = Int64.ofNat (subrBase.toNat + (off + sz)))) := by
  have hInv : off % 2 = 0 ∧ (sz = 2 ∨ sz = 4) := by
    unfold fetchDecode at hfd0
    have hlt64 : off < 2 ^ 64 := by omega
    have hnat : (Int64.ofNat off).toUInt64.toNat = off := by
      simp [Nat.mod_eq_of_lt hlt64]
    by_cases h1 : pcInImage 0#32 subr.size (Int64.ofNat off)
    · simp only [h1, hnat, ↓reduceIte, Config.rv32imc, Config.ialign, Config.hasExt32,
        BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero] at hfd0
      by_cases h2 : off % 2 = 0
      · simp only [h2, ↓reduceIte] at hfd0
        by_cases h3 : off + 2 ≤ subr.size
        · simp only [h3, ↓reduceIte] at hfd0
          by_cases h4 : ((readU16LE subr off).extractLsb' 0 2 == 3#2) = true
          · simp only [h4, ↓reduceIte] at hfd0
            by_cases h5 : off + 4 ≤ subr.size
            · simp only [h5, ↓reduceIte] at hfd0
              cases hd : decode32 .RV32 (readU32LE subr off) <;> rw [hd] at hfd0 <;> cases hfd0
              exact ⟨h2, Or.inr rfl⟩
            · simp only [h5, ↓reduceIte] at hfd0
              cases hfd0
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hfd0
            cases hd : decode16 .RV32 (readU16LE subr off) <;> rw [hd] at hfd0 <;> cases hfd0
            exact ⟨h2, Or.inl rfl⟩
        · simp only [h3, ↓reduceIte] at hfd0
          cases hfd0
      · simp only [h2, ↓reduceIte] at hfd0
        cases hfd0
    · simp only [h1, ↓reduceIte] at hfd0
      cases hfd0
  obtain ⟨hoffEven, hsz24⟩ := hInv
  have hoffLt32 : off < 2 ^ 32 := by omega
  have hfdSub := fetchDecode_reloc (base := subrBase) (Nat.le_of_lt hfit) heven hoffLt32 hfd0
  have hpcNat : (Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat = subrBase.toNat + off := by
    simp [Nat.mod_eq_of_lt (by omega : subrBase.toNat + off < 2 ^ 64)]
  have hpcBv : (Int64.ofNat (subrBase.toNat + off)).toBitVec.setWidth 32 =
      subrBase + BitVec.ofNat 32 off := by
    apply BitVec.eq_of_toNat_eq
    have hbv : (Int64.ofNat (subrBase.toNat + off)).toBitVec =
        BitVec.ofNat 64 (subrBase.toNat + off) := rfl
    rw [hbv]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : subrBase.toNat + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : subrBase.toNat + off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : subrBase.toNat + off < 2 ^ 32)]
  have hpcNext :
      Int64.ofBitVec
        (((Int64.ofNat (subrBase.toNat + off)).toBitVec.setWidth 32 +
          BitVec.ofNat 32 sz).zeroExtend 64) = Int64.ofNat (subrBase.toNat + (off + sz)) := by
    change Int64.ofBitVec _ = Int64.ofBitVec (BitVec.ofNat 64 (subrBase.toNat + (off + sz)))
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [hpcBv]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : subrBase.toNat + off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : subrBase.toNat + off + sz < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : subrBase.toNat + off + sz < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : subrBase.toNat + (off + sz) < 2 ^ 64)]
    omega
  intro s Q hpc hstep
  have hinSub : pcInImage subrBase subr.size (Int64.ofNat (subrBase.toNat + off)) :=
    ⟨Nat.le_of_lt hfit, by rw [hpcNat]; omega, by rw [hpcNat]; omega⟩
  have hinImg : pcInImage 0#32 img.size (Int64.ofNat (subrBase.toNat + off)) := by
    refine ⟨by have := hsub.1; omega, ?_, ?_⟩
    · simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      omega
    · have := hsub.2.2.1
      rw [hpcNat]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at this ⊢
      omega
  have hevPc : (Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat % 2 = 0 := by
    rw [hpcNat]
    omega
  have h2Sub : (Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat - subrBase.toNat + 2 ≤
      subr.size := by rw [hpcNat]; omega
  have h2Img : (Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat - (0#32 : BitVec 32).toNat +
      2 ≤ img.size := by have := hsub.2.2.1; rw [hpcNat]; simp at this ⊢; omega
  have hoffEq : (Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat - (0#32 : BitVec 32).toNat =
      (subrBase.toNat - (0#32 : BitVec 32).toNat) +
      ((Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat - subrBase.toNat) := by
    rw [hpcNat]
    simp
  have h16 : readU16LE img ((Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat -
      (0#32 : BitVec 32).toNat) =
      readU16LE subr ((Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat - subrBase.toNat) :=
    hoffEq ▸ hsub.readU16LE_eq h2Sub
  have hfdBoth : fetchDecode Config.rv32imc img 0#32 s.ms.pc = some (sz, ins) ∧
      stepB Config.rv32imc subr subrBase s.ms .done =
        stepB Config.rv32imc img 0#32 s.ms .done ∧
      stepB Config.rv32imc subr subrBase s.ms .done =
        execDecoded Config.rv32imc s.ms sz ins .done := by
    rcases s with ⟨⟨dat, pc⟩, lk⟩
    dsimp only at hpc ⊢
    subst hpc
    unfold fetchDecode at hfdSub ⊢
    unfold stepB
    simp only [hinSub, hinImg, hevPc, h2Sub, h2Img, h16, ↓reduceIte, Config.rv32imc,
      Config.ialign, Config.hasExt32] at hfdSub ⊢
    by_cases h32 : ((readU16LE subr ((Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat -
        subrBase.toNat)).extractLsb' 0 2 == 3#2) = true
    · simp only [h32, ↓reduceIte] at hfdSub ⊢
      have h4Sub : (Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat - subrBase.toNat + 4 ≤
          subr.size := by
        by_cases h4 : (Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat - subrBase.toNat + 4 ≤
            subr.size
        · exact h4
        · simp only [h4, ↓reduceIte] at hfdSub
          cases hfdSub
      have h4Img : (Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat -
          (0#32 : BitVec 32).toNat + 4 ≤ img.size := by
        have := hsub.2.2.1
        rw [hpcNat]
        simp at this ⊢
        omega
      have h32Eq : readU32LE img ((Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat -
          (0#32 : BitVec 32).toNat) =
          readU32LE subr ((Int64.ofNat (subrBase.toNat + off)).toUInt64.toNat - subrBase.toNat) :=
        hoffEq ▸ hsub.readU32LE_eq h4Sub
      simp only [h4Sub, h4Img, h32Eq, ↓reduceIte] at hfdSub ⊢
      cases hd : decode32 .RV32 (readU32LE subr ((Int64.ofNat (subrBase.toNat +
        off)).toUInt64.toNat -
          subrBase.toNat)) with
      | none =>
        rw [hd] at hfdSub
        cases hfdSub
      | some ins' =>
        rw [hd] at hfdSub
        cases hfdSub
        exact ⟨rfl, rfl, rfl⟩
    · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfdSub ⊢
      cases hd : decode16 .RV32 (readU16LE subr ((Int64.ofNat (subrBase.toNat +
        off)).toUInt64.toNat -
          subrBase.toNat)) with
      | none =>
        rw [hd] at hfdSub
        cases hfdSub
      | some ins' =>
        rw [hd] at hfdSub
        cases hfdSub
        exact ⟨rfl, rfl, rfl⟩
  have hΔEq : byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms =
      byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 s.ms := by
    unfold byteStepDelta
    rw [hfdBoth.1, hpc, hfdSub]
  have hstepSub : byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase s
      (fun s' => Q s' ∧
        s'.leak = s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms) := by
    unfold byteStepCT byteStep1 at hstep ⊢
    rw [hfdBoth.2.1, hΔEq]
    exact effects_all_mono (fun _ hm => ⟨hm, rfl⟩) _ hstep
  have hΔProps :
      (byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms).length = k ∧
      fetchPcsOfLeak (byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms) =
        [subrBase + BitVec.ofNat 32 off] := by
    unfold byteStepDelta
    rw [hpc, hfdSub, hpcBv]
    exact straightLineOp_leakProps hop _ s.ms.data sz _
  have hComb : ∀ {D : Type} {w : Nat} {e : Kraken.Effects D w}
      {P₁ P₂ : Kraken.MachineState D → Prop},
      e.All P₁ → e.All P₂ → e.All (fun x => P₁ x ∧ P₂ x) := by
    intro D w e P₁ P₂ h1 h2
    induction e with
    | done _ => exact ⟨h1, h2⟩
    | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
    | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact False.elim h1
    | undefined _ ih => exact fun a => ih a (h1 a) (h2 a)
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () h1 h2
  unfold byteStepCT byteStep1 at hstepSub ⊢
  by_cases hnr : isRet = false
  · subst hnr
    have hnp : (stepB Config.rv32imc subr subrBase s.ms .done).All
        (fun ms' => ms'.pc = Int64.ofNat (subrBase.toNat + (off + sz))) := by
      rw [hfdBoth.2.2]
      have hQ0 : (execDecoded Config.rv32imc s.ms sz ins .done).All
          (fun ms' => Q ⟨ms', s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase
            s.ms⟩ ∧
            s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms =
              s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms) := by
        simpa [hfdBoth.2.2] using hstepSub
      have heff := straightLineOp_nextPc hop s.ms sz hQ0
      rw [hpc, hpcNext] at heff
      exact heff
    refine effects_all_mono (fun _ ⟨⟨hq, hlk⟩, hpc'⟩ =>
      ⟨hq, hlk, hΔProps.1, hΔProps.2, fun _ => hpc'⟩) _ (hComb hstepSub hnp)
  · refine effects_all_mono (fun _ ⟨hq, hlk⟩ =>
      ⟨hq, hlk, hΔProps.1, hΔProps.2, fun h => absurd h hnr⟩) _ hstepSub

private theorem eventually_done_of_leak_eq_len {img : ByteArray} {L : LeakTrace 32}
    {P : MachineState 32 → Prop} {st : MachineStateCT 32}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
      (fun s => P s.ms ∧ s.leak = L) st)
    (hlen : st.leak.length = L.length) :
    P st.ms ∧ st.leak = L := by
  induction hev with
  | done s hq => exact hq
  | step s mid_p hstep hrest ih =>
    by_cases hin : pcInImage 0#32 img.size s.ms.pc
    · obtain ⟨ms', hr, hmid⟩ := byteStepRel_exists hstep
      obtain ⟨_, _, _, hΔ, _⟩ := byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr
      have hLe : ∀ st', Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
          (fun u => P u.ms ∧ u.leak = L) st' → st'.leak.length ≤ L.length := by
        intro st' h0
        induction h0 with
        | done u hu =>
          rw [hu.2]
          exact Nat.le_refl _
        | step u mp hs _ ih0 =>
          by_cases hiu : pcInImage 0#32 img.size u.ms.pc
          · obtain ⟨ms'', _, hm''⟩ := byteStepRel_exists hs
            have hle := ih0 ⟨ms'', u.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32
              u.ms⟩ hm''
            simp only [List.length_append] at hle
            omega
          · have hΔ0 : byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 u.ms = [] := by
              unfold byteStepDelta fetchDecode
              simp [hiu]
            have hm0 : mp u := by
              unfold byteStepCT byteStep1 stepB at hs
              simp only [hiu, ↓reduceIte, Kraken.Effects.All, hΔ0, List.append_nil] at hs
              exact hs
            exact ih0 u hm0
      have hbad := hLe _ (hrest _ hmid)
      rw [hΔ] at hbad
      simp only [List.length_append, List.length_cons] at hbad
      omega
    · have hΔ0 : byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 s.ms = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hm0 : mid_p s := by
        unfold byteStepCT byteStep1 stepB at hstep
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔ0, List.append_nil] at hstep
        exact hstep
      exact ih s hm0 hlen

private theorem restrict_straightLineRet_aux {img subr : ByteArray} {subrBase : BitVec 32}
    {L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hsub : SubImageAt img subr 0#32 subrBase)
    (hfit : subrBase.toNat + subr.size < 2 ^ 32)
    (heven : subrBase.toNat % 2 = 0) :
    ∀ (fuel off n : Nat) (steps : List (Nat × Nat)) (st : MachineStateCT 32),
      checkStraightLineRetAux subr off fuel = some (steps, n) →
      st.ms.pc = Int64.ofNat (subrBase.toNat + off) →
      st.leak.length + n = L.length →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
        (fun s => P s.ms ∧ s.leak = L) st →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
        (fun s => P s.ms ∧ s.leak = L ∧
          fetchPcsOfLeak s.leak =
            fetchPcsOfLeak st.leak ++ steps.map (fun p => subrBase + BitVec.ofNat 32 p.1))
        st := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ hc
    cases hc
  | succ f ih =>
    intro off n steps st hc hpc hlen hev
    unfold checkStraightLineRetAux at hc
    cases hfd : fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off) with
    | none =>
      rw [hfd] at hc
      cases hc
    | some p =>
      rcases p with ⟨sz, ins⟩
      rw [hfd] at hc
      dsimp only at hc
      by_cases hoff : off + sz ≤ subr.size
      · simp only [hoff, ↓reduceIte] at hc
        cases hop : straightLineOpLeakLen ins.op with
        | none =>
          rw [hop] at hc
          cases hc
        | some q =>
          rcases q with ⟨k, isRet⟩
          rw [hop] at hc
          have hkPos := straightLineOpLeakLen_pos hop
          cases isRet
          · dsimp only at hc
            cases hrec : checkStraightLineRetAux subr (off + sz) f with
            | none =>
              rw [hrec] at hc
              cases hc
            | some r =>
              rcases r with ⟨rest, n'⟩
              rw [hrec] at hc
              cases hc
              cases hev with
              | done _ hq =>
                rw [hq.2] at hlen
                omega
              | step _ mid_p hstep hrest =>
                have hSub := straightLine_step_props hsub hfit heven hoff hfd hop st mid_p hpc hstep
                refine .step st _ hSub fun s' ⟨hmid, hlk, hkl, hfp, hpc'⟩ => ?_
                have hsubEv := ih (off + sz) n' rest s' hrec (hpc' rfl)
                  (by rw [hlk, List.length_append, hkl]; omega) (hrest s' hmid)
                refine eventually_mono hsubEv fun u ⟨hu1, hu2, hu3⟩ => ⟨hu1, hu2, ?_⟩
                rw [hu3, hlk, fetchPcsOfLeak_append, hfp]
                simp [List.append_assoc]
          · dsimp only at hc
            cases hc
            cases hev with
            | done _ hq =>
              rw [hq.2] at hlen
              omega
            | step _ mid_p hstep hrest =>
              have hSub := straightLine_step_props hsub hfit heven hoff hfd hop st mid_p hpc hstep
              refine .step st _ hSub fun s' ⟨hmid, hlk, hkl, hfp, _⟩ => ?_
              have hDone := eventually_done_of_leak_eq_len (hrest s' hmid)
                (by rw [hlk, List.length_append, hkl]; omega)
              refine .done s' ⟨hDone.1, hDone.2, ?_⟩
              rw [hlk, fetchPcsOfLeak_append, hfp]
              rfl
      · simp only [hoff, ↓reduceIte] at hc
        cases hc

/-- **Generic Straight-Line-Return `CoreIoExec` Lifter (`coreIoExec_of_straightLineRet`):**
Lifts any `Eventually (byteStepCT .rv32imc CtProfile.bao1x img 0#32)` whose target leak length
matches `checkStraightLineRetPcs subr subrBase n pcs` onto `CoreIoExec cid` with exact PC trace
`pcs`. -/
theorem coreIoExec_of_straightLineRet {cid : CoreId} {img subr : ByteArray}
    {subrBase : BitVec 32} {ra : Int64} {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {L : LeakTrace 32} {P : MachineState 32 → Prop}
    {n : Nat} {pcs : List (BitVec 32)}
    (hsub : SubImageAt img subr 0#32 subrBase)
    (hpure : BioImagePureRv32eScratch subr subrBase)
    (hcheck : checkStraightLineRetPcs subr subrBase n pcs = true)
    (hfit : subrBase.toNat + subr.size < 2 ^ 32)
    (heven : subrBase.toNat % 2 = 0)
    (hrel₀ : BioKrakenRelScratch cid img 0#32 c₀ sh₀ ks₀)
    (hloc₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = Int64.ofNat subrBase.toNat)
    (hLlen : L.length = n)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = L) ⟨ks₀, []⟩) :
    ∃ c₁ sh₁ ks₁,
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      BioKrakenRelScratch cid img 0#32 c₁ sh₁ ks₁ ∧
      ks₁.pc = ra ∧ P ks₁ ∧
      (∀ a : BitVec 32, a ∈ ks₁.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh₁ := by
  unfold checkStraightLineRetPcs at hcheck
  cases hret : checkStraightLineRet subr with
  | none =>
    rw [hret] at hcheck
    cases hcheck
  | some pair =>
    rcases pair with ⟨steps, m⟩
    rw [hret] at hcheck
    have ⟨hm, hpcs⟩ := (Bool.and_eq_true _ _).mp hcheck
    have hmEq : m = n := of_decide_eq_true hm
    have hpcsEq : steps.map (fun p => subrBase + BitVec.ofNat 32 p.1) = pcs := beq_iff_eq.mp hpcs
    subst hmEq
    subst hpcsEq
    have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
        (fun st => (st.ms.pc = ra ∧ P st.ms) ∧ st.leak = L) ⟨ks₀, []⟩ :=
      eventually_mono hev fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩
    have hRes := restrict_straightLineRet_aux (P := fun ms => ms.pc = ra ∧ P ms)
      hsub hfit heven (subr.size + 1) 0 m steps
      ⟨ks₀, []⟩ hret (by simpa using hpc₀)
      (by simp only [List.length_nil, Nat.zero_add]; exact hLlen.symm) hev'
    have hFpEq : fetchPcsOfLeak L = steps.map (fun p => subrBase + BitVec.ofNat 32 p.1) := by
      have hEx : ∀ st, Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
          (fun s => (s.ms.pc = ra ∧ P s.ms) ∧ s.leak = L ∧
            fetchPcsOfLeak s.leak =
              fetchPcsOfLeak [] ++ steps.map (fun p => subrBase + BitVec.ofNat 32 p.1)) st →
          fetchPcsOfLeak L = steps.map (fun p => subrBase + BitVec.ofNat 32 p.1) := by
        intro st h0
        induction h0 with
        | done s hs => simpa [hs.2.1, fetchPcsOfLeak] using hs.2.2
        | step s mp hstep _ ih =>
          by_cases hin : pcInImage subrBase subr.size s.ms.pc
          · obtain ⟨ms', _, hm'⟩ := byteStepRel_exists hstep
            exact ih ⟨ms',
            s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms⟩
              hm'
          · have hΔ0 : byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase s.ms = [] := by
              unfold byteStepDelta fetchDecode
              simp [hin]
            have hm0 : mp s := by
              unfold byteStepCT byteStep1 stepB at hstep
              simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔ0, List.append_nil] at hstep
              exact hstep
            exact ih s hm0
      exact hEx _ hRes
    have hRes' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
        (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = [] ++ L) ⟨ks₀, []⟩ :=
      eventually_mono hRes fun _ ⟨⟨h1, h2⟩, h3, _⟩ => ⟨h1, h2, h3⟩
    obtain ⟨c₁, sh₁, ks₁, hIo, hrel₁, hpc₁, hP₁, hdom, hoff⟩ :=
      coreIoExec_of_eventually_subimage hsub hpure hrel₀ hloc₀ hRes'
    rw [hFpEq] at hIo
    exact ⟨c₁, sh₁, ks₁, hIo, hrel₁, hpc₁, hP₁, hdom, hoff⟩

/-! ## 3. Direct `CoreIoExec c` Lifts of Radix-4 CT/GS Butterflies & `eval_batch_6` Check -/

private theorem residentR4Ct3Subr_pure :
    BioImagePureRv32eScratch residentR4Ct3Subr 0x034c#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem residentR4Gs3Subr_pure :
    BioImagePureRv32eScratch residentR4Gs3Subr 0x03d4#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem w6DzBatch6CheckSubr_pure :
    BioImagePureRv32eScratch w6DzBatch6CheckSubr 0x0190#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

/-- Exact 25-step PC trace of `r4_ct3_core` (`0x034c..0x03ac`) across all 4
`resident_1bio_v6_c{0..3}` cores. -/
def residentR4Ct3Pcs : List (BitVec 32) :=
  (List.range 23).map (fun i => 0x034c#32 + BitVec.ofNat 32 (4 * i)) ++
    [0x03a8#32, 0x03aa#32]

/-- Exact 25-step PC trace of `r4_gs3_core` (`0x03d4..0x0434`) across all 4
`resident_1bio_v6_c{0..3}` cores. -/
def residentR4Gs3Pcs : List (BitVec 32) :=
  (List.range 23).map (fun i => 0x03d4#32 + BitVec.ofNat 32 (4 * i)) ++
    [0x0430#32, 0x0432#32]

/-- Exact 24-step PC trace of `eval_batch_6` range-check tail (`0x0190..0x01cc`) across all 4
`w6_dz_1bio_c{0..3}` cores. -/
def w6DzBatch6CheckPcs : List (BitVec 32) :=
  [ 0x0190#32, 0x0192#32, 0x0194#32, 0x0196#32, 0x0198#32, 0x019a#32, 0x019c#32, 0x019e#32,
    0x01a0#32, 0x01a2#32, 0x01a4#32, 0x01a8#32, 0x01ac#32, 0x01b0#32, 0x01b4#32, 0x01b8#32,
    0x01bc#32, 0x01be#32, 0x01c0#32, 0x01c2#32, 0x01c4#32, 0x01c6#32, 0x01c8#32, 0x01ca#32 ]

/-- **Parameterized `resident_1bio_v6_c{0..3}` Radix-4 Cooley-Tukey Butterfly (`0x034c`, 25 steps)
Lifted to `CoreIoExec c`.** -/
theorem resident_1bio_v6_r4_ct3_coreIoExec (c : Fin 4)
    (a0 a1 a2 a3 z0 z1 z2 ra : BitVec 32) (s : MachineData 32)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (hrel₀ : BioKrakenRelScratch c (bioImageTextBytes (resident1BioV6Img c)) 0#32 c₀ sh₀
      ⟨{ s with regs := (((((((((s.regs.set .x26 8380417#32).set .t0 z0).set .t1 z1).set .t2 z2).set
        .gp (z0 * 58728449#32)).set .tp (z1 * 58728449#32)).set .s1 (z2 * 58728449#32)).set
        .a0 a0).set .a1 a1).set .a2 a2 |>.set .a3 a3 |>.set .ra ra }, Int64.ofNat 0x034c⟩)
    (hloc₀ : BioLocalSramDom s.dmem) :
    let (y0, y1, y2, y3) := mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2
    ∃ c₁ sh₁ ks₁,
      (∀ clks : List (BitVec 30), clks.length = 25 →
        CoreIoExec c c₀ sh₀ clks c₁ sh₁ [] residentR4Ct3Pcs) ∧
      c₁.pc = ra &&& ~~~1#32 ∧
      c₁.regs.get .a0 = y0 ∧ c₁.regs.get .a1 = y1 ∧
      c₁.regs.get .a2 = y2 ∧ c₁.regs.get .a3 = y3 ∧
      BioKrakenRelScratch c (bioImageTextBytes (resident1BioV6Img c)) 0#32 c₁ sh₁ ks₁ := by
  have hMem : (resident1BioV6Img c, 0x034c, 0x03d4, 0x0940) ∈ residentNttEntries := by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
      simp [resident1BioV6Img, residentNttEntries]
  obtain ⟨L, hLen, hev⟩ :=
    resident_r4_ct3_ct_correct (resident1BioV6Img c, 0x034c, 0x03d4, 0x0940) hMem
      a0 a1 a2 a3 z0 z1 z2 ra s
  obtain ⟨c₁, sh₁, ks₁, hIo, hrel₁, hpc₁, hOut, _, _⟩ :=
    coreIoExec_of_straightLineRet
      (P := fun ms =>
        ms.data.regs.X10 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).1 ∧
        ms.data.regs.X11 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).2.1 ∧
        ms.data.regs.X12 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).2.2.1 ∧
        ms.data.regs.X13 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).2.2.2)
      (resident_1bio_v6_matches_template c).2.2.2.1 residentR4Ct3Subr_pure
      (by decide : checkStraightLineRetPcs residentR4Ct3Subr 0x034c#32 26 residentR4Ct3Pcs = true)
      (by decide) (by decide) hrel₀ hloc₀ rfl hLen
      (eventually_mono hev fun _ ⟨h1, h2, h3, h4, h5, _, h7⟩ => ⟨h1, ⟨h2, h3, h4, h5⟩, h7⟩)
  exact ⟨c₁, sh₁, ks₁, by simpa [show residentR4Ct3Pcs.length = 25 by decide] using hIo,
    pc_of_rel_eq hrel₁ hpc₁,
    (hrel₁.regsEq .a0 (by decide)).symm.trans hOut.1,
    (hrel₁.regsEq .a1 (by decide)).symm.trans hOut.2.1,
    (hrel₁.regsEq .a2 (by decide)).symm.trans hOut.2.2.1,
    (hrel₁.regsEq .a3 (by decide)).symm.trans hOut.2.2.2, hrel₁⟩

/-- **Parameterized `resident_1bio_v6_c{0..3}` Radix-4 Gentleman-Sande Butterfly (`0x03d4`, 25
steps) Lifted to `CoreIoExec c`.** -/
theorem resident_1bio_v6_r4_gs3_coreIoExec (c : Fin 4)
    (a0 a1 a2 a3 z0 z1 z2 ra : BitVec 32) (s : MachineData 32)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (hrel₀ : BioKrakenRelScratch c (bioImageTextBytes (resident1BioV6Img c)) 0#32 c₀ sh₀
      ⟨{ s with regs := (((((((((s.regs.set .x26 8380417#32).set .t0 z0).set .t1 z1).set .t2 z2).set
        .gp (z0 * 58728449#32)).set .tp (z1 * 58728449#32)).set .s1 (z2 * 58728449#32)).set
        .a0 a0).set .a1 a1).set .a2 a2 |>.set .a3 a3 |>.set .ra ra }, Int64.ofNat 0x03d4⟩)
    (hloc₀ : BioLocalSramDom s.dmem) :
    let (y0, y1, y2, y3) := mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2
    ∃ c₁ sh₁ ks₁,
      (∀ clks : List (BitVec 30), clks.length = 25 →
        CoreIoExec c c₀ sh₀ clks c₁ sh₁ [] residentR4Gs3Pcs) ∧
      c₁.pc = ra &&& ~~~1#32 ∧
      c₁.regs.get .a0 = y0 ∧ c₁.regs.get .a1 = y1 ∧
      c₁.regs.get .a2 = y2 ∧ c₁.regs.get .a3 = y3 ∧
      BioKrakenRelScratch c (bioImageTextBytes (resident1BioV6Img c)) 0#32 c₁ sh₁ ks₁ := by
  have hMem : (resident1BioV6Img c, 0x034c, 0x03d4, 0x0940) ∈ residentNttEntries := by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
      simp [resident1BioV6Img, residentNttEntries]
  obtain ⟨L, hLen, hev⟩ :=
    resident_r4_gs3_ct_correct (resident1BioV6Img c, 0x034c, 0x03d4, 0x0940) hMem
      a0 a1 a2 a3 z0 z1 z2 ra s
  obtain ⟨c₁, sh₁, ks₁, hIo, hrel₁, hpc₁, hOut, _, _⟩ :=
    coreIoExec_of_straightLineRet
      (P := fun ms =>
        ms.data.regs.X10 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).1 ∧
        ms.data.regs.X11 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).2.1 ∧
        ms.data.regs.X12 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).2.2.1 ∧
        ms.data.regs.X13 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).2.2.2)
      (resident_1bio_v6_matches_template c).2.2.2.2.1 residentR4Gs3Subr_pure
      (by decide : checkStraightLineRetPcs residentR4Gs3Subr 0x03d4#32 26 residentR4Gs3Pcs = true)
      (by decide) (by decide) hrel₀ hloc₀ rfl hLen
      (eventually_mono hev fun _ ⟨h1, h2, h3, h4, h5, _, h7⟩ => ⟨h1, ⟨h2, h3, h4, h5⟩, h7⟩)
  exact ⟨c₁, sh₁, ks₁, by simpa [show residentR4Gs3Pcs.length = 25 by decide] using hIo,
    pc_of_rel_eq hrel₁ hpc₁,
    (hrel₁.regsEq .a0 (by decide)).symm.trans hOut.1,
    (hrel₁.regsEq .a1 (by decide)).symm.trans hOut.2.1,
    (hrel₁.regsEq .a2 (by decide)).symm.trans hOut.2.2.1,
    (hrel₁.regsEq .a3 (by decide)).symm.trans hOut.2.2.2, hrel₁⟩

/-- **Parameterized `w6_dz_1bio_c{0..3}` 6-Lane Infinity-Norm Check (`0x0190`, 24 steps) Lifted
to `CoreIoExec c`.** -/
theorem w6_dz_1bio_batch6_check_coreIoExec (c : Fin 4) (bound : Nat)
    (hb1 : 0 < bound) (hb2 : bound < 2 ^ 30)
    (v0 v1 v2 v3 v4 v5 : BitVec 32)
    (hv0 : -(2 ^ 30 : Int) ≤ v0.toInt ∧ v0.toInt < 2 ^ 30)
    (hv1 : -(2 ^ 30 : Int) ≤ v1.toInt ∧ v1.toInt < 2 ^ 30)
    (hv2 : -(2 ^ 30 : Int) ≤ v2.toInt ∧ v2.toInt < 2 ^ 30)
    (hv3 : -(2 ^ 30 : Int) ≤ v3.toInt ∧ v3.toInt < 2 ^ 30)
    (hv4 : -(2 ^ 30 : Int) ≤ v4.toInt ∧ v4.toInt < 2 ^ 30)
    (hv5 : -(2 ^ 30 : Int) ≤ v5.toInt ∧ v5.toInt < 2 ^ 30)
    (passIn : Bool) (ra : BitVec 32) (R : Mem 32 → Prop) (s : MachineData 32)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (hmem : s.dmem =⋆
      Eq ((UInt32.ofBitVec (if passIn then 1#32 else 0#32)).At 0x0364#32) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (bound - 1))).At 0x0378#32) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * bound - 1))).At 0x037c#32) ⋆
      Eq ((UInt32.ofBitVec ra).At 0x0380#32) ⋆ R)
    (hrel₀ : BioKrakenRelScratch c (bioImageTextBytes (w6Dz1BioImg c)) 0#32 c₀ sh₀
      ⟨{ s with regs := (((((((s.regs.set .sp 0x0360#32).set .s1 v0).set .a0 v1).set .a1 v2).set
        .a2 v3).set .a3 v4).set .a4 v5) }, Int64.ofNat 0x0190⟩)
    (hloc₀ : BioLocalSramDom s.dmem) :
    let passOut : Bool := passIn &&
      decide (-(bound : Int) < v0.toInt ∧ v0.toInt < bound) &&
      decide (-(bound : Int) < v1.toInt ∧ v1.toInt < bound) &&
      decide (-(bound : Int) < v2.toInt ∧ v2.toInt < bound) &&
      decide (-(bound : Int) < v3.toInt ∧ v3.toInt < bound) &&
      decide (-(bound : Int) < v4.toInt ∧ v4.toInt < bound) &&
      decide (-(bound : Int) < v5.toInt ∧ v5.toInt < bound)
    ∃ c₁ sh₁ ks₁,
      (∀ clks : List (BitVec 30), clks.length = 24 →
        CoreIoExec c c₀ sh₀ clks c₁ sh₁ [] w6DzBatch6CheckPcs) ∧
      c₁.pc = ra &&& ~~~1#32 ∧
      c₁.regs.get .a5 = (if passOut then 1#32 else 0#32) ∧
      BioKrakenRelScratch c (bioImageTextBytes (w6Dz1BioImg c)) 0#32 c₁ sh₁ ks₁ := by
  obtain ⟨L, hLen, hev⟩ := w6_dz_batch6_check_ct_correct c bound hb1 hb2 v0 v1 v2 v3 v4 v5
    hv0 hv1 hv2 hv3 hv4 hv5 passIn ra R s hmem
  have hsub : SubImageAt (bioImageTextBytes (w6Dz1BioImg c)) w6DzBatch6CheckSubr 0#32 0x0190#32 :=
    by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
      exact subImageAt_of_checkBio (by decide +kernel)
  obtain ⟨c₁, sh₁, ks₁, hIo, hrel₁, hpc₁, hA5, _, _⟩ :=
    coreIoExec_of_straightLineRet
      (P := fun ms => ms.data.regs.X15 =
        if (passIn &&
          decide (-(bound : Int) < v0.toInt ∧ v0.toInt < bound) &&
          decide (-(bound : Int) < v1.toInt ∧ v1.toInt < bound) &&
          decide (-(bound : Int) < v2.toInt ∧ v2.toInt < bound) &&
          decide (-(bound : Int) < v3.toInt ∧ v3.toInt < bound) &&
          decide (-(bound : Int) < v4.toInt ∧ v4.toInt < bound) &&
          decide (-(bound : Int) < v5.toInt ∧ v5.toInt < bound)) then 1#32 else 0#32)
      hsub w6DzBatch6CheckSubr_pure
      (by decide : checkStraightLineRetPcs w6DzBatch6CheckSubr 0x0190#32 30 w6DzBatch6CheckPcs =
        true)
      (by decide) (by decide) hrel₀ hloc₀ rfl hLen
      (eventually_mono hev fun _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩)
  exact ⟨c₁, sh₁, ks₁, by simpa [show w6DzBatch6CheckPcs.length = 24 by decide] using hIo,
    pc_of_rel_eq hrel₁ hpc₁, (hrel₁.regsEq .a5 (by decide)).symm.trans hA5, hrel₁⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
