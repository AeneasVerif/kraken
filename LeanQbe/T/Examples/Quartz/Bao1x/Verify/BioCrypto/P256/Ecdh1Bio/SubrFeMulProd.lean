/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.RunKit
import Kraken.RISCV.Regs

/-!
# `fe_mul` FIFO-Scratchpad 256×256 Product (`0x3c2..0x518`) (`Ecdh1Bio.SubrFeMulProd`)

Verifies Pass 1 & Pass 2 of the compact FIFO-scratchpad 256×256-bit schoolbook multiplier in
`p256_ecdh_1core` (`0x3c2..0x518`):
- Starts at `0x3c2#32` with `FIFO0 = []`, `FIFO1 = []`, `Fe8Readable` inputs `a` (`a1`) and `b`
  (`a2`), and 3-word scratch frame `[sp0 - 16, sp0 - 4)` in stack `[0x0d30, 0x1000)`.
- Ends at `0x518#32` (`.Lmont_red8_fifo_lazy`) with exact 16-word product `T : Fe16` (`T.val =
  a.val * b.val`) split across `FIFO0 = T.lo.toList` (8 words), `FIFO1 = [T.hi.l0..l6]` (7 words),
  and register `t2 = T.hi.l7`, with completely secret-independent `pcs` and `BioObsStep` trace!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Unsigned 32-Bit MAC Arithmetic Lemmas -/

private theorem bv32_mulhu_exact (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  have h1 : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := BitVec.toNat_mul a b
  have h2 : (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold rvMulhu
    have ha := a.isLt
    have hb := b.isLt
    have h64 : a.toNat * b.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (by decide)
    change (((a.setWidth 64).toNat * (b.setWidth 64).toNat % 2 ^ 64) >>> 32) % 2 ^ 32 =
      a.toNat * b.toNat / 2 ^ 32
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt h64, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32)]
  rw [h1, h2]
  have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 32)
  omega

private theorem bv32_wmac_exact (ai a0 wDst cIn : BitVec 32) :
    let pLo := ai * a0
    let pHi := rvMulhu ai a0
    let s1 := pLo + cIn
    let w' := wDst + s1
    let k1 := cond (s1.ult cIn) 1#32 0#32
    let k2 := cond (w'.ult s1) 1#32 0#32
    let cOut := pHi + k1 + k2
    w'.toNat + 2 ^ 32 * cOut.toNat = ai.toNat * a0.toNat + wDst.toNat + cIn.toNat := by
  dsimp only
  have hm := bv32_mulhu_exact ai a0
  have ⟨hc1, hcb1⟩ := bv32_add_carry_nat (ai * a0) cIn
  have ⟨hc2, hcb2⟩ := bv32_add_carry_nat wDst (ai * a0 + cIn)
  have ha := ai.isLt
  have hb := a0.isLt
  have hw := wDst.isLt
  have hc := cIn.isLt
  have hprod : ai.toNat * a0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsumTot : (wDst + (ai * a0 + cIn)).toNat +
      2 ^ 32 * ((rvMulhu ai a0).toNat + (cond ((ai * a0 + cIn).ult cIn) 1#32 0#32).toNat +
        (cond ((wDst + (ai * a0 + cIn)).ult (ai * a0 + cIn)) 1#32 0#32).toNat) =
      ai.toNat * a0.toNat + wDst.toNat + cIn.toNat := by omega
  have hnoOv : (rvMulhu ai a0).toNat + (cond ((ai * a0 + cIn).ult cIn) 1#32 0#32).toNat +
      (cond ((wDst + (ai * a0 + cIn)).ult (ai * a0 + cIn)) 1#32 0#32).toNat < 2 ^ 32 := by omega
  have hs1 : (rvMulhu ai a0 + cond ((ai * a0 + cIn).ult cIn) 1#32 0#32).toNat =
      (rvMulhu ai a0).toNat + (cond ((ai * a0 + cIn).ult cIn) 1#32 0#32).toNat :=
    bv32_add_toNat_of_lt (by omega)
  have hs2 : (rvMulhu ai a0 + cond ((ai * a0 + cIn).ult cIn) 1#32 0#32 +
      cond ((wDst + (ai * a0 + cIn)).ult (ai * a0 + cIn)) 1#32 0#32).toNat =
      (rvMulhu ai a0).toNat + (cond ((ai * a0 + cIn).ult cIn) 1#32 0#32).toNat +
      (cond ((wDst + (ai * a0 + cIn)).ult (ai * a0 + cIn)) 1#32 0#32).toNat := by
    rw [bv32_add_toNat_of_lt (by rw [hs1]; omega), hs1]
  rw [hs2]
  exact hsumTot

private theorem bv32_fstep0_exact (s0 a0 w0 : BitVec 32) :
    let out := s0 * a0 + w0
    let cOut := rvMulhu s0 a0 + cond (out.ult w0) 1#32 0#32
    out.toNat + 2 ^ 32 * cOut.toNat = s0.toNat * a0.toNat + w0.toNat := by
  dsimp only
  have hm := bv32_mulhu_exact s0 a0
  have ⟨hc, hcb⟩ := bv32_add_carry_nat (s0 * a0) w0
  have ha := s0.isLt
  have hb := a0.isLt
  have hw := w0.isLt
  have hprod : s0.toNat * a0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsumTot : (s0 * a0 + w0).toNat +
      2 ^ 32 * ((rvMulhu s0 a0).toNat + (cond ((s0 * a0 + w0).ult w0) 1#32 0#32).toNat) =
      s0.toNat * a0.toNat + w0.toNat := by omega
  have hnoOv : (rvMulhu s0 a0).toNat + (cond ((s0 * a0 + w0).ult w0) 1#32 0#32).toNat < 2 ^ 32 := by
    omega
  rw [bv32_add_toNat_of_lt hnoOv]
  exact hsumTot

private theorem bv32_fstep0_add_exact (s0 a0 p w0 : BitVec 32) :
    let s1 := s0 * a0 + p
    let k1 := cond (s1.ult (s0 * a0)) 1#32 0#32
    let out := s1 + w0
    let k2 := cond (out.ult w0) 1#32 0#32
    let cOut := rvMulhu s0 a0 + k1 + k2
    out.toNat + 2 ^ 32 * cOut.toNat = s0.toNat * a0.toNat + p.toNat + w0.toNat := by
  dsimp only
  have hm := bv32_mulhu_exact s0 a0
  have ⟨hc1, hcb1⟩ := bv32_add_carry_nat p (s0 * a0)
  rw [BitVec.add_comm p (s0 * a0)] at hc1 hcb1
  have ⟨hc2, hcb2⟩ := bv32_add_carry_nat (s0 * a0 + p) w0
  have ha := s0.isLt
  have hb := a0.isLt
  have hp := p.isLt
  have hw := w0.isLt
  have hprod : s0.toNat * a0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsumTot : (s0 * a0 + p + w0).toNat +
      2 ^ 32 * ((rvMulhu s0 a0).toNat + (cond ((s0 * a0 + p).ult (s0 * a0)) 1#32 0#32).toNat +
        (cond ((s0 * a0 + p + w0).ult w0) 1#32 0#32).toNat) =
      s0.toNat * a0.toNat + p.toNat + w0.toNat := by omega
  have hnoOv : (rvMulhu s0 a0).toNat + (cond ((s0 * a0 + p).ult (s0 * a0)) 1#32 0#32).toNat +
      (cond ((s0 * a0 + p + w0).ult w0) 1#32 0#32).toNat < 2 ^ 32 := by omega
  have hs1 : (rvMulhu s0 a0 + cond ((s0 * a0 + p).ult (s0 * a0)) 1#32 0#32).toNat =
      (rvMulhu s0 a0).toNat + (cond ((s0 * a0 + p).ult (s0 * a0)) 1#32 0#32).toNat :=
    bv32_add_toNat_of_lt (by omega)
  have hs2 : (rvMulhu s0 a0 + cond ((s0 * a0 + p).ult (s0 * a0)) 1#32 0#32 +
      cond ((s0 * a0 + p + w0).ult w0) 1#32 0#32).toNat =
      (rvMulhu s0 a0).toNat + (cond ((s0 * a0 + p).ult (s0 * a0)) 1#32 0#32).toNat +
      (cond ((s0 * a0 + p + w0).ult w0) 1#32 0#32).toNat := by
    rw [bv32_add_toNat_of_lt (by rw [hs1]; omega), hs1]
  rw [hs2]
  exact hsumTot

/-- Ground checker for one BIO `ADD rd, rs1, x(16+fid)` instruction at PC `pc`. -/
noncomputable def checkBioAddFifoAt (pc : BitVec 32) (rd rs1 : Reg) (fid : FifoId)
  (sz : Nat) : Bool :=
  match bioDecode (ecdhHalfAt pc) (ecdhWord32At pc) with
  | none => false
  | some d =>
    decide (d.instr.op = .ADD rd rs1 (fifoReg fid)) && decide (d.size = sz) &&
    decide (d.rd = some rd) && decide (bioFifoRdMask d = (1#4 : BitVec 4) <<< fid.val) &&
    !bioQuantaRd d && !bioEventRd d

/-- Ground checker for one BIO `mv x(16+fid), rs2` push instruction at PC `pc`. -/
noncomputable def checkBioPushFifoAt (pc : BitVec 32) (fid : FifoId) (rs2 : Reg) : Bool :=
  match bioDecode (ecdhHalfAt pc) (ecdhWord32At pc) with
  | none => false
  | some d =>
    decide (d.instr.op = .ADD (fifoReg fid) .x0 rs2) && decide (d.size = 2) &&
    decide (d.rd = some (fifoReg fid)) && decide (bioFifoRdMask d = 0#4) &&
    !bioQuantaRd d && !bioEventRd d

/-- One-liner `EcdhRun` BIO FIFO pop/add step at concrete PC `pc`. -/
theorem ecdhRun_addFifo_at {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {pc : BitVec 32} {rd rs1 : Reg} {fid : FifoId} {sz : Nat}
    {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : c₀.pc = pc) (hv : fastValidEcdhPc pc = true) (hne264 : pc.toNat ≠ 0x0264)
    (hchk : checkBioAddFifoAt pc rd rs1 fid sz = true) (hsz24 : sz = 2 ∨ sz = 4)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true) (hrs1Sc : isRv32eScratchReg rs1 = true)
    (hFifo : (sh₀.fifos.get fid).entries = v :: rest)
    (hnextLt : pc.toNat + 4 < 3054) :
    let val : BitVec 32 := ks₀.data.regs.get rs1 + v
    let nextPc : BitVec 32 := pc + BitVec.ofNat 32 sz
    let sh' : BioSharedState :=
      { sh₀ with fifos := sh₀.fifos.set fid { entries := rest, lastRead := v } }
    let ks' : MachineState 32 :=
      ⟨{ ks₀.data with regs := ks₀.data.regs.set rd val }, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
    EcdhRun c₀ sh₀ ks₀ [pc] [mkStepObs pc] (fun ks₁ sh₁ => ks₁ = ks' ∧ sh₁ = sh') := by
  unfold checkBioAddFifoAt at hchk
  cases hdec : bioDecode (ecdhHalfAt pc) (ecdhWord32At pc) with
  | none => rw [hdec] at hchk; cases hchk
  | some d =>
    rw [hdec] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hop, hsz⟩, hrd⟩, hmk⟩, hnq⟩, hne⟩ := hchk
    have hs := EcdhRun.step_addFifo (rd := rd) (rs1 := rs1) (fid := fid) (sz := sz)
      hrel₀ hdom₀ him₀ (hpc ▸ isValidEcdhPc_of_fast hv) (hpc ▸ hne264)
      (hpc ▸ hdec) hop hsz hsz24 hrd0 hrdSc hrs1Sc hFifo hrd hmk hnq hne (hpc ▸ hnextLt)
    simpa [hpc] using hs

/-- One-liner `EcdhRun` BIO FIFO push step at concrete PC `pc`. -/
theorem ecdhRun_pushFifo_at {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {pc : BitVec 32} {fid : FifoId} {rs2 : Reg}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : c₀.pc = pc) (hv : fastValidEcdhPc pc = true) (hne264 : pc.toNat ≠ 0x0264)
    (hchk : checkBioPushFifoAt pc fid rs2 = true) (hrs2Sc : isRv32eScratchReg rs2 = true)
    (hw : (sh₀.fifos.get fid).entries.length < bioFifoDepth)
    (hnextLt : pc.toNat + 4 < 3054) :
    let v : BitVec 32 := ks₀.data.regs.get rs2
    let nextPc : BitVec 32 := pc + 2#32
    let f' : BioFifo := { (sh₀.fifos.get fid) with entries := (sh₀.fifos.get fid).entries ++ [v] }
    let sh' : BioSharedState := { sh₀ with fifos := sh₀.fifos.set fid f' }
    let ks' : MachineState 32 := ⟨ks₀.data, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
    EcdhRun c₀ sh₀ ks₀ [pc] [mkStepObs pc] (fun ks₁ sh₁ => ks₁ = ks' ∧ sh₁ = sh') := by
  unfold checkBioPushFifoAt at hchk
  cases hdec : bioDecode (ecdhHalfAt pc) (ecdhWord32At pc) with
  | none => rw [hdec] at hchk; cases hchk
  | some d =>
    rw [hdec] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hop, hsz⟩, hrd⟩, hmk⟩, hnq⟩, hne⟩ := hchk
    have hs := EcdhRun.step_pushFifo (fid := fid) (rs2 := rs2)
      hrel₀ hdom₀ him₀ (hpc ▸ isValidEcdhPc_of_fast hv) (hpc ▸ hne264)
      (hpc ▸ hdec) hop hsz hrs2Sc hw hrd hmk
      (fun clk => by unfold checkReadBlock; rw [hmk, hnq, hne]; rfl) (hpc ▸ hnextLt)
    simpa [hpc] using hs

/-- Pure 4-limb value `w0 + 2^32*w1 + 2^64*w2 + 2^96*w3`. -/
def val4 (w0 w1 w2 w3 : BitVec 32) : Nat :=
  w0.toNat + 2 ^ 32 * w1.toNat + 2 ^ 64 * w2.toNat + 2 ^ 96 * w3.toNat

/-! ## 2. Exact ALU Blocks & BIO-Interleaved PC / Observation Traces -/

/-- Three consecutive `L1_WMAC_A0` blocks (`s1, gp, tp`) parameterized by
target regs `(w1, w2, w3, w0)`. -/
noncomputable def fstepMacOps (w1 w2 w3 w0 : Reg) : List (Nat × Operation) :=
  [(4, .MUL .a3 .s1 .a0), (4, .MULHU .a4 .s1 .a0), (2, .ADD .a3 .a3 .ra), (2, .ADD w1 w1 .a3),
   (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 w1 .a3), (2, .ADD .a4 .a4 .a5), (2, .ADD .a4 .a4 .a3),
   (4, .MUL .a3 .gp .a0), (4, .MULHU .ra .gp .a0), (2, .ADD .a3 .a3 .a4), (2, .ADD w2 w2 .a3),
   (4, .SLTU .a5 .a3 .a4), (4, .SLTU .a3 w2 .a3), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a3),
   (4, .MUL .a3 .tp .a0), (4, .MULHU w0 .tp .a0), (2, .ADD .a3 .a3 .ra), (2, .ADD w3 w3 .a3),
   (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 w3 .a3), (2, .ADD w0 w0 .a5), (2, .ADD w0 w0 .a3)]

/-- Loop-tail register rotation + pointer/counter update (`0x4e4..0x4f7`, 20 B). -/
noncomputable def feMulTailOps : List (Nat × Operation) :=
  [(2, .ADD .a3 .x0 .t0), (2, .ADD .t0 .x0 .t2), (2, .ADD .t2 .x0 .a3),
   (2, .ADD .a3 .x0 .t1), (2, .ADD .t1 .x0 .x26), (2, .ADD .x26 .x0 .a3),
   (2, .ADDI .a2 .a2 (.int64 8)), (4, .ANDI .a3 .x27 (.int64 3)),
   (2, .ADDI .x27 .x27 (.int64 (-1)))]

/-- Exact PC list & `BioObsStep` trace of one `L1_FSTEP` at base `base ∈ {0x3e4, 0x464}`
for `(pass2, pushF0)` and word load address `bAddr`. -/
noncomputable def fstepPcsObs (base bAddr : BitVec 32) (pass2 pushF0 : Bool) :
    List (BitVec 32) × List BioObsStep :=
  let pre : LeakTrace 32 :=
    [.fetch base 4, .load bAddr .W32, .fetch (base + 4#32) 4, .fetch (base + 8#32) 4,
     .fetch (base + 12#32) 4, .branch (!pass2)]
  let mid1Pcs : List (BitVec 32) :=
    if pass2 then
      [base + 16#32, base + 20#32, base + 24#32, base + 28#32, base + 30#32]
    else [base + 32#32]
  let mid1Obs : List BioObsStep :=
    if pass2 then
      [mkStepObs (base + 16#32), mkStepObs (base + 20#32), mkStepObs (base + 24#32),
       mkStepObs (base + 28#32), mkStepObs (base + 30#32)]
    else [mkStepObs (base + 32#32)]
  let mid2 : LeakTrace 32 :=
    [.fetch (base + 34#32) 4, .fetch (base + 38#32) 4, .fetch (base + 42#32) 4,
     .fetch (base + 46#32) 4, .branch (!pushF0)]
  let pushPcs : List (BitVec 32) :=
    if pushF0 then [base + 50#32, base + 52#32] else [base + 54#32]
  let pushObs : List BioObsStep :=
    if pushF0 then [mkStepObs (base + 50#32),
      mkStepObs (base + 52#32)] else [mkStepObs (base + 54#32)]
  let macL : LeakTrace 32 :=
    aluBlockLeak 0#32 (base.toNat + 56) (fstepMacOps .t1 .t2 .x26 .t0)
  (fetchPcsOfLeak pre ++ mid1Pcs ++ fetchPcsOfLeak mid2 ++ pushPcs ++ fetchPcsOfLeak macL,
   obsTraceOfLeak pre ++ mid1Obs ++ obsTraceOfLeak mid2 ++ pushObs ++ obsTraceOfLeak macL)

/-- Exact PC list & `BioObsStep` trace of one 2-limb iteration (`b_off = 0, 4` + tail)
of `.L1f_step`. -/
noncomputable def feMulIterPcsObs (bCur : BitVec 32) (pass2 pushF0 cont : Bool) :
    List (BitVec 32) × List BioObsStep :=
  let (p0, o0) := fstepPcsObs 0x3e4#32 bCur pass2 pushF0
  let (p1, o1) := fstepPcsObs 0x464#32 (bCur + 4#32) pass2 pushF0
  let tailL : LeakTrace 32 :=
    aluBlockLeak 0#32 0x4e4 feMulTailOps ++ [.fetch 0x4f8#32 4, .branch cont]
  (p0 ++ p1 ++ fetchPcsOfLeak tailL, o0 ++ o1 ++ obsTraceOfLeak tailL)

/-- Exact PC list & `BioObsStep` trace of one full 4-iteration pass (`.L1f_pass .. .L1f_done`). -/
noncomputable def feMulPassPcsObs (aPtr bPtr : BitVec 32) (pass2 : Bool) :
    List (BitVec 32) × List BioObsStep :=
  let aBase := if pass2 then aPtr + 16#32 else aPtr
  let hdrL : LeakTrace 32 :=
    [.fetch 0x3cc#32 4, .load aBase .W32, .fetch 0x3d0#32 4, .load (aBase + 4#32) .W32,
     .fetch 0x3d4#32 4, .load (aBase + 8#32) .W32, .fetch 0x3d8#32 4, .load (aBase + 12#32) .W32] ++
    aluBlockLeak 0#32 0x3dc
      [(2, .ADDI .t0 .x0 (.int64 0)), (2, .ADDI .t1 .x0 (.int64 0)),
       (2, .ADDI .t2 .x0 (.int64 0)), (2, .ADDI .x26 .x0 (.int64 0))]
  let (pi0, oi0) := feMulIterPcsObs bPtr pass2 true true
  let (pi1, oi1) := feMulIterPcsObs (bPtr + 8#32) pass2 true true
  let (pi2, oi2) := feMulIterPcsObs (bPtr + 16#32) pass2 false true
  let (pi3, oi3) := feMulIterPcsObs (bPtr + 24#32) pass2 false false
  let endPcs : List (BitVec 32) := [0x4fc#32, 0x4fe#32, 0x500#32, 0x502#32, 0x504#32]
  let endObs : List BioObsStep :=
    [mkStepObs 0x4fc#32, mkStepObs 0x4fe#32, mkStepObs 0x500#32,
     mkStepObs 0x502#32, mkStepObs 0x504#32]
  (fetchPcsOfLeak hdrL ++ pi0 ++ pi1 ++ pi2 ++ pi3 ++ endPcs,
   obsTraceOfLeak hdrL ++ oi0 ++ oi1 ++ oi2 ++ oi3 ++ endObs)

/-- Exact PC list & `BioObsStep` trace of the full 256×256 product (`0x3c2..0x518`). -/
noncomputable def feMulProdPcsObs (sp0 aPtr bPtr : BitVec 32) :
    List (BitVec 32) × List BioObsStep :=
  let proL : LeakTrace 32 :=
    [.fetch 0x3c2#32 2, .fetch 0x3c4#32 2, .store (sp0 - 16#32) .W32,
     .fetch 0x3c6#32 2, .store (sp0 - 12#32) .W32,
     .fetch 0x3c8#32 2, .store (sp0 - 8#32) .W32, .fetch 0x3ca#32 2]
  let (pp1, op1) := feMulPassPcsObs aPtr bPtr false
  let midL : LeakTrace 32 :=
    [.fetch 0x50a#32 2, .load (sp0 - 8#32) .W32, .fetch 0x50c#32 2,
     .fetch 0x50e#32 4, .fetch 0x512#32 2, .fetch 0x514#32 2, .jump]
  let (pp2, op2) := feMulPassPcsObs aPtr bPtr true
  (fetchPcsOfLeak proL ++ pp1 ++ [0x508#32] ++ fetchPcsOfLeak midL ++ pp2 ++ [0x516#32],
   obsTraceOfLeak proL ++ op1 ++ [mkStepObs 0x508#32] ++ obsTraceOfLeak midL ++ op2 ++
     [mkStepObs 0x516#32])

/-! ## 3. Parameterized `L1_FSTEP` Execution Lemma (Half 0 & Half 1) -/

private theorem wmac1_eval (ai wDst cIn cOut : Reg)
    (h1 : ai ≠ .a3) (h2 : ai ≠ .a5) (h3 : ai ≠ wDst) (h4 : ai ≠ cOut)
    (h5 : wDst ≠ .a3) (h6 : wDst ≠ .a5) (h7 : wDst ≠ cOut)
    (h8 : cOut ≠ .a3) (h9 : cOut ≠ .a5) (h10 : cIn ≠ .a3) (h11 : cIn ≠ cOut)
    (h12 : wDst ≠ cIn) (h13 : wDst ≠ .a0) (h14 : cOut ≠ .a0) (h15 : cIn ≠ .a0)
    (h16 : ai ≠ .x0) (h17 : wDst ≠ .x0) (h18 : cOut ≠ .x0) (rf : RegFile 32) :
    let ops : List (Nat × Operation) :=
      [(4, .MUL .a3 ai .a0), (4, .MULHU cOut ai .a0), (2, .ADD .a3 .a3 cIn),
       (2, .ADD wDst wDst .a3), (4, .SLTU .a5 .a3 cIn), (4, .SLTU .a3 wDst .a3),
       (2, .ADD cOut cOut .a5), (2, .ADD cOut cOut .a3)]
    let rf' := evalAluOps rf ops
    (rf'.get wDst).toNat + 2 ^ 32 * (rf'.get cOut).toNat =
      (rf.get ai).toNat * (rf.get .a0).toNat + (rf.get wDst).toNat + (rf.get cIn).toNat ∧
    ∀ r : Reg, r ≠ .a3 → r ≠ .a5 → r ≠ wDst → r ≠ cOut → rf'.get r = rf.get r := by
  have h16' := h16
  dsimp only [evalAluOps, evalAluOp32]
  have g0 : (rf.set .a3 (rf.get ai * rf.get .a0)).get ai = rf.get ai :=
    RegFile.get_set_of_ne _ h1.symm _
  have g0a0 : (rf.set .a3 (rf.get ai * rf.get .a0)).get .a0 = rf.get .a0 :=
    RegFile.get_set_of_ne _ (by decide) _
  let pLo := rf.get ai * rf.get .a0
  let pHi := rvMulhu (rf.get ai) (rf.get .a0)
  let r1 := rf.set .a3 pLo
  let r2 := r1.set cOut pHi
  let s1 := pLo + rf.get cIn
  let r3 := r2.set .a3 s1
  let w' := rf.get wDst + s1
  let r4 := r3.set wDst w'
  let k1 := cond (s1.ult (rf.get cIn)) 1#32 0#32
  let r5 := r4.set .a5 k1
  let k2 := cond (w'.ult s1) 1#32 0#32
  let r6 := r5.set .a3 k2
  let r7 := r6.set cOut (pHi + k1)
  let r8 := r7.set cOut (pHi + k1 + k2)
  have hr2 : r1.set cOut (rvMulhu (r1.get ai) (r1.get .a0)) = r2 := by
    dsimp only [r2, pHi]; rw [g0, g0a0]
  have hr3 : r2.set .a3 (r2.get .a3 + r2.get cIn) = r3 := by
    dsimp only [r3, s1, r2, r1]
    rw [RegFile.get_set_of_ne _ h8, RegFile.get_set_same _ (by decide),
      RegFile.get_set_of_ne _ h11.symm, RegFile.get_set_of_ne _ h10.symm]
  have hr4 : r3.set wDst (r3.get wDst + r3.get .a3) = r4 := by
    dsimp only [r4, w', r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h7.symm,
      RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_same _ (by decide)]
  have hr5 : r4.set .a5 (cond ((r4.get .a3).ult (r4.get cIn)) 1#32 0#32) = r5 := by
    dsimp only [r5, k1, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h5, RegFile.get_set_same _ (by decide),
      RegFile.get_set_of_ne _ h12, RegFile.get_set_of_ne _ h10.symm,
      RegFile.get_set_of_ne _ h11.symm, RegFile.get_set_of_ne _ h10.symm]
  have hr6 : r5.set .a3 (cond ((r5.get wDst).ult (r5.get .a3)) 1#32 0#32) = r6 := by
    dsimp only [r6, k2, r5, r4, r3]
    rw [RegFile.get_set_of_ne _ h6.symm, RegFile.get_set_same _ h17,
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ h5,
      RegFile.get_set_same _ (by decide)]
  have hr7 : r6.set cOut (r6.get cOut + r6.get .a5) = r7 := by
    dsimp only [r7, r6, r5, r4, r3, r2]
    rw [RegFile.get_set_of_ne _ h8.symm, RegFile.get_set_of_ne _ h9.symm,
      RegFile.get_set_of_ne _ h7, RegFile.get_set_of_ne _ h8.symm, RegFile.get_set_same _ h18,
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have hr8 : r7.set cOut (r7.get cOut + r7.get .a3) = r8 := by
    dsimp only [r8, r7, r6]
    rw [RegFile.get_set_same _ h18, RegFile.get_set_of_ne _ h8, RegFile.get_set_same _ (by decide)]
  have hr1 : rf.set .a3 (rf.get ai * rf.get .a0) = r1 := rfl
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
  have _ := And.intro h2 (And.intro h3 (And.intro h4 (And.intro h13
    (And.intro h14 (And.intro h15 h16')))))
  refine ⟨?_, fun r ha3 ha5 hw hc => ?_⟩
  · have hwE : r8.get wDst = w' := by
      dsimp only [r8, r7, r6, r5, r4]
      rw [RegFile.get_set_of_ne _ h7.symm, RegFile.get_set_of_ne _ h7.symm,
        RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h6.symm,
        RegFile.get_set_same _ h17]
    have hcE : r8.get cOut = pHi + k1 + k2 := RegFile.get_set_same _ h18 _
    rw [hwE, hcE]
    exact bv32_wmac_exact (rf.get ai) (rf.get .a0) (rf.get wDst) (rf.get cIn)
  · dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ hc.symm, RegFile.get_set_of_ne _ hc.symm,
      RegFile.get_set_of_ne _ ha3.symm, RegFile.get_set_of_ne _ ha5.symm,
      RegFile.get_set_of_ne _ hw.symm, RegFile.get_set_of_ne _ ha3.symm,
      RegFile.get_set_of_ne _ hc.symm, RegFile.get_set_of_ne _ ha3.symm]

private theorem fstep_mac_half0 (rf : RegFile 32) :
    let s1 := rf.get .s1; let gp := rf.get .gp; let tp := rf.get .tp
    let a0 := rf.get .a0; let c0 := rf.get .ra
    let w1 := rf.get .t1; let w2 := rf.get .t2; let w3 := rf.get .x26
    let rf' := evalAluOps rf (fstepMacOps .t1 .t2 .x26 .t0)
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = s1 ∧ rf'.get .gp = gp ∧ rf'.get .tp = tp ∧
    rf'.get .a2 = rf.get .a2 ∧ rf'.get .x27 = rf.get .x27 ∧ rf'.get .sp = rf.get .sp ∧
    val4 (rf'.get .t1) (rf'.get .t2) (rf'.get .x26) (rf'.get .t0) =
      (s1.toNat + 2 ^ 32 * gp.toNat + 2 ^ 64 * tp.toNat) * a0.toNat +
      w1.toNat + 2 ^ 32 * w2.toNat + 2 ^ 64 * w3.toNat + c0.toNat := by
  let ops1 : List (Nat × Operation) :=
    [(4, .MUL .a3 .s1 .a0), (4, .MULHU .a4 .s1 .a0), (2, .ADD .a3 .a3 .ra), (2, .ADD .t1 .t1 .a3),
     (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 .t1 .a3), (2, .ADD .a4 .a4 .a5), (2, .ADD .a4 .a4 .a3)]
  let ops2 : List (Nat × Operation) :=
    [(4, .MUL .a3 .gp .a0), (4, .MULHU .ra .gp .a0), (2, .ADD .a3 .a3 .a4), (2, .ADD .t2 .t2 .a3),
     (4, .SLTU .a5 .a3 .a4), (4, .SLTU .a3 .t2 .a3), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a3)]
  let ops3 : List (Nat × Operation) :=
    [(4, .MUL .a3 .tp .a0), (4, .MULHU .t0 .tp .a0), (2, .ADD .a3 .a3 .ra), (2, .ADD .x26 .x26 .a3),
     (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 .x26 .a3), (2, .ADD .t0 .t0 .a5), (2, .ADD .t0 .t0 .a3)]
  have hsp : fstepMacOps .t1 .t2 .x26 .t0 = ops1 ++ ops2 ++ ops3 := rfl
  dsimp only
  rw [hsp, evalAluOps_append, evalAluOps_append]
  have ⟨e1, p1⟩ := wmac1_eval .s1 .t1 .ra .a4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rf
  let rf1 := evalAluOps rf ops1
  have ⟨e2, p2⟩ := wmac1_eval .gp .t2 .a4 .ra (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rf1
  let rf2 := evalAluOps rf1 ops2
  have ⟨e3, p3⟩ := wmac1_eval .tp .x26 .ra .t0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rf2
  have hpres : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra →
      r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 → (evalAluOps rf2 ops3).get r = rf.get r :=
    fun r h3 h4 h5 hra ht0 ht1 ht2 h26 => by
      rw [p3 r h3 h5 h26 ht0, p2 r h3 h5 ht2 hra, p1 r h3 h5 ht1 h4]
  refine ⟨hpres .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide),
    hpres .s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .a2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), ?_⟩
  dsimp only [val4]
  rw [p3 .t1 (by decide) (by decide) (by decide) (by decide),
    p2 .t1 (by decide) (by decide) (by decide) (by decide),
    p3 .t2 (by decide) (by decide) (by decide) (by decide)]
  rw [p1 .gp (by decide) (by decide) (by decide) (by decide),
    p1 .a0 (by decide) (by decide) (by decide) (by decide),
    p1 .t2 (by decide) (by decide) (by decide) (by decide)] at e2
  rw [p2 .tp (by decide) (by decide) (by decide) (by decide),
    p1 .tp (by decide) (by decide) (by decide) (by decide),
    p2 .a0 (by decide) (by decide) (by decide) (by decide),
    p1 .a0 (by decide) (by decide) (by decide) (by decide),
    p2 .x26 (by decide) (by decide) (by decide) (by decide),
    p1 .x26 (by decide) (by decide) (by decide) (by decide)] at e3
  grind

private theorem fstep_mac_half1 (rf : RegFile 32) :
    let s1 := rf.get .s1; let gp := rf.get .gp; let tp := rf.get .tp
    let a0 := rf.get .a0; let c0 := rf.get .ra
    let w1 := rf.get .t2; let w2 := rf.get .x26; let w3 := rf.get .t0
    let rf' := evalAluOps rf (fstepMacOps .t2 .x26 .t0 .t1)
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = s1 ∧ rf'.get .gp = gp ∧ rf'.get .tp = tp ∧
    rf'.get .a2 = rf.get .a2 ∧ rf'.get .x27 = rf.get .x27 ∧ rf'.get .sp = rf.get .sp ∧
    val4 (rf'.get .t2) (rf'.get .x26) (rf'.get .t0) (rf'.get .t1) =
      (s1.toNat + 2 ^ 32 * gp.toNat + 2 ^ 64 * tp.toNat) * a0.toNat +
      w1.toNat + 2 ^ 32 * w2.toNat + 2 ^ 64 * w3.toNat + c0.toNat := by
  let ops1 : List (Nat × Operation) :=
    [(4, .MUL .a3 .s1 .a0), (4, .MULHU .a4 .s1 .a0), (2, .ADD .a3 .a3 .ra), (2, .ADD .t2 .t2 .a3),
     (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 .t2 .a3), (2, .ADD .a4 .a4 .a5), (2, .ADD .a4 .a4 .a3)]
  let ops2 : List (Nat × Operation) :=
    [(4, .MUL .a3 .gp .a0), (4, .MULHU .ra .gp .a0), (2, .ADD .a3 .a3 .a4), (2, .ADD .x26 .x26 .a3),
     (4, .SLTU .a5 .a3 .a4), (4, .SLTU .a3 .x26 .a3), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a3)]
  let ops3 : List (Nat × Operation) :=
    [(4, .MUL .a3 .tp .a0), (4, .MULHU .t1 .tp .a0), (2, .ADD .a3 .a3 .ra), (2, .ADD .t0 .t0 .a3),
     (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 .t0 .a3), (2, .ADD .t1 .t1 .a5), (2, .ADD .t1 .t1 .a3)]
  have hsp : fstepMacOps .t2 .x26 .t0 .t1 = ops1 ++ ops2 ++ ops3 := rfl
  dsimp only
  rw [hsp, evalAluOps_append, evalAluOps_append]
  have ⟨e1, p1⟩ := wmac1_eval .s1 .t2 .ra .a4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rf
  let rf1 := evalAluOps rf ops1
  have ⟨e2, p2⟩ := wmac1_eval .gp .x26 .a4 .ra (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rf1
  let rf2 := evalAluOps rf1 ops2
  have ⟨e3, p3⟩ := wmac1_eval .tp .t0 .ra .t1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rf2
  have hpres : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra →
      r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 → (evalAluOps rf2 ops3).get r = rf.get r :=
    fun r h3 h4 h5 hra ht0 ht1 ht2 h26 => by
      rw [p3 r h3 h5 ht0 ht1, p2 r h3 h5 h26 hra, p1 r h3 h5 ht2 h4]
  refine ⟨hpres .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide),
    hpres .s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .a2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hpres .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), ?_⟩
  dsimp only [val4]
  rw [p3 .t2 (by decide) (by decide) (by decide) (by decide),
    p2 .t2 (by decide) (by decide) (by decide) (by decide),
    p3 .x26 (by decide) (by decide) (by decide) (by decide)]
  rw [p1 .gp (by decide) (by decide) (by decide) (by decide),
    p1 .a0 (by decide) (by decide) (by decide) (by decide),
    p1 .x26 (by decide) (by decide) (by decide) (by decide)] at e2
  rw [p2 .tp (by decide) (by decide) (by decide) (by decide),
    p1 .tp (by decide) (by decide) (by decide) (by decide),
    p2 .a0 (by decide) (by decide) (by decide) (by decide),
    p1 .a0 (by decide) (by decide) (by decide) (by decide),
    p2 .t0 (by decide) (by decide) (by decide) (by decide),
    p1 .t0 (by decide) (by decide) (by decide) (by decide)] at e3
  grind

private theorem aluBlockLeak_fstepMac_eq (base : Nat) (w1 w2 w3 w0 : Reg) :
    aluBlockLeak 0#32 base (fstepMacOps w1 w2 w3 w0) =
    aluBlockLeak 0#32 base (fstepMacOps .t1 .t2 .x26 .t0) := rfl

private theorem fstep_exec_half_p1 (isH1 : Bool) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {bPtr bv a0v a1v a2v a3v w0v w1v w2v w3v x27v : BitVec 32}
    {pass2 : Bool} {f0l f1l : List (BitVec 32)} {pHead : BitVec 32}
    {f1Tail : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 (if isH1 then 0x464 else 0x3e4))
    (hbAl : isAligned .W32 bPtr = true) (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hs0 : ks₀.data.regs.get .s0 = a0v) (hs1 : ks₀.data.regs.get .s1 = a1v)
    (hgp : ks₀.data.regs.get .gp = a2v) (htp : ks₀.data.regs.get .tp = a3v)
    (hx27 : ks₀.data.regs.get .x27 = x27v)
    (hw0 : ks₀.data.regs.get (if isH1 then .t1 else .t0) = w0v)
    (hw1 : ks₀.data.regs.get (if isH1 then .t2 else .t1) = w1v)
    (hw2 : ks₀.data.regs.get (if isH1 then .x26 else .t2) = w2v)
    (hw3 : ks₀.data.regs.get (if isH1 then .t0 else .x26) = w3v)
    (hpass : x27v.slt 0#32 = pass2)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec bv).At (if isH1 then bPtr + 4#32 else bPtr)) ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = f0l)
    (hf1 : (sh₀.fifos.get 1).entries = f1l)
    (hf1Pop : pass2 = true → f1l = pHead :: f1Tail) :
    let base : BitVec 32 := if isH1 then 0x464#32 else 0x3e4#32
    let bAddr : BitVec 32 := if isH1 then bPtr + 4#32 else bPtr
    let preL : LeakTrace 32 :=
      [.fetch base 4, .load bAddr .W32, .fetch (base + 4#32) 4, .fetch (base + 8#32) 4,
       .fetch (base + 12#32) 4, .branch (!pass2)]
    EcdhRun c₀ sh₀ ks₀
      (fetchPcsOfLeak preL ++
        (if pass2 then [base + 16#32, base + 20#32, base + 24#32, base + 28#32, base + 30#32]
         else [base + 32#32]))
      (obsTraceOfLeak preL ++
        (if pass2 then [mkStepObs (base + 16#32), mkStepObs (base + 20#32),
          mkStepObs (base + 24#32), mkStepObs (base + 28#32), mkStepObs (base + 30#32)]
         else [mkStepObs (base + 32#32)]))
      fun ks2 sh2 =>
        ks2.pc = pcAt 0#32 (if isH1 then 0x486 else 0x406) ∧
        ks2.data.dmem = ks₀.data.dmem ∧
        ks2.data.regs.get .a0 = bv ∧ ks2.data.regs.get .a2 = bPtr ∧
        ks2.data.regs.get .sp = ks₀.data.regs.get .sp ∧
        ks2.data.regs.get .s0 = a0v ∧ ks2.data.regs.get .s1 = a1v ∧
        ks2.data.regs.get .gp = a2v ∧ ks2.data.regs.get .tp = a3v ∧
        ks2.data.regs.get .x27 = x27v ∧
        ks2.data.regs.get (if isH1 then .t1 else .t0) = w0v ∧
        ks2.data.regs.get (if isH1 then .t2 else .t1) = w1v ∧
        ks2.data.regs.get (if isH1 then .x26 else .t2) = w2v ∧
        ks2.data.regs.get (if isH1 then .t0 else .x26) = w3v ∧
        ks2.data.regs.get .a3 = (if pass2 then a0v * bv + pHead + w0v else a0v * bv + w0v) ∧
        ks2.data.regs.get .ra =
          (if pass2 then rvMulhu a0v bv + cond ((a0v * bv + pHead).ult (a0v * bv)) 1#32 0#32
           else rvMulhu a0v bv) ∧
        (sh2.fifos.get 0).entries = f0l ∧
        (sh2.fifos.get 1).entries = (if pass2 then f1Tail else f1l) ∧
        sh2.fifos.get 2 = sh₀.fifos.get 2 ∧ sh2.fifos.get 3 = sh₀.fifos.get 3 := by
  -- Step 1 (pure): lw a0; mul a3, s0, a0; mulhu ra, s0, a0; bgez x27, +20
  have hpcC0 : c₀.pc = if isH1 then 0x464#32 else 0x3e4#32 := by
    refine EcdhRun.pc_eq_of_rel hrel₀ ?_
    cases isH1 <;> exact hpc
  have hv0 : isValidEcdhPc c₀.pc = true :=
    isValidEcdhPc_of_fast (by rw [hpcC0]; cases isH1 <;> decide)
  let base : BitVec 32 := if isH1 then 0x464#32 else 0x3e4#32
  let bAddr : BitVec 32 := if isH1 then bPtr + 4#32 else bPtr
  let preL : LeakTrace 32 :=
    [.fetch base 4, .load bAddr .W32, .fetch (base + 4#32) 4, .fetch (base + 8#32) 4,
     .fetch (base + 12#32) 4, .branch (!pass2)]
  have hPrePure : EcdhPureLeakOk preL := by
    cases isH1 <;> cases pass2 <;>
      exact ecdhPureLeakOk_of_noStore
        (by
          dsimp only [preL, base, fetchPcsOfLeak]
          decide +kernel)
        (fun _ _ h => by simp [preL] at h)
  have hEv1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        (st.ms.pc = pcAt 0#32 (if pass2 then (if isH1 then 0x474 else 0x3f4)
                               else (if isH1 then 0x484 else 0x404)) ∧
         st.ms.data.dmem = ks₀.data.dmem ∧
         st.ms.data.regs = evalAluOps (ks₀.data.regs.set .a0 bv)
           [(4, .MUL .a3 .s0 .a0), (4, .MULHU .ra .s0 .a0)]) ∧
        st.leak = [] ++ preL) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨d0, pc0⟩
    dsimp only at hpc ha2 hs0 hs1 hgp htp hx27 hw0 hw1 hw2 hw3 hmem
    subst hpc
    cases isH1
    · refine reloc_lw_off (sz := 4) (off := 0) (rd := .a0) (rs1 := .a2) (v := bv)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [ha2, BitVec.add_zero]; exact hmem) (by rw [ha2, BitVec.add_zero]; exact hbAl) ?_
      refine ecdh_aluBlock_step (byteLen := 8) [(4, .MUL .a3 .s0 .a0), (4, .MULHU .ra .s0 .a0)]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have hbge : (!((evalAluOps (d0.regs.set .a0 bv)
          [(4, .MUL .a3 .s0 .a0), (4, .MULHU .ra .s0 .a0)]).get .x27).slt
          ((evalAluOps (d0.regs.set .a0 bv)
          [(4, .MUL .a3 .s0 .a0), (4, .MULHU .ra .s0 .a0)]).get .x0)) = !pass2 := by
        dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_x0, hx27, hpass]
      refine reloc_bge_step (off := 0x3f0) (sz := 4) (rs1 := .x27) (rs2 := .x0) (delta := 20)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [hbge]
      refine .done _ ⟨⟨by dsimp only; cases pass2 <;> (unfold pcAt; decide), rfl, rfl⟩, ?_⟩
      rw [ha2, BitVec.add_zero]
      dsimp only [preL, base, bAddr, aluBlockLeak, blockByteSize]
      simp only [List.cons_append, List.nil_append, BitVec.zero_add]
      rfl
    · refine reloc_lw_off (sz := 4) (off := 4) (rd := .a0) (rs1 := .a2) (v := bv)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [ha2]; exact hmem) (by rw [ha2]; exact isAligned32_add_const hbAl 4 (by decide)) ?_
      refine ecdh_aluBlock_step (byteLen := 8) [(4, .MUL .a3 .s0 .a0), (4, .MULHU .ra .s0 .a0)]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have hbge : (!((evalAluOps (d0.regs.set .a0 bv)
          [(4, .MUL .a3 .s0 .a0), (4, .MULHU .ra .s0 .a0)]).get .x27).slt
          ((evalAluOps (d0.regs.set .a0 bv)
          [(4, .MUL .a3 .s0 .a0), (4, .MULHU .ra .s0 .a0)]).get .x0)) = !pass2 := by
        dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_x0, hx27, hpass]
      refine reloc_bge_step (off := 0x470) (sz := 4) (rs1 := .x27) (rs2 := .x0) (delta := 20)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [hbge]
      refine .done _ ⟨⟨by dsimp only; cases pass2 <;> (unfold pcAt; decide), rfl, rfl⟩, ?_⟩
      rw [ha2]
      dsimp only [preL, base, bAddr, aluBlockLeak, blockByteSize]
      simp only [List.cons_append, List.nil_append, BitVec.zero_add]
      rfl
  have hRun1 := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 (if pass2 then (if isH1 then 0x474 else 0x3f4)
                                       else (if isH1 then 0x484 else 0x404)) ∧
      ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = evalAluOps (ks₀.data.regs.set .a0 bv)
        [(4, .MUL .a3 .s0 .a0), (4, .MULHU .ra .s0 .a0)])
    hrel₀ hdom₀ him₀ hv0 hEv1 hPrePure fun ks hks =>
      isValidEcdhPc_of_fast (by rw [hks.1]; cases isH1 <;> cases pass2 <;> decide)
  -- Step 2: pass2 = true pops FIFO1 & adds w0; pass2 = false adds w0 directly!
  have hRun2 : EcdhRun c₀ sh₀ ks₀
      (fetchPcsOfLeak preL ++
        (if pass2 then [base + 16#32, base + 20#32, base + 24#32, base + 28#32, base + 30#32]
         else [base + 32#32]))
      (obsTraceOfLeak preL ++
        (if pass2 then [mkStepObs (base + 16#32), mkStepObs (base + 20#32),
          mkStepObs (base + 24#32), mkStepObs (base + 28#32), mkStepObs (base + 30#32)]
         else [mkStepObs (base + 32#32)]))
      fun ks2 sh2 =>
        ks2.pc = pcAt 0#32 (if isH1 then 0x486 else 0x406) ∧
        ks2.data.dmem = ks₀.data.dmem ∧
        ks2.data.regs.get .a0 = bv ∧ ks2.data.regs.get .a2 = bPtr ∧
        ks2.data.regs.get .sp = ks₀.data.regs.get .sp ∧
        ks2.data.regs.get .s0 = a0v ∧ ks2.data.regs.get .s1 = a1v ∧
        ks2.data.regs.get .gp = a2v ∧ ks2.data.regs.get .tp = a3v ∧
        ks2.data.regs.get .x27 = x27v ∧
        ks2.data.regs.get (if isH1 then .t1 else .t0) = w0v ∧
        ks2.data.regs.get (if isH1 then .t2 else .t1) = w1v ∧
        ks2.data.regs.get (if isH1 then .x26 else .t2) = w2v ∧
        ks2.data.regs.get (if isH1 then .t0 else .x26) = w3v ∧
        ks2.data.regs.get .a3 = (if pass2 then a0v * bv + pHead + w0v else a0v * bv + w0v) ∧
        ks2.data.regs.get .ra =
          (if pass2 then rvMulhu a0v bv + cond ((a0v * bv + pHead).ult (a0v * bv)) 1#32 0#32
           else rvMulhu a0v bv) ∧
        (sh2.fifos.get 0).entries = f0l ∧
        (sh2.fifos.get 1).entries = (if pass2 then f1Tail else f1l) ∧
        sh2.fifos.get 2 = sh₀.fifos.get 2 ∧ sh2.fifos.get 3 = sh₀.fifos.get 3 := by
    refine hRun1.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hdm1, hrf1⟩, hfif1⟩ => ?_
    have hr1 : ks1.data.regs.get .a0 = bv ∧ ks1.data.regs.get .a2 = bPtr ∧
        ks1.data.regs.get .sp = ks₀.data.regs.get .sp ∧
        ks1.data.regs.get .s0 = a0v ∧ ks1.data.regs.get .s1 = a1v ∧
        ks1.data.regs.get .gp = a2v ∧ ks1.data.regs.get .tp = a3v ∧
        ks1.data.regs.get .x27 = x27v ∧
        ks1.data.regs.get (if isH1 then .t1 else .t0) = w0v ∧
        ks1.data.regs.get (if isH1 then .t2 else .t1) = w1v ∧
        ks1.data.regs.get (if isH1 then .x26 else .t2) = w2v ∧
        ks1.data.regs.get (if isH1 then .t0 else .x26) = w3v ∧
        ks1.data.regs.get .a3 = a0v * bv ∧ ks1.data.regs.get .ra = rvMulhu a0v bv := by
      rw [hrf1]
      rcases ks₀ with ⟨⟨rf0, _, _⟩, _⟩
      dsimp only at ha2 hs0 hs1 hgp htp hx27 hw0 hw1 hw2 hw3
      cases isH1 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hw0 hw1 hw2 hw3 ⊢
                      cases rf0
                      dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set] at *
                      rw [ha2, hs0, hs1, hgp, htp, hx27, hw0, hw1, hw2, hw3]
                      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    cases pass2
    · -- Pass 1: single pure `add a3, a3, t0/t1` at 0x404 / 0x484
      have hpcC1 : c1.pc = if isH1 then 0x484#32 else 0x404#32 := by
        refine EcdhRun.pc_eq_of_rel hrel1 ?_; cases isH1 <;> exact hpc1
      let addL : LeakTrace 32 := [.fetch (base + 32#32) 2]
      have hEvAdd : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
          (fun st => (st.ms.pc = pcAt 0#32 (if isH1 then 0x486 else 0x406) ∧
            st.ms.data.dmem = ks1.data.dmem ∧
            st.ms.data.regs = ks1.data.regs.set .a3 (a0v * bv + w0v)) ∧ st.leak = [] ++ addL)
          ⟨ks1, []⟩ := by
        rcases ks1 with ⟨d1, pc1⟩
        dsimp only at hpc1 hr1; subst hpc1
        cases isH1
        · refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a3 .a3 .t0)]
            (by decide) (by decide) (by decide) (by decide +kernel) ?_
          refine .done _ ⟨⟨rfl, rfl, ?_⟩, ?_⟩
          · dsimp only [evalAluOps, evalAluOp32]
            rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.1,
              show d1.regs.get .t0 = w0v from hr1.2.2.2.2.2.2.2.2.1]
          · dsimp only [addL, base, aluBlockLeak]; simp
        · refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a3 .a3 .t1)]
            (by decide) (by decide) (by decide) (by decide +kernel) ?_
          refine .done _ ⟨⟨rfl, rfl, ?_⟩, ?_⟩
          · dsimp only [evalAluOps, evalAluOp32]
            rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.1,
              show d1.regs.get .t1 = w0v from hr1.2.2.2.2.2.2.2.2.1]
          · dsimp only [addL, base, aluBlockLeak]; simp
      have hOkAdd : EcdhPureLeakOk addL := by
        cases isH1 <;> exact ecdhPureLeakOk_of_noStore
          (by dsimp only [addL, base, fetchPcsOfLeak]; decide +kernel) (fun _ _ h =>
            by simp [addL] at h)
      refine (EcdhRun.of_pure
        (P := fun ms => ms.pc = pcAt 0#32 (if isH1 then 0x486 else 0x406) ∧
          ms.data.dmem = ks1.data.dmem ∧
          ms.data.regs = ks1.data.regs.set .a3 (a0v * bv + w0v))
        hrel1 hdom1 him1 (isValidEcdhPc_of_fast (by rw [hpcC1]; cases isH1 <;> decide))
        hEvAdd hOkAdd
        (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; cases isH1 <;> decide))).conseq
        fun ks2 sh2 ⟨⟨hp2, hd2, hrg2⟩, hff2⟩ => ?_
      rw [hff2, hfif1]
      refine ⟨hp2, hd2.trans hdm1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hf0, hf1,
        rfl, rfl⟩
      all_goals (try rw [hrg2])
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.1
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.1
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.1
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.1
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.1
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.2.1
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.1
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.1
      · cases isH1 <;> (rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.1)
      · cases isH1 <;> (rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.1)
      · cases isH1 <;> (rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.1)
      · cases isH1 <;> (rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.2.1)
      · exact RegFile.get_set_same _ (by decide) _
      · rw [RegFile.get_set_of_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.2
    · -- Pass 2: BIO `add a4, a3, x17` at 0x3f4 / 0x474, then pure `sltu; add; add; j`!
      have hpcC1 : c1.pc = if isH1 then 0x474#32 else 0x3f4#32 := by
        refine EcdhRun.pc_eq_of_rel hrel1 ?_; cases isH1 <;> exact hpc1
      have hF1eq : (sh1.fifos.get 1).entries = pHead :: f1Tail := by rw [hfif1, hf1, hf1Pop rfl]
      have hBioPop : EcdhRun c1 sh1 ks1 [base + 16#32] [mkStepObs (base + 16#32)] fun ks1a sh1a =>
          ks1a = ⟨{ ks1.data with regs := ks1.data.regs.set .a4 (a0v * bv + pHead) },
            pcAt 0#32 (if isH1 then 0x478 else 0x3f8)⟩ ∧
          sh1a = { sh1 with fifos := sh1.fifos.set 1 { entries := f1Tail, lastRead := pHead } } :=
            by
        cases isH1
        · have hs := ecdhRun_addFifo_at (pc := 0x3f4#32) (rd := .a4) (rs1 := .a3) (fid := 1) (sz :=
            4)
            hrel1 hdom1 him1 hpcC1 (by decide) (by decide) (by decide +kernel) (Or.inr rfl)
            (by decide) (by decide) (by decide) hF1eq (by decide)
          rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.1] at hs
          exact hs.conseq fun k s ⟨hk, hs'⟩ => ⟨by rw [hk]; rfl, hs'⟩
        · have hs := ecdhRun_addFifo_at (pc := 0x474#32) (rd := .a4) (rs1 := .a3) (fid := 1) (sz :=
            4)
            hrel1 hdom1 him1 hpcC1 (by decide) (by decide) (by decide +kernel) (Or.inr rfl)
            (by decide) (by decide) (by decide) hF1eq (by decide)
          rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.1] at hs
          exact hs.conseq fun k s ⟨hk, hs'⟩ => ⟨by rw [hk]; rfl, hs'⟩
      refine (hBioPop.trans fun c1a sh1a ks1a hrel1a hdom1a him1a ⟨hks1a, hsh1a⟩ => ?_).conseq
        fun k s h => h
      have hpcC1a : c1a.pc = if isH1 then 0x478#32 else 0x3f8#32 := by
        refine EcdhRun.pc_eq_of_rel hrel1a ?_; rw [hks1a]; cases isH1 <;> rfl
      let p2Ops : List (Nat × Operation) :=
        [(4, .SLTU .a5 .a4 .a3), (4, .ADD .a3 .a4 (if isH1 then .t1 else .t0)),
          (2, .ADD .ra .ra .a5)]
      let p2L : LeakTrace 32 :=
        aluBlockLeak 0#32 (if isH1 then 0x478 else 0x3f8) p2Ops ++ [.fetch (base + 30#32) 2, .jump]
      have hEvP2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
          (fun st => (st.ms.pc = pcAt 0#32 (if isH1 then 0x486 else 0x406) ∧
            st.ms.data.dmem = ks1.data.dmem ∧
            st.ms.data.regs = evalAluOps (ks1.data.regs.set .a4 (a0v * bv + pHead)) p2Ops) ∧
            st.leak = [] ++ p2L) ⟨ks1a, []⟩ := by
        rw [hks1a]
        cases isH1
        · refine ecdh_aluBlock_step (byteLen := 10) p2Ops
            (by decide) (by decide) (by decide) (by decide +kernel) ?_
          refine reloc_jal_step (off := 0x402) (sz := 2) (rd := .x0) (delta := 4)
            (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
            (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
            (by decide) (by decide) (by decide) ?_
          rw [RegFile.set_x0]
          refine .done _ ⟨⟨by dsimp only; unfold pcAt; decide, rfl, rfl⟩, ?_⟩
          dsimp only [p2L, base, aluBlockLeak, blockByteSize, p2Ops]
          simp only [List.cons_append, List.nil_append, BitVec.zero_add]; rfl
        · refine ecdh_aluBlock_step (byteLen := 10) p2Ops
            (by decide) (by decide) (by decide) (by decide +kernel) ?_
          refine reloc_jal_step (off := 0x482) (sz := 2) (rd := .x0) (delta := 4)
            (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
            (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
            (by decide) (by decide) (by decide) ?_
          rw [RegFile.set_x0]
          refine .done _ ⟨⟨by dsimp only; unfold pcAt; decide, rfl, rfl⟩, ?_⟩
          dsimp only [p2L, base, aluBlockLeak, blockByteSize, p2Ops]
          simp only [List.cons_append, List.nil_append, BitVec.zero_add]; rfl
      have hOkP2 : EcdhPureLeakOk p2L := by
        cases isH1 <;> exact ecdhPureLeakOk_of_noStore
          (by dsimp only [p2L, base, p2Ops, aluBlockLeak, fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp [p2L, p2Ops, aluBlockLeak] at h)
      have hR := EcdhRun.of_pure
        (P := fun ms => ms.pc = pcAt 0#32 (if isH1 then 0x486 else 0x406) ∧
          ms.data.dmem = ks1.data.dmem ∧
          ms.data.regs = evalAluOps (ks1.data.regs.set .a4 (a0v * bv + pHead)) p2Ops)
        hrel1a hdom1a him1a (isValidEcdhPc_of_fast (by rw [hpcC1a]; cases isH1 <;> decide))
        hEvP2 hOkP2
        (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; cases isH1 <;> decide))
      have hp2 : fetchPcsOfLeak p2L = [base + 20#32, base + 24#32, base + 28#32, base + 30#32] := by
        cases isH1 <;> decide
      have ho2 : obsTraceOfLeak p2L = [mkStepObs (base + 20#32), mkStepObs (base + 24#32),
          mkStepObs (base + 28#32), mkStepObs (base + 30#32)] := by
        cases isH1 <;> rfl
      rw [hp2, ho2] at hR
      refine hR.conseq fun ks2 sh2 ⟨⟨hp2, hd2, hrg2⟩, hff2⟩ => ?_
      have hregs :
          ks2.data.regs.get .a0 = bv ∧ ks2.data.regs.get .a2 = bPtr ∧
          ks2.data.regs.get .sp = ks₀.data.regs.get .sp ∧
          ks2.data.regs.get .s0 = a0v ∧ ks2.data.regs.get .s1 = a1v ∧
          ks2.data.regs.get .gp = a2v ∧ ks2.data.regs.get .tp = a3v ∧
          ks2.data.regs.get .x27 = x27v ∧
          ks2.data.regs.get (if isH1 then .t1 else .t0) = w0v ∧
          ks2.data.regs.get (if isH1 then .t2 else .t1) = w1v ∧
          ks2.data.regs.get (if isH1 then .x26 else .t2) = w2v ∧
          ks2.data.regs.get (if isH1 then .t0 else .x26) = w3v ∧
          ks2.data.regs.get .a3 = a0v * bv + pHead + w0v ∧
          ks2.data.regs.get .ra = rvMulhu a0v bv +
            cond ((a0v * bv + pHead).ult (a0v * bv)) 1#32 0#32 := by
        rw [hrg2]
        rcases ks1 with ⟨⟨rf1, _, _⟩, _⟩
        dsimp only at hr1
        cases isH1 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hr1 ⊢
                        cases rf1
                        dsimp only [p2Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set] at *
                        rw [hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2.1, hr1.2.2.2.2.1, hr1.2.2.2.2.2.1,
                          hr1.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.1,
                          hr1.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.1,
                          hr1.2.2.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.2.2.1,
                          hr1.2.2.2.2.2.2.2.2.2.2.2.2.2]
                        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                          rfl⟩)
      rw [hff2, hsh1a]
      exact ⟨hp2, hd2.trans hdm1, hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1,
        hregs.2.2.2.2.2.1, hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1,
        hregs.2.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.2.2.1,
        hregs.2.2.2.2.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.2.2.2.2,
        by rw [Vec4.get_set_of_ne _ (by decide), hfif1, hf0],
        by rw [Vec4.get_set_same]; rfl,
        by rw [Vec4.get_set_of_ne _ (by decide), hfif1],
        by rw [Vec4.get_set_of_ne _ (by decide), hfif1]⟩
  exact hRun2

private theorem fstep_exec_half_p2 (isH1 : Bool) {c2 : BioCoreState} {sh2 : BioSharedState}
    {ks2 : MachineState 32} {dm0 : Mem 32} {sp0 : BitVec 32} {f2_0 f3_0 : BioFifo}
    {bPtr bv a0v a1v a2v a3v w0v w1v w2v w3v x27v : BitVec 32}
    {pass2 pushF0 : Bool} {f0l f1l : List (BitVec 32)} {pHead : BitVec 32}
    {f1Tail : List (BitVec 32)}
    (hrel2 : BioKrakenRelScratch 0 ecdhImg 0#32 c2 sh2 ks2)
    (hdom2 : EcdhDmemDom ks2.data.dmem) (him2 : EcdhImemLoaded sh2.imems)
    (hpush : ((x27v &&& 2#32) == 0#32) = !pushF0)
    (hfLen : if pushF0 then f0l.length < bioFifoDepth
             else (if pass2 then f1Tail.length else f1l.length) < bioFifoDepth)
    (hpc2 : ks2.pc = pcAt 0#32 (if isH1 then 0x486 else 0x406))
    (hdm2 : ks2.data.dmem = dm0)
    (ha02 : ks2.data.regs.get .a0 = bv) (ha22 : ks2.data.regs.get .a2 = bPtr)
    (hsp2 : ks2.data.regs.get .sp = sp0)
    (hs02 : ks2.data.regs.get .s0 = a0v) (hs12 : ks2.data.regs.get .s1 = a1v)
    (hgp2 : ks2.data.regs.get .gp = a2v) (htp2 : ks2.data.regs.get .tp = a3v)
    (hx272 : ks2.data.regs.get .x27 = x27v)
    (hw02 : ks2.data.regs.get (if isH1 then .t1 else .t0) = w0v)
    (hw12 : ks2.data.regs.get (if isH1 then .t2 else .t1) = w1v)
    (hw22 : ks2.data.regs.get (if isH1 then .x26 else .t2) = w2v)
    (hw32 : ks2.data.regs.get (if isH1 then .t0 else .x26) = w3v)
    (ha32 : ks2.data.regs.get .a3 = (if pass2 then a0v * bv + pHead + w0v else a0v * bv + w0v))
    (hra2 : ks2.data.regs.get .ra =
      (if pass2 then rvMulhu a0v bv + cond ((a0v * bv + pHead).ult (a0v * bv)) 1#32 0#32
       else rvMulhu a0v bv))
    (hf02 : (sh2.fifos.get 0).entries = f0l)
    (hf12 : (sh2.fifos.get 1).entries = (if pass2 then f1Tail else f1l))
    (hf22 : sh2.fifos.get 2 = f2_0) (hf32 : sh2.fifos.get 3 = f3_0) :
    let base : BitVec 32 := if isH1 then 0x464#32 else 0x3e4#32
    let mid2L : LeakTrace 32 :=
      [.fetch (base + 34#32) 4, .fetch (base + 38#32) 4, .fetch (base + 42#32) 4,
       .fetch (base + 46#32) 4, .branch (!pushF0)]
    let pushPcs : List (BitVec 32) :=
      if pushF0 then [base + 50#32, base + 52#32] else [base + 54#32]
    let pushObs : List BioObsStep :=
      if pushF0 then [mkStepObs (base + 50#32), mkStepObs (base + 52#32)]
      else [mkStepObs (base + 54#32)]
    let macL : LeakTrace 32 := aluBlockLeak 0#32 (base.toNat + 56) (fstepMacOps .t1 .t2 .x26 .t0)
    EcdhRun c2 sh2 ks2
      (fetchPcsOfLeak mid2L ++ (pushPcs ++ fetchPcsOfLeak macL))
      (obsTraceOfLeak mid2L ++ (pushObs ++ obsTraceOfLeak macL))
      (fun ks₁ sh₁ =>
        ks₁.pc = pcAt 0#32 (if isH1 then 0x4e4 else 0x464) ∧
        ks₁.data.dmem = dm0 ∧
        ks₁.data.regs.get .a2 = bPtr ∧
        ks₁.data.regs.get .sp = sp0 ∧
        ks₁.data.regs.get .s0 = a0v ∧
        ks₁.data.regs.get .s1 = a1v ∧
        ks₁.data.regs.get .gp = a2v ∧
        ks₁.data.regs.get .tp = a3v ∧
        ks₁.data.regs.get .x27 = x27v ∧
        sh₁.fifos.get 2 = f2_0 ∧
        sh₁.fifos.get 3 = f3_0 ∧
        ∃ outW : BitVec 32,
          outW.toNat + 2 ^ 32 *
            val4 (ks₁.data.regs.get (if isH1 then .t2 else .t1))
                 (ks₁.data.regs.get (if isH1 then .x26 else .t2))
                 (ks₁.data.regs.get (if isH1 then .t0 else .x26))
                 (ks₁.data.regs.get (if isH1 then .t1 else .t0)) =
            (if pass2 then pHead.toNat else 0) + val4 w0v w1v w2v w3v +
            val4 a0v a1v a2v a3v * bv.toNat ∧
          (sh₁.fifos.get 0).entries = (if pushF0 then f0l ++ [outW] else f0l) ∧
          (sh₁.fifos.get 1).entries =
            (let f1Mid := if pass2 then f1Tail else f1l
             if pushF0 then f1Mid else f1Mid ++ [outW])) := by
    dsimp only
    let base : BitVec 32 := if isH1 then 0x464#32 else 0x3e4#32
    let mid2L : LeakTrace 32 :=
      [.fetch (base + 34#32) 4, .fetch (base + 38#32) 4, .fetch (base + 42#32) 4,
       .fetch (base + 46#32) 4, .branch (!pushF0)]
    let pushPcs : List (BitVec 32) :=
      if pushF0 then [base + 50#32, base + 52#32] else [base + 54#32]
    let pushObs : List BioObsStep :=
      if pushF0 then [mkStepObs (base + 50#32), mkStepObs (base + 52#32)]
      else [mkStepObs (base + 54#32)]
    let macL : LeakTrace 32 := aluBlockLeak 0#32 (base.toNat + 56) (fstepMacOps .t1 .t2 .x26 .t0)
    let outW : BitVec 32 := if pass2 then a0v * bv + pHead + w0v else a0v * bv + w0v
    let raNew : BitVec 32 :=
      (if pass2 then rvMulhu a0v bv + cond ((a0v * bv + pHead).ult (a0v * bv)) 1#32 0#32
       else rvMulhu a0v bv) + cond (outW.ult w0v) 1#32 0#32
    have hpcC2 : c2.pc = if isH1 then 0x486#32 else 0x406#32 := by
      refine EcdhRun.pc_eq_of_rel hrel2 ?_; cases isH1 <;> exact hpc2
    let m2Ops : List (Nat × Operation) :=
      [(4, .SLTU .a5 .a3 (if isH1 then .t1 else .t0)), (4, .ADD .ra .ra .a5),
       (4, .ANDI .a4 .x27 (.int64 2))]
    have hEv3 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 (if pushF0 then (if isH1 then 0x496 else 0x416)
                                          else (if isH1 then 0x49a else 0x41a)) ∧
          st.ms.data.dmem = ks2.data.dmem ∧
          st.ms.data.regs = evalAluOps ks2.data.regs m2Ops) ∧ st.leak = [] ++ mid2L) ⟨ks2, []⟩ := by
      rcases ks2 with ⟨d2, pc2⟩; dsimp only at hpc2 hx272; subst hpc2
      cases isH1
      · refine ecdh_aluBlock_step (byteLen := 12) m2Ops
          (by decide) (by decide) (by decide) (by decide +kernel) ?_
        have hbeq : ((evalAluOps d2.regs m2Ops).get .a4 == (evalAluOps d2.regs m2Ops).get .x0) =
            !pushF0 := by
          dsimp only [m2Ops, evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_x0, hx272]; exact hpush
        refine reloc_beq_step (off := 0x412) (sz := 4) (rs1 := .a4) (rs2 := .x0) (delta := 8)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
          (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
        dsimp only; rw [hbeq]
        refine .done _ ⟨⟨by dsimp only; cases pushF0 <;> (unfold pcAt; decide), rfl, rfl⟩, ?_⟩
        dsimp only [mid2L, base, aluBlockLeak, m2Ops, blockByteSize]
        simp only [List.cons_append, List.nil_append, BitVec.zero_add]; rfl
      · refine ecdh_aluBlock_step (byteLen := 12) m2Ops
          (by decide) (by decide) (by decide) (by decide +kernel) ?_
        have hbeq : ((evalAluOps d2.regs m2Ops).get .a4 == (evalAluOps d2.regs m2Ops).get .x0) =
            !pushF0 := by
          dsimp only [m2Ops, evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_x0, hx272]; exact hpush
        refine reloc_beq_step (off := 0x492) (sz := 4) (rs1 := .a4) (rs2 := .x0) (delta := 8)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
          (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
        dsimp only; rw [hbeq]
        refine .done _ ⟨⟨by dsimp only; cases pushF0 <;> (unfold pcAt; decide), rfl, rfl⟩, ?_⟩
        dsimp only [mid2L, base, aluBlockLeak, m2Ops, blockByteSize]
        simp only [List.cons_append, List.nil_append, BitVec.zero_add]; rfl
    have hOk3 : EcdhPureLeakOk mid2L := by
      cases isH1 <;> cases pushF0 <;> exact ecdhPureLeakOk_of_noStore
        (by dsimp only [mid2L, base, fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp [mid2L] at h)
    have hRun3 := EcdhRun.of_pure
      (P := fun ms => ms.pc = pcAt 0#32 (if pushF0 then (if isH1 then 0x496 else 0x416)
                                         else (if isH1 then 0x49a else 0x41a)) ∧
        ms.data.dmem = ks2.data.dmem ∧ ms.data.regs = evalAluOps ks2.data.regs m2Ops)
      hrel2 hdom2 him2 (isValidEcdhPc_of_fast (by rw [hpcC2]; cases isH1 <;> decide))
      hEv3 hOk3
      (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; cases isH1 <;> cases pushF0 <;> decide))
    refine hRun3.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨⟨hpc3, hdm3, hrf3⟩, hfif3⟩ => ?_
    have hr3 : ks3.data.regs.get .a0 = bv ∧ ks3.data.regs.get .a2 = bPtr ∧
        ks3.data.regs.get .sp = sp0 ∧
        ks3.data.regs.get .s0 = a0v ∧ ks3.data.regs.get .s1 = a1v ∧
        ks3.data.regs.get .gp = a2v ∧ ks3.data.regs.get .tp = a3v ∧
        ks3.data.regs.get .x27 = x27v ∧ ks3.data.regs.get .a3 = outW ∧
        ks3.data.regs.get .ra = raNew ∧
        ks3.data.regs.get (if isH1 then .t2 else .t1) = w1v ∧
        ks3.data.regs.get (if isH1 then .x26 else .t2) = w2v ∧
        ks3.data.regs.get (if isH1 then .t0 else .x26) = w3v := by
      rw [hrf3]
      rcases ks2 with ⟨⟨rf2, _, _⟩, _⟩
      dsimp only at ha02 ha22 hsp2 hs02 hs12 hgp2 htp2 hx272 hw02 hw12 hw22 hw32 ha32 hra2
      cases isH1 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hw02 hw12 hw22 hw32 ⊢
                      cases rf2
                      dsimp only [m2Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set] at *
                      rw [ha02, ha22, hsp2, hs02, hs12, hgp2, htp2, hx272, hw02, hw12, hw22, hw32,
                        ha32, hra2]
                      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    -- Step 4: BIO push to FIFO0 (+ jump) or FIFO1
    have hRunPush : EcdhRun c3 sh3 ks3 pushPcs pushObs fun ks4 sh4 =>
        ks4.pc = pcAt 0#32 (if isH1 then 0x49c else 0x41c) ∧
        ks4.data = ks3.data ∧
        (sh4.fifos.get 0).entries = (if pushF0 then f0l ++ [outW] else f0l) ∧
        (sh4.fifos.get 1).entries =
          (let f1Mid := if pass2 then f1Tail else f1l
           if pushF0 then f1Mid else f1Mid ++ [outW]) ∧
        sh4.fifos.get 2 = f2_0 ∧ sh4.fifos.get 3 = f3_0 := by
      cases pushF0
      · -- Push to FIFO1 at 0x41a / 0x49a (falls straight through to 0x41c / 0x49c!)
        have hpcC3 : c3.pc = if isH1 then 0x49a#32 else 0x41a#32 := by
          refine EcdhRun.pc_eq_of_rel hrel3 ?_; cases isH1 <;> exact hpc3
        have hw1Len : (sh3.fifos.get 1).entries.length < bioFifoDepth := by
          rw [hfif3, hf12]
          cases pass2 <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hfLen
        dsimp only [pushPcs, pushObs, base]
        cases isH1
        · have hs := ecdhRun_pushFifo_at (pc := 0x41a#32) (fid := 1) (rs2 := .a3)
            hrel3 hdom3 him3 hpcC3 (by decide) (by decide) (by decide +kernel) (by decide)
            hw1Len (by decide)
          rw [hr3.2.2.2.2.2.2.2.2.1] at hs
          exact hs.conseq fun k s ⟨hk, hs'⟩ =>
            ⟨by rw [hk]; dsimp only [pcAt]; decide,
             by rw [hk],
             by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf02]; rfl,
             by rw [hs', Vec4.get_set_same]; dsimp only; rw [hfif3, hf12]; rfl,
             by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf22],
             by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf32]⟩
        · have hs := ecdhRun_pushFifo_at (pc := 0x49a#32) (fid := 1) (rs2 := .a3)
            hrel3 hdom3 him3 hpcC3 (by decide) (by decide) (by decide +kernel) (by decide)
            hw1Len (by decide)
          rw [hr3.2.2.2.2.2.2.2.2.1] at hs
          exact hs.conseq fun k s ⟨hk, hs'⟩ =>
            ⟨by rw [hk]; dsimp only [pcAt]; decide,
             by rw [hk],
             by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf02]; rfl,
             by rw [hs', Vec4.get_set_same]; dsimp only; rw [hfif3, hf12]; rfl,
             by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf22],
             by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf32]⟩
      · -- Push to FIFO0 at 0x416 / 0x496 + pure `j +4` at 0x418 / 0x498!
        have hpcC3 : c3.pc = if isH1 then 0x496#32 else 0x416#32 := by
          refine EcdhRun.pc_eq_of_rel hrel3 ?_; cases isH1 <;> exact hpc3
        have hw0Len : (sh3.fifos.get 0).entries.length < bioFifoDepth := by
          rw [hfif3, hf02]
          simpa only [↓reduceIte] using hfLen
        have hStep0 : EcdhRun c3 sh3 ks3 [base + 50#32] [mkStepObs (base + 50#32)] fun ks3a sh3a =>
            ks3a = ⟨ks3.data, pcAt 0#32 (if isH1 then 0x498 else 0x418)⟩ ∧
            (sh3a.fifos.get 0).entries = f0l ++ [outW] ∧
            (sh3a.fifos.get 1).entries = (if pass2 then f1Tail else f1l) ∧
            sh3a.fifos.get 2 = f2_0 ∧ sh3a.fifos.get 3 = f3_0 := by
          dsimp only [base]
          cases isH1
          · have hs := ecdhRun_pushFifo_at (pc := 0x416#32) (fid := 0) (rs2 := .a3)
              hrel3 hdom3 him3 hpcC3 (by decide) (by decide) (by decide +kernel) (by decide)
              hw0Len (by decide)
            rw [hr3.2.2.2.2.2.2.2.2.1] at hs
            exact hs.conseq fun k s ⟨hk, hs'⟩ =>
              ⟨by rw [hk]; congr 1,
               by rw [hs', Vec4.get_set_same]; dsimp only; rw [hfif3, hf02],
               by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf12],
               by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf22],
               by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf32]⟩
          · have hs := ecdhRun_pushFifo_at (pc := 0x496#32) (fid := 0) (rs2 := .a3)
              hrel3 hdom3 him3 hpcC3 (by decide) (by decide) (by decide +kernel) (by decide)
              hw0Len (by decide)
            rw [hr3.2.2.2.2.2.2.2.2.1] at hs
            exact hs.conseq fun k s ⟨hk, hs'⟩ =>
              ⟨by rw [hk]; congr 1,
               by rw [hs', Vec4.get_set_same]; dsimp only; rw [hfif3, hf02],
               by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf12],
               by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf22],
               by rw [hs', Vec4.get_set_of_ne _ (by decide), hfif3, hf32]⟩
        refine hStep0.trans fun c3a sh3a ks3a hrel3a hdom3a him3a ⟨hks3a, hf0a, hf1a, hf2a, hf3a⟩ =>
          ?_
        have hpcC3a : c3a.pc = if isH1 then 0x498#32 else 0x418#32 := by
          refine EcdhRun.pc_eq_of_rel hrel3a ?_; rw [hks3a]; cases isH1 <;> rfl
        let jL : LeakTrace 32 := [.fetch (base + 52#32) 2, .jump]
        have hEvJ : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
            (fun st => (st.ms.pc = pcAt 0#32 (if isH1 then 0x49c else 0x41c) ∧
              st.ms.data = ks3.data) ∧ st.leak = [] ++ jL) ⟨ks3a, []⟩ := by
          rw [hks3a]
          cases isH1
          · refine reloc_jal_step (off := 0x418) (sz := 2) (rd := .x0) (delta := 4)
              (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
              (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
              (by decide) (by decide) (by decide) ?_
            rw [RegFile.set_x0]
            exact .done _ ⟨⟨by dsimp only [pcAt]; decide, rfl⟩,
              by dsimp only [jL, base]; simp only [List.nil_append]; rfl⟩
          · refine reloc_jal_step (off := 0x498) (sz := 2) (rd := .x0) (delta := 4)
              (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
              (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
              (by decide) (by decide) (by decide) ?_
            rw [RegFile.set_x0]
            exact .done _ ⟨⟨by dsimp only [pcAt]; decide, rfl⟩,
              by dsimp only [jL, base]; simp only [List.nil_append]; rfl⟩
        have hOkJ : EcdhPureLeakOk jL := by
          cases isH1 <;> exact ecdhPureLeakOk_of_noStore
            (by dsimp only [jL, base, fetchPcsOfLeak]; decide +kernel)
            (fun _ _ h => by simp [jL] at h)
        exact (EcdhRun.of_pure
          (P := fun ms => ms.pc = pcAt 0#32 (if isH1 then 0x49c else 0x41c) ∧ ms.data = ks3.data)
          hrel3a hdom3a him3a (isValidEcdhPc_of_fast (by rw [hpcC3a]; cases isH1 <;> decide))
          hEvJ hOkJ (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; cases isH1 <;> decide))).conseq
          fun k s ⟨⟨hp, hd⟩, hff⟩ => ⟨hp, hd, by rw [hff, hf0a]; rfl, by rw [hff, hf1a]; rfl,
            by rw [hff, hf2a], by rw [hff, hf3a]⟩
    -- Step 5 (pure): 3x L1_WMAC_A0 block!
    refine hRunPush.trans fun c4 sh4 ks4 hrel4 hdom4 him4 ⟨hpc4, hdat4, hf04, hf14, hf24, hf34⟩ =>
      ?_
    have hpcC4 : c4.pc = if isH1 then 0x49c#32 else 0x41c#32 := by
      refine EcdhRun.pc_eq_of_rel hrel4 ?_; cases isH1 <;> exact hpc4
    let macOps := if isH1 then fstepMacOps .t2 .x26 .t0 .t1 else fstepMacOps .t1 .t2 .x26 .t0
    have hEv5 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 (if isH1 then 0x4e4 else 0x464) ∧
          st.ms.data.dmem = ks4.data.dmem ∧
          st.ms.data.regs = evalAluOps ks4.data.regs macOps) ∧ st.leak = [] ++ macL) ⟨ks4, []⟩ := by
      rcases ks4 with ⟨d4, pc4⟩
      dsimp only at hpc4
      subst hpc4
      cases isH1
      · let o1 : List (Nat × Operation) :=
          [(4, .MUL .a3 .s1 .a0), (4, .MULHU .a4 .s1 .a0), (2, .ADD .a3 .a3 .ra),
            (2, .ADD .t1 .t1 .a3),
           (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 .t1 .a3), (2, .ADD .a4 .a4 .a5),
             (2, .ADD .a4 .a4 .a3)]
        let o2 : List (Nat × Operation) :=
          [(4, .MUL .a3 .gp .a0), (4, .MULHU .ra .gp .a0), (2, .ADD .a3 .a3 .a4),
            (2, .ADD .t2 .t2 .a3),
           (4, .SLTU .a5 .a3 .a4), (4, .SLTU .a3 .t2 .a3), (2, .ADD .ra .ra .a5),
             (2, .ADD .ra .ra .a3)]
        let o3 : List (Nat × Operation) :=
          [(4, .MUL .a3 .tp .a0), (4, .MULHU .t0 .tp .a0), (2, .ADD .a3 .a3 .ra),
            (2, .ADD .x26 .x26 .a3),
           (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 .x26 .a3), (2, .ADD .t0 .t0 .a5),
             (2, .ADD .t0 .t0 .a3)]
        refine ecdh_aluBlock_step (byteLen :=
          24) o1 (by decide) (by decide) (by decide) (by decide +kernel) ?_
        refine ecdh_aluBlock_step (byteLen :=
          24) o2 (by decide) (by decide) (by decide) (by decide +kernel) ?_
        refine ecdh_aluBlock_step (byteLen :=
          24) o3 (by decide) (by decide) (by decide) (by decide +kernel) ?_
        have hrfEq : evalAluOps (evalAluOps (evalAluOps d4.regs o1) o2) o3 =
            evalAluOps d4.regs (fstepMacOps .t1 .t2 .x26 .t0) := by
          have hsp : fstepMacOps .t1 .t2 .x26 .t0 = o1 ++ o2 ++ o3 := rfl
          rw [hsp, evalAluOps_append, evalAluOps_append]
        refine .done _ ⟨⟨by dsimp only [o1, o2, o3, blockByteSize]; unfold pcAt; decide, rfl,
          hrfEq⟩, ?_⟩
        dsimp only [macL, base, fstepMacOps, o1, o2, o3, aluBlockLeak, blockByteSize]
        simp only [List.cons_append, List.nil_append]
        rfl
      · let o1 : List (Nat × Operation) :=
          [(4, .MUL .a3 .s1 .a0), (4, .MULHU .a4 .s1 .a0), (2, .ADD .a3 .a3 .ra),
            (2, .ADD .t2 .t2 .a3),
           (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 .t2 .a3), (2, .ADD .a4 .a4 .a5),
             (2, .ADD .a4 .a4 .a3)]
        let o2 : List (Nat × Operation) :=
          [(4, .MUL .a3 .gp .a0), (4, .MULHU .ra .gp .a0), (2, .ADD .a3 .a3 .a4),
            (2, .ADD .x26 .x26 .a3),
           (4, .SLTU .a5 .a3 .a4), (4, .SLTU .a3 .x26 .a3), (2, .ADD .ra .ra .a5),
             (2, .ADD .ra .ra .a3)]
        let o3 : List (Nat × Operation) :=
          [(4, .MUL .a3 .tp .a0), (4, .MULHU .t1 .tp .a0), (2, .ADD .a3 .a3 .ra),
            (2, .ADD .t0 .t0 .a3),
           (4, .SLTU .a5 .a3 .ra), (4, .SLTU .a3 .t0 .a3), (2, .ADD .t1 .t1 .a5),
             (2, .ADD .t1 .t1 .a3)]
        refine ecdh_aluBlock_step (byteLen :=
          24) o1 (by decide) (by decide) (by decide) (by decide +kernel) ?_
        refine ecdh_aluBlock_step (byteLen :=
          24) o2 (by decide) (by decide) (by decide) (by decide +kernel) ?_
        refine ecdh_aluBlock_step (byteLen :=
          24) o3 (by decide) (by decide) (by decide) (by decide +kernel) ?_
        have hrfEq : evalAluOps (evalAluOps (evalAluOps d4.regs o1) o2) o3 =
            evalAluOps d4.regs (fstepMacOps .t2 .x26 .t0 .t1) := by
          have hsp : fstepMacOps .t2 .x26 .t0 .t1 = o1 ++ o2 ++ o3 := rfl
          rw [hsp, evalAluOps_append, evalAluOps_append]
        refine .done _ ⟨⟨by dsimp only [o1, o2, o3, blockByteSize]; unfold pcAt; decide, rfl,
          hrfEq⟩, ?_⟩
        dsimp only [macL, base, fstepMacOps, o1, o2, o3, aluBlockLeak, blockByteSize]
        simp only [List.cons_append, List.nil_append]
        rfl
    have hOk5 : EcdhPureLeakOk macL := by
      cases isH1 <;> exact ecdhPureLeakOk_aluBlock
        (by dsimp only [base]; decide +kernel)
    refine (EcdhRun.of_pure
      (P := fun ms => ms.pc = pcAt 0#32 (if isH1 then 0x4e4 else 0x464) ∧
        ms.data.dmem = ks4.data.dmem ∧ ms.data.regs = evalAluOps ks4.data.regs macOps)
      hrel4 hdom4 him4 (isValidEcdhPc_of_fast (by rw [hpcC4]; cases isH1 <;> decide)) hEv5 hOk5
      (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; cases isH1 <;> decide))).conseq
      fun ks5 sh5 ⟨⟨hp5, hd5, hrg5⟩, hff5⟩ => ?_
    have hd5' : ks5.data.dmem = dm0 := by rw [hd5, hdat4, hdm3, hdm2]
    have h0eq : outW.toNat + 2 ^ 32 * raNew.toNat =
        (if pass2 then pHead.toNat else 0) + w0v.toNat + a0v.toNat * bv.toNat := by
      cases pass2
      · have h := bv32_fstep0_exact a0v bv w0v
        dsimp only [outW, raNew] at *
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        omega
      · have h := bv32_fstep0_add_exact a0v bv pHead w0v
        dsimp only [outW, raNew] at *
        simp only [↓reduceIte] at h ⊢
        omega
    cases isH1
    · have hm := fstep_mac_half0 ks4.data.regs
      simp only [Bool.false_eq_true, ↓reduceIte, macOps] at hr3 hrg5
      rw [← hrg5, hdat4, hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2.1,
        hr3.2.2.2.2.2.1, hr3.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.1,
        hr3.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.1,
        hr3.2.2.2.2.2.2.2.2.2.2.2.2] at hm
      refine ⟨hp5, hd5', hm.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
        hm.2.2.2.2.2.1, by rw [hff5, hf24], by rw [hff5, hf34],
        outW, ?_, by rw [hff5, hf04], by rw [hff5, hf14]⟩
      dsimp only [val4] at hm ⊢
      have := hm.2.2.2.2.2.2.2
      grind
    · have hm := fstep_mac_half1 ks4.data.regs
      simp only [↓reduceIte, macOps] at hr3 hrg5
      rw [← hrg5, hdat4, hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2.1,
        hr3.2.2.2.2.2.1, hr3.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.1,
        hr3.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.1,
        hr3.2.2.2.2.2.2.2.2.2.2.2.2] at hm
      refine ⟨hp5, hd5', hm.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
        hm.2.2.2.2.2.1, by rw [hff5, hf24], by rw [hff5, hf34],
        outW, ?_, by rw [hff5, hf04], by rw [hff5, hf14]⟩
      dsimp only [val4] at hm ⊢
      have := hm.2.2.2.2.2.2.2
      grind

theorem fstep_exec_half (isH1 : Bool) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {bPtr bv a0v a1v a2v a3v w0v w1v w2v w3v x27v : BitVec 32}
    {pass2 pushF0 : Bool} {f0l f1l : List (BitVec 32)} {pHead : BitVec 32}
    {f1Tail : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 (if isH1 then 0x464 else 0x3e4))
    (hbAl : isAligned .W32 bPtr = true) (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hs0 : ks₀.data.regs.get .s0 = a0v) (hs1 : ks₀.data.regs.get .s1 = a1v)
    (hgp : ks₀.data.regs.get .gp = a2v) (htp : ks₀.data.regs.get .tp = a3v)
    (hx27 : ks₀.data.regs.get .x27 = x27v)
    (hw0 : ks₀.data.regs.get (if isH1 then .t1 else .t0) = w0v)
    (hw1 : ks₀.data.regs.get (if isH1 then .t2 else .t1) = w1v)
    (hw2 : ks₀.data.regs.get (if isH1 then .x26 else .t2) = w2v)
    (hw3 : ks₀.data.regs.get (if isH1 then .t0 else .x26) = w3v)
    (hpass : x27v.slt 0#32 = pass2)
    (hpush : ((x27v &&& 2#32) == 0#32) = !pushF0)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec bv).At (if isH1 then bPtr + 4#32 else bPtr)) ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = f0l)
    (hf1 : (sh₀.fifos.get 1).entries = f1l)
    (hf1Pop : pass2 = true → f1l = pHead :: f1Tail)
    (hfLen : if pushF0 then f0l.length < bioFifoDepth
             else (if pass2 then f1Tail.length else f1l.length) < bioFifoDepth) :
    let base : BitVec 32 := if isH1 then 0x464#32 else 0x3e4#32
    let bAddr : BitVec 32 := if isH1 then bPtr + 4#32 else bPtr
    let (pcs, obs) := fstepPcsObs base bAddr pass2 pushF0
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 (if isH1 then 0x4e4 else 0x464) ∧
      ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs.get .a2 = bPtr ∧ ks₁.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks₁.data.regs.get .s0 = a0v ∧ ks₁.data.regs.get .s1 = a1v ∧
      ks₁.data.regs.get .gp = a2v ∧ ks₁.data.regs.get .tp = a3v ∧
      ks₁.data.regs.get .x27 = x27v ∧
      (sh₁.fifos.get 2) = (sh₀.fifos.get 2) ∧ (sh₁.fifos.get 3) = (sh₀.fifos.get 3) ∧
      ∃ outW : BitVec 32,
        outW.toNat + 2 ^ 32 * val4
          (ks₁.data.regs.get (if isH1 then .t2 else .t1))
          (ks₁.data.regs.get (if isH1 then .x26 else .t2))
          (ks₁.data.regs.get (if isH1 then .t0 else .x26))
          (ks₁.data.regs.get (if isH1 then .t1 else .t0)) =
        (if pass2 then pHead.toNat else 0) + val4 w0v w1v w2v w3v +
        val4 a0v a1v a2v a3v * bv.toNat ∧
        (sh₁.fifos.get 0).entries = (if pushF0 then f0l ++ [outW] else f0l) ∧
        (sh₁.fifos.get 1).entries =
          (let f1Mid := if pass2 then f1Tail else f1l
           if pushF0 then f1Mid else f1Mid ++ [outW]) := by
  have hRun1 := fstep_exec_half_p1 isH1 hrel₀ hdom₀ him₀ hpc hbAl ha2 hs0 hs1 hgp htp hx27
    hw0 hw1 hw2 hw3 hpass hmem hf0 hf1 hf1Pop
  have hRunAll := hRun1.trans fun _ _ _ hrel2 hdom2 him2
    ⟨hpc2, hdm2, ha02, ha22, hsp2, hs02, hs12, hgp2, htp2, hx272, hw02, hw12, hw22, hw32,
     ha32, hra2, hf02, hf12, hf22, hf32⟩ =>
    fstep_exec_half_p2 isH1 hrel2 hdom2 him2 hpush hfLen hpc2 hdm2 ha02 ha22 hsp2 hs02 hs12
      hgp2 htp2 hx272 hw02 hw12 hw22 hw32 ha32 hra2 hf02 hf12 hf22 hf32
  simpa only [fstepPcsObs, List.append_assoc] using hRunAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
