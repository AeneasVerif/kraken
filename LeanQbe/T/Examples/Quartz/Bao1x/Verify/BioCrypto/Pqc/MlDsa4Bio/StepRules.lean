/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.ProtocolSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Per-Instruction `BioIsa.stepCore` & `CoreObsExec` Rules (`MlDsa4Bio.StepRules`)

Shared 1-step `BioIsa.stepCore` soundness, local IMEM read/write framing, and `(pc, memAccess,
status)` observation-trace rules powering `MlDsa4Bio.StepEngine` across ALL **76** 4-BIO ML-DSA
binaries:
1. Local IMEM fetch/read/write helpers (`bioReadWord32_local`, `bioWriteWord32_local`,
   `bioFetchHalf_of_word`, `bioFetchWord32_of_words`).
2. `CoreObsExec` bundling `CoreIoExec` with exact `bioCoreObsTrace` (`List BioObsStep`).
3. Uniform 1-step `stepCoreCleanOp` rules covering ALL pure RV32IMC ops (including `x26`/`x27`
   scratch-register `LUI`/`ADDI`), `LW`/`SW`, `JAL`/`JALR`, `BEQ`/`BNE` (taken & not-taken),
   and compressed `c.mv` BIO blocking rules (`fifoPop` empty, `fifoPush` full, `evWait` unready).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Local IMEM Fetch/Read/Write Helpers -/

/-- Exact read of an aligned local SRAM/IMEM word at byte address `4 * idx` (`idx < 1024`). -/
theorem bioReadWord32_local (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have h1 : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 idx := by
    wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  simp only [beq_self_eq_true, ↓reduceIte, h1]

private theorem mergeWordMask_allOnes (old v : BitVec 32) :
    mergeWordMask old v 0b1111#4 = v := by
  unfold mergeWordMask
  simp only [show (0b1111#4 : BitVec 4).getLsbD 0 = true by decide,
    show (0b1111#4 : BitVec 4).getLsbD 1 = true by decide,
    show (0b1111#4 : BitVec 4).getLsbD 2 = true by decide,
    show (0b1111#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega,
        show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h16, h24, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
      · simp [h24, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

/-- Exact write of an aligned local SRAM word at byte address `4 * idx` (`idx < 1024`). -/
theorem bioWriteWord32_local (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) (v : BitVec 32) :
    let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 idx) v
    bioWriteWord32 cid sh (BitVec.ofNat 32 (4 * idx)) v =
      { sh with imems := sh.imems.set cid im' } := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have h1 : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 idx := by
    wnf_omega
  have hroute : routeAddr sh.filter (BitVec.ofNat 32 (4 * idx)) =
      .localRam (BitVec.ofNat 10 idx) := by
    unfold routeAddr
    dsimp only
    rw [htop]
    simp only [beq_self_eq_true, ↓reduceIte, h1]
  dsimp only
  unfold bioWriteWord32 bioWriteMasked
  rw [hroute]
  simp [WordMem.writeMasked, mergeWordMask_allOnes]

/-- Exact 16-bit halfword read at even local address `off` (`off % 2 = 0`, `off + 2 ≤ 4096`). -/
theorem bioReadHalf_local (cid : CoreId) (sh : BioSharedState) (off : Nat)
    (heven : off % 2 = 0) (hlt : off + 2 ≤ 4096) :
    bioReadHalf cid sh (BitVec.ofNat 32 off) =
      let w := (sh.imems.get cid).readWord (BitVec.ofNat 10 (off / 4))
      if (off / 2) % 2 == 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16 := by
  have hwEq : bioReadWord32 cid sh (BitVec.ofNat 32 off) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 (off / 4)) := by
    rw [← bioReadWord32_local cid sh (off / 4) (by omega)]
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 off &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * (off / 4)) &&& ~~~3#32 by wnf_omega]
  have hb1 : (BitVec.ofNat 32 off).getLsbD 1 = ((off / 2) % 2 == 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.testBit_eq_decide_div_mod_eq]
    by_cases hodd : (off / 2) % 2 = 1 <;> simp [hodd] <;> omega
  unfold bioReadHalf
  rw [hwEq, hb1]

/-- Under `im.readWord (off / 4) = dsaImgWordAt img (off / 4)`, `bioFetchHalf` equals
`dsaImgHalfAt img off`. -/
theorem bioFetchHalf_of_word {cid : CoreId} {img : BioCryptoImage} {sh : BioSharedState}
    {off : Nat} (heven : off % 2 = 0) (hlt : off + 2 ≤ 4096)
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 (off / 4)) = dsaImgWordAt img (off / 4)) :
    bioFetchHalf cid sh (BitVec.ofNat 32 off) = dsaImgHalfAt img off := by
  unfold bioFetchHalf dsaImgHalfAt
  rw [bioReadHalf_local cid sh off heven hlt, hw]

/-- Under matching IMEM words at `off / 4` and `(off + 2) / 4`, `bioFetchWord32` equals
`dsaImgWord32At img off`. -/
theorem bioFetchWord32_of_words {cid : CoreId} {img : BioCryptoImage} {sh : BioSharedState}
    {off : Nat} (heven : off % 2 = 0) (hlt : off + 4 ≤ 4096)
    (hw0 : (sh.imems.get cid).readWord (BitVec.ofNat 10 (off / 4)) = dsaImgWordAt img (off / 4))
    (hw1 : (sh.imems.get cid).readWord (BitVec.ofNat 10 ((off + 2) / 4)) =
      dsaImgWordAt img ((off + 2) / 4)) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 off) = dsaImgWord32At img off := by
  unfold bioFetchWord32 dsaImgWord32At
  have hadd : BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) := by wnf_omega
  rw [hadd, bioReadHalf_local cid sh off heven (by omega),
    bioReadHalf_local cid sh (off + 2) (by omega) (by omega), hw0, hw1]
  rfl

/-- Writing a word at `w ≥ img.imageBytes / 4` preserves `ImemMatchesDsaImg img`. -/
theorem imemMatchesDsaImg_writeWord_above {img : BioCryptoImage} {im : Imem}
    (him : ImemMatchesDsaImg img im) (hfit : img.imageBytes ≤ 4096) {w : Nat}
    (hge : img.imageBytes / 4 ≤ w) (hw : w < 1024) (v : BitVec 32) :
    ImemMatchesDsaImg img (im.writeWord (BitVec.ofNat 10 w) v) := by
  intro k hk
  have hne : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 k := fun hEq => by
    have hn := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt (by omega : k < 1024)] at hn
    omega
  rw [WordMem.readWord_writeWord_ne _ hne]
  exact him k hk

/-! ## 2. `CoreObsExec` & Decoded-Instruction GPIO-Freedom -/

/-- Strengthened sequential execution judgment bundling `CoreIoExec` with the exact
`(pc, memAccess, status)` `bioCoreObsTrace`. -/
structure CoreObsExec (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) (obs : List BioObsStep) : Prop where
  io : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs
  obs_eq : bioCoreObsTrace cid c₀ sh₀ (nonQuantumEnvs clks) = obs

theorem bioCoreObsTrace_append' (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (e1 e2 : List BioCoreEnv) :
    let (c1, sh1) := bioCoreSteps cid c₀ sh₀ e1
    bioCoreObsTrace cid c₀ sh₀ (e1 ++ e2) =
      bioCoreObsTrace cid c₀ sh₀ e1 ++ bioCoreObsTrace cid c1 sh1 e2 := by
  induction e1 generalizing c₀ sh₀ with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreObsTrace, bioCoreSteps]
    rcases stepCore cid c₀ sh₀ e with ⟨c', sh', st⟩
    exact congrArg (_ :: ·) (ih c' sh')

theorem CoreObsExec.refl (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) :
    CoreObsExec cid c sh [] c sh [] [] [] :=
  ⟨CoreIoExec.refl cid c sh, rfl⟩

theorem CoreObsExec.trans {cid : CoreId} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState} {ks₁ ks₂ : List (BitVec 30)}
    {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    {obs₁ obs₂ : List BioObsStep}
    (h₁ : CoreObsExec cid c₀ sh₀ ks₁ c₁ sh₁ ops₁ pcs₁ obs₁)
    (h₂ : CoreObsExec cid c₁ sh₁ ks₂ c₂ sh₂ ops₂ pcs₂ obs₂) :
    CoreObsExec cid c₀ sh₀ (ks₁ ++ ks₂) c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) (obs₁ ++ obs₂) := by
  refine ⟨h₁.io.trans h₂.io, ?_⟩
  have hnq : nonQuantumEnvs (ks₁ ++ ks₂) = nonQuantumEnvs ks₁ ++ nonQuantumEnvs ks₂ := by
    simp [nonQuantumEnvs]
  rw [hnq]
  have happ := bioCoreObsTrace_append' cid c₀ sh₀ (nonQuantumEnvs ks₁) (nonQuantumEnvs ks₂)
  rw [h₁.io.run_eq] at happ
  rw [happ, h₁.obs_eq, h₂.obs_eq]

/-- Clean `NoGpioAccess` predicate directly on a decoded BIO instruction `d`. -/
def decNoGpio (d : DecodedBioInstr) : Bool :=
  decide (d.raddr1 ≠ .x21) && decide (d.raddr2 ≠ .x21) &&
  match d.rd with
  | none => true
  | some rd =>
    decide (rd ≠ .x21) && decide (rd ≠ .x22) && decide (rd ≠ .x23) &&
    decide (rd ≠ .x24) && decide (rd ≠ .x25)

/-- Prove `NoGpioAccess` directly from `decNoGpio d = true`. -/
theorem noGpioAccess_of_decNoGpio {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : decNoGpio d = true) :
    NoGpioAccess cid c sh := by
  unfold NoGpioAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  unfold decNoGpio at hng
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hng
  refine ⟨.inl ⟨hng.1.1, hng.1.2⟩, ?_⟩
  cases hrd : d.rd with
  | none => trivial
  | some rd =>
    have h2 := hng.2
    rw [hrd] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩

theorem coreObsExec_of_step {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {ops : List BioIoOp} {ma : Option (Bool × BitVec 32 × Nat)}
    (clk : BitVec 30) (hnt : c₀.trapped = false)
    (hstep : ∀ e : BioCoreEnv, stepCore cid c₀ sh₀ e = (c₁, sh₁, .stepped))
    (hng : NoGpioAccess cid c₀ sh₀)
    (hcomm : SharedCommStateEq sh₁ (applyBioIoOps sh₀ ops))
    (hgpio : sh₁.gpio = sh₀.gpio)
    (hother : ∀ other : CoreId, other ≠ cid → sh₁.imems.get other = sh₀.imems.get other)
    (hma : bioCoreMemAccess cid c₀ sh₀ = ma) :
    CoreObsExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc]
      [{ pc := c₀.pc, memAccess := ma, status := some .stepped }] := by
  refine ⟨CoreIoExec.single
    (by
      rw [hstep]
      exact ⟨rfl, rfl⟩)
    hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c₀ sh₀ clk
      (by
        rw [hstep]
        intro h
        cases h)
      (by
        rw [hstep]
        intro h
        cases h))
    (bioCoreGpioIrrel_of_noGpioAccess hng) hcomm hgpio hother,
    by simp [nonQuantumEnvs, bioCoreObsTrace, hstep, hma]⟩

/-! ## 3. Pure-Register (`x0..x15`, `x26`, `x27`) & Clean Datapath Helpers -/

/-- Pure (non-IO) register predicate: RV32E GPRs `x0..x15` plus scratch registers `x26`
(`gpioMask`) and `x27` (`eventMask`). -/
def isPureReg (r : Reg) : Bool :=
  r.toNat < 16 || r == .x26 || r == .x27

/-- Read a pure register (`x0..x15`, `x26`, `x27`) from `BioCoreState`. -/
def readPureReg (c : BioCoreState) (r : Reg) : BitVec 32 :=
  if r == .x26 then c.gpioMask
  else if r == .x27 then c.eventMask
  else c.regs.get r

/-- Write a pure register (`x1..x15`, `x26`, `x27`) into `BioCoreState`. -/
def writePureReg (c : BioCoreState) (r : Reg) (v : BitVec 32) : BioCoreState :=
  if r == .x26 then { c with gpioMask := v }
  else if r == .x27 then { c with eventMask := v }
  else { c with regs := c.regs.set r v }

theorem pure_rd_lt16_ne0 {rd : Reg} (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    (rd == .x0) = false ∧
    (∀ sh e, checkWriteBlock sh e rd = none) ∧
    (∀ c sh v, applyDeviceWrite c sh rd v = ({ c with regs := c.regs.set rd v }, sh)) := by
  cases rd with
  | x0 => exact absurd rfl hrd0
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    exact ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | _ => exact absurd hrd16 (by decide)

theorem pure_src_lt16 {r : Reg} (hr : r.toNat < 16) :
    fifoMaskOfReg r = 0#4 ∧ (some r == some .x30) = false ∧ ¬ (r.toNat ≥ 16) := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    exact ⟨rfl, rfl, by decide⟩
  | _ => exact absurd hr (by decide)

theorem pureReg_props {r : Reg} (hr : isPureReg r = true) :
    fifoMaskOfReg r = 0#4 ∧ (some r == some .x30) = false ∧
    (∀ sh e, checkWriteBlock sh e r = none) ∧
    (r ≠ .x0 → (r == .x0) = false ∧
      ∀ c sh v, applyDeviceWrite c sh r v = (writePureReg c r v, sh)) := by
  cases r with
  | x0 => exact ⟨rfl, rfl, fun _ _ => rfl, fun h => absurd rfl h⟩
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => ⟨rfl, fun _ _ _ => rfl⟩⟩
  | x26 | x27 =>
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => ⟨rfl, fun _ _ _ => rfl⟩⟩
  | _ => exact absurd hr (by decide)

theorem pc_next_back (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec
      ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  wnf_omega

theorem pc_jal_back (pc : BitVec 32) (imm : Int64) :
    BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32
          (Int64.ofBitVec (BitVec.zeroExtend 64 (pc &&& ~~~1#32)) + imm).toBitVec
          &&& ~~~1#32))).toBitVec &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
  rw [Int64.toBitVec_ofBitVec, Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
  wnf_bv

theorem pc_jalr_back (v : BitVec 32) (imm : Int64) :
    BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32
          (Int64.ofBitVec ((v + imm.toBitVec.setWidth 32 &&& ~~~1#32).zeroExtend 64)).toBitVec
          &&& ~~~1#32))).toBitVec &&& ~~~1#32 =
    (v + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
  rw [Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec]
  wnf_bv

theorem pc32_of_even_nat (pc : Nat) (heven : pc % 2 = 0) (hlt : pc < 2 ^ 32) :
    BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by wnf_omega

theorem bioGprVal_eq_get_lt16 (c : BioCoreState) (r : Reg) (hr : r.toNat < 16) :
    bioGprVal c (BitVec.ofNat 5 r.toNat) = c.regs.get r := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem popMaskedFifos_of_zero {sh : BioSharedState} {op : Operation}
    (h : archFifoRdMask op = 0#4) : popMaskedFifos sh (archFifoRdMask op) = sh := by
  rw [h]
  cases sh
  rfl

private theorem checkArchReadBlock_none_of {c : BioCoreState} {sh : BioSharedState}
    {op : Operation} (hfm : archFifoRdMask op = 0#4) (hev : archEventRd op = false) :
    checkArchReadBlock c sh op = none := by
  unfold checkArchReadBlock
  rw [hfm, hev]
  rfl

private theorem mem_loadInt_empty_none (addr : BitVec 32) (k : Nat) :
    Mem.loadInt (∅ : Mem 32) addr (k + 1) = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
  simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEffects_require_read (cid : CoreId) (shared : BioSharedState)
    (addr bytes : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (Kraken.require_access .require_read_access addr bytes ok) =
      evalBioEffects cid shared (ok ()) := by
  dsimp only [Kraken.require_access]
  split <;> rfl

private theorem evalBioEffects_require_write (cid : CoreId) (shared : BioSharedState)
    (addr bytes : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (Kraken.require_access .require_write_access addr bytes ok) =
      evalBioEffects cid shared (ok ()) := by
  dsimp only [Kraken.require_access]
  split <;> rfl

/-! ## 4. Uniform 1-Step `stepCoreCleanOp` Rules for Pure ALU, Memory, & Branches -/

/-- `LUI rd imm` (`rd ∈ x1..x15, x26, x27`). -/
theorem stepClean_lui (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd : isPureReg rd = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := imm.toBitVec.setWidth 32 <<< 12
    stepCoreCleanOp cid c sh e (.LUI rd imm) sz =
      ({ writePureReg c rd v with pc := nextPc }, sh, .stepped) := by
  have ⟨_, _, hcw, hwr⟩ := pureReg_props hrd
  have ⟨hb0, hdw⟩ := hwr hrd0
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of (op := .LUI rd imm) rfl rfl,
    popMaskedFifos_of_zero (op := .LUI rd imm) rfl]
  dsimp only [opArchRd, bioDestReg, archEvalRegs, opSrcRegs]
  rw [hb0]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
  rw [RegFile.get_set_same _ hrd0, pc_next_back, hcw]
  dsimp only
  rw [hdw, BitVec.signExtend_eq]

/-- `AUIPC rd imm` (`rd ∈ x1..x15`). -/
theorem stepClean_auipc (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := (c.pc &&& ~~~1#32) + (imm.toBitVec.setWidth 32 <<< 12)
    stepCoreCleanOp cid c sh e (.AUIPC rd imm) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  have hpcExt : (Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
      c.pc &&& ~~~1#32 := by wnf_omega
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of (op := .AUIPC rd imm) rfl rfl,
    popMaskedFifos_of_zero (op := .AUIPC rd imm) rfl]
  dsimp only [opArchRd, bioDestReg, archEvalRegs, opSrcRegs]
  rw [hrdBeq]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
  rw [RegFile.get_set_same _ hrd0, hpcExt, pc_next_back, hwb, hdw]
  simp only [BitVec.signExtend_eq]

/-- `ADDI rd rs imm` (`rd ∈ x1..x15, x26, x27`, `rs ∈ x0..x15, x26, x27`). -/
theorem stepClean_addi (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd rs : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd : isPureReg rd = true) (hrs : isPureReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := readPureReg c rs + imm.toBitVec.setWidth 32
    stepCoreCleanOp cid c sh e (.ADDI rd rs imm) sz =
      ({ writePureReg c rd v with pc := nextPc }, sh, .stepped) := by
  have ⟨_, _, hcw, hwr⟩ := pureReg_props hrd
  have ⟨hb0, hdw⟩ := hwr hrd0
  have ⟨hfm, hne30, _, _⟩ := pureReg_props hrs
  have hfmOp : archFifoRdMask (.ADDI rd rs imm) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm]
    rfl
  have hevOp : archEventRd (.ADDI rd rs imm) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne30]
    rfl
  have hget : (archEvalRegs cid c sh e (.ADDI rd rs imm)).get rs = readPureReg c rs := by
    cases rs with
    | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
    | x26 => rfl
    | x27 => rfl
    | _ => exact absurd hrs (by decide)
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp]
  dsimp only [opArchRd, bioDestReg]
  rw [hb0]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
  rw [hget, RegFile.get_set_same _ hrd0, pc_next_back, hcw]
  dsimp only
  rw [hdw]

/-- `ANDI rd rs imm` (`rd ∈ x1..x15`, `rs < 16`). -/
theorem stepClean_andi (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd rs : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := c.regs.get rs &&& imm.toBitVec.setWidth 32
    stepCoreCleanOp cid c sh e (.ANDI rd rs imm) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  have ⟨hfm, hne30, hge⟩ := pure_src_lt16 hrs16
  have hfmOp : archFifoRdMask (.ANDI rd rs imm) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm]
    rfl
  have hevOp : archEventRd (.ANDI rd rs imm) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne30]
    rfl
  have haev : archEvalRegs cid c sh e (.ANDI rd rs imm) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
  dsimp only [opArchRd, bioDestReg]
  rw [hrdBeq]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
  rw [BioRegs.toRegFile_get_lt16 _ hrs16, RegFile.get_set_same _ hrd0, pc_next_back, hwb, hdw]

/-- `SLTIU rd rs imm` (`rd ∈ x1..x15`, `rs < 16`). -/
theorem stepClean_sltiu (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd rs : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v : BitVec 32 := if (c.regs.get rs).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32
    stepCoreCleanOp cid c sh e (.SLTIU rd rs imm) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  have ⟨hfm, hne30, hge⟩ := pure_src_lt16 hrs16
  have hfmOp : archFifoRdMask (.SLTIU rd rs imm) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm]
    rfl
  have hevOp : archEventRd (.SLTIU rd rs imm) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne30]
    rfl
  have haev : archEvalRegs cid c sh e (.SLTIU rd rs imm) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
  dsimp only [opArchRd, bioDestReg]
  rw [hrdBeq]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
  rw [BioRegs.toRegFile_get_lt16 _ hrs16, RegFile.get_set_same _ hrd0, pc_next_back, hwb, hdw]
  rfl

/-- `SRLI` / `SLLI` (`rd ∈ x1..x15`, `rs < 16`, `shamt < 32`). -/
theorem stepClean_shift_imm (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (isLeft : Bool) (rd rs : Reg) (shamt sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs.toNat < 16) (hsh : shamt < 32) :
    let op : Operation := if isLeft then .SLLI rd rs shamt else .SRLI rd rs shamt
    let v : BitVec 32 := if isLeft then c.regs.get rs <<< shamt else c.regs.get rs >>> shamt
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e op sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  have ⟨hfm, hne30, hge⟩ := pure_src_lt16 hrs16
  cases isLeft with
  | true =>
    dsimp only
    simp only [↓reduceIte]
    have hfmOp : archFifoRdMask (.SLLI rd rs shamt) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [hfm]
      rfl
    have hevOp : archEventRd (.SLLI rd rs shamt) = false := by
      unfold archEventRd opSrcRegs
      dsimp only
      rw [hne30]
      rfl
    have haev : archEvalRegs cid c sh e (.SLLI rd rs shamt) = c.regs.toRegFile := by
      unfold archEvalRegs opSrcRegs
      dsimp only
      simp [hge]
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
    dsimp only [opArchRd, bioDestReg]
    rw [hrdBeq]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg,
      isFenceOp, Config.bits, Xlen.bits]
    rw [decide_eq_true hsh]
    simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, Option.map]
    rw [BioRegs.toRegFile_get_lt16 _ hrs16, RegFile.get_set_same _ hrd0, pc_next_back, hwb, hdw]
  | false =>
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfmOp : archFifoRdMask (.SRLI rd rs shamt) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [hfm]
      rfl
    have hevOp : archEventRd (.SRLI rd rs shamt) = false := by
      unfold archEventRd opSrcRegs
      dsimp only
      rw [hne30]
      rfl
    have haev : archEvalRegs cid c sh e (.SRLI rd rs shamt) = c.regs.toRegFile := by
      unfold archEvalRegs opSrcRegs
      dsimp only
      simp [hge]
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
    dsimp only [opArchRd, bioDestReg]
    rw [hrdBeq]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg,
      isFenceOp, Config.bits, Xlen.bits]
    rw [decide_eq_true hsh]
    simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, Option.map]
    rw [BioRegs.toRegFile_get_lt16 _ hrs16, RegFile.get_set_same _ hrd0, pc_next_back, hwb, hdw]
    rfl

/-- `ADD` / `SUB` (`rd ∈ x1..x15`, `r1, r2 < 16`). -/
theorem stepClean_add_sub (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (isAdd : Bool) (rd r1 r2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hr1 : r1.toNat < 16) (hr2 : r2.toNat < 16) :
    let op : Operation := if isAdd then .ADD rd r1 r2 else .SUB rd r1 r2
    let v : BitVec 32 := if isAdd then c.regs.get r1 + c.regs.get r2
      else c.regs.get r1 - c.regs.get r2
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e op sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  have ⟨hfm1, hne1, hge1⟩ := pure_src_lt16 hr1
  have ⟨hfm2, hne2, hge2⟩ := pure_src_lt16 hr2
  cases isAdd with
  | true =>
    dsimp only
    simp only [↓reduceIte]
    have hfmOp : archFifoRdMask (.ADD rd r1 r2) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [hfm1, hfm2]
      rfl
    have hevOp : archEventRd (.ADD rd r1 r2) = false := by
      unfold archEventRd opSrcRegs
      dsimp only
      rw [hne1, hne2]
      rfl
    have haev : archEvalRegs cid c sh e (.ADD rd r1 r2) = c.regs.toRegFile := by
      unfold archEvalRegs opSrcRegs
      dsimp only
      simp [hge1, hge2]
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
    dsimp only [opArchRd, bioDestReg]
    rw [hrdBeq]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg,
      evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
    rw [BioRegs.toRegFile_get_lt16 _ hr1, BioRegs.toRegFile_get_lt16 _ hr2,
      RegFile.get_set_same _ hrd0, pc_next_back, hwb, hdw]
  | false =>
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfmOp : archFifoRdMask (.SUB rd r1 r2) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [hfm1, hfm2]
      rfl
    have hevOp : archEventRd (.SUB rd r1 r2) = false := by
      unfold archEventRd opSrcRegs
      dsimp only
      rw [hne1, hne2]
      rfl
    have haev : archEvalRegs cid c sh e (.SUB rd r1 r2) = c.regs.toRegFile := by
      unfold archEvalRegs opSrcRegs
      dsimp only
      simp [hge1, hge2]
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
    dsimp only [opArchRd, bioDestReg]
    rw [hrdBeq]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg,
      evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
    rw [BioRegs.toRegFile_get_lt16 _ hr1, BioRegs.toRegFile_get_lt16 _ hr2,
      RegFile.get_set_same _ hrd0, pc_next_back, hwb, hdw]

/-- `LW rd, off(base)` (aligned local SRAM word read at word index `idx < 1024`). -/
theorem stepClean_lw (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd base : Reg) (off : Int64) (sz idx : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hb16 : base.toNat < 16)
    (hidx : idx < 1024)
    (haddr : c.regs.get base + off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * idx)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := (sh.imems.get cid).readWord (BitVec.ofNat 10 idx)
    stepCoreCleanOp cid c sh e (.LW rd ⟨base, off⟩) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  have ⟨hfm, hne30, hge⟩ := pure_src_lt16 hb16
  have hfmOp : archFifoRdMask (.LW rd ⟨base, off⟩) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm]
    rfl
  have hevOp : archEventRd (.LW rd ⟨base, off⟩) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne30]
    rfl
  have haev : archEvalRegs cid c sh e (.LW rd ⟨base, off⟩) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge]
  have hal : isAligned .W32 (BitVec.ofNat 32 (4 * idx)) = true := by
    unfold isAligned
    rw [show (BitVec.ofNat 32 (4 * idx)).extractLsb' 0 2 = 0#2 by wnf_omega]
    rfl
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hme : ∀ p, MemExpr.eval ⟨base, off⟩ c.regs.toRegFile p = BitVec.ofNat 32 (4 * idx) :=
    fun _ => by
      unfold MemExpr.eval
      rw [BioRegs.toRegFile_get_lt16 _ hb16]
      exact haddr
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
  dsimp only [opArchRd, bioDestReg]
  rw [hrdBeq]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.load,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, isFenceOp]
  rw [hme, hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects_require_read,
    mem_loadInt_empty_none, evalBioEffects, Option.map,
    show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    MachineData.setReg, BitVec.setWidth_eq, BitVec.signExtend_eq,
    bioReadWord32_local cid sh idx hidx]
  rw [RegFile.get_set_same _ hrd0, pc_next_back, hwb, hdw]

/-- `SW rs, off(base)` (aligned local SRAM word write at word index `idx < 1024`). -/
theorem stepClean_sw (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rs base : Reg) (off : Int64) (sz idx : Nat)
    (hrs16 : rs.toNat < 16) (hb16 : base.toNat < 16) (hidx : idx < 1024)
    (haddr : c.regs.get base + off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * idx)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 idx) (c.regs.get rs)
    stepCoreCleanOp cid c sh e (.SW rs ⟨base, off⟩) sz =
      ({ c with pc := nextPc }, { sh with imems := sh.imems.set cid im' }, .stepped) := by
  have ⟨hfm1, hne1, hge1⟩ := pure_src_lt16 hb16
  have ⟨hfm2, hne2, hge2⟩ := pure_src_lt16 hrs16
  have hfmOp : archFifoRdMask (.SW rs ⟨base, off⟩) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm1, hfm2]
    rfl
  have hevOp : archEventRd (.SW rs ⟨base, off⟩) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne1, hne2]
    rfl
  have haev : archEvalRegs cid c sh e (.SW rs ⟨base, off⟩) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge1, hge2]
  have hal : isAligned .W32 (BitVec.ofNat 32 (4 * idx)) = true := by
    unfold isAligned
    rw [show (BitVec.ofNat 32 (4 * idx)).extractLsb' 0 2 = 0#2 by wnf_omega]
    rfl
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hme : ∀ p, MemExpr.eval ⟨base, off⟩ c.regs.toRegFile p = BitVec.ofNat 32 (4 * idx) :=
    fun _ => by
      unfold MemExpr.eval
      rw [BioRegs.toRegFile_get_lt16 _ hb16]
      exact haddr
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
  dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
    MachineData.store, MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, isFenceOp]
  rw [hme, BioRegs.toRegFile_get_lt16 _ hrs16, hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects_require_write,
    mem_loadInt_empty_none, evalBioEffects,
    show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    BitVec.setWidth_eq, bioWriteWord32_local cid sh idx hidx, pc_next_back]

/-- `JAL rd imm` (`rd ∈ x0..x15`). -/
theorem stepClean_jal (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let tgtPc := ((c.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid c sh e (.JAL rd imm) sz =
      (if rd == .x0 then { c with pc := tgtPc }
       else { c with pc := tgtPc, regs := c.regs.set rd nextPc }, sh, .stepped) := by
  by_cases hrd0 : rd = .x0
  · subst hrd0
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none_of (op := .JAL .x0 imm) rfl rfl,
      popMaskedFifos_of_zero (op := .JAL .x0 imm) rfl]
    dsimp only [opArchRd, bioDestReg, archEvalRegs, opSrcRegs, execBioDatapathOp,
      Operation.interp, MachineData.setReg, ConstExpr.interp!, ConstExpr.evalBranchTarget,
      evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
    rw [pc_jal_back]
    rfl
  · have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
    have hlnk : (Int64.ofBitVec
        ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend
          64)).toBitVec.setWidth 32 =
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by wnf_omega
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none_of (op := .JAL rd imm) rfl rfl,
      popMaskedFifos_of_zero (op := .JAL rd imm) rfl]
    dsimp only [opArchRd, bioDestReg, archEvalRegs, opSrcRegs]
    rw [hrdBeq]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
    rw [RegFile.get_set_same _ hrd0, hlnk, pc_jal_back, hwb, hdw]

/-- `JALR x0 rs 0` (`rs < 16`). -/
theorem stepClean_jalr_x0 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs16 : rs.toNat < 16) :
    stepCoreCleanOp cid c sh e (.JALR .x0 rs (.int64 0)) sz =
      ({ c with pc := c.regs.get rs &&& ~~~1#32 }, sh, .stepped) := by
  have ⟨hfm, hne30, hge⟩ := pure_src_lt16 hrs16
  have hfmOp : archFifoRdMask (.JALR .x0 rs (.int64 0)) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm]
    rfl
  have hevOp : archEventRd (.JALR .x0 rs (.int64 0)) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne30]
    rfl
  have haev : archEvalRegs cid c sh e (.JALR .x0 rs (.int64 0)) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
  dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  rw [BioRegs.toRegFile_get_lt16 _ hrs16]
  have hjb := pc_jalr_back (c.regs.get rs) 0
  rw [show ((0 : Int64).toBitVec.setWidth 32) = 0#32 from rfl, BitVec.add_zero] at hjb ⊢
  exact congrArg (fun p => ({ c with pc := p }, sh, StepStatus.stepped)) hjb

/-- `BEQ r1 r2 imm` (`r1, r2 < 16`, both taken and not-taken). -/
theorem stepClean_beq (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (r1 r2 : Reg) (imm : Int64) (sz : Nat)
    (hr1 : r1.toNat < 16) (hr2 : r2.toNat < 16) :
    let pc32 := c.pc &&& ~~~1#32
    let nextPc := if c.regs.get r1 == c.regs.get r2 then
        (pc32 + imm.toBitVec.setWidth 32) &&& ~~~1#32
      else (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e (.BEQ r1 r2 (.int64 imm)) sz =
      ({ c with pc := nextPc }, sh, .stepped) := by
  have ⟨hfm1, hne1, hge1⟩ := pure_src_lt16 hr1
  have ⟨hfm2, hne2, hge2⟩ := pure_src_lt16 hr2
  have hfmOp : archFifoRdMask (.BEQ r1 r2 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm1, hfm2]
    rfl
  have hevOp : archEventRd (.BEQ r1 r2 (.int64 imm)) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne1, hne2]
    rfl
  have haev : archEvalRegs cid c sh e (.BEQ r1 r2 (.int64 imm)) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge1, hge2]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
  dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget,
    Config.bits, Xlen.bits, isFenceOp, evalBioEffects, Option.map]
  rw [BioRegs.toRegFile_get_lt16 _ hr1, BioRegs.toRegFile_get_lt16 _ hr2]
  by_cases hEq : c.regs.get r1 = c.regs.get r2
  · have hbt : (c.regs.get r1 == c.regs.get r2) = true := beq_iff_eq.mpr hEq
    simp only [hbt, ↓reduceIte, evalBioEffects, pc_jal_back]
  · have hbf : (c.regs.get r1 == c.regs.get r2) = false := beq_false_of_ne hEq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, evalBioEffects, pc_next_back]

/-- `BNE r1 r2 imm` (`r1, r2 < 16`, both taken and not-taken). -/
theorem stepClean_bne (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (r1 r2 : Reg) (imm : Int64) (sz : Nat)
    (hr1 : r1.toNat < 16) (hr2 : r2.toNat < 16) :
    let pc32 := c.pc &&& ~~~1#32
    let nextPc := if c.regs.get r1 != c.regs.get r2 then
        (pc32 + imm.toBitVec.setWidth 32) &&& ~~~1#32
      else (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e (.BNE r1 r2 (.int64 imm)) sz =
      ({ c with pc := nextPc }, sh, .stepped) := by
  have ⟨hfm1, hne1, hge1⟩ := pure_src_lt16 hr1
  have ⟨hfm2, hne2, hge2⟩ := pure_src_lt16 hr2
  have hfmOp : archFifoRdMask (.BNE r1 r2 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm1, hfm2]
    rfl
  have hevOp : archEventRd (.BNE r1 r2 (.int64 imm)) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne1, hne2]
    rfl
  have haev : archEvalRegs cid c sh e (.BNE r1 r2 (.int64 imm)) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge1, hge2]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfmOp hevOp, popMaskedFifos_of_zero hfmOp, haev]
  dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget,
    Config.bits, Xlen.bits, isFenceOp, evalBioEffects, Option.map]
  rw [BioRegs.toRegFile_get_lt16 _ hr1, BioRegs.toRegFile_get_lt16 _ hr2]
  by_cases hNe : c.regs.get r1 ≠ c.regs.get r2
  · have hbt : (c.regs.get r1 != c.regs.get r2) = true := bne_iff_ne.mpr hNe
    simp only [hbt, ↓reduceIte, evalBioEffects, pc_jal_back]
  · have hEq : c.regs.get r1 = c.regs.get r2 := Classical.not_not.mp hNe
    have hbf : (c.regs.get r1 != c.regs.get r2) = false := by simp [hEq]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, evalBioEffects, pc_next_back]

/-! ## 5. Compressed `c.mv` BIO Blocking Rules (`fifoPop`, `fifoPush`, `evWait`) -/

/-- Blocking lemma for compressed `c.mv rd, x(16+fid)` when FIFO `fid` is empty. -/
theorem stepCore_cmv_fifoPop_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 (fifoReg fid))
    (hempty : (sh.fifos.get fid).entries = []) :
    stepCore cid c sh env = (c, sh, .blocked (.fifoEmpty fid)) := by
  have he : (sh.fifos.get fid).readable = false := by simp [BioFifo.readable, hempty]
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  unfold stepCoreCleanOp checkArchReadBlock
  have hfe : firstEmptyFifo sh (archFifoRdMask (.ADD rd .x0 (fifoReg fid))) = some fid := by
    rcases coreId_cases4 fid with rfl | rfl | rfl | rfl <;>
      simp [archFifoRdMask, opSrcRegs, fifoReg, fifoMaskOfReg, firstEmptyFifo, he]
  rw [hfe]

/-- Blocking lemma for compressed `c.mv x(16+fid), rs` when FIFO `fid` is full. -/
theorem stepCore_cmv_fifoPush_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : rs.toNat < 16) (hfull : (sh.fifos.get fid).writable = false) :
    stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid)) := by
  have ⟨hfm, hne30, hge⟩ := pure_src_lt16 hrs
  have ham : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm]
    rfl
  have hev : archEventRd (.ADD (fifoReg fid) .x0 rs) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne30]
    rfl
  have haev : archEvalRegs cid c sh env (.ADD (fifoReg fid) .x0 rs) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge]
  have hvol : archHasSideEffectOrVolatileRead (.ADD (fifoReg fid) .x0 rs) = false := by
    cases rs <;> first | exact absurd hrs (by decide) | rfl
  have hfp : ∀ (rd : Reg), rd = fifoReg fid → rd ≠ .x0 → (rd == .x0) = false →
      checkWriteBlock sh env rd = some (.fifoFull fid) →
      stepCoreCleanOp cid c sh env (.ADD rd .x0 rs) d.size =
        (c, sh, .blocked (.fifoFull fid)) := by
    intro rd hrd hrd0 hbeq hcw
    subst hrd
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none_of ham hev, popMaskedFifos_of_zero ham, haev]
    dsimp only [opArchRd, bioDestReg]
    rw [hbeq]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      MachineData.setReg, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
    rw [RegFile.get_set_same _ hrd0, hcw]
    simp only [hvol, Bool.false_eq_true, ↓reduceIte]
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
  · exact hfp .x16 rfl (by decide) rfl (by simp [checkWriteBlock, hfull])
  · exact hfp .x17 rfl (by decide) rfl (by simp [checkWriteBlock, hfull])
  · exact hfp .x18 rfl (by decide) rfl (by simp [checkWriteBlock, hfull])
  · exact hfp .x19 rfl (by decide) rfl (by simp [checkWriteBlock, hfull])

/-- Blocking lemma for compressed `c.mv rd, x30` when `eventMask ≠ 0` and no bit matches. -/
theorem stepCore_cmv_evWait_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore cid c sh env = (c, sh, .blocked .event) := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  unfold stepCoreCleanOp checkArchReadBlock
  rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
    show firstEmptyFifo sh 0#4 = none from rfl,
    show archEventRd (.ADD rd .x0 .x30) = true from rfl]
  simp [hm, he]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
