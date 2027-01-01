/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.ProtocolSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Per-Instruction `BioIsa.stepCore` & `CoreObsExec` Rules (`MlKemSplit4.StepRules`)

Shared 1-step `BioIsa.stepCore` soundness and `(pc, memAccess, status)` observation-trace rules
used by `MlKemSplit4.CoreLift`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Local IMEM Fetch/Read/Write & Secret-SRAM Framing -/

private theorem bv10_ofNat_ne {a b : Nat} (hne : a ≠ b) (ha : a < 1024) (hb : b < 1024) :
    BitVec.ofNat 10 a ≠ BitVec.ofNat 10 b := fun h => by
  have hn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
  omega

private theorem routeAddr_local_at (sh : BioSharedState) (idx : Nat) (hidx : idx < 1024) :
    routeAddr sh.filter (BitVec.ofNat 32 (4 * idx)) = .localRam (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have h1 : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 idx := by
    wnf_omega
  unfold routeAddr
  dsimp only
  rw [htop]
  simp only [beq_self_eq_true, ↓reduceIte, h1]

/-- Exact read of an aligned local SRAM/IMEM word at byte address `4 * idx` (`idx < 1024`). -/
theorem bioReadWord32_local_at (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
  simp only [bioReadWord32, routeAddr_local_at sh idx hidx]

private theorem mergeWordMask_allOnes (old v : BitVec 32) :
    mergeWordMask old v 0b1111#4 = v := by
  unfold mergeWordMask
  simp only [show (0b1111#4 : BitVec 4).getLsbD 0 = true by decide,
    show (0b1111#4 : BitVec 4).getLsbD 1 = true by decide,
    show (0b1111#4 : BitVec 4).getLsbD 2 = true by decide,
    show (0b1111#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte]
  wnf_bv

/-- Exact write of an aligned local SRAM word at byte address `4 * idx` (`idx < 1024`). -/
theorem bioWriteWord32_local_at (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) (v : BitVec 32) :
    let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 idx) v
    bioWriteWord32 cid sh (BitVec.ofNat 32 (4 * idx)) v =
      { sh with imems := sh.imems.set cid im' } := by
  simp [bioWriteWord32, bioWriteMasked, routeAddr_local_at sh idx hidx,
    WordMem.writeMasked, mergeWordMask_allOnes]

/-- Exact 16-bit halfword read at even local address `off` (`off % 2 = 0`, `off + 2 ≤ 4096`). -/
theorem bioReadHalf_local_at (cid : CoreId) (sh : BioSharedState) (off : Nat)
    (heven : off % 2 = 0) (hlt : off + 2 ≤ 4096) :
    bioReadHalf cid sh (BitVec.ofNat 32 off) =
      let w := (sh.imems.get cid).readWord (BitVec.ofNat 10 (off / 4))
      if (off / 2) % 2 == 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16 := by
  have hwEq : bioReadWord32 cid sh (BitVec.ofNat 32 off) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 (off / 4)) := by
    rw [← bioReadWord32_local_at cid sh (off / 4) (by omega)]
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 off &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * (off / 4)) &&& ~~~3#32 by wnf_omega]
  have hb1 : (BitVec.ofNat 32 off).getLsbD 1 = ((off / 2) % 2 == 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.testBit_eq_decide_div_mod_eq]
    by_cases hodd : (off / 2) % 2 = 1 <;> simp [hodd] <;> omega
  unfold bioReadHalf
  rw [hwEq, hb1]

theorem bioReadHalf_of_imem {cid : CoreId} {img : BioCryptoImage} {sh : BioSharedState}
    (him : ImemMatchesBioImg img (sh.imems.get cid)) (hfit : img.imageBytes ≤ 4096)
    (hdiv : img.imageBytes % 4 = 0) {off : Nat} (heven : off % 2 = 0)
    (hbd : off + 2 ≤ img.imageBytes) :
    bioReadHalf cid sh (BitVec.ofNat 32 off) = bioImgHalfAt img off := by
  rw [bioReadHalf_local_at cid sh off heven (by omega), him (off / 4) (by omega)]
  rfl

theorem bioFetchHalf_of_imem {cid : CoreId} {img : BioCryptoImage} {sh : BioSharedState}
    (him : ImemMatchesBioImg img (sh.imems.get cid)) (hfit : img.imageBytes ≤ 4096)
    (hdiv : img.imageBytes % 4 = 0) {off : Nat} (heven : off % 2 = 0)
    (hbd : off + 2 ≤ img.imageBytes) :
    bioFetchHalf cid sh (BitVec.ofNat 32 off) = bioImgHalfAt img off :=
  bioReadHalf_of_imem him hfit hdiv heven hbd

theorem bioFetchWord32_of_imem {cid : CoreId} {img : BioCryptoImage} {sh : BioSharedState}
    (him : ImemMatchesBioImg img (sh.imems.get cid)) (hfit : img.imageBytes ≤ 4096)
    (hdiv : img.imageBytes % 4 = 0) {off : Nat} (heven : off % 2 = 0)
    (hbd : off + 4 ≤ img.imageBytes) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 off) = bioImgWord32At img off := by
  unfold bioFetchWord32 bioImgWord32At
  rw [bioReadHalf_of_imem him hfit hdiv heven (by omega),
    show BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) from by wnf_omega,
    bioReadHalf_of_imem him hfit hdiv (by omega) hbd]

theorem imemMatchesBioImg_writeWord_stack {img : BioCryptoImage} {im : Imem}
    (him : ImemMatchesBioImg img im) (hfit : img.imageBytes ≤ 4096)
    {widx : Nat} (hge : img.imageBytes / 4 ≤ widx) (hlt : widx < 1024) (v : BitVec 32) :
    ImemMatchesBioImg img (im.writeWord (BitVec.ofNat 10 widx) v) := fun k hk => by
  rw [WordMem.readWord_writeWord_ne _ (bv10_ofNat_ne (by omega) hlt (by omega))]
  exact him k hk

theorem imem_readWord_writeWord_secret_frame (im : Imem) {widx w : Nat}
    (hlt : widx < w) (hw : w < 1024) (v : BitVec 32) :
    (im.writeWord (BitVec.ofNat 10 widx) v).readWord (BitVec.ofNat 10 w) =
      im.readWord (BitVec.ofNat 10 w) :=
  WordMem.readWord_writeWord_ne im (bv10_ofNat_ne (by omega) (by omega) hw) v

/-! ## 2. `CoreObsExec` (`CoreIoExec` + Exact `(pc, memAccess, status)` `BioObsStep`) -/

/-- Strengthened per-core execution judgment bundling `CoreIoExec` with exact `bioCoreObsTrace`. -/
structure CoreObsExec (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) (obs : List BioObsStep) : Prop where
  io : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs
  obs_eq : bioCoreObsTrace cid c₀ sh₀ (nonQuantumEnvs clks) = obs

theorem bioCoreObsTrace_append (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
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
    {sh₀ sh₁ sh₂ : BioSharedState} {clks₁ clks₂ : List (BitVec 30)}
    {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    {obs₁ obs₂ : List BioObsStep}
    (h₁ : CoreObsExec cid c₀ sh₀ clks₁ c₁ sh₁ ops₁ pcs₁ obs₁)
    (h₂ : CoreObsExec cid c₁ sh₁ clks₂ c₂ sh₂ ops₂ pcs₂ obs₂) :
    CoreObsExec cid c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂)
      (obs₁ ++ obs₂) := by
  refine ⟨h₁.io.trans h₂.io, ?_⟩
  have hnq : nonQuantumEnvs (clks₁ ++ clks₂) = nonQuantumEnvs clks₁ ++ nonQuantumEnvs clks₂ := by
    simp [nonQuantumEnvs]
  have happ := bioCoreObsTrace_append cid c₀ sh₀ (nonQuantumEnvs clks₁) (nonQuantumEnvs clks₂)
  rw [h₁.io.run_eq] at happ
  rw [hnq, happ, h₁.obs_eq, h₂.obs_eq]

/-- Clean `NoGpioAccess` predicate directly on a decoded BIO instruction `d`. -/
def decNoGpio (d : DecodedBioInstr) : Bool :=
  decide (d.raddr1 ≠ .x21) && decide (d.raddr2 ≠ .x21) &&
  match d.rd with
  | none => true
  | some rd =>
    decide (rd ≠ .x21) && decide (rd ≠ .x22) && decide (rd ≠ .x23) &&
    decide (rd ≠ .x24) && decide (rd ≠ .x25)

theorem noGpio_of_dec {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : decNoGpio d = true) : NoGpioAccess cid c sh := by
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

theorem bioCoreObsTrace_single_eq {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {st : StepStatus} (clk : BitVec 30)
    (hstep : stepCore cid c₀ sh₀ { quantum := false, clkCount := clk } = (c₁, sh₁, st))
    {ma : Option (Bool × BitVec 32 × Nat)} (hma : bioCoreMemAccess cid c₀ sh₀ = ma) :
    bioCoreObsTrace cid c₀ sh₀ (nonQuantumEnvs [clk]) =
      [{ pc := c₀.pc, memAccess := ma, status := some st }] := by
  simp [nonQuantumEnvs, bioCoreObsTrace, hstep, hma]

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
      [{ pc := c₀.pc, memAccess := ma, status := some .stepped }] :=
  ⟨CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c₀ sh₀ clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess hng) hcomm hgpio hother,
    bioCoreObsTrace_single_eq clk (hstep _) hma⟩

/-! ## 3. Clean 1-Step `stepCoreCleanOp` Primitives -/

theorem mem_loadInt_empty_none (addr : BitVec 32) (k : Nat) :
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

theorem bioGprVal_eq_get_lt16 (c : BioCoreState) (r : Reg) (hr : r.toNat < 16) :
    bioGprVal c (BitVec.ofNat 5 r.toNat) = c.regs.get r := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

theorem pc_next_back (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec
      ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by wnf_omega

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

theorem pc_add_sz_even (pc sz : Nat) (heven : pc % 2 = 0) (hsz : sz % 2 = 0)
    (hlt : pc + sz < 2 ^ 32) :
    ((BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32) =
      BitVec.ofNat 32 ((pc + sz) % 2 ^ 32) := by wnf_omega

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

private theorem arch_pure_of_srcs {cid c sh e op}
    (h1 : ∀ r, (opSrcRegs op).1 = some r → r.toNat < 16)
    (h2 : ∀ r, (opSrcRegs op).2 = some r → r.toNat < 16) :
    checkArchReadBlock c sh op = none ∧
    popMaskedFifos sh (archFifoRdMask op) = sh ∧
    archEvalRegs cid c sh e op = c.regs.toRegFile := by
  have hall : archFifoRdMask op = 0#4 ∧ archEventRd op = false ∧
      archEvalRegs cid c sh e op = c.regs.toRegFile := by
    unfold archFifoRdMask archEventRd archEvalRegs
    rcases hs : opSrcRegs op with ⟨o1, o2⟩
    cases o1 with
    | none =>
      cases o2 with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some r2 =>
        have p2 := pure_src_lt16 (h2 r2 (by rw [hs]))
        simp [p2.1, p2.2.1, p2.2.2]
    | some r1 =>
      have p1 := pure_src_lt16 (h1 r1 (by rw [hs]))
      cases o2 with
      | none => simp [p1.1, p1.2.1, p1.2.2]
      | some r2 =>
        have p2 := pure_src_lt16 (h2 r2 (by rw [hs]))
        simp [p1.1, p1.2.1, p1.2.2, p2.1, p2.2.1, p2.2.2]
  exact ⟨by unfold checkArchReadBlock; rw [hall.1, hall.2.1]; rfl,
    by rw [hall.1]; cases sh; rfl, hall.2.2⟩

/-- Generic 1-step `c.mv` / `addi` device write rule for `x27`/`x28`/`x29`. -/
theorem stepCoreCleanOp_mv_devWr (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (dst rs : Reg) (sz : Nat) (isCmv : Bool)
    (hdst : dst = .x27 ∨ dst = .x28 ∨ dst = .x29) (hrs : rs.toNat < 16) :
    let op : Operation := if isCmv then .ADD dst .x0 rs else .ADDI dst rs (.int64 0)
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := c.regs.get rs
    stepCoreCleanOp cid c sh e op sz =
      match dst with
      | .x27 => ({ c with pc := nextPc, eventMask := v }, sh, .stepped)
      | .x28 => ({ c with pc := nextPc },
          { sh with eventBits := sh.eventBits ||| v.extractLsb' 0 24 }, .stepped)
      | .x29 => ({ c with pc := nextPc },
          { sh with eventBits := sh.eventBits &&& ~~~(v.extractLsb' 0 24) }, .stepped)
      | _ => (c, sh, .stepped) := by
  cases isCmv with
  | true =>
    rcases hdst with rfl | rfl | rfl <;> (
      dsimp only
      simp only [↓reduceIte]
      obtain ⟨hrb, hpop, haev⟩ := arch_pure_of_srcs (cid := cid) (c := c) (sh := sh) (e := e)
        (op := .ADD _ .x0 rs) (by rintro _ ⟨⟩; decide) (by rintro _ ⟨⟩; exact hrs)
      unfold stepCoreCleanOp
      rw [hrb, hpop, haev]
      dsimp only [opArchRd, bioDestReg, checkWriteBlock, applyDeviceWrite, execBioDatapathOp,
        Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
      simp only [show (Reg.x27 == .x0) = false from rfl, show (Reg.x28 == .x0) = false from rfl,
        show (Reg.x29 == .x0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.map]
      rw [RegFile.get_set_same _ (by decide), show c.regs.toRegFile.get .x0 = 0#32 from rfl,
        BitVec.zero_add, BioRegs.toRegFile_get_lt16 _ hrs, pc_next_back])
  | false =>
    rcases hdst with rfl | rfl | rfl <;>
      exact stepCoreCleanOp_mv_deviceWrite cid c sh e _ rs sz (by decide) rfl hrs

/-- Generic 1-step `c.mv rd, x30` (`ADD rd .x0 .x30`) event-wait rule (ready case). -/
theorem stepCoreCleanOp_cmv_evWait_ok (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (e : BioCoreEnv) (rd : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e (.ADD rd .x0 .x30) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := by
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show firstEmptyFifo sh 0#4 = none from rfl,
      show archEventRd (.ADD rd .x0 .x30) = true from rfl]
    rcases hready with h0 | hne
    · simp [h0]
    · simp [beq_false_of_ne hne]
  have hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 .x30)) = sh := by
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl]
    cases sh
    rfl
  unfold stepCoreCleanOp
  rw [hrb, hpop, show archEvalRegs cid c sh e (.ADD rd .x0 .x30) =
    c.regs.toRegFile.set .x30 sh.aggregatedEvents from rfl]
  dsimp only [opArchRd, bioDestReg]
  rw [hrdBeq]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, evalBioEffects,
    isFenceOp, Config.bits, Xlen.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
  rw [RegFile.get_set_same _ hrd0, RegFile.get_set_of_ne _ (by decide : Reg.x30 ≠ .x0),
    RegFile.get_set_same _ (by decide : Reg.x30 ≠ .x0),
    show c.regs.toRegFile.get .x0 = 0#32 from rfl, BitVec.zero_add, pc_next_back, hwb, hdw]

/-- Generic 1-step `c.mv rd, x30` (`ADD rd .x0 .x30`) event-wait blocking lemma. -/
theorem stepCoreCleanOp_cmv_evWait_blocked (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (e : BioCoreEnv) (rd : Reg) (sz : Nat)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCoreCleanOp cid c sh e (.ADD rd .x0 .x30) sz = (c, sh, .blocked .event) := by
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = some .event := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show firstEmptyFifo sh 0#4 = none from rfl,
      show archEventRd (.ADD rd .x0 .x30) = true from rfl]
    simp [hm, he]
  unfold stepCoreCleanOp
  rw [hrb]

private theorem stepCoreCleanOp_pure_rd {cid c sh e op sz rd v nextPc}
    (h1 : ∀ r, (opSrcRegs op).1 = some r → r.toNat < 16)
    (h2 : ∀ r, (opSrcRegs op).2 = some r → r.toNat < 16)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hord : opArchRd op = some rd)
    (hex : execBioDatapathOp cid sh c.regs.toRegFile (c.pc &&& ~~~1#32) op sz (some rd) =
      some (nextPc, some v, sh)) :
    stepCoreCleanOp cid c sh e op sz = ({ c with pc := nextPc, regs := c.regs.set rd v }, sh,
      .stepped) := by
  have ⟨_, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  obtain ⟨hrb, hpop, haev⟩ := arch_pure_of_srcs (cid := cid) (c := c) (sh := sh) (e := e)
    (op := op) h1 h2
  unfold stepCoreCleanOp
  rw [hrb, hpop, haev, hord]
  dsimp only
  rw [hex]
  dsimp only
  rw [hwb]
  dsimp only
  rw [hdw]

/-- Generic 1-step local `LW rd, off(base)` rule. -/
theorem stepCoreCleanOp_lw_local (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd base : Reg) (off : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hb16 : base.toNat < 16)
    (hal : isAligned .W32 (c.regs.get base + off.toBitVec.setWidth 32) = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := bioReadWord32 cid sh (c.regs.get base + off.toBitVec.setWidth 32)
    stepCoreCleanOp cid c sh e (.LW rd ⟨base, off⟩) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have hrdBeq := (pure_rd_lt16_ne0 hrd0 hrd16).1
  refine stepCoreCleanOp_pure_rd (by rintro _ ⟨⟩; exact hb16) (by rintro _ h; cases h) hrd0 hrd16
    (by dsimp only [opArchRd, bioDestReg]; rw [hrdBeq]; rfl) ?_
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hme : ∀ p, MemExpr.eval ⟨base, off⟩ c.regs.toRegFile p =
      c.regs.get base + off.toBitVec.setWidth 32 := fun _ => by
    unfold MemExpr.eval
    rw [BioRegs.toRegFile_get_lt16 _ hb16]
    rfl
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.load,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, isFenceOp]
  rw [hme, hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects_require_read,
    mem_loadInt_empty_none, evalBioEffects, Option.map,
    show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    ofBytes_toBytes_32, MachineData.setReg, BitVec.setWidth_eq, BitVec.signExtend_eq,
    RegFile.get_set_same _ hrd0, pc_next_back]

/-- Generic 1-step local `LHU rd, off(base)` rule. -/
theorem stepCoreCleanOp_lhu_local (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd base : Reg) (off : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hb16 : base.toNat < 16)
    (hal : isAligned .W16 (c.regs.get base + off.toBitVec.setWidth 32) = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := (bioReadHalf cid sh (c.regs.get base + off.toBitVec.setWidth 32)).zeroExtend 32
    stepCoreCleanOp cid c sh e (.LHU rd ⟨base, off⟩) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have hrdBeq := (pure_rd_lt16_ne0 hrd0 hrd16).1
  refine stepCoreCleanOp_pure_rd (by rintro _ ⟨⟩; exact hb16) (by rintro _ h; cases h) hrd0 hrd16
    (by dsimp only [opArchRd, bioDestReg]; rw [hrdBeq]; rfl) ?_
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hme : ∀ p, MemExpr.eval ⟨base, off⟩ c.regs.toRegFile p =
      c.regs.get base + off.toBitVec.setWidth 32 := fun _ => by
    unfold MemExpr.eval
    rw [BioRegs.toRegFile_get_lt16 _ hb16]
    rfl
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.load,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, isFenceOp]
  rw [hme, hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects_require_read,
    mem_loadInt_empty_none, evalBioEffects, Option.map,
    show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
    ofBytes_toBytes_16, MachineData.setReg, RegFile.get_set_same _ hrd0, pc_next_back]
  have hz : ∀ h : BitVec 16, ((h.zeroExtend 32).setWidth 16).zeroExtend 32 = h.zeroExtend 32 :=
    fun _ => by wnf_bv
  rw [hz]

/-- Generic 1-step local `SW rs, off(base)` rule. -/
theorem stepCoreCleanOp_sw_local (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rs base : Reg) (off : Int64) (sz : Nat)
    (hrs16 : rs.toNat < 16) (hb16 : base.toNat < 16)
    (widx : Nat) (hwlt : widx < 1024)
    (haddr : c.regs.get base + off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * widx)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 widx) (c.regs.get rs)
    stepCoreCleanOp cid c sh e (.SW rs ⟨base, off⟩) sz =
      ({ c with pc := nextPc }, { sh with imems := sh.imems.set cid im' }, .stepped) := by
  obtain ⟨hrb, hpop, haev⟩ := arch_pure_of_srcs (cid := cid) (c := c) (sh := sh) (e := e)
    (op := .SW rs ⟨base, off⟩)
    (by rintro _ ⟨⟩; first | exact hb16 | exact hrs16)
    (by rintro _ ⟨⟩; first | exact hrs16 | exact hb16)
  have hal : isAligned .W32 (BitVec.ofNat 32 (4 * widx)) = true := by
    unfold isAligned
    rw [show (BitVec.ofNat 32 (4 * widx)).extractLsb' 0 2 = 0#2 by wnf_omega]
    rfl
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hme : ∀ p, MemExpr.eval ⟨base, off⟩ c.regs.toRegFile p = BitVec.ofNat 32 (4 * widx) :=
    fun _ => by unfold MemExpr.eval; rw [BioRegs.toRegFile_get_lt16 _ hb16]; exact haddr
  unfold stepCoreCleanOp
  rw [hrb, hpop, haev]
  dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
    MachineData.store, MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, isFenceOp]
  rw [hme, BioRegs.toRegFile_get_lt16 _ hrs16, hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects_require_write,
    mem_loadInt_empty_none, evalBioEffects, Int.toBytes_length,
    show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    ofBytes_toBytes_32, BitVec.setWidth_eq, bioWriteWord32_local_at cid sh widx hwlt, pc_next_back]

/-- Generic 1-step `LUI rd, imm` rule (`rd ∈ x1..x15`). -/
theorem stepCoreCleanOp_lui (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e (.LUI rd imm) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd (imm.toBitVec.setWidth 32 <<< 12) },
       sh, .stepped) := by
  have hrdBeq := (pure_rd_lt16_ne0 hrd0 hrd16).1
  refine stepCoreCleanOp_pure_rd (by rintro _ h; cases h) (by rintro _ h; cases h) hrd0 hrd16
    (by dsimp only [opArchRd, bioDestReg]; rw [hrdBeq]; rfl) ?_
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map, RegFile.get_set_same _ hrd0,
    pc_next_back, BitVec.signExtend_eq]

/-- Generic 1-step `AUIPC rd, imm` rule (`rd ∈ x1..x15`). -/
theorem stepCoreCleanOp_auipc (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := (c.pc &&& ~~~1#32) + (imm.toBitVec.setWidth 32 <<< 12)
    stepCoreCleanOp cid c sh e (.AUIPC rd imm) sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have hrdBeq := (pure_rd_lt16_ne0 hrd0 hrd16).1
  refine stepCoreCleanOp_pure_rd (by rintro _ h; cases h) (by rintro _ h; cases h) hrd0 hrd16
    (by dsimp only [opArchRd, bioDestReg]; rw [hrdBeq]; rfl) ?_
  have hpcExt : (Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
      c.pc &&& ~~~1#32 := by wnf_omega
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map, RegFile.get_set_same _ hrd0,
    hpcExt, pc_next_back, BitVec.signExtend_eq]

/-- Generic 1-step immediate ALU (`ADDI`/`ANDI`/`XORI`) rule (`rd ∈ x1..x15`, `rs < 16`). -/
theorem stepCoreCleanOp_imm_alu (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (kind : Fin 3) (rd rs : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs.toNat < 16) :
    let op : Operation := match kind.val with
      | 0 => .ADDI rd rs imm | 1 => .ANDI rd rs imm | _ => .XORI rd rs imm
    let v : BitVec 32 := match kind.val with
      | 0 => c.regs.get rs + imm.toBitVec.setWidth 32
      | 1 => c.regs.get rs &&& imm.toBitVec.setWidth 32
      | _ => c.regs.get rs ^^^ imm.toBitVec.setWidth 32
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e op sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have hrdBeq := (pure_rd_lt16_ne0 hrd0 hrd16).1
  rcases kind with ⟨k, hk⟩
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> (
    simp only []
    refine stepCoreCleanOp_pure_rd (by rintro _ ⟨⟩; exact hrs16) (by rintro _ h; cases h) hrd0
      hrd16 (by dsimp only [opArchRd, bioDestReg]; rw [hrdBeq]; rfl) ?_
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
      evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map, BioRegs.toRegFile_get_lt16 _ hrs16,
      RegFile.get_set_same _ hrd0, pc_next_back])

/-- Generic 1-step immediate shift (`SLLI`/`SRLI`) rule (`rd ∈ x1..x15`, `rs < 16`, `sh < 32`). -/
theorem stepCoreCleanOp_imm_shift (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (isLeft : Bool) (rd rs : Reg) (shamt : Nat) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs.toNat < 16) (hsh : shamt < 32) :
    let op : Operation := if isLeft then .SLLI rd rs shamt else .SRLI rd rs shamt
    let v : BitVec 32 := if isLeft then c.regs.get rs <<< shamt else c.regs.get rs >>> shamt
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e op sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have hrdBeq := (pure_rd_lt16_ne0 hrd0 hrd16).1
  cases isLeft <;> (
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine stepCoreCleanOp_pure_rd (by rintro _ ⟨⟩; exact hrs16) (by rintro _ h; cases h) hrd0
      hrd16 (by dsimp only [opArchRd, bioDestReg]; rw [hrdBeq]; rfl) ?_
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg,
      isFenceOp, Config.bits, Xlen.bits]
    rw [decide_eq_true hsh]
    simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, Option.map,
      BioRegs.toRegFile_get_lt16 _ hrs16, RegFile.get_set_same _ hrd0, pc_next_back]
    try rfl)

/-- Generic 1-step register ALU (`ADD`/`SLL`) rule (`rd ∈ x1..x15`, `r1, r2 < 16`). -/
theorem stepCoreCleanOp_reg_alu (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (isAdd : Bool) (rd r1 r2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hr1 : r1.toNat < 16) (hr2 : r2.toNat < 16) :
    let op : Operation := if isAdd then .ADD rd r1 r2 else .SLL rd r1 r2
    let v : BitVec 32 := if isAdd then c.regs.get r1 + c.regs.get r2
      else c.regs.get r1 <<< ((c.regs.get r2).toNat % 32)
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh e op sz =
      ({ c with pc := nextPc, regs := c.regs.set rd v }, sh, .stepped) := by
  have hrdBeq := (pure_rd_lt16_ne0 hrd0 hrd16).1
  cases isAdd <;> (
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine stepCoreCleanOp_pure_rd (by rintro _ ⟨⟩; exact hr1) (by rintro _ ⟨⟩; exact hr2) hrd0
      hrd16 (by dsimp only [opArchRd, bioDestReg]; rw [hrdBeq]; rfl) ?_
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg,
      evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map,
      BioRegs.toRegFile_get_lt16 _ hr1, BioRegs.toRegFile_get_lt16 _ hr2,
      RegFile.get_set_same _ hrd0, pc_next_back])

/-- Generic 1-step `JAL rd, imm` rule (`rd < 16`). -/
theorem stepCoreCleanOp_jal (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let tgtPc := ((c.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid c sh e (.JAL rd imm) sz =
      (if rd == .x0 then { c with pc := tgtPc }
       else { c with pc := tgtPc, regs := c.regs.set rd nextPc }, sh, .stepped) := by
  obtain ⟨hrb, hpop, haev⟩ := arch_pure_of_srcs (cid := cid) (c := c) (sh := sh) (e := e)
    (op := .JAL rd imm) (by rintro _ h; cases h) (by rintro _ h; cases h)
  by_cases hrd0 : rd = .x0
  · subst hrd0
    unfold stepCoreCleanOp
    rw [hrb, hpop, haev]
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, MachineData.setReg,
      ConstExpr.interp!, ConstExpr.evalBranchTarget, evalBioEffects, isFenceOp, Config.bits,
      Xlen.bits]
    rw [pc_jal_back]
    rfl
  · have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
    have hlnk : (Int64.ofBitVec
        ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend
          64)).toBitVec.setWidth 32 =
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by wnf_omega
    unfold stepCoreCleanOp
    rw [hrb, hpop, haev]
    dsimp only [opArchRd, bioDestReg]
    rw [hrdBeq]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
    rw [RegFile.get_set_same _ hrd0, hlnk, pc_jal_back, hwb, hdw]

/-- Generic 1-step `JALR x0, rs, 0` (`c.jr rs`) rule (`rs < 16`). -/
theorem stepCoreCleanOp_jr (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs16 : rs.toNat < 16) :
    stepCoreCleanOp cid c sh e (.JALR .x0 rs (.int64 0)) sz =
      ({ c with pc := c.regs.get rs &&& ~~~1#32 }, sh, .stepped) := by
  obtain ⟨hrb, hpop, haev⟩ := arch_pure_of_srcs (cid := cid) (c := c) (sh := sh) (e := e)
    (op := .JALR .x0 rs (.int64 0)) (by rintro _ ⟨⟩; exact hrs16) (by rintro _ h; cases h)
  unfold stepCoreCleanOp
  rw [hrb, hpop, haev]
  dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, evalBioEffects, isFenceOp, Config.bits, Xlen.bits]
  rw [BioRegs.toRegFile_get_lt16 _ hrs16]
  have hjb := pc_jalr_back (c.regs.get rs) 0
  rw [show ((0 : Int64).toBitVec.setWidth 32) = 0#32 from rfl, BitVec.add_zero] at hjb ⊢
  exact congrArg (fun p => ({ c with pc := p }, sh, StepStatus.stepped)) hjb

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4
