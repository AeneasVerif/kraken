/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.BioEchoWorker
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Curve25519Math

/-! # M2 Pure-Region Lifter & Real-ISA Firmware Block Verification (`BioBlockKit`) -/

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open Kraken.RISCV Bio.Verify.BioIsa

@[expose] public section

def runCoreSteps (id : CoreId) (es : Nat → BioCoreEnv) :
    Nat → BioCoreState → BioSharedState → BioCoreState × BioSharedState × Bool
  | 0, c, s => (c, s, true)
  | n + 1, c, s =>
    match stepCore id c s (es n) with
    | (c, s, .stepped) => runCoreSteps id es n c s
    | (c, s, _) => (c, s, false)

theorem stepCore_multi_of_byteStep1
    {cid} {img : ByteArray} {b} (es)
    (hp : ∀ c s, (∃ k, BioKrakenRel cid img b c s k) →
      pcInImage b img.size (Int64.ofBitVec (c.pc.zeroExtend _)) →
      match bioDecode (bioFetchHalf cid s c.pc) (bioFetchWord32 cid s c.pc) with
      | some d => isPureRv32eBioInstr d = true
      | none => False) :
    ∀ n c s k Q, BioKrakenRel cid img b c s k →
      (Nat.rec Q (fun _ P st => pcInImage b img.size st.pc ∧ byteStep1 .rv32imc img b st P) n k) →
      let (c', s', ok) := runCoreSteps cid es n c s
      ok = true ∧ s'.fifos = s.fifos ∧ s'.eventBits = s.eventBits ∧ s'.gpio = s.gpio ∧
      (∀ j, j ≠ cid → s'.imems.get j = s.imems.get j) ∧
      ∃ k', BioKrakenRel cid img b c' s' k' ∧ Q k' := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ hr hq => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, _, hr, hq⟩
  | succ m ih =>
    rintro c s k _ hr ⟨hi, hs⟩
    have h1 := stepCore_simulates_byteStep1 (env := es m) hr hi hs
      (hp c s ⟨k, hr⟩ (hr.pcEq.symm ▸ hi))
    rcases h : stepCore cid c s (es m) with ⟨_, _, _⟩
    simp [runCoreSteps, h] at h1 ⊢
    rcases h1 with ⟨rfl, _, _, _, _, _, _, _, _, _, _, hr1, hq1⟩
    have := ih _ _ _ _ hr1 hq1
    grind

def shippedDivstepsNHalfwords : List (BitVec 16) :=
  [ 0x4405, 0x4481, 0x4281, 0x4305, 0x1693, 0x01f6, 0x5713, 0x41f5,
    0x86fd, 0x8f75, 0x8d39, 0x8d19, 0xf7b3, 0x00d5, 0x8fb9, 0x8f99,
    0xc1b3, 0x00c5, 0xf1b3, 0x00e1, 0xc5b3, 0x0035, 0x963e, 0x8605,
    0x77b3, 0x00d4, 0x8fb9, 0x8f99, 0x41b3, 0x0054, 0xf1b3, 0x00e1,
    0x4433, 0x0034, 0x92be, 0x0406, 0xf7b3, 0x00d4, 0x8fb9, 0x8f99,
    0xc1b3, 0x0064, 0xf1b3, 0x00e1, 0xc4b3, 0x0034, 0x933e, 0x0486,
    0x1579, 0x13fd, 0x92e3, 0xfa03, 0x8082 ]

theorem shippedDivstepsN_pure_rv32e :
    checkBioHalfwordsWith isPureRv32eBioInstr shippedDivstepsNHalfwords = true ∧
    checkBioHalfwords shippedDivstepsNHalfwords = true :=
  ⟨rfl, rfl⟩

def runShippedDivstepsN (d f g : W) (n : Nat) :
    BioCoreState × BioSharedState × Bool :=
  runCore0 (4 + 33 * n + 1)
    { regs := { X1 := 0x200, X10 := d, X11 := f, X12 := g, X7 := .ofNat _ n } }
    { imems := ⟨loadWordsImem 0 (bioHalfwordsToWords shippedDivstepsNHalfwords), {}, {}, {}⟩ }

theorem shippedDivstepsN_matches_divstep2_all_cases :
    let i : Int → W := .ofInt _
    let k n d f g :=
      let (c, _, ok) := runShippedDivstepsN (i (-d)) (.ofNat _ f) (.ofNat _ g) n
      let (d', _, _, m) := divstep2Iter n d f g
      let r := c.regs
      ok = true ∧ c.pc = 0x200 ∧ r.X10 = i (-d') ∧
      r.X8 = i m.u ∧ r.X9 = i m.v ∧ r.X5 = i m.q ∧ r.X6 = i m.r
    k 1 1 17 3 ∧ k 1 1 17 4 ∧ k 1 (-1) 17 3 ∧ k 1 (-1) 17 4 ∧ k 4 1 1000003 777777 := by
  repeat constructor

section
variable (d s : Nat) (i : Int)
def encAndi  : W := encAddi d s i ||| 0x7000
def encXori  : W := encAddi d s i ||| 0x4000
def encSltiu : W := encAddi d s i ||| 0x3000
def encLw    : W := encAddi d s i ^^^ 0x2010
end

section
variable (d s t : Nat)
def encSll : W := encAddi d s (t % 32) ||| 0x1020
def encXor : W := encAddi d s (t % 32) ||| 0x4020
def encAnd : W := encAddi d s (t % 32) ||| 0x7020
def encOr  : W := encAddi d s (t % 32) ||| 0x6020
def encSub : W := encAddi d s (t % 32) ||| 0x40000020
end

def altBarrierFireWords : List W :=
  let a := encAddi
  [ encAndi 11 10 1, a 12 0 2, encSll 12 12 11, encXori 13 12 6, a 29 13 0, a 28 12 0 ]

theorem altBarrierFire_wellFormed : checkBioWords altBarrierFireWords = true := rfl

theorem altBarrierFire_real_stepCore :
    let im := loadWordsImem 0 altBarrierFireWords
    let (_, sE, oE) := runCore0 6 {} { eventBits := 4, imems := ⟨im, {}, {}, {}⟩ }
    let (_, sO, oO) := runCore0 6 { regs := { X10 := 1 } }
      { eventBits := 2, imems := ⟨im, {}, {}, {}⟩ }
    oE = true ∧ sE.eventBits = 2 ∧ oO = true ∧ sO.eventBits = 4 := by
  repeat constructor

def ctCombScan16Words : List W :=
  let a := encAddi
  [ a 12 0 0, a 13 0 0, encXor 14 13 11, encSltiu 14 14 1, encSub 14 0 14, encLw 15 10 0,
    encAnd 15 15 14, encOr 12 12 15, a 10 10 4, a 13 13 1, a 14 0 16, encBne 13 14 (-36) ]

theorem ctCombScan16_wellFormed : checkBioWords ctCombScan16Words = true := rfl

def ctCombScan8FifoWords : List W :=
  let a := encAddi
  [ a 12 0 0, a 13 0 0, encXor 14 13 11, encSltiu 14 14 1, encSub 14 0 14, a 15 16 0,
    encAnd 15 15 14, encOr 12 12 15, a 13 13 1, a 14 0 8, encBne 13 14 (-32) ]

theorem ctCombScan8Fifo_wellFormed : checkBioWords ctCombScan8FifoWords = true := rfl

theorem ctCombScan8Fifo_real_stepCore_both_halves :
    let s : BioSharedState :=
      { fifos := ⟨⟨[0xA0, 0xA1, 0xA2, 0xA3, 0xB0, 0xB1, 0xB2, 0xB3], 0⟩, {}, {}, {}⟩
        imems := ⟨loadWordsImem 0 ctCombScan8FifoWords, {}, {}, {}⟩ }
    let (cL, sL, oL) := runCore0 74 { regs := { X11 := 1 } } s
    let (cH, sH, oH) := runCore0 74 { regs := { X11 := 6 } } s
    oL = true ∧ cL.pc = 0x2c ∧ sL.fifos.e0.entries = [] ∧ cL.regs.X12 = 0xA1 ∧
    oH = true ∧ cH.pc = 0x2c ∧ sH.fifos.e0.entries = [] ∧ cH.regs.X12 = 0xB2 := by
  repeat constructor

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
