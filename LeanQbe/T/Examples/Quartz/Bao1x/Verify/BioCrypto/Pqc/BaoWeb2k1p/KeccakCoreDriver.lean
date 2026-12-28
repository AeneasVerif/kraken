/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ImageData
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SpongeAbsorbMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakBioBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SampNttScan
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakHeadExec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakPreAbsorbExec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakAbsorbExec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakSqueezeExec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakFlushCycExec

/-!
# BaoWeb ML-KEM-768 2K+1P Core 0 & Core 1 Keccak End-to-End Driver (`KeccakCoreDriver`)

Top-level pure-`BioIsa` formal verification of BOTH Keccak BIO coprocessor binaries
`baoweb_2k1p_768_c0` (Core 0 / `K0` / `FIFO0`) and `baoweb_2k1p_768_c1` (Core 1 / `K1` / `FIFO1`),
with **zero Kraken semantics** in any public theorem signature:
- All 8 firmware commands (`SHA3-256`, `SHA3-512` + `K_SEED_BUF` caching, `SHAKE256` / `J` /
  `PRF_η2`, cached-seed `PRF_η2`, `SampleNTT` FIPS 203 Alg. 7, Core 0 fused
  `H(ek)`-then-`G(m||H(ek))`, `OP_GET_CYC`, and `OP_HALT` with secret GPR + `K_SEED_BUF` scrub
  and clean trap).
- Arbitrary multi-command session induction (`_start` → `List (KeccakSessionCmd isC1)` → `OP_HALT`)
  threading `K_SEED_BUF` and cycle counters, with strict FIFO/event/IMEM/GPIO isolation.
- Concrete Core 0 & Core 1 end-to-end headlines (`baoweb_2k1p_768_c0_end_to_end`,
  `baoweb_2k1p_768_c1_end_to_end`) and `qPicoRv32` RTL hardware refinement
  (`baoweb_2k1p_768_keccak_qPicoRv32_refines`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Command Word Encoding & Pure-`BioIsa` Loop-Ready Invariant -/

/-- Rate in 64-bit Keccak lanes for firmware opcode `op`. -/
def kcCmdRateLanes (op : Nat) : Nat :=
  if op = 1 then 9 else if op = 3 then 21 else 17

/-- Domain separation byte for firmware opcode `op` (`0x06` for SHA3, `0x1f` for SHAKE). -/
def kcCmdDomByte (op : Nat) : UInt8 :=
  if op = 0 ∨ op = 1 ∨ op = 4 then 0x06 else 0x1f

/-- Pack `(op, inLen, outWords)` into the 32-bit BIO Keccak command header word. -/
def kcEncodeCmd (op inLen outWords : Nat) : BitVec 32 :=
  BitVec.ofNat 32 op ||| (BitVec.ofNat 32 inLen <<< 3) ||| (BitVec.ofNat 32 outWords <<< 17)

theorem kcEncodeCmd_op {op inLen outWords : Nat} (hop : op < 8) :
    (kcEncodeCmd op inLen outWords &&& 7#32).toNat = op := by
  unfold kcEncodeCmd
  have h : (BitVec.ofNat 32 op ||| (BitVec.ofNat 32 inLen <<< 3) |||
      (BitVec.ofNat 32 outWords <<< 17)) &&& 7#32 = BitVec.ofNat 32 op := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
    by_cases h3 : j < 3
    · have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj3 with rfl | rfl | rfl <;>
        simp [show Nat.testBit 7 0 = true by decide, show Nat.testBit 7 1 = true by decide,
          show Nat.testBit 7 2 = true by decide]
    · have h7 : Nat.testBit 7 j = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      have hopB : Nat.testBit op j = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega : op < 2 ^ 3)
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      simp [h7, hopB]
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem kcEncodeCmd_inLen {op inLen outWords : Nat} (hop : op < 8) (hin : inLen < 16384) :
    ((kcEncodeCmd op inLen outWords <<< 15) >>> 18).toNat = inLen := by
  unfold kcEncodeCmd
  have h : ((BitVec.ofNat 32 op ||| (BitVec.ofNat 32 inLen <<< 3) |||
      (BitVec.ofNat 32 outWords <<< 17)) <<< 15) >>> 18 = BitVec.ofNat 32 inLen := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
      BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
    by_cases h14 : j < 14
    · have hopB : Nat.testBit op (18 + j - 15) = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega : op < 2 ^ 3)
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      simp [show 18 + j < 32 by omega, show ¬ (18 + j < 15) by omega,
        show 18 + j - 15 < 32 by omega, show ¬ (18 + j - 15 < 3) by omega,
        show 18 + j - 15 < 17 by omega, show 18 + j - 15 - 3 = j by omega,
        show j < 32 by omega, hopB]
    · have hinB : Nat.testBit inLen j = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega : inLen < 2 ^ 14)
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      simp [show ¬ (18 + j < 32) by omega, hinB]
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem kcEncodeCmd_outWords {op inLen outWords : Nat} (hop : op < 8) (hin : inLen < 16384)
    (hout : outWords < 32768) :
    (kcEncodeCmd op inLen outWords >>> 17).toNat = outWords := by
  unfold kcEncodeCmd
  have h : (BitVec.ofNat 32 op ||| (BitVec.ofNat 32 inLen <<< 3) |||
      (BitVec.ofNat 32 outWords <<< 17)) >>> 17 = BitVec.ofNat 32 outWords := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
      BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
    by_cases h15 : j < 15
    · have hopB : Nat.testBit op (17 + j) = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega : op < 2 ^ 3)
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      have hinB : Nat.testBit inLen (17 + j - 3) = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega : inLen < 2 ^ 14)
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      simp [show 17 + j < 32 by omega, show ¬ (17 + j < 3) by omega,
        show ¬ (17 + j < 17) by omega, show 17 + j - 17 = j by omega,
        show j < 32 by omega, show 17 + j - 3 < 32 by omega, hopB, hinB]
    · have houtB : Nat.testBit outWords j = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega : outWords < 2 ^ 15)
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      simp [show ¬ (17 + j < 32) by omega, houtB]
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Pure-`BioIsa` command-loop invariant at `.Lcmd_loop` (`pc = 0x000c#32`), zero Kraken types. -/
structure KeccakCmdReady (isC1 : Bool) (core : BioCoreState) (sh : BioSharedState)
    (seedBuf : List (BitVec 32)) (lastCyc totalCyc : BitVec 32) : Prop where
  notTrapped : core.trapped = false
  noPending : core.pendingWb = none
  atLoop : core.pc = 0x000c#32
  spOk : core.regs.get .sp = kStkBase
  imemOk : KeccakImemLoaded isC1 sh.imems
  evCfg : KeccakFifoEmptyEvCfg isC1 sh.fifoEvents
  fifoEmpty : (sh.fifos.get (kcFifo isC1)).entries = []
  seedLen : seedBuf.length = 8
  seedOk : ∀ j (hj : j < 8),
    (readBioWords (kcCid isC1) sh kStkBase 244).getD (235 + j) 0#32 =
      seedBuf[j]'(by rw [seedLen]; exact hj)
  lastCycOk : (readBioWords (kcCid isC1) sh kStkBase 244).getD 6 0#32 = lastCyc
  totalCycOk : (readBioWords (kcCid isC1) sh kStkBase 244).getD 7 0#32 = totalCyc

/-- Pure-`BioIsa` scrubbed-halt postcondition: `K_SEED_BUF` (`stk[235..242]`) and all 12 secret
GPRs (`t0..t2, s0, s1, a0..a5, gpioMask`) are zeroed and the core is cleanly trapped. -/
def KeccakHaltedScrubbed (isC1 : Bool) (core : BioCoreState) (sh : BioSharedState) : Prop :=
  core.trapped = true ∧ core.pc = kcHaltTrapPc isC1 ∧
  (∀ r ∈ [Kraken.RISCV.Reg.t0, .t1, .t2, .s0, .s1, .a0, .a1, .a2, .a3, .a4, .a5],
    core.regs.get r = 0#32) ∧
  core.gpioMask = 0#32 ∧
  (∀ j, j < 8 → (readBioWords (kcCid isC1) sh kStkBase 244).getD (235 + j) 0#32 = 0#32)

/-- 30-bit cycle delta computed by `.Lfinish_flush`. -/
def kcCycDelta (isC1 : Bool) (clkStart clkEnd : BitVec 30) : BitVec 32 :=
  (((kcCidBits isC1 ++ clkEnd) - (kcCidBits isC1 ++ clkStart)) <<< 2) >>> 2

/-! ## 2. Startup & All 8 Firmware Command Theorems -/

theorem keccak_startup_ready {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hcfg : KeccakFifoEmptyEvCfg isC1 sh₀.fifoEvents)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = []) :
    let seed0 := (readBioWords (kcCid isC1) sh₀ kStkBase 244).drop 235 |>.take 8
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      KeccakCmdReady isC1 core₁ sh₁ seed0 0#32 0#32 := by
  intro seed0
  let stk := readBioWords (kcCid isC1) sh₀ kStkBase 244
  have hlen : stk.length = 244 := by simp [stk, readBioWords]
  obtain ⟨c1, sh1, pcs, hStr, hnt1, hnp1, hpc1, hsp1, him1, hstk1, hfif1, _, hfev1⟩ :=
    keccak_startup_exec hlen hnt hnp hpc him₀ rfl
  refine ⟨c1, sh1, pcs, hStr, ⟨hnt1, hnp1, hpc1, hsp1, him1, by rw [hfev1]; exact hcfg,
    by rw [hfif1]; exact hempty, by simp [seed0, readBioWords], fun j hj => ?_, ?_, ?_⟩⟩
  · rw [hstk1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen]; omega),
      Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    simp [seed0, stk]
  · rw [hstk1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen]),
      Option.getD_some, List.getElem_set_self]
  · rw [hstk1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen]),
      Option.getD_some, List.getElem_set_ne (by decide), List.getElem_set_self]

/-- Unified driver for standard sponge commands `op ∈ {0 (SHA3-256), 1 (SHA3-512), 2 (SHAKE256)}`
with `inLen < 8192`, even `outWords ≤ 120`, and `op = 1 → 16 ≤ outWords`. -/
theorem keccak_cmd_sponge {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf ws : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    {op inLen outWords : Nat} (clkStart clkEnd : BitVec 30)
    (hready : KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc)
    (hop : op = 0 ∨ op = 1 ∨ op = 2) (hin : inLen < 8192)
    (hev : outWords % 2 = 0) (houtLe : outWords ≤ 120) (h16 : op = 1 → 16 ≤ outWords)
    (hwsLen : ws.length = (inLen + 3) / 4) :
    let cmd := kcEncodeCmd op inLen outWords
    let out := bioSqueezeLoop (kcCmdRateLanes op) outWords
      (bioAbsorbPad (kcCmdRateLanes op) (kcCmdDomByte op) inLen ws)
    let delta := kcCycDelta isC1 clkStart clkEnd
    let seed' := if op = 1 then (out.drop 8).take 8 else seedBuf
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ (cmd :: ws) out ops pcs ∧
      KeccakCmdReady isC1 core₁ sh₁ seed' delta (totalCyc + delta) := by
  intro cmd out delta seed'
  have hopLt5 : op < 5 := by omega
  have hopNo4 : isC1 = true → op ≠ 4 := fun _ => by omega
  have hopNe3 : op ≠ 3 := by omega
  have hopNe4 : op ≠ 4 := by omega
  have hrlPos : 1 ≤ kcRateLanes op := by rcases hop with rfl | rfl | rfl <;> decide
  have hrlLe : kcRateLanes op ≤ 25 := by rcases hop with rfl | rfl | rfl <;> decide
  let stk0 := readBioWords (kcCid isC1) sh₀ kStkBase 244
  have hlen0 : stk0.length = 244 := by simp [stk0, readBioWords]
  obtain ⟨c1, sh1, _, _, hPop, hnt1, hnp1, hpc1, hregs1, hemp1, him1, hstk1, _, hfev1⟩ :=
    keccak_popCmd_exec cmd hready.notTrapped hready.noPending hready.atLoop hready.imemOk
      hready.fifoEmpty
  have hsp1 : c1.regs.get .sp = kStkBase := by
    rw [hregs1]; simpa [BioRegs.get, BioRegs.set] using hready.spOk
  have ha01 : c1.regs.get .a0 = cmd := by rw [hregs1]; simp [BioRegs.get, BioRegs.set]
  obtain ⟨c2, sh2, _, hDisp, hnt2, hnp2, hsp2, him2, hfif2, _, hfev2, hBranch⟩ :=
    keccak_dispatch_exec hlen0 hnt1 hnp1 hpc1 hsp1 ha01 him1 ((hstk1 244).trans rfl)
  rw [kcEncodeCmd_op (by omega), kcEncodeCmd_inLen (by omega) (by omega),
    kcEncodeCmd_outWords (by omega) (by omega) (by omega)] at hBranch
  have hCond1 : ¬ (op ≥ 6 ∨ isC1 = true ∧ op = 4) := by omega
  have hCond2 : ¬ (op = 5) := by omega
  simp only [hCond1, hCond2, ↓reduceIte] at hBranch
  obtain ⟨hpc2, ha12, hs12, hstk2⟩ := hBranch
  let stk2 := ((stk0.set 2 (BitVec.ofNat 32 op)).set 4 (BitVec.ofNat 32 outWords)).set 1
    (BitVec.ofNat 32 (kcRateLanes op))
  have hlen2 : stk2.length = 244 := by simp [stk2, hlen0]
  obtain ⟨c3, sh3, _, _, hPostClk, hnt3, hnp3, hpc3, hsp3, hs13, hemp3, him3, hstk3, hbuf3,
      _, hfev3⟩ :=
    keccak_postClk_exec (mWords := []) clkStart hlen2 hopLt5 hopNo4 (by omega)
      (by simp [hopNe4]) hnt2 hnp2 hpc2 hsp2 ha12 hs12
      (by dsimp only [stk2]; rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
            List.getElem_set_self])
      him2 (by rw [hfif2]; exact hemp1) hstk2
  have hpc3' : c3.pc = 0x00b4#32 := by
    have : ¬ (op = 2 ∧ 8192 ≤ inLen) := by omega
    simpa [this] using hpc3
  let stk3 := applyCompZero (if isC1 = false ∧ op = 4 then
      writeStkWords (stk2.set 0 (kcCidBits isC1 ++ clkStart)) 115 []
    else stk2.set 0 (kcCidBits isC1 ++ clkStart))
  have hlen3 : stk3.length = 244 := hbuf3.stkLen
  have hstk3_out : ∀ k (hk : k < 244), k < 8 ∨ 58 ≤ k →
      stk3[k]'(by rw [hlen3]; exact hk) =
        (stk2.set 0 (kcCidBits isC1 ++ clkStart))[k]'(by simp [hlen2]; exact hk) := by
    intro k hk hout
    have hif : (if isC1 = false ∧ op = 4 then
        writeStkWords (stk2.set 0 (kcCidBits isC1 ++ clkStart)) 115 []
      else stk2.set 0 (kcCidBits isC1 ++ clkStart)) =
      stk2.set 0 (kcCidBits isC1 ++ clkStart) := by simp [hopNe4]
    have hlenS : (stk2.set 0 (kcCidBits isC1 ++ clkStart)).length = 244 := by simp [hlen2]
    change (applyCompZero _)[k]'_ = _
    simp only [hif]
    exact applyCompZero_getElem_outside _ hlenS k (by rw [hlenS]; exact hk) hout
  have hstk3_0 : stk3[0]'(by rw [hlen3]; decide) = kcCidBits isC1 ++ clkStart := by
    rw [hstk3_out 0 (by decide) (Or.inl (by decide)), List.getElem_set_self]
  have hstk3_1 : stk3[1]'(by rw [hlen3]; decide) = BitVec.ofNat 32 (kcRateLanes op) := by
    rw [hstk3_out 1 (by decide) (Or.inl (by decide)), List.getElem_set_ne (by decide)]
    dsimp only [stk2]; rw [List.getElem_set_self]
  have hstk3_2 : stk3[2]'(by rw [hlen3]; decide) = BitVec.ofNat 32 op := by
    rw [hstk3_out 2 (by decide) (Or.inl (by decide)), List.getElem_set_ne (by decide)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide), List.getElem_set_self]
  have hstk3_4 : stk3[4]'(by rw [hlen3]; decide) = BitVec.ofNat 32 outWords := by
    rw [hstk3_out 4 (by decide) (Or.inl (by decide)), List.getElem_set_ne (by decide)]
    dsimp only [stk2]; rw [List.getElem_set_ne (by decide), List.getElem_set_self]
  have hstk3_7 : stk3[7]'(by rw [hlen3]; decide) = totalCyc := by
    rw [hstk3_out 7 (by decide) (Or.inl (by decide)), List.getElem_set_ne (by decide)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
      List.getElem_set_ne (by decide)]
    have htc := hready.totalCycOk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; decide),
      Option.getD_some] at htc
  have hstk3_seed : ∀ j (hj : j < 8), stk3[235 + j]'(by rw [hlen3]; omega) =
      seedBuf[j]'(by rw [hready.seedLen]; exact hj) := by
    intro j hj
    rw [hstk3_out (235 + j) (by omega) (Or.inr (by omega)), List.getElem_set_ne (by omega)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega)]
    have hs := hready.seedOk j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; omega),
      Option.getD_some] at hs
  obtain ⟨c4, sh4, stk4, _, _, hAbs, hnt4, hnp4, hpc4, hsp4, hemp4, him4, hstk4, hbuf4, hpres4,
      _, hfev4⟩ :=
    keccak_absorb_exec hopLt5 hopNo4 hrlPos hrlLe (by omega) hwsLen hnt3 hnp3 hpc3' hsp3 hs13
      hbuf3 hstk3_1 hstk3_2 him3 hemp3 hstk3
  obtain ⟨c5, sh5, _, hBr, hnt5, hnp5, hpc5, hsp5, him5, hstk5, hfif5, _, hfev5⟩ :=
    keccak_postAbsorb_branch_exec hbuf4.stkLen hopLt5 hopNo4 hnt4 hnp4 hpc4 hsp4
      ((hpres4 2 (by decide) (Or.inl (by decide))).trans hstk3_2) him4 hstk4
  have hpc5' : c5.pc = kcSqzStartPc isC1 := by simpa [hopNe3, hopNe4] using hpc5
  obtain ⟨c6, sh6, stk6, _, hSqz, hnt6, hnp6, hpc6, hsp6, him6, hstk6, hlen6, h6_0, h6_4, h6_7,
      h6_out, h6_seed, hfif6, _, hfev6⟩ :=
    keccak_squeezeGen_exec hopLt5 hrlPos hrlLe hev houtLe hnt5 hnp5 hpc5' hsp5 hbuf4
      ((hpres4 1 (by decide) (Or.inl (by decide))).trans hstk3_1)
      ((hpres4 2 (by decide) (Or.inl (by decide))).trans hstk3_2)
      ((hpres4 4 (by decide) (Or.inl (by decide))).trans hstk3_4) him5 hstk5
  obtain ⟨c7, sh7, _, _, hFl, hnt7, hnp7, hpc7, hsp7, hemp7, him7, hstk7, _, hfev7⟩ :=
    keccak_finishFlush_exec clkEnd hlen6 (by omega) hnt6 hnp6 hpc6 hsp6 h6_4 him6
      (by rw [hfev6, hfev5, hfev4, hfev3, hfev2, hfev1]; exact hready.evCfg)
      (by rw [hfif6, hfif5]; exact hemp4) hstk6
  have htr := (((((hPop.trans hDisp).trans hPostClk).trans hAbs).trans hBr).trans hSqz).trans hFl
  simp only [List.append_nil, List.nil_append, List.cons_append] at htr
  rw [h6_out] at htr
  have h0Eq : stk6[0]'(by rw [hlen6]; decide) = kcCidBits isC1 ++ clkStart :=
    h6_0.trans ((hpres4 0 (by decide) (Or.inl (by decide))).trans hstk3_0)
  have h7Eq : stk6[7]'(by rw [hlen6]; decide) = totalCyc :=
    h6_7.trans ((hpres4 7 (by decide) (Or.inl (by decide))).trans hstk3_7)
  have hdeltaEq : (((kcCidBits isC1 ++ clkEnd) - stk6[0]'(by rw [hlen6]; decide)) <<< 2) >>> 2 =
      delta := by rw [h0Eq]; rfl
  have houtLen : out.length = outWords :=
    bioSqueezeLoop_length (kcRateLanes op) (by omega) outWords _ hev
  refine ⟨c7, sh7, _, _, htr, ⟨hnt7, hnp7, hpc7, hsp7, him7,
    by rw [hfev7, hfev6, hfev5, hfev4, hfev3, hfev2, hfev1]; exact hready.evCfg,
    hemp7, by dsimp only [seed']; by_cases h1 : op = 1
              · simp [h1, houtLen]; have := h16 h1; omega
              · simp [h1, hready.seedLen],
    fun j hj => ?_, ?_, ?_⟩⟩
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]; omega),
      Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        h6_seed j hj]
    dsimp only [seed']
    by_cases h1 : op = 1
    · have hge := h16 h1
      simp only [h1, show 8 + j < outWords by omega, ↓reduceIte, ↓reduceDIte, List.getElem_take,
        List.getElem_drop]
      dsimp only [out]; simp only [h1]; rfl
    · simp only [h1, ↓reduceIte]
      exact (hpres4 (235 + j) (by omega) (Or.inr (by omega))).trans (hstk3_seed j hj)
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]),
      Option.getD_some, List.getElem_set_ne (by decide), List.getElem_set_self, hdeltaEq]
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]),
      Option.getD_some, List.getElem_set_self, h7Eq, hdeltaEq]

/-- **Command 0 (`SHA3-256` / `H`):** exact FIPS 202 `sha3_256 msg`. -/
theorem keccak_cmd_sha3_256 {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf ws : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    {msg : List UInt8} (clkStart clkEnd : BitVec 30)
    (hready : KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc)
    (hmsgLen : msg.length < 8192) (henc : WordsEncodeBytes ws msg) :
    let out := bioSqueezeLoop 17 8 (bioAbsorbPad 17 0x06 msg.length ws)
    let delta := kcCycDelta isC1 clkStart clkEnd
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ (kcEncodeCmd 0 msg.length 8 :: ws) out ops pcs ∧
      wordsLEBytes out = sha3_256 msg ∧
      KeccakCmdReady isC1 core₁ sh₁ seedBuf delta (totalCyc + delta) := by
  intro out delta
  obtain ⟨c1, sh1, ops, pcs, hStr, hR⟩ :=
    keccak_cmd_sponge (outWords := 8) clkStart clkEnd hready (Or.inl rfl) hmsgLen rfl (by decide)
      (by intro h; cases h) henc.1
  exact ⟨c1, sh1, ops, pcs, hStr, bioSponge_sha3_256 msg ws henc, hR⟩

/-- **Command 1 (`SHA3-512` / `G`):** exact FIPS 202 `sha3_512 msg`, caching `out[8..15]` in
`K_SEED_BUF`. -/
theorem keccak_cmd_sha3_512 {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf ws : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    {msg : List UInt8} (clkStart clkEnd : BitVec 30)
    (hready : KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc)
    (hmsgLen : msg.length < 8192) (henc : WordsEncodeBytes ws msg) :
    let out := bioSqueezeLoop 9 16 (bioAbsorbPad 9 0x06 msg.length ws)
    let delta := kcCycDelta isC1 clkStart clkEnd
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ (kcEncodeCmd 1 msg.length 16 :: ws) out ops pcs ∧
      wordsLEBytes out = sha3_512 msg ∧
      KeccakCmdReady isC1 core₁ sh₁ ((out.drop 8).take 8) delta (totalCyc + delta) := by
  intro out delta
  obtain ⟨c1, sh1, ops, pcs, hStr, hR⟩ :=
    keccak_cmd_sponge (outWords := 16) clkStart clkEnd hready (Or.inr (Or.inl rfl)) hmsgLen rfl
      (by decide) (fun _ => by decide) henc.1
  exact ⟨c1, sh1, ops, pcs, hStr, bioSponge_sha3_512 msg ws henc, hR⟩

/-- **Command 2 (`SHAKE256` / `J` / uncached `PRF_η2`):** exact FIPS 202 `shake256 (4*outWords)
  msg`. -/
theorem keccak_cmd_shake256 {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf ws : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    {msg : List UInt8} {outWords : Nat} (clkStart clkEnd : BitVec 30)
    (hready : KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc)
    (hmsgLen : msg.length < 8192) (hev : outWords % 2 = 0) (houtLe : outWords ≤ 120)
    (henc : WordsEncodeBytes ws msg) :
    let out := bioSqueezeLoop 17 outWords (bioAbsorbPad 17 0x1f msg.length ws)
    let delta := kcCycDelta isC1 clkStart clkEnd
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ (kcEncodeCmd 2 msg.length outWords :: ws) out ops
        pcs ∧
      wordsLEBytes out = shake256 (4 * outWords) msg ∧
      KeccakCmdReady isC1 core₁ sh₁ seedBuf delta (totalCyc + delta) := by
  intro out delta
  obtain ⟨c1, sh1, ops, pcs, hStr, hR⟩ :=
    keccak_cmd_sponge clkStart clkEnd hready (Or.inr (Or.inr rfl)) hmsgLen hev houtLe
      (by intro h; cases h) henc.1
  exact ⟨c1, sh1, ops, pcs, hStr, bioSponge_shake256 outWords hev msg ws henc, hR⟩

/-- **Command 2 Cached (`PRF_η2` on `K_SEED_BUF`):** zero input words beyond command header,
exact `BoringSsl.Ref.MlKem768.prfEta2 (wordsLEBytes seedBuf) nonce`. -/
theorem keccak_cmd_prfCached {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    (nonce : UInt8) (clkStart clkEnd : BitVec 30)
    (hready : KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc) :
    let out := bioSqueezeLoop 17 32 (bioPrfCachedState seedBuf nonce)
    let delta := kcCycDelta isC1 clkStart clkEnd
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁
        [kcEncodeCmd 2 (8192 + nonce.toNat) 32] out ops pcs ∧
      wordsLEBytes out = prfEta2 (wordsLEBytes seedBuf) nonce ∧
      KeccakCmdReady isC1 core₁ sh₁ seedBuf delta (totalCyc + delta) := by
  intro out delta
  have hnonceLt : nonce.toNat < 256 := nonce.toBitVec.isLt
  have hmod : (8192 + nonce.toNat) % 256 = nonce.toNat := by omega
  have hnonceEq : UInt8.ofNat ((8192 + nonce.toNat) % 256) = nonce := by
    rw [hmod]; exact UInt8.ofNat_toNat
  let cmd := kcEncodeCmd 2 (8192 + nonce.toNat) 32
  let stk0 := readBioWords (kcCid isC1) sh₀ kStkBase 244
  have hlen0 : stk0.length = 244 := by simp [stk0, readBioWords]
  obtain ⟨c1, sh1, _, _, hPop, hnt1, hnp1, hpc1, hregs1, hemp1, him1, hstk1, _, hfev1⟩ :=
    keccak_popCmd_exec cmd hready.notTrapped hready.noPending hready.atLoop hready.imemOk
      hready.fifoEmpty
  have hsp1 : c1.regs.get .sp = kStkBase := by
    rw [hregs1]; simpa [BioRegs.get, BioRegs.set] using hready.spOk
  have ha01 : c1.regs.get .a0 = cmd := by rw [hregs1]; simp [BioRegs.get, BioRegs.set]
  obtain ⟨c2, sh2, _, hDisp, hnt2, hnp2, hsp2, him2, hfif2, _, hfev2, hBranch⟩ :=
    keccak_dispatch_exec hlen0 hnt1 hnp1 hpc1 hsp1 ha01 him1 ((hstk1 244).trans rfl)
  rw [kcEncodeCmd_op (by decide), kcEncodeCmd_inLen (by decide) (by omega),
    kcEncodeCmd_outWords (by decide) (by omega) (by decide)] at hBranch
  simp only [show ¬ ((2 : Nat) ≥ 6 ∨ isC1 = true ∧ 2 = 4) by cases isC1 <;> decide,
    show ¬ ((2 : Nat) = 5) by decide, ↓reduceIte] at hBranch
  obtain ⟨hpc2, ha12, hs12, hstk2⟩ := hBranch
  let stk2 := ((stk0.set 2 2#32).set 4 32#32).set 1 17#32
  have hlen2 : stk2.length = 244 := by simp [stk2, hlen0]
  obtain ⟨c3, sh3, _, _, hPostClk, hnt3, hnp3, hpc3, hsp3, hs13, hemp3, him3, hstk3, hbuf3,
      _, hfev3⟩ :=
    keccak_postClk_exec (mWords := []) clkStart hlen2 (by decide) (fun _ => by decide) (by omega)
      (by simp) hnt2 hnp2 hpc2 hsp2 ha12 hs12
      (by dsimp only [stk2]; rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
            List.getElem_set_self])
      him2 (by rw [hfif2]; exact hemp1) hstk2
  have hpc3' : c3.pc = kcPrfAbsPc isC1 := by
    simpa [show (2 : Nat) = 2 ∧ 8192 ≤ 8192 + nonce.toNat by omega] using hpc3
  let stk3 := applyCompZero (if isC1 = false ∧ (2 : Nat) = 4 then
      writeStkWords (stk2.set 0 (kcCidBits isC1 ++ clkStart)) 115 []
    else stk2.set 0 (kcCidBits isC1 ++ clkStart))
  have hlen3 : stk3.length = 244 := hbuf3.stkLen
  have hstk3_out : ∀ k (hk : k < 244), k < 8 ∨ 58 ≤ k →
      stk3[k]'(by rw [hlen3]; exact hk) =
        (stk2.set 0 (kcCidBits isC1 ++ clkStart))[k]'(by simp [hlen2]; exact hk) := by
    intro k hk hout
    have hif : (if isC1 = false ∧ (2 : Nat) = 4 then
        writeStkWords (stk2.set 0 (kcCidBits isC1 ++ clkStart)) 115 []
      else stk2.set 0 (kcCidBits isC1 ++ clkStart)) =
      stk2.set 0 (kcCidBits isC1 ++ clkStart) := by simp
    have hlenS : (stk2.set 0 (kcCidBits isC1 ++ clkStart)).length = 244 := by simp [hlen2]
    change (applyCompZero _)[k]'_ = _
    simp only [hif]
    exact applyCompZero_getElem_outside _ hlenS k (by rw [hlenS]; exact hk) hout
  have hstk3_seed : ∀ j (hj : j < 8), stk3[235 + j]'(by rw [hlen3]; omega) =
      seedBuf[j]'(by rw [hready.seedLen]; exact hj) := by
    intro j hj
    rw [hstk3_out (235 + j) (by omega) (Or.inr (by omega)), List.getElem_set_ne (by omega)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega)]
    have hs := hready.seedOk j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; omega),
      Option.getD_some] at hs
  obtain ⟨c4, sh4, stk4, _, hPrf, hnt4, hnp4, hpc4, hsp4, him4, hstk4, hbuf4, hpres4,
      hfif4, _, hfev4⟩ :=
    keccak_prfCached_exec hready.seedLen hnt3 hnp3 hpc3' hsp3 hs13 him3 hstk3 hbuf3 hstk3_seed
  rw [hnonceEq] at hbuf4
  have hstk4_1 : stk4[1]'(by rw [hbuf4.stkLen]; decide) = 17#32 := by
    rw [hpres4 1 (by decide) (Or.inl (by decide)), hstk3_out 1 (by decide) (Or.inl (by decide)),
      List.getElem_set_ne (by decide)]
    dsimp only [stk2]; rw [List.getElem_set_self]
  have hstk4_2 : stk4[2]'(by rw [hbuf4.stkLen]; decide) = 2#32 := by
    rw [hpres4 2 (by decide) (Or.inl (by decide)), hstk3_out 2 (by decide) (Or.inl (by decide)),
      List.getElem_set_ne (by decide)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide), List.getElem_set_self]
  have hstk4_4 : stk4[4]'(by rw [hbuf4.stkLen]; decide) = 32#32 := by
    rw [hpres4 4 (by decide) (Or.inl (by decide)), hstk3_out 4 (by decide) (Or.inl (by decide)),
      List.getElem_set_ne (by decide)]
    dsimp only [stk2]; rw [List.getElem_set_ne (by decide), List.getElem_set_self]
  obtain ⟨c5, sh5, stk5, _, hSqz, hnt5, hnp5, hpc5, hsp5, him5, hstk5, hlen5, h5_0, h5_4, h5_7,
      h5_out, h5_seed, hfif5, _, hfev5⟩ :=
    keccak_squeezeGen_exec (op := 2) (rateLanes := 17) (outWords := 32) (by decide) (by decide)
      (by decide) rfl (by decide) hnt4 hnp4 hpc4 hsp4 hbuf4 hstk4_1 hstk4_2 hstk4_4 him4 hstk4
  obtain ⟨c6, sh6, _, _, hFl, hnt6, hnp6, hpc6, hsp6, hemp6, him6, hstk6, _, hfev6⟩ :=
    keccak_finishFlush_exec clkEnd hlen5 (by decide) hnt5 hnp5 hpc5 hsp5 h5_4 him5
      (by rw [hfev5, hfev4, hfev3, hfev2, hfev1]; exact hready.evCfg)
      (by rw [hfif5, hfif4]; exact hemp3) hstk5
  have htr := ((((hPop.trans hDisp).trans hPostClk).trans hPrf).trans hSqz).trans hFl
  simp only [List.append_nil, List.nil_append] at htr
  rw [h5_out] at htr
  have h0Eq : stk5[0]'(by rw [hlen5]; decide) = kcCidBits isC1 ++ clkStart := by
    rw [h5_0, hpres4 0 (by decide) (Or.inl (by decide)),
      hstk3_out 0 (by decide) (Or.inl (by decide)), List.getElem_set_self]
  have h7Eq : stk5[7]'(by rw [hlen5]; decide) = totalCyc := by
    rw [h5_7, hpres4 7 (by decide) (Or.inl (by decide)),
      hstk3_out 7 (by decide) (Or.inl (by decide)), List.getElem_set_ne (by decide)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
      List.getElem_set_ne (by decide)]
    have htc := hready.totalCycOk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; decide),
      Option.getD_some] at htc
  have hdeltaEq : (((kcCidBits isC1 ++ clkEnd) - stk5[0]'(by rw [hlen5]; decide)) <<< 2) >>> 2 =
      delta := by rw [h0Eq]; rfl
  refine ⟨c6, sh6, _, _, htr, bioPrfCached_eq_prfEta2 seedBuf hready.seedLen nonce,
    ⟨hnt6, hnp6, hpc6, hsp6, him6, by
      rw [hfev6, hfev5, hfev4, hfev3, hfev2, hfev1]; exact hready.evCfg,
     hemp6, hready.seedLen, fun j hj => ?_, ?_, ?_⟩⟩
  · rw [hstk6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen5]; omega),
      Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    have hs5 := h5_seed j hj
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hs5
    rw [hs5, hpres4 (235 + j) (by omega) (Or.inr (by omega)), hstk3_seed j hj]
  · rw [hstk6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen5]),
      Option.getD_some, List.getElem_set_ne (by decide), List.getElem_set_self, hdeltaEq]
  · rw [hstk6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen5]),
      Option.getD_some, List.getElem_set_self, h7Eq, hdeltaEq]

/-- **Command 3 (`SampleNTT`, FIPS 203 Alg. 7):** consumes `rho || [b0, b1]` words and outputs
the exact 128 packed 16-bit NTT polynomial words `packPolyU16 poly`. (Since `OUT_BUF[120..127]`
aliases `K_SEED_BUF = stk[235..242]`, `seedBuf` updates to `(packPolyU16 poly).drop 120`.) -/
theorem keccak_cmd_sampleNTT {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf ws : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    {rho : List UInt8} {b0 b1 : UInt8} {maxBlocks : Nat} {poly : Poly}
    (clkStart clkEnd : BitVec 30)
    (hready : KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc)
    (hrhoLen : (rho ++ [b0, b1]).length < 8192)
    (henc : WordsEncodeBytes ws (rho ++ [b0, b1]))
    (hsamp : sampleNTT rho b0 b1 maxBlocks = some poly) :
    let delta := kcCycDelta isC1 clkStart clkEnd
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁
        (kcEncodeCmd 3 (rho ++ [b0, b1]).length 128 :: ws) (packPolyU16 poly) ops pcs ∧
      KeccakCmdReady isC1 core₁ sh₁ ((packPolyU16 poly).drop 120) delta (totalCyc + delta) := by
  intro delta
  let cmd := kcEncodeCmd 3 (rho ++ [b0, b1]).length 128
  let stk0 := readBioWords (kcCid isC1) sh₀ kStkBase 244
  have hlen0 : stk0.length = 244 := by simp [stk0, readBioWords]
  obtain ⟨c1, sh1, _, _, hPop, hnt1, hnp1, hpc1, hregs1, hemp1, him1, hstk1, _, hfev1⟩ :=
    keccak_popCmd_exec cmd hready.notTrapped hready.noPending hready.atLoop hready.imemOk
      hready.fifoEmpty
  have hsp1 : c1.regs.get .sp = kStkBase := by
    rw [hregs1]; simpa [BioRegs.get, BioRegs.set] using hready.spOk
  have ha01 : c1.regs.get .a0 = cmd := by rw [hregs1]; simp [BioRegs.get, BioRegs.set]
  obtain ⟨c2, sh2, _, hDisp, hnt2, hnp2, hsp2, him2, hfif2, _, hfev2, hBranch⟩ :=
    keccak_dispatch_exec hlen0 hnt1 hnp1 hpc1 hsp1 ha01 him1 ((hstk1 244).trans rfl)
  rw [kcEncodeCmd_op (by decide), kcEncodeCmd_inLen (by decide) (by omega),
    kcEncodeCmd_outWords (by decide) (by omega) (by decide)] at hBranch
  simp only [show ¬ ((3 : Nat) ≥ 6 ∨ isC1 = true ∧ 3 = 4) by cases isC1 <;> decide,
    show ¬ ((3 : Nat) = 5) by decide, ↓reduceIte] at hBranch
  obtain ⟨hpc2, ha12, hs12, hstk2⟩ := hBranch
  let stk2 := ((stk0.set 2 3#32).set 4 128#32).set 1 21#32
  have hlen2 : stk2.length = 244 := by simp [stk2, hlen0]
  obtain ⟨c3, sh3, _, _, hPostClk, hnt3, hnp3, hpc3, hsp3, hs13, hemp3, him3, hstk3, hbuf3,
      _, hfev3⟩ :=
    keccak_postClk_exec (mWords := []) clkStart hlen2 (by decide) (fun _ => by decide) (by omega)
      (by simp) hnt2 hnp2 hpc2 hsp2 ha12 hs12
      (by dsimp only [stk2]; rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
            List.getElem_set_self])
      him2 (by rw [hfif2]; exact hemp1) hstk2
  have hpc3' : c3.pc = 0x00b4#32 := by simp at hpc3; exact hpc3
  let stk3 := applyCompZero (if isC1 = false ∧ (3 : Nat) = 4 then
      writeStkWords (stk2.set 0 (kcCidBits isC1 ++ clkStart)) 115 []
    else stk2.set 0 (kcCidBits isC1 ++ clkStart))
  have hlen3 : stk3.length = 244 := hbuf3.stkLen
  have hstk3_out : ∀ k (hk : k < 244), k < 8 ∨ 58 ≤ k →
      stk3[k]'(by rw [hlen3]; exact hk) =
        (stk2.set 0 (kcCidBits isC1 ++ clkStart))[k]'(by simp [hlen2]; exact hk) := by
    intro k hk hout
    have hif : (if isC1 = false ∧ (3 : Nat) = 4 then
        writeStkWords (stk2.set 0 (kcCidBits isC1 ++ clkStart)) 115 []
      else stk2.set 0 (kcCidBits isC1 ++ clkStart)) =
      stk2.set 0 (kcCidBits isC1 ++ clkStart) := by simp
    have hlenS : (stk2.set 0 (kcCidBits isC1 ++ clkStart)).length = 244 := by simp [hlen2]
    change (applyCompZero _)[k]'_ = _
    simp only [hif]
    exact applyCompZero_getElem_outside _ hlenS k (by rw [hlenS]; exact hk) hout
  have hstk3_0 : stk3[0]'(by rw [hlen3]; decide) = kcCidBits isC1 ++ clkStart := by
    rw [hstk3_out 0 (by decide) (Or.inl (by decide)), List.getElem_set_self]
  have hstk3_1 : stk3[1]'(by rw [hlen3]; decide) = 21#32 := by
    rw [hstk3_out 1 (by decide) (Or.inl (by decide)), List.getElem_set_ne (by decide)]
    dsimp only [stk2]; rw [List.getElem_set_self]
  have hstk3_2 : stk3[2]'(by rw [hlen3]; decide) = 3#32 := by
    rw [hstk3_out 2 (by decide) (Or.inl (by decide)), List.getElem_set_ne (by decide)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide), List.getElem_set_self]
  have hstk3_7 : stk3[7]'(by rw [hlen3]; decide) = totalCyc := by
    rw [hstk3_out 7 (by decide) (Or.inl (by decide)), List.getElem_set_ne (by decide)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
      List.getElem_set_ne (by decide)]
    have htc := hready.totalCycOk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; decide),
      Option.getD_some] at htc
  obtain ⟨c4, sh4, stk4, _, _, hAbs, hnt4, hnp4, hpc4, hsp4, hemp4, him4, hstk4, hbuf4, hpres4,
      _, hfev4⟩ :=
    keccak_absorb_exec (op := 3) (rateLanes := 21) (by decide) (fun _ => by decide) (by decide)
      (by decide) (by omega) henc.1 hnt3 hnp3 hpc3' hsp3 hs13 hbuf3 hstk3_1 hstk3_2 him3 hemp3 hstk3
  obtain ⟨c5, sh5, _, hBr, hnt5, hnp5, hpc5, hsp5, him5, hstk5, hfif5, _, hfev5⟩ :=
    keccak_postAbsorb_branch_exec hbuf4.stkLen (by decide) (fun _ => by decide) hnt4 hnp4 hpc4 hsp4
      ((hpres4 2 (by decide) (Or.inl (by decide))).trans hstk3_2) him4 hstk4
  have hpc5' : c5.pc = kcAuxBase isC1 := by simpa using hpc5
  have hsamp' : sampleNTTScan (keccakSqueezeAux 168 maxBlocks
      (keccakF1600 (bioAbsorbPad 21 0x1f (rho ++ [b0, b1]).length ws))) [] = some poly := by
    rw [sampleNTTScan_bioAbsorbPad_eq rho b0 b1 ws maxBlocks henc]; exact hsamp
  obtain ⟨c6, sh6, stk6, _, hSamp, hnt6, hnp6, hpc6, hsp6, him6, hstk6, hlen6, h6_0, h6_4, h6_7,
      h6_pack, hfif6, _, hfev6⟩ :=
    keccak_sampNtt_exec hnt5 hnp5 hpc5' hsp5 him5 hstk5 hbuf4 hsamp'
  obtain ⟨c7, sh7, _, _, hFl, hnt7, hnp7, hpc7, hsp7, hemp7, him7, hstk7, _, hfev7⟩ :=
    keccak_finishFlush_exec clkEnd hlen6 (by decide) hnt6 hnp6 hpc6 hsp6 h6_4 him6
      (by rw [hfev6, hfev5, hfev4, hfev3, hfev2, hfev1]; exact hready.evCfg)
      (by rw [hfif6, hfif5]; exact hemp4) hstk6
  have houtEq : (stk6.drop 115).take 128 = packPolyU16 poly := by
    apply List.ext_getElem
    · simp [hlen6, packPolyU16_length]
    · intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_drop]
      exact h6_pack k (by rw [packPolyU16_length] at hk2; exact hk2)
  have htr := (((((hPop.trans hDisp).trans hPostClk).trans hAbs).trans hBr).trans hSamp).trans hFl
  simp only [List.append_nil, List.nil_append, List.cons_append] at htr
  rw [houtEq] at htr
  have h0Eq : stk6[0]'(by rw [hlen6]; decide) = kcCidBits isC1 ++ clkStart :=
    h6_0.trans ((hpres4 0 (by decide) (Or.inl (by decide))).trans hstk3_0)
  have h7Eq : stk6[7]'(by rw [hlen6]; decide) = totalCyc :=
    h6_7.trans ((hpres4 7 (by decide) (Or.inl (by decide))).trans hstk3_7)
  have hdeltaEq : (((kcCidBits isC1 ++ clkEnd) - stk6[0]'(by rw [hlen6]; decide)) <<< 2) >>> 2 =
      delta := by rw [h0Eq]; rfl
  refine ⟨c7, sh7, _, _, htr, ⟨hnt7, hnp7, hpc7, hsp7, him7,
    by rw [hfev7, hfev6, hfev5, hfev4, hfev3, hfev2, hfev1]; exact hready.evCfg,
    hemp7, by simp [packPolyU16_length], fun j hj => ?_, ?_, ?_⟩⟩
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]; omega),
      Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_drop]
    have hidx : 235 + j = 115 + (120 + j) := by omega
    simp only [hidx]
    exact h6_pack (120 + j) (by omega)
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]),
      Option.getD_some, List.getElem_set_ne (by decide), List.getElem_set_self, hdeltaEq]
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]),
      Option.getD_some, List.getElem_set_self, h7Eq, hdeltaEq]

/-- **Command 4 (Core 0 Fused `H(ek)`-then-`G(m || H(ek))`):** consumes
`kcEncodeCmd 4 ek.length 16 :: mWords ++ ekWords`, outputs `gWords` with
`wordsLEBytes gWords = sha3_512 (wordsLEBytes mWords ++ sha3_256 ek)`, and caches
`r = gWords[8..15]` in `K_SEED_BUF`. -/
theorem keccak_cmd_hThenG_c0 {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf mWords ekWords : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    {ek : List UInt8} (clkStart clkEnd : BitVec 30)
    (hready : KeccakCmdReady false core₀ sh₀ seedBuf lastCyc totalCyc)
    (hmLen : mWords.length = 8) (hekLen : ek.length < 8192)
    (henc : WordsEncodeBytes ekWords ek) :
    let hWords := laneWords (keccakF1600 (bioAbsorbPad 17 0x06 ek.length ekWords)) 0 4
    let gWords := laneWords (keccakF1600 (bioHgAbsorbState (mWords ++ hWords))) 0 8
    let delta := kcCycDelta false clkStart clkEnd
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec false core₀ sh₀ core₁ sh₁
        (kcEncodeCmd 4 ek.length 16 :: (mWords ++ ekWords)) gWords ops pcs ∧
      wordsLEBytes gWords = sha3_512 (wordsLEBytes mWords ++ sha3_256 ek) ∧
      KeccakCmdReady false core₁ sh₁ ((gWords.drop 8).take 8) delta (totalCyc + delta) := by
  intro hWords gWords delta
  let cmd := kcEncodeCmd 4 ek.length 16
  let stk0 := readBioWords (kcCid false) sh₀ kStkBase 244
  have hlen0 : stk0.length = 244 := by simp [stk0, readBioWords]
  obtain ⟨c1, sh1, _, _, hPop, hnt1, hnp1, hpc1, hregs1, hemp1, him1, hstk1, _, hfev1⟩ :=
    keccak_popCmd_exec cmd hready.notTrapped hready.noPending hready.atLoop hready.imemOk
      hready.fifoEmpty
  have hsp1 : c1.regs.get .sp = kStkBase := by
    rw [hregs1]; simpa [BioRegs.get, BioRegs.set] using hready.spOk
  have ha01 : c1.regs.get .a0 = cmd := by rw [hregs1]; simp [BioRegs.get, BioRegs.set]
  obtain ⟨c2, sh2, _, hDisp, hnt2, hnp2, hsp2, him2, hfif2, _, hfev2, hBranch⟩ :=
    keccak_dispatch_exec hlen0 hnt1 hnp1 hpc1 hsp1 ha01 him1 ((hstk1 244).trans rfl)
  rw [kcEncodeCmd_op (by decide), kcEncodeCmd_inLen (by decide) (by omega),
    kcEncodeCmd_outWords (by decide) (by omega) (by decide)] at hBranch
  simp only [show ¬ ((4 : Nat) = 5) by decide, ↓reduceIte] at hBranch
  obtain ⟨hpc2, ha12, hs12, hstk2⟩ := hBranch
  let stk2 := ((stk0.set 2 4#32).set 4 16#32).set 1 17#32
  have hlen2 : stk2.length = 244 := by simp [stk2, hlen0]
  obtain ⟨c3, sh3, _, _, hPostClk, hnt3, hnp3, hpc3, hsp3, hs13, hemp3, him3, hstk3, hbuf3,
      _, hfev3⟩ :=
    keccak_postClk_exec (mWords := mWords) clkStart hlen2 (by decide) (by decide) (by omega)
      (by simp [hmLen]) hnt2 hnp2 hpc2 hsp2 ha12 hs12
      (by dsimp only [stk2]; rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
            List.getElem_set_self])
      him2 (by rw [hfif2]; exact hemp1) hstk2
  have hpc3' : c3.pc = 0x00b4#32 := by simp at hpc3; exact hpc3
  let stk3 := applyCompZero (if (false : Bool) = false ∧ (4 : Nat) = 4 then
      writeStkWords (stk2.set 0 (kcCidBits false ++ clkStart)) 115 mWords
    else stk2.set 0 (kcCidBits false ++ clkStart))
  have hlen3 : stk3.length = 244 := hbuf3.stkLen
  have hlenW : (writeStkWords (stk2.set 0 (kcCidBits false ++ clkStart)) 115 mWords).length = 244 :=
    by
    rw [writeStkWords_length]; simp [hlen2]
  have hstk3_out : ∀ k (hk : k < 244), k < 8 ∨ 58 ≤ k →
      stk3[k]'(by rw [hlen3]; exact hk) =
        (writeStkWords (stk2.set 0 (kcCidBits false ++ clkStart)) 115 mWords)[k]'(by
          rw [hlenW]; exact hk) := by
    intro k hk hout
    exact applyCompZero_getElem_outside _ hlenW k (by rw [hlenW]; exact hk) hout
  have hstk3_0 : stk3[0]'(by rw [hlen3]; decide) = kcCidBits false ++ clkStart := by
    rw [hstk3_out 0 (by decide) (Or.inl (by decide)),
      writeStkWords_getElem_outside _ 115 mWords 0 (by simp [hlen2]) (Or.inl (by decide)),
      List.getElem_set_self]
  have hstk3_1 : stk3[1]'(by rw [hlen3]; decide) = 17#32 := by
    rw [hstk3_out 1 (by decide) (Or.inl (by decide)),
      writeStkWords_getElem_outside _ 115 mWords 1 (by simp [hlen2]) (Or.inl (by decide)),
      List.getElem_set_ne (by decide)]
    dsimp only [stk2]; rw [List.getElem_set_self]
  have hstk3_2 : stk3[2]'(by rw [hlen3]; decide) = 4#32 := by
    rw [hstk3_out 2 (by decide) (Or.inl (by decide)),
      writeStkWords_getElem_outside _ 115 mWords 2 (by simp [hlen2]) (Or.inl (by decide)),
      List.getElem_set_ne (by decide)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide), List.getElem_set_self]
  have hstk3_7 : stk3[7]'(by rw [hlen3]; decide) = totalCyc := by
    rw [hstk3_out 7 (by decide) (Or.inl (by decide)),
      writeStkWords_getElem_outside _ 115 mWords 7 (by simp [hlen2]) (Or.inl (by decide)),
      List.getElem_set_ne (by decide)]
    dsimp only [stk2]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
      List.getElem_set_ne (by decide)]
    have htc := hready.totalCycOk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; decide),
      Option.getD_some] at htc
  have hstk3_m : ∀ j (hj : j < 8), stk3[115 + j]'(by rw [hlen3]; omega) =
      mWords[j]'(by rw [hmLen]; exact hj) := by
    intro j hj
    rw [hstk3_out (115 + j) (by omega) (Or.inr (by omega)),
      writeStkWords_getElem_inside _ 115 mWords j (by rw [hmLen]; exact hj)
        (by simp [hlen2, hmLen])]
  obtain ⟨c4, sh4, stk4, _, _, hAbs, hnt4, hnp4, hpc4, hsp4, hemp4, him4, hstk4, hbuf4, hpres4,
      _, hfev4⟩ :=
    keccak_absorb_exec (isC1 := false) (op := 4) (rateLanes := 17) (by decide) (by decide)
      (by decide) (by decide) (by omega) henc.1 hnt3 hnp3 hpc3' hsp3 hs13 hbuf3 hstk3_1 hstk3_2
      him3 hemp3 hstk3
  obtain ⟨c5, sh5, _, hBr, hnt5, hnp5, hpc5, hsp5, him5, hstk5, hfif5, _, hfev5⟩ :=
    keccak_postAbsorb_branch_exec (isC1 := false) hbuf4.stkLen (by decide) (by decide) hnt4 hnp4
      hpc4 hsp4 ((hpres4 2 (by decide) (Or.inl (by decide))).trans hstk3_2) him4 hstk4
  have hpc5' : c5.pc = 0x018c#32 := by simpa using hpc5
  obtain ⟨c6, sh6, stk6, _, hHg, hnt6, hnp6, hpc6, hsp6, him6, hstk6, hlen6, h6_0, h6_4, h6_7,
      h6_out, h6_seed, hfif6, _, hfev6⟩ :=
    keccak_hThenG_exec hmLen hnt5 hnp5 hpc5' hsp5 hbuf4
      (fun j hj => (hpres4 (115 + j) (by omega) (Or.inr (by omega))).trans (hstk3_m j hj))
      him5 hstk5
  obtain ⟨c7, sh7, _, _, hFl, hnt7, hnp7, hpc7, hsp7, hemp7, him7, hstk7, _, hfev7⟩ :=
    keccak_finishFlush_exec clkEnd hlen6 (by decide) hnt6 hnp6 hpc6 hsp6 h6_4 him6
      (by rw [hfev6, hfev5, hfev4, hfev3, hfev2, hfev1]; exact hready.evCfg)
      (by rw [hfif6, hfif5]; exact hemp4) hstk6
  have htr := (((((hPop.trans hDisp).trans hPostClk).trans hAbs).trans hBr).trans hHg).trans hFl
  simp only [List.append_nil, List.nil_append, List.cons_append] at htr
  rw [h6_out] at htr
  have h0Eq : stk6[0]'(by rw [hlen6]; decide) = kcCidBits false ++ clkStart :=
    h6_0.trans ((hpres4 0 (by decide) (Or.inl (by decide))).trans hstk3_0)
  have h7Eq : stk6[7]'(by rw [hlen6]; decide) = totalCyc :=
    h6_7.trans ((hpres4 7 (by decide) (Or.inl (by decide))).trans hstk3_7)
  have hdeltaEq : (((kcCidBits false ++ clkEnd) - stk6[0]'(by rw [hlen6]; decide)) <<< 2) >>> 2 =
      delta := by rw [h0Eq]; rfl
  have hgLen : gWords.length = 16 := laneWords_length ..
  refine ⟨c7, sh7, _, _, htr, (bioHg_eq_sha3_512 mWords hmLen ek ekWords henc).2,
    ⟨hnt7, hnp7, hpc7, hsp7, him7,
     by rw [hfev7, hfev6, hfev5, hfev4, hfev3, hfev2, hfev1]; exact hready.evCfg,
     hemp7, by simp [hgLen], fun j hj => ?_, ?_, ?_⟩⟩
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]; omega),
      Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        h6_seed j hj]
    simp only [List.getElem_take, List.getElem_drop]
    rfl
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]),
      Option.getD_some, List.getElem_set_ne (by decide), List.getElem_set_self, hdeltaEq]
  · rw [hstk7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen6]),
      Option.getD_some, List.getElem_set_self, h7Eq, hdeltaEq]

/-- **Command 5 (`OP_GET_CYC`):** pushes `[lastCyc, totalCyc, kcCidBits isC1 ++ curClk]` and
resets `totalCyc` to `0` iff `resetTotal = true`. -/
theorem keccak_cmd_getCyc {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    (resetTotal : Bool) (curClk : BitVec 30)
    (hready : KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc) :
    let cmd := kcEncodeCmd 5 (if resetTotal then 1 else 0) 0
    let curVal := kcCidBits isC1 ++ curClk
    let total' := if resetTotal then 0#32 else totalCyc
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [cmd] [lastCyc, totalCyc, curVal] ops pcs ∧
      KeccakCmdReady isC1 core₁ sh₁ seedBuf lastCyc total' := by
  intro cmd curVal total'
  let inLen := if resetTotal then 1 else 0
  let stk0 := readBioWords (kcCid isC1) sh₀ kStkBase 244
  have hlen0 : stk0.length = 244 := by simp [stk0, readBioWords]
  obtain ⟨c1, sh1, _, _, hPop, hnt1, hnp1, hpc1, hregs1, hemp1, him1, hstk1, _, hfev1⟩ :=
    keccak_popCmd_exec cmd hready.notTrapped hready.noPending hready.atLoop hready.imemOk
      hready.fifoEmpty
  have hsp1 : c1.regs.get .sp = kStkBase := by
    rw [hregs1]; simpa [BioRegs.get, BioRegs.set] using hready.spOk
  have ha01 : c1.regs.get .a0 = cmd := by rw [hregs1]; simp [BioRegs.get, BioRegs.set]
  obtain ⟨c2, sh2, _, hDisp, hnt2, hnp2, hsp2, him2, hfif2, _, hfev2, hBranch⟩ :=
    keccak_dispatch_exec hlen0 hnt1 hnp1 hpc1 hsp1 ha01 him1 ((hstk1 244).trans rfl)
  rw [kcEncodeCmd_op (by decide), kcEncodeCmd_inLen (by decide) (by cases resetTotal <;> decide),
    kcEncodeCmd_outWords (by decide) (by cases resetTotal <;> decide) (by decide)] at hBranch
  simp only [show ¬ ((5 : Nat) ≥ 6 ∨ isC1 = true ∧ 5 = 4) by cases isC1 <;> decide,
    ↓reduceIte] at hBranch
  obtain ⟨hpc2, ha22, hstk2⟩ := hBranch
  obtain ⟨c3, sh3, _, _, hCyc, hnt3, hnp3, hpc3, hsp3, hemp3, him3, hstk3, _, hfev3⟩ :=
    keccak_getCyc_exec curClk hlen0 (by cases resetTotal <;> decide) hnt2 hnp2
      hpc2 hsp2 ha22 him2 (by rw [hfev2, hfev1]; exact hready.evCfg)
      (by rw [hfif2]; exact hemp1) hstk2
  have htr := (hPop.trans hDisp).trans hCyc
  simp only [List.append_nil, List.nil_append] at htr
  have hlEq : stk0[6]'(by rw [hlen0]; decide) = lastCyc := by
    have hlc := hready.lastCycOk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; decide),
      Option.getD_some] at hlc
  have htEq : stk0[7]'(by rw [hlen0]; decide) = totalCyc := by
    have htc := hready.totalCycOk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; decide),
      Option.getD_some] at htc
  rw [hlEq, htEq] at htr
  refine ⟨c3, sh3, _, _, htr, ⟨hnt3, hnp3, hpc3, hsp3, him3,
    by rw [hfev3, hfev2, hfev1]; exact hready.evCfg, hemp3, hready.seedLen,
    fun j hj => ?_, ?_, ?_⟩⟩
  · rw [hstk3]; cases resetTotal
    · simpa using hready.seedOk j hj
    · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen0]; omega),
        Option.getD_some, List.getElem_set_ne (by omega)]
      have hs := hready.seedOk j hj
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; omega),
        Option.getD_some] at hs
  · rw [hstk3]; cases resetTotal
    · simpa using hready.lastCycOk
    · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen0]),
        Option.getD_some, List.getElem_set_ne (by decide), hlEq]
  · rw [hstk3]; cases resetTotal
    · simpa [total'] using hready.totalCycOk
    · simp only [total', ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen0]),
        Option.getD_some, List.getElem_set_self]

/-- **Command 6+ (`OP_HALT` with Secret Scrub & Trap):** scrubs `K_SEED_BUF` and all 12 secret
GPRs (`t0..t2, s0, s1, a0..a5, gpioMask`) to `0` and traps cleanly at `kcHaltTrapPc isC1`. -/
theorem keccak_cmd_halt {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {seedBuf : List (BitVec 32)} {lastCyc totalCyc : BitVec 32}
    (hready : KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc) :
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [kcEncodeCmd 6 0 0] [] ops pcs ∧
      KeccakHaltedScrubbed isC1 core₁ sh₁ := by
  let cmd := kcEncodeCmd 6 0 0
  let stk0 := readBioWords (kcCid isC1) sh₀ kStkBase 244
  have hlen0 : stk0.length = 244 := by simp [stk0, readBioWords]
  obtain ⟨c1, sh1, _, _, hPop, hnt1, hnp1, hpc1, hregs1, _, him1, hstk1, _, _⟩ :=
    keccak_popCmd_exec cmd hready.notTrapped hready.noPending hready.atLoop hready.imemOk
      hready.fifoEmpty
  have hsp1 : c1.regs.get .sp = kStkBase := by
    rw [hregs1]; simpa [BioRegs.get, BioRegs.set] using hready.spOk
  have ha01 : c1.regs.get .a0 = cmd := by rw [hregs1]; simp [BioRegs.get, BioRegs.set]
  obtain ⟨c2, sh2, _, hDisp, hnt2, hnp2, hsp2, him2, _, _, _, hBranch⟩ :=
    keccak_dispatch_exec hlen0 hnt1 hnp1 hpc1 hsp1 ha01 him1 ((hstk1 244).trans rfl)
  rw [kcEncodeCmd_op (by decide)] at hBranch
  simp only [show (6 : Nat) ≥ 6 ∨ isC1 = true ∧ 6 = 4 by cases isC1 <;> decide,
    ↓reduceIte] at hBranch
  obtain ⟨hpc2, hstk2⟩ := hBranch
  obtain ⟨c3, sh3, _, _, hHalt, htr3, hpc3, hgpr3, hgpio3, hseed3, _, _, _, _⟩ :=
    keccak_haltScrub_exec hlen0 hnt2 hnp2 hpc2 hsp2 him2 hstk2
  have htr := (hPop.trans hDisp).trans hHalt
  simp only [List.append_nil] at htr
  refine ⟨c3, sh3, _, _, htr, htr3, hpc3, hgpr3, hgpio3, fun j hj => ?_⟩
  have hlen3 : (readBioWords (kcCid isC1) sh3 kStkBase 244).length = 244 := by simp [readBioWords]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen3]; omega), Option.getD_some]
  exact hseed3.2 (235 + j) (by rw [hlen3]; omega) (by omega) (by omega)

/-! ## 3. Multi-Command Session Induction, Core 0/1 End-to-End & `qPicoRv32` RTL Refinement -/

/-- Typed session command executed on Core 0 (`isC1 = false`) or Core 1 (`isC1 = true`). -/
inductive KeccakSessionCmd (isC1 : Bool) where
  | sha3_256 (msg : List UInt8) (ws : List (BitVec 32)) (hLen : msg.length < 8192)
      (henc : WordsEncodeBytes ws msg) (clkStart clkEnd : BitVec 30)
  | sha3_512 (msg : List UInt8) (ws : List (BitVec 32)) (hLen : msg.length < 8192)
      (henc : WordsEncodeBytes ws msg) (clkStart clkEnd : BitVec 30)
  | shake256 (msg : List UInt8) (ws : List (BitVec 32)) (outWords : Nat)
      (hLen : msg.length < 8192) (hev : outWords % 2 = 0) (houtLe : outWords ≤ 120)
      (henc : WordsEncodeBytes ws msg) (clkStart clkEnd : BitVec 30)
  | prfCached (nonce : UInt8) (clkStart clkEnd : BitVec 30)
  | sampleNTT (rho : List UInt8) (b0 b1 : UInt8) (ws : List (BitVec 32)) (maxBlocks : Nat)
      (poly : Poly) (hLen : (rho ++ [b0, b1]).length < 8192)
      (henc : WordsEncodeBytes ws (rho ++ [b0, b1]))
      (hsamp : sampleNTT rho b0 b1 maxBlocks = some poly) (clkStart clkEnd : BitVec 30)
  | hThenG (hc0 : isC1 = false) (mWords : List (BitVec 32)) (ek : List UInt8)
      (ekWords : List (BitVec 32)) (hmLen : mWords.length = 8) (hekLen : ek.length < 8192)
      (henc : WordsEncodeBytes ekWords ek) (clkStart clkEnd : BitVec 30)
  | getCyc (resetTotal : Bool) (curClk : BitVec 30)

/-- Pure functional reference state transition for one `KeccakSessionCmd`. -/
noncomputable def evalKeccakCmd {isC1 : Bool} (c : KeccakSessionCmd isC1)
    (seedBuf : List (BitVec 32)) (lastCyc totalCyc : BitVec 32) :
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 32 × BitVec 32 :=
  match c with
  | .sha3_256 msg ws _ _ cs ce =>
    let out := bioSqueezeLoop 17 8 (bioAbsorbPad 17 0x06 msg.length ws)
    let d := kcCycDelta isC1 cs ce
    (kcEncodeCmd 0 msg.length 8 :: ws, out, seedBuf, d, totalCyc + d)
  | .sha3_512 msg ws _ _ cs ce =>
    let out := bioSqueezeLoop 9 16 (bioAbsorbPad 9 0x06 msg.length ws)
    let d := kcCycDelta isC1 cs ce
    (kcEncodeCmd 1 msg.length 16 :: ws, out, (out.drop 8).take 8, d, totalCyc + d)
  | .shake256 msg ws ow _ _ _ _ cs ce =>
    let out := bioSqueezeLoop 17 ow (bioAbsorbPad 17 0x1f msg.length ws)
    let d := kcCycDelta isC1 cs ce
    (kcEncodeCmd 2 msg.length ow :: ws, out, seedBuf, d, totalCyc + d)
  | .prfCached nonce cs ce =>
    let out := bioSqueezeLoop 17 32 (bioPrfCachedState seedBuf nonce)
    let d := kcCycDelta isC1 cs ce
    ([kcEncodeCmd 2 (8192 + nonce.toNat) 32], out, seedBuf, d, totalCyc + d)
  | .sampleNTT rho b0 b1 ws _ poly _ _ _ cs ce =>
    let out := packPolyU16 poly
    let d := kcCycDelta isC1 cs ce
    (kcEncodeCmd 3 (rho ++ [b0, b1]).length 128 :: ws, out, out.drop 120, d, totalCyc + d)
  | .hThenG _ mWords ek ekWords _ _ _ cs ce =>
    let hWords := laneWords (keccakF1600 (bioAbsorbPad 17 0x06 ek.length ekWords)) 0 4
    let gWords := laneWords (keccakF1600 (bioHgAbsorbState (mWords ++ hWords))) 0 8
    let d := kcCycDelta isC1 cs ce
    (kcEncodeCmd 4 ek.length 16 :: (mWords ++ ekWords), gWords, (gWords.drop 8).take 8, d,
      totalCyc + d)
  | .getCyc rst curClk =>
    ([kcEncodeCmd 5 (if rst then 1 else 0) 0], [lastCyc, totalCyc, kcCidBits isC1 ++ curClk],
      seedBuf, lastCyc, if rst then 0#32 else totalCyc)

/-- Pure functional reference I/O streams for a multi-command session (terminated by `OP_HALT`). -/
noncomputable def evalKeccakSession {isC1 : Bool} :
    List (KeccakSessionCmd isC1) → List (BitVec 32) → BitVec 32 → BitVec 32 →
    List (BitVec 32) × List (BitVec 32)
  | [], _, _, _ => ([kcEncodeCmd 6 0 0], [])
  | c :: rest, seed, lastC, totC =>
    let (hi, ho, seed', last', tot') := evalKeccakCmd c seed lastC totC
    let (hiR, hoR) := evalKeccakSession rest seed' last' tot'
    (hi ++ hiR, ho ++ hoR)

private theorem keccak_session_loop {isC1 : Bool} (cmds : List (KeccakSessionCmd isC1)) :
    ∀ {core₀ : BioCoreState} {sh₀ : BioSharedState} {seedBuf : List (BitVec 32)}
      {lastCyc totalCyc : BitVec 32},
      KeccakCmdReady isC1 core₀ sh₀ seedBuf lastCyc totalCyc →
      let (hostIn, hostOut) := evalKeccakSession cmds seedBuf lastCyc totalCyc
      ∃ core₁ sh₁ ops pcs,
        KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ hostIn hostOut ops pcs ∧
        KeccakHaltedScrubbed isC1 core₁ sh₁ := by
  induction cmds with
  | nil =>
    intro core₀ sh₀ seedBuf lastCyc totalCyc hready
    exact keccak_cmd_halt hready
  | cons c rest ih =>
    intro core₀ sh₀ seedBuf lastCyc totalCyc hready
    dsimp only [evalKeccakSession]
    have hStep :
        let (hi, ho, seed', last', tot') := evalKeccakCmd c seedBuf lastCyc totalCyc
        ∃ c1 sh1 ops1 pcs1,
          KeccakStreamExec isC1 core₀ sh₀ c1 sh1 hi ho ops1 pcs1 ∧
          KeccakCmdReady isC1 c1 sh1 seed' last' tot' := by
      cases c with
      | sha3_256 msg ws hL henc cs ce =>
        obtain ⟨c1, sh1, ops1, pcs1, hS, _, hR⟩ := keccak_cmd_sha3_256 cs ce hready hL henc
        exact ⟨c1, sh1, ops1, pcs1, hS, hR⟩
      | sha3_512 msg ws hL henc cs ce =>
        obtain ⟨c1, sh1, ops1, pcs1, hS, _, hR⟩ := keccak_cmd_sha3_512 cs ce hready hL henc
        exact ⟨c1, sh1, ops1, pcs1, hS, hR⟩
      | shake256 msg ws ow hL hev hoL henc cs ce =>
        obtain ⟨c1, sh1, ops1, pcs1, hS, _, hR⟩ := keccak_cmd_shake256 cs ce hready hL hev hoL henc
        exact ⟨c1, sh1, ops1, pcs1, hS, hR⟩
      | prfCached nonce cs ce =>
        obtain ⟨c1, sh1, ops1, pcs1, hS, _, hR⟩ := keccak_cmd_prfCached nonce cs ce hready
        exact ⟨c1, sh1, ops1, pcs1, hS, hR⟩
      | sampleNTT rho b0 b1 ws maxB poly hL henc hsamp cs ce =>
        obtain ⟨c1, sh1, ops1, pcs1, hS, hR⟩ := keccak_cmd_sampleNTT cs ce hready hL henc hsamp
        exact ⟨c1, sh1, ops1, pcs1, hS, hR⟩
      | hThenG hc0 mWords ek ekWords hmL hekL henc cs ce =>
        dsimp only [evalKeccakCmd]
        subst hc0
        obtain ⟨c1, sh1, ops1, pcs1, hS, _, hR⟩ :=
          keccak_cmd_hThenG_c0 cs ce hready hmL hekL henc
        exact ⟨c1, sh1, ops1, pcs1, hS, hR⟩
      | getCyc rst curClk =>
        obtain ⟨c1, sh1, ops1, pcs1, hS, hR⟩ := keccak_cmd_getCyc rst curClk hready
        exact ⟨c1, sh1, ops1, pcs1, hS, hR⟩
    rcases hStep with ⟨c1, sh1, ops1, pcs1, hS1, hR1⟩
    obtain ⟨c2, sh2, ops2, pcs2, hS2, hHalt⟩ := ih hR1
    exact ⟨c2, sh2, _, _, hS1.trans hS2, hHalt⟩

/-- **Unified Core 0 & Core 1 End-to-End Session Theorem (`keccak_session_exec`):**
Starting from `_start` (`pc = 0#32`) on Core 0 (`isC1 = false`) or Core 1 (`isC1 = true`),
executes ANY arbitrary sequence `cmds : List (KeccakSessionCmd isC1)` followed by `OP_HALT`:
- consumes exact `hostIn` and emits exact `hostOut` on `kcFifo isC1`,
- scrubs `K_SEED_BUF` and all 12 secret GPRs and traps cleanly at `kcHaltTrapPc isC1`,
- strictly preserves all other FIFOs, event registers, GPIO, and other cores' IMEMs. -/
theorem keccak_session_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    (cmds : List (KeccakSessionCmd isC1))
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hcfg : KeccakFifoEmptyEvCfg isC1 sh₀.fifoEvents)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = []) :
    let seed0 := (readBioWords (kcCid isC1) sh₀ kStkBase 244).drop 235 |>.take 8
    let (hostIn, hostOut) := evalKeccakSession cmds seed0 0#32 0#32
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ hostIn hostOut ops pcs ∧
      KeccakHaltedScrubbed isC1 core₁ sh₁ ∧
      (∀ f' : FifoId, f' ≠ kcFifo isC1 → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents ∧
      sh₁.gpio = sh₀.gpio ∧
      (∀ other : CoreId, other ≠ kcCid isC1 → sh₁.imems.get other = sh₀.imems.get other) := by
  intro seed0
  obtain ⟨c1, sh1, pcs1, hStart, hReady⟩ := keccak_startup_ready hnt hnp hpc him₀ hcfg hempty
  obtain ⟨c2, sh2, ops2, pcs2, hSess, hHalt⟩ := keccak_session_loop cmds hReady
  have hAll := hStart.trans hSess
  simp only [List.nil_append] at hAll
  have hIso := hAll.preserves_isolation
  exact ⟨c2, sh2, _, _, hAll, hHalt, hIso.1, hIso.2.1, hIso.2.2.1, hIso.2.2.2.1, hIso.2.2.2.2⟩

/-- **Concrete Core 0 (`baoweb_2k1p_768_c0` / `K0` / `FIFO0`) End-to-End Headline:**
combines static firmware certification (`PqcImageStaticOk`, `0 x19`, `0 x28`/`x29`) with full
multi-command functional correctness (including fused `H`-then-`G`), secret scrub on halt, and
strict multi-core isolation. -/
theorem baoweb_2k1p_768_c0_end_to_end {core₀ : BioCoreState} {sh₀ : BioSharedState}
    (cmds : List (KeccakSessionCmd false))
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him₀ : KeccakImemLoaded false sh₀.imems)
    (hcfg : KeccakFifoEmptyEvCfg false sh₀.fifoEvents)
    (hempty : (sh₀.fifos.get ⟨0, by decide⟩).entries = []) :
    let seed0 := (readBioWords 0 sh₀ kStkBase 244).drop 235 |>.take 8
    let (hostIn, hostOut) := evalKeccakSession cmds seed0 0#32 0#32
    (PqcImageStaticOk baoweb_2k1p_768_c0 ∧
      checkNoX19RawHalfwords baoweb_2k1p_768_c0.execHalfwords = true ∧
      checkKeccakNoX28X29RawHalfwords baoweb_2k1p_768_c0.execHalfwords = true) ∧
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec false core₀ sh₀ core₁ sh₁ hostIn hostOut ops pcs ∧
      KeccakHaltedScrubbed false core₁ sh₁ ∧
      (∀ f' : FifoId, f' ≠ ⟨0, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents ∧
      sh₁.gpio = sh₀.gpio ∧
      (∀ other : CoreId, other ≠ 0 → sh₁.imems.get other = sh₀.imems.get other) :=
  ⟨baoweb_2k1p_768_c0_static_ok, keccak_session_exec cmds hnt hnp hpc him₀ hcfg hempty⟩

/-- **Concrete Core 1 (`baoweb_2k1p_768_c1` / `K1` / `FIFO1`) End-to-End Headline:**
combines static firmware certification (`PqcImageStaticOk`, `0 x19`, `0 x28`/`x29`) with full
multi-command functional correctness, secret scrub on halt, and strict multi-core isolation. -/
theorem baoweb_2k1p_768_c1_end_to_end {core₀ : BioCoreState} {sh₀ : BioSharedState}
    (cmds : List (KeccakSessionCmd true))
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him₀ : KeccakImemLoaded true sh₀.imems)
    (hcfg : KeccakFifoEmptyEvCfg true sh₀.fifoEvents)
    (hempty : (sh₀.fifos.get ⟨1, by decide⟩).entries = []) :
    let seed0 := (readBioWords 1 sh₀ kStkBase 244).drop 235 |>.take 8
    let (hostIn, hostOut) := evalKeccakSession cmds seed0 0#32 0#32
    (PqcImageStaticOk baoweb_2k1p_768_c1 ∧
      checkNoX19RawHalfwords baoweb_2k1p_768_c1.execHalfwords = true ∧
      checkKeccakNoX28X29RawHalfwords baoweb_2k1p_768_c1.execHalfwords = true) ∧
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec true core₀ sh₀ core₁ sh₁ hostIn hostOut ops pcs ∧
      KeccakHaltedScrubbed true core₁ sh₁ ∧
      (∀ f' : FifoId, f' ≠ ⟨1, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents ∧
      sh₁.gpio = sh₀.gpio ∧
      (∀ other : CoreId, other ≠ 1 → sh₁.imems.get other = sh₀.imems.get other) :=
  ⟨baoweb_2k1p_768_c1_static_ok, keccak_session_exec cmds hnt hnp hpc him₀ hcfg hempty⟩

/-- **`qPicoRv32` Synthesized RTL Hardware Refinement
  (`baoweb_2k1p_768_keccak_qPicoRv32_refines`):**
Lifts any `n`-step `BioIsa` execution of Core 0 (`isC1 = false`) or Core 1 (`isC1 = true`)
satisfying an inductive `StepPrecondStream` invariant directly to the `1,202`-FF Quartz
`qPicoRv32` gate-level RTL stream (`runPicoCoreStream`), with exact `CoreBoundaryRel`. -/
theorem baoweb_2k1p_768_keccak_qPicoRv32_refines (isC1 : Bool) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel (kcCid isC1) q core shared)
    (Inv : BioCoreState → BioSharedState → Prop) (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream (kcCid isC1) c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore (kcCid isC1) c sh stepEnv
      Inv c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps (kcCid isC1) core shared stepEnvs
      runPicoCoreStream (kcCid isC1) q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel (kcCid isC1) q' core' shared' :=
  qPicoRv32_refines_bioCoreSteps_stream (kcCid isC1) q core shared envs readys t0 n hlive hrel
    Inv hInv0 hInvPre hInvNext

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
