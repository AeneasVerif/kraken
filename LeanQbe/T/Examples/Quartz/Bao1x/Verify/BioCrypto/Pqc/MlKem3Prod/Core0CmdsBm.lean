/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0CmdsBasic
import Kraken.RISCV.Regs

/-!
# Core 0 Command 8 `.L_cmd_basemul_mac` (`MlKem3Prod.Core0CmdsBm`)

Zero-Kraken-TCB `Core0HostExec` verification for CMD 8 `.L_cmd_basemul_mac` (`0x7c0..0x858`)
in both input formats (`dec12 = false`: 128 packed-u16 words; `dec12 = true`: 96 12-bit packed
words) and both store/accumulate modes (`mac = false` overwrite, `mac = true` SWAR-MAC):
1. **`bmPairUpdate` / `bmU16Loop` / `bmDec12Loop`**: exact functional specs matching `.L_bm_pair`.
2. **`c0_cmd_basemul_mac_exec`**: full `Core0HostExec` theorem returning to `.L_cmd_loop` (`0x020`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Pure Specifications for Packed-U16 & 12-Bit BaseMul-MAC -/

/-- Single-pair update to `polyA[idx]` matching `c0_bm_pair_exec`. -/
def bmPairUpdate (mac : BitVec 32) (a0 a1 idx : Nat)
    (polyA vecBuf : List (BitVec 32)) : List (BitVec 32) :=
  let vWord := vecBuf.getD idx 0#32
  let prod := bmPairWord a0 a1 (swarLo16 vWord.toNat) (swarHi16 vWord.toNat) idx
  let outWord := if mac == 0#32 then prod else prod + polyA.getD idx 0#32
  polyA.set idx outWord

theorem bmPairUpdate_length (mac : BitVec 32) (a0 a1 idx : Nat)
    (polyA vecBuf : List (BitVec 32)) :
    (bmPairUpdate mac a0 a1 idx polyA vecBuf).length = polyA.length := by
  simp [bmPairUpdate]

/-- 128-pair packed-u16 BaseMul-MAC loop (`dec12 = false`). -/
def bmU16Loop (mac : BitVec 32) (vecBuf : List (BitVec 32)) :
    Nat → List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | _, pA, [] => pA
  | idx, pA, w :: ws =>
    let a0 := (w &&& c0Mask16).toNat
    let a1 := (w >>> 16).toNat
    bmU16Loop mac vecBuf (idx + 1) (bmPairUpdate mac a0 a1 idx pA vecBuf) ws

theorem bmU16Loop_length (mac : BitVec 32) (vecBuf : List (BitVec 32)) :
    ∀ idx pA ws, (bmU16Loop mac vecBuf idx pA ws).length = pA.length
  | _, _, [] => rfl
  | idx, pA, _ :: ws => by
    unfold bmU16Loop; rw [bmU16Loop_length, bmPairUpdate_length]

/-- One 12-bit extraction from the bit-buffer `(bb, nb, ws)` matching `0x800..0x838`. -/
def bmDec12Extract (bb : BitVec 32) (nb : Nat) (ws : List (BitVec 32)) :
    BitVec 32 × BitVec 32 × Nat × List (BitVec 32) × List BioIoOp :=
  if nb < 12 then
    match ws with
    | [] => (0#32, bb, nb, [], [])
    | w :: rest =>
      let raw := bb ||| (w <<< nb)
      (raw &&& 0xfff#32, w >>> (12 - nb), nb + 20, rest, [.fifoPop ⟨0, by decide⟩ w])
  else
    (bb &&& 0xfff#32, bb >>> 12, nb - 12, ws, [])

/-- Number of 32-bit words consumed by `n` 12-bit extractions starting from `nb`. -/
def bmDec12WordCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, nb => if nb < 12 then 1 + bmDec12WordCount n (nb + 20) else bmDec12WordCount n (nb - 12)

theorem bmDec12WordCount_256 : bmDec12WordCount 256 0 = 96 := by
  have hstep : ∀ k, bmDec12WordCount (8 * (k + 1)) 0 = 3 + bmDec12WordCount (8 * k) 0 := fun k => by
    simp [show 8 * (k + 1) = 8 * k + 8 by omega, bmDec12WordCount]; omega
  have hgen : ∀ k, bmDec12WordCount (8 * k) 0 = 3 * k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k, ih]; omega
  exact hgen 32

/-- 128-pair 12-bit packed BaseMul-MAC loop (`dec12 = true`). -/
def bmDec12Loop (mac : BitVec 32) (vecBuf : List (BitVec 32)) :
    Nat → Nat → List (BitVec 32) → BitVec 32 → Nat → List (BitVec 32) →
    List (BitVec 32) × List BioIoOp × List (BitVec 32)
  | 0, _, pA, _, _, ws => (pA, [], ws)
  | n + 1, idx, pA, bb, nb, ws =>
    let (c0, bb1, nb1, ws1, ops0) := bmDec12Extract bb nb ws
    let (c1, bb2, nb2, ws2, ops1) := bmDec12Extract bb1 nb1 ws1
    let pA' := bmPairUpdate mac c0.toNat c1.toNat idx pA vecBuf
    let (pAF, opsR, wsF) := bmDec12Loop mac vecBuf n (idx + 1) pA' bb2 nb2 ws2
    (pAF, ops0 ++ ops1 ++ opsR, wsF)

/-! ## 2. PC Traces -/

noncomputable def bmU16IterPcs (macZero : Bool) (idx : Nat) : List (BitVec 32) :=
  [0x7d0#32, 0x7d4#32, 0x7d8#32, 0x7dc#32] ++
  fetchPcsOfLeak (bmPairLeak 0x7e0#32 idx macZero) ++
  [0x7e0#32, 0x7e4#32, 0x7e6#32, 0x7e8#32, 0x7ec#32]

def bmDec12ExtPcs (nb : Nat) (first : Bool) : List (BitVec 32) :=
  [0x800#32, 0x804#32] ++
  (if nb < 12 then
    [0x808#32, 0x80c#32, 0x810#32, 0x814#32, 0x818#32, 0x81c#32, 0x820#32, 0x824#32]
   else [0x828#32, 0x82c#32, 0x82e#32]) ++
  [0x830#32, 0x834#32, 0x838#32] ++ (if first then [0x83c#32, 0x83e#32] else [])

noncomputable def bmDec12LoopPcs (macZero : Bool) : Nat → Nat → Nat → List (BitVec 32)
  | 0, _, _ => []
  | n + 1, idx, nb =>
    let nb1 := if nb < 12 then nb + 20 else nb - 12
    let nb2 := if nb1 < 12 then nb1 + 20 else nb1 - 12
    [0x7fc#32] ++ bmDec12ExtPcs nb true ++ bmDec12ExtPcs nb1 false ++
    [0x840#32] ++ fetchPcsOfLeak (bmPairLeak 0x844#32 idx macZero) ++
    [0x844#32, 0x848#32, 0x84a#32, 0x84c#32, 0x850#32] ++
    bmDec12LoopPcs macZero n (idx + 1) nb2

noncomputable def c0CmdBasemulMacPcs (flags : BitVec 32) : List (BitVec 32) :=
  [0x7c0#32, 0x7c2#32, 0x7c4#32, 0x7c6#32, 0x7c8#32, 0x7cc#32] ++
  if (flags &&& 2#32) == 0#32 then
    ((List.range 128).map (bmU16IterPcs (flags == 0#32))).flatten ++ [0x7f0#32]
  else
    [0x7f4#32, 0x7f8#32, 0x7fa#32] ++
    bmDec12LoopPcs ((flags &&& 1#32) == 0#32) 128 0 0 ++ [0x854#32]

/-! ## 3. Single-Extraction Helper (`0x800..0x840`) -/

private theorem c0_bm_dec12_extract_exec {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf ws : List (BitVec 32)} {nb : Nat} {bb a0Val : BitVec 32} {first : Bool}
    (hs : Core0SramState c sh st pA vecBuf) (hreg : Core0RegInv c.regs)
    (hnb : nb < 32) (hpc : c.pc = 0x800#32)
    (hx13 : c.regs.X13 = bb) (hx14 : c.regs.X14 = a0Val)
    (ha0Sign : a0Val.msb = first) (hx26 : c.gpioMask = BitVec.ofNat 32 nb)
    (hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = ws)
    (hne : nb < 12 → ws ≠ []) :
    let res := bmDec12Extract bb nb ws
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      Core0HostExec c sh c₁ sh₁ res.2.2.2.2 (bmDec12ExtPcs nb first) ∧
      Core0SramState c₁ sh₁ st pA vecBuf ∧ Core0RegInv c₁.regs ∧
      c₁.pc = (if first then 0x800#32 else 0x840#32) ∧
      c₁.regs.X10 = res.1 ∧ c₁.regs.X13 = res.2.1 ∧
      c₁.regs.X14 = (if first then res.1 else a0Val) ∧
      c₁.gpioMask = BitVec.ofNat 32 res.2.2.1 ∧
      (∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 13, 14] → c₁.regs.get r = c.regs.get r) ∧
      c₁.eventMask = c.eventMask ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = res.2.2.2.1 ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh.fifos.get fid) ∧
      sh₁.eventBits = sh.eventBits ∧ sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
  have hsge : (!((BitVec.ofNat 32 nb).slt 12#32)) = decide (12 ≤ nb) := by
    simp only [BitVec.slt, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : nb < 2 ^ 32), show (12#32 : BitVec 32).toNat = 12 from rfl]
    have h1 : Int.bmod ((nb : Nat) : Int) (2 ^ 32) = ((nb : Nat) : Int) := by
      rw [Int.bmod_def]; split <;> omega
    have h2 : Int.bmod ((12 : Nat) : Int) (2 ^ 32) = 12 := by decide
    rw [h1, h2]
    by_cases h : 12 ≤ nb <;> (simp [h]; omega)
  let brPc : BitVec 32 := if nb < 12 then 0x808#32 else 0x828#32
  obtain ⟨cB, shB, stB, pB, vbB, rfB, hBr, hsB, hpcB, hregB, hgpB, hevB,
      ⟨hstB, hpB, hvbB, hBx5, hBpres⟩, hfB, heB, hfeB⟩ :=
    c0_lift_subr_pcs (lo := 0x800) (hi := 0x808) (pc₀ := 0x800) (ra := brPc)
      (L := [.fetch 0x800#32 4, .fetch 0x804#32 4, .branch (decide (12 ≤ nb))])
      (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧ rf.get .x5 = 12#32 ∧
        ∀ r : Reg, r ≠ .x5 → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide : ([0x800#32, 0x804#32].all c0PcPure) =
        true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hs hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx26' : dr.get .x26 = BitVec.ofNat 32 nb := by
          rw [hregs, c.toScratchRegFile_get_x26]
          exact hx26
        bct_step ⟨.ADDI .x5 .x0 (.int64 12)⟩
        rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 12) = 12#32 by decide]
        bct_step ⟨.BGE .x26 .x5 (.int64 36)⟩; rw [hx26', hsge]
        by_cases hlt : nb < 12
        · simp only [show decide (12 ≤ nb) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
            Kraken.Effects.All]
          refine .done _ ⟨by
            simp only [brPc, hlt,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x808 (by decide)).symm,
            ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, by simp⟩
        · simp only [show decide (12 ≤ nb) = true by simp; omega, ↓reduceIte]
          bct_jmp 0x804 0x808 36 0x828
          refine .done _ ⟨by
            simp only [brPc, hlt,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x828 (by decide)).symm,
            ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
                by simp⟩)
  rw [hstB, hpB, hvbB] at hsB
  have hBrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x5 → cB.regs.get r = c.regs.get r := fun r hr h5 => by
    rw [hregB r hr, hBpres r h5, c.toScratchRegFile_get_lt16 hr]
  have hBgp : cB.gpioMask = BitVec.ofNat 32 nb := by
    rw [hgpB, hBpres .x26 (by decide), c.toScratchRegFile_get_x26]; exact hx26
  have hBev : cB.eventMask = c.eventMask := by
    rw [hevB, hBpres .x27 (by decide), c.toScratchRegFile_get_x27]
  -- Mid: either refill (`nb < 12`) or have (`12 ≤ nb`), landing at `0x830` with `(raw, bb', nb')`
  have hMid : ∃ (cM : BioCoreState) (shM : BioSharedState) (rawV bb' : BitVec 32) (nb' : Nat)
      (ws' : List (BitVec 32)) (opsM : List BioIoOp),
      Core0HostExec cB shB cM shM opsM
        (if nb < 12 then [0x808#32, 0x80c#32, 0x810#32, 0x814#32, 0x818#32, 0x81c#32, 0x820#32,
          0x824#32]
         else [0x828#32, 0x82c#32, 0x82e#32]) ∧
      Core0SramState cM shM st pA vecBuf ∧ Core0RegInv cM.regs ∧ cM.pc = 0x830#32 ∧
      cM.regs.X10 = rawV ∧ cM.regs.X13 = bb' ∧ cM.gpioMask = BitVec.ofNat 32 nb' ∧
      (∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 13] → cM.regs.get r = c.regs.get r) ∧
      cM.eventMask = c.eventMask ∧
      (shM.fifos.get ⟨0, by decide⟩).entries = ws' ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shM.fifos.get fid = sh.fifos.get fid) ∧
      shM.eventBits = sh.eventBits ∧ shM.fifoEvents = sh.fifoEvents ∧
      bmDec12Extract bb nb ws = (rawV &&& 0xfff#32, bb', nb', ws', opsM) := by
    by_cases hlt : nb < 12
    · match ws, hne hlt, hf0 with
      | [], hne0, _ => exact absurd rfl hne0
      | w :: wsRest, _, hf0 =>
        have hpcB' : cB.pc = 0x808#32 := by simpa [brPc, hlt] using hpcB
        obtain ⟨dP, hdecP, hszP, hopP, hwfP⟩ := c0_bioDecode_spec hsB.2.2.1 0x808 4
          (.ADDI .x6 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
        rw [← hpcB'] at hdecP
        let cP : BioCoreState := { setBioScratch cB .x6 w with pc := 0x80c#32 }
        let shP : BioSharedState :=
          { shB with fifos := shB.fifos.set ⟨0, by decide⟩ (shB.fifos.get ⟨0, by decide⟩).pop.2 }
        have hPop : ∀ clk, CoreIoExec 0 cB shB [clk] cP shP [.fifoPop ⟨0,
          by decide⟩ w] [0x808#32] :=
          fun clk => by
            have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x6) (isAdd := false) clk
              hsB.1 hsB.2.1 hdecP hwfP (by simpa [fifoReg] using hopP) (by decide) (by decide)
              (by rw [hfB]; exact hf0)
            rw [hpcB', hszP, show ((0x808#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
              0x80c#32 by decide] at h
            exact h
        have hsP : Core0SramState cP shP st pA vecBuf :=
          ⟨hsB.1, hsB.2.1, hsB.2.2.1, hstL, hpL, hvL,
           hsB.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2⟩
        have hsh1 : (BitVec.ofNat 32 nb).toNat % 32 = nb := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 32), Nat.mod_eq_of_lt hnb]
        have hsub1 : (12#32 : BitVec 32) - BitVec.ofNat 32 nb = BitVec.ofNat 32 (12 - nb) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have hsh2 : (BitVec.ofNat 32 (12 - nb)).toNat % 32 = 12 - nb := by
          rw [BitVec.toNat_ofNat]; omega
        have hsub2 : (32#32 : BitVec 32) - BitVec.ofNat 32 (12 - nb) = BitVec.ofNat 32 (nb + 20) :=
          by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        obtain ⟨cM, shM, stM, pM, vbM, rfM, hRef, hsM, hpcM, hregM, hgpM, hevM,
            ⟨hstM, hpM, hvbM, hMx10, hMx13, hMx26, hMpres⟩, hfM, heM, hfeM⟩ :=
          c0_lift_subr_pcs (lo := 0x80c) (hi := 0x828) (pc₀ := 0x80c) (ra := 0x830#32)
            (L := [.fetch 0x80c#32 4, .fetch 0x810#32 4, .fetch 0x814#32 4, .fetch 0x818#32 4,
                   .fetch 0x81c#32 4, .fetch 0x820#32 4, .fetch 0x824#32 4, .jump])
            (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧
              rf.get .x10 = bb ||| (w <<< nb) ∧ rf.get .x13 = w >>> (12 - nb) ∧
              rf.get .x26 = BitVec.ofNat 32 (nb + 20) ∧
              ∀ r : Reg, r.toNat ∉ [7, 10, 13, 26] → rf.get r = cP.toScratchRegFile.get r)
            (by decide) (by decide) (by decide) (by decide)
            (fun pc hpc' => List.all_eq_true.mp (by decide :
              ([0x80c#32, 0x810#32, 0x814#32, 0x818#32, 0x81c#32, 0x820#32,
                0x824#32].all c0PcPure) = true) pc
              (by simpa [fetchPcsOfLeak] using hpc'))
            hsP rfl
            (fun d R hregs hmem => by
              rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
              have hx5' : dr.get .x5 = 12#32 := by
                rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
                exact (hregB .x5 (by decide)).trans hBx5
              have hx6' : dr.get .x6 = w := by
                rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
                rfl
              have hx13' : dr.get .x13 = bb := by
                rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
                exact (hBrc .x13 (by decide) (by decide)).trans hx13
              have hx26' : dr.get .x26 = BitVec.ofNat 32 nb := by
                rw [hregs, cP.toScratchRegFile_get_x26]
                exact hBgp
              bct_step ⟨.SLL .x7 .x6 .x26⟩; rw [hx6', hx26', hsh1]
              bct_step ⟨.OR .x10 .x13 .x7⟩; rw [hx13']
              bct_step ⟨.SUB .x7 .x5 .x26⟩; rw [hx5', hx26', hsub1]
              bct_step ⟨.SRL .x13 .x6 .x7⟩; rw [hx6', hsh2]
              bct_step ⟨.ADDI .x26 .x0 (.int64 32)⟩
              rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 32) =
                32#32 by decide]
              bct_step ⟨.SUB .x26 .x26 .x7⟩; rw [hsub2]
              bct_step ⟨.JAL .x0 (.int64 12)⟩
              bct_jmp 0x824 0x828 12 0x830
              refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x830 (by decide)).symm,
                ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_same],
                  fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                    rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
        rw [hstM, hpM, hvbM] at hsM
        have hMrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 13] → cM.regs.get r =
          c.regs.get r :=
          fun r hr hnm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
            rw [hregM r hr, hMpres r (by simp [hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2]; omega),
              cP.toScratchRegFile_get_lt16 hr]
            have hPc : cP.regs.get r = cB.regs.get r := by
              cases r <;> first | rfl | exact absurd rfl hnm.2.1 | exact absurd hr (by decide)
            rw [hPc, hBrc r hr (reg_ne_of_toNat_ne hnm.1)]
        refine ⟨cM, shM, bb ||| (w <<< nb), w >>> (12 - nb), nb + 20, wsRest, [.fifoPop ⟨0,
          by decide⟩ w],
          by simpa [hlt,
            fetchPcsOfLeak] using (Core0HostExec.of_single hPop).trans
              (Core0HostExec.of_coreIoExec hRef),
          hsM, core0RegInv_of_pres hreg hMrc (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hpcM, (hregM .x10 (by decide)).trans hMx10, (hregM .x13 (by decide)).trans hMx13,
          hgpM.trans hMx26, hMrc,
          by rw [hevM, hMpres .x27 (by decide), cP.toScratchRegFile_get_x27]; exact hBev,
          by rw [hfM]; dsimp only [shP]; rw [Vec4.get_set_same, hfB]
             cases hf : sh.fifos.get ⟨0, by decide⟩ with
             | mk es lr => simp only [hf] at hf0; simp [BioFifo.pop, hf0],
          fun fid h0 => by rw [hfM]; dsimp only [shP]; rw [Vec4.get_set_of_ne _ (Ne.symm h0), hfB],
          heM.trans heB, hfeM.trans hfeB, by simp [bmDec12Extract, hlt]⟩
    · have hpcB' : cB.pc = 0x828#32 := by simpa [brPc, hlt] using hpcB
      have hsub12 : BitVec.ofNat 32 nb + BitVec.setWidth 32 (Int64.toBitVec (-12)) =
          BitVec.ofNat 32 (nb - 12) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (BitVec.setWidth 32 (Int64.toBitVec (-12))).toNat = 2 ^ 32 - 12 by decide]; omega
      obtain ⟨cM, shM, stM, pM, vbM, rfM, hHave, hsM, hpcM, hregM, hgpM, hevM,
          ⟨hstM, hpM, hvbM, hMx10, hMx13, hMx26, hMpres⟩, hfM, heM, hfeM⟩ :=
        c0_lift_subr_pcs (lo := 0x828) (hi := 0x830) (pc₀ := 0x828) (ra := 0x830#32)
          (L := [.fetch 0x828#32 4, .fetch 0x82c#32 2, .fetch 0x82e#32 2])
          (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧
            rf.get .x10 = bb ∧ rf.get .x13 = bb >>> 12 ∧ rf.get .x26 = BitVec.ofNat 32 (nb - 12) ∧
            ∀ r : Reg, r.toNat ∉ [10, 13, 26] → rf.get r = cB.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc' => List.all_eq_true.mp (by decide :
            ([0x828#32, 0x82c#32, 0x82e#32].all c0PcPure) = true) pc
            (by simpa [fetchPcsOfLeak] using hpc'))
          hsB hpcB'
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx13' : dr.get .x13 = bb := by
              rw [hregs, cB.toScratchRegFile_get_lt16 (by decide)]
              exact (hBrc .x13 (by decide) (by decide)).trans hx13
            have hx26' : dr.get .x26 = BitVec.ofNat 32 nb := by
              rw [hregs, cB.toScratchRegFile_get_x26]
              exact hBgp
            bct_step ⟨.ADDI .x10 .x13 (.int64 0)⟩; rw [hx13']
            bct_step ⟨.SRLI .x13 .x13 12⟩; rw [hx13']
            bct_step ⟨.ADDI .x26 .x26 (.int64 (-12))⟩; rw [hx26', hsub12]
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x830 (by decide)).symm,
              ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_same],
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
      rw [hstM, hpM, hvbM] at hsM
      have hMrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 13] → cM.regs.get r =
        c.regs.get r :=
        fun r hr hnm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
          rw [hregM r hr, hMpres r (by simp [hnm.2.2.2.1, hnm.2.2.2.2]; omega),
            cB.toScratchRegFile_get_lt16 hr, hBrc r hr (reg_ne_of_toNat_ne hnm.1)]
      refine ⟨cM, shM, bb, bb >>> 12, nb - 12, ws, [],
        by simpa [hlt, fetchPcsOfLeak] using Core0HostExec.of_coreIoExec hHave,
        hsM, core0RegInv_of_pres hreg hMrc (by decide) (by decide) (by decide) (by decide)
          (by decide),
        hpcM, (hregM .x10 (by decide)).trans hMx10, (hregM .x13 (by decide)).trans hMx13,
        hgpM.trans hMx26, hMrc,
        by rw [hevM, hMpres .x27 (by decide), cB.toScratchRegFile_get_x27]; exact hBev,
        by rw [hfM, hfB]; exact hf0, fun fid _ => by rw [hfM, hfB],
        heM.trans heB, hfeM.trans hfeB, by simp [bmDec12Extract, hlt]⟩
  obtain ⟨cM, shM, rawV, bb', nb', ws', opsM, hMidEx, hsM, hregM, hpcM, hMx10, hMx13, hMx26,
      hMrc, hMev, hfM0, hfMOth, heM, hfeM, hResEq⟩ := hMid
  -- Tail (`0x830..0x840`): mask `0xfff`, branch `bgez x14, 0x840`, else `mv x14, x10; j 0x800`
  have hbgez : (!(a0Val.slt 0#32)) = !first := by
    rw [BitVec.slt_zero_eq_msb, ha0Sign]
  let endPc : BitVec 32 := if first then 0x800#32 else 0x840#32
  let tailLk : LeakTrace 32 :=
    [.fetch 0x830#32 4, .fetch 0x834#32 4, .fetch 0x838#32 4, .branch (!first)] ++
    if first then [.fetch 0x83c#32 2, .fetch 0x83e#32 2, .jump] else []
  obtain ⟨cT, shT, stT, pT, vbT, rfT, hTail, hsT, hpcT, hregT, hgpT, hevT,
      ⟨hstT, hpT, hvbT, hTx10, hTx14, hTpres⟩, hfT, heT, hfeT⟩ :=
    c0_lift_subr_pcs (lo := 0x830) (hi := 0x840) (pc₀ := 0x830) (ra := endPc) (L := tailLk)
      (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧
        rf.get .x10 = rawV &&& 0xfff#32 ∧
        rf.get .x14 = (if first then rawV &&& 0xfff#32 else a0Val) ∧
        ∀ r : Reg, r.toNat ∉ [6, 10, 14] → rf.get r = cM.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (by
        intro pc hpc'
        cases first
        · simp only [tailLk, Bool.not_false, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hpc'
          rcases hpc' with rfl | rfl | rfl <;> decide
        · simp only [tailLk, Bool.not_true, ↓reduceIte, fetchPcsOfLeak, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpc'
          rcases hpc' with rfl | rfl | rfl | rfl | rfl <;> decide)
      hsM hpcM
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx9' : dr.get .x9 = c0Mask16 := by
          rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
          exact hregM.2.2.2.2
        have hx10' : dr.get .x10 = rawV := by
          rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
          exact hMx10
        have hx14' : dr.get .x14 = a0Val := by
          rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
          exact (hMrc .x14 (by decide) (by decide)).trans hx14
        bct_step ⟨.SRLI .x6 .x9 4⟩; rw [hx9', show c0Mask16 >>> 4 = 0xfff#32 by decide]
        bct_step ⟨.AND .x10 .x10 .x6⟩; rw [hx10']
        bct_step ⟨.BGE .x14 .x0 (.int64 8)⟩; rw [hx14', hbgez]
        cases first
        · simp only [Bool.not_false, ↓reduceIte]
          bct_jmp 0x838 0x83c 8 0x840
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x840 (by decide)).symm,
            ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, hx14'],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩,
            by simp [tailLk]⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          bct_step ⟨.ADD .x14 .x0 .x10⟩; rw [BitVec.zero_add]
          bct_step ⟨.JAL .x0 (.int64 (-62))⟩
          bct_jmp 0x83e 0x840 (-62) 0x800
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x800 (by decide)).symm,
            ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩,
            by simp [tailLk]⟩)
  rw [hstT, hpT, hvbT] at hsT
  have hTrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 13, 14] → cT.regs.get r =
    c.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hregT r hr, hTpres r (by simp [hnm.2.1, hnm.2.2.2.1, hnm.2.2.2.2.2]),
        cM.toScratchRegFile_get_lt16 hr, hMrc r hr (by
          simp [hnm.1, hnm.2.1, hnm.2.2.1,
            hnm.2.2.2.1, hnm.2.2.2.2.1])]
  rw [hResEq]
  refine ⟨cT, shT, ?_, hsT,
    core0RegInv_of_pres hreg hTrc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpcT, (hregT .x10 (by decide)).trans hTx10,
    by change cT.regs.get .x13 = _; rw [hregT .x13 (by decide), hTpres .x13 (by decide),
      cM.toScratchRegFile_get_lt16 (by decide)]; exact hMx13,
    (hregT .x14 (by decide)).trans hTx14,
    by rw [hgpT, hTpres .x26 (by decide), cM.toScratchRegFile_get_x26]; exact hMx26,
    hTrc, by rw [hevT, hTpres .x27 (by decide), cM.toScratchRegFile_get_x27]; exact hMev,
    by rw [hfT]; exact hfM0, fun fid h0 => by rw [hfT]; exact hfMOth fid h0,
    heT.trans heM, hfeT.trans hfeM⟩
  have hAll :=
    ((Core0HostExec.of_coreIoExec hBr).trans hMidEx).trans (Core0HostExec.of_coreIoExec hTail)
  cases first <;>
  · simp only [bmDec12ExtPcs, tailLk, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      fetchPcsOfLeak, List.append_nil, List.nil_append, List.append_assoc] at hAll ⊢
    exact hAll

/-! ## 4. Full CMD 8 `.L_cmd_basemul_mac` (`0x7c0..0x858`) Theorem -/

private theorem c0_bm_dec12_loop_exec {st vecBuf rest : List (BitVec 32)} {mac : BitVec 32} :
    ∀ (n idx nb : Nat) (pA ws' : List (BitVec 32)) (bb : BitVec 32)
      (c : BioCoreState) (sh : BioSharedState),
      idx + n = 128 → 1 ≤ n → nb < 32 → ws'.length = bmDec12WordCount (2 * n) nb →
      Core0SramState c sh st pA vecBuf → Core0RegInv c.regs → c.pc = 0x7fc#32 →
      c.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X12 = c0PolyABase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X13 = bb → c.regs.X15 = mac →
      c.gpioMask = BitVec.ofNat 32 nb → c.eventMask = BitVec.ofNat 32 idx →
      (sh.fifos.get ⟨0, by decide⟩).entries = ws' ++ rest →
      let res := bmDec12Loop mac vecBuf n idx pA bb nb (ws' ++ rest)
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE (ws'.map (BioIoOp.fifoPop ⟨0, by decide⟩))
          (bmDec12LoopPcs (mac == 0#32) n idx nb) ∧
        Core0SramState cE shE st res.1 vecBuf ∧ Core0RegInv cE.regs ∧ cE.pc = 0x854#32 ∧
        (shE.fifos.get ⟨0, by decide⟩).entries = rest ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shE.fifos.get fid = sh.fifos.get fid) ∧
        shE.eventBits = sh.eventBits ∧ shE.fifoEvents = sh.fifoEvents := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ m ih =>
    intro idx nb pA ws' bb c sh hsum _ hnb hwl hs hreg hpc' hx11' hx12' hx13' hx15' hx26' hx27' hf0C
    have hvL := hs.2.2.2.2.2.1
    obtain ⟨cS, shS, stS, pS, vbS, rfS, hSet14, hsS, hpcS, hregS, hgpS, hevS,
        ⟨hstS, hpS, hvbS, hSx14, hSpres⟩, hfS, heS, hfeS⟩ :=
      c0_lift_subr_pcs (lo := 0x7fc) (hi := 0x800) (pc₀ := 0x7fc) (ra := 0x800#32)
        (L := [.fetch 0x7fc#32 4])
        (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧ rf.get .x14 = 0xffffffff#32 ∧
          ∀ r : Reg, r ≠ .x14 → rf.get r = c.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc'' => by
          simp only [fetchPcsOfLeak,
            List.mem_singleton] at hpc''; rw [hpc'']; decide)
        hs hpc'
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
          bct_step ⟨.ADDI .x14 .x0 (.int64 (-1))⟩
          rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
            0xffffffff#32 by decide]
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x800 (by decide)).symm,
            ⟨st, pA, vecBuf, hs.2.2.2.1, hs.2.2.2.2.1, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_same],
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
    rw [hstS, hpS, hvbS] at hsS
    have hSrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x14 → cS.regs.get r = c.regs.get r :=
      fun r hr h14 => by
      rw [hregS r hr, hSpres r h14, c.toScratchRegFile_get_lt16 hr]
    have hregS' := core0RegInv_of_pres (clob := [14]) hreg
      (fun r hr hnm => hSrc r hr (reg_ne_of_toNat_ne (show r.toNat ≠ Reg.x14.toNat by
        simp only [List.mem_singleton] at hnm; exact hnm)))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hne1 : nb < 12 → ws' ++ rest ≠ [] := fun hlt hnil => by
      have := congrArg List.length hnil
      simp only [List.length_append, List.length_nil] at this
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, bmDec12WordCount, ite_eq_left hlt] at hwl
      omega
    obtain ⟨c1, sh1, hEx1, hs1, hreg1, hpc1, h1x10, h1x13, h1x14, h1x26, h1rc, h1ev, hf10, hf1Oth,
      he1, hfe1⟩ :=
      c0_bm_dec12_extract_exec (first := true) (a0Val := 0xffffffff#32) hsS hregS' hnb hpcS
        ((hSrc .x13 (by decide) (by decide)).trans hx13') ((hregS .x14 (by decide)).trans hSx14)
        (by decide) (by rw [hgpS, hSpres .x26 (by decide), c.toScratchRegFile_get_x26]; exact hx26')
        (by rw [hfS]; exact hf0C) hne1
    let e1 := bmDec12Extract bb nb (ws' ++ rest)
    have h4096 : ∀ x : BitVec 32, (x &&& 0xfff#32).toNat < 4096 := fun x => by
      rw [BitVec.toNat_and, show (0xfff#32 : BitVec 32).toNat = 2 ^ 12 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have he1S : ∃ ws1, e1.2.2.2.1 = ws1 ++ rest ∧ ws1.length = bmDec12WordCount (2 * m +
      1) e1.2.2.1 ∧
        e1.2.2.1 < 32 ∧ e1.1.toNat < 4096 ∧
        ws'.map (BioIoOp.fifoPop ⟨0, by decide⟩) = e1.2.2.2.2 ++ ws1.map (BioIoOp.fifoPop ⟨0,
          by decide⟩) := by
      by_cases hlt : nb < 12
      · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, bmDec12WordCount, ite_eq_left hlt] at hwl
        cases hwsC : ws' with
        | nil => rw [hwsC] at hwl; simp at hwl; omega
        | cons w wr =>
          rw [hwsC] at hwl
          have hEq : e1 = ((bb ||| (w <<< nb)) &&& 0xfff#32, w >>> (12 - nb), nb + 20, wr ++ rest,
              [BioIoOp.fifoPop ⟨0, by decide⟩ w]) := by
            dsimp only [e1, bmDec12Extract]
            rw [hwsC]
            simp only [hlt, ↓reduceIte, List.cons_append]
          rw [hEq]; dsimp only
          exact ⟨wr, rfl, by simp only [List.length_cons] at hwl; omega, by omega, h4096 _, rfl⟩
      · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, bmDec12WordCount, ite_eq_right hlt] at hwl
        have hEq : e1 = (bb &&& 0xfff#32, bb >>> 12, nb - 12, ws' ++ rest, []) := by
          dsimp only [e1, bmDec12Extract]; simp only [hlt, ↓reduceIte]
        rw [hEq]; dsimp only
        exact ⟨ws', rfl, hwl, by omega, h4096 _, rfl⟩
    obtain ⟨ws1, hws1E, hws1L, hnb1, hc0Lt, hops1E⟩ := he1S
    have ha0Msb : e1.1.msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, show 32 - 1 = 31 from rfl, BitVec.getLsbD,
        Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    have hne2 : e1.2.2.1 < 12 → ws1 ++ rest ≠ [] := fun hlt hnil => by
      have := congrArg List.length hnil
      simp only [List.length_append, List.length_nil] at this
      rw [bmDec12WordCount, ite_eq_left hlt] at hws1L; omega
    obtain ⟨c2, sh2, hEx2, hs2, hreg2, hpc2, h2x10, h2x13, h2x14, h2x26, h2rc, h2ev, hf20, hf2Oth,
      he2, hfe2⟩ :=
      c0_bm_dec12_extract_exec (first := false) (a0Val := e1.1) hs1 hreg1 hnb1 hpc1
        h1x13 h1x14 ha0Msb h1x26 (by rw [hf10, hws1E]) hne2
    let e2 := bmDec12Extract e1.2.1 e1.2.2.1 (ws1 ++ rest)
    have he2S : ∃ ws2, e2.2.2.2.1 = ws2 ++ rest ∧ ws2.length = bmDec12WordCount (2 * m) e2.2.2.1 ∧
        e2.2.2.1 < 32 ∧ e2.1.toNat < 4096 ∧
        ws1.map (BioIoOp.fifoPop ⟨0, by decide⟩) = e2.2.2.2.2 ++ ws2.map (BioIoOp.fifoPop ⟨0,
          by decide⟩) := by
      by_cases hlt : e1.2.2.1 < 12
      · rw [bmDec12WordCount, ite_eq_left hlt] at hws1L
        cases hwsC : ws1 with
        | nil => rw [hwsC] at hws1L; simp at hws1L; omega
        | cons w wr =>
          rw [hwsC] at hws1L
          have hEq : e2 = ((e1.2.1 ||| (w <<< e1.2.2.1)) &&& 0xfff#32, w >>> (12 - e1.2.2.1),
              e1.2.2.1 + 20, wr ++ rest, [BioIoOp.fifoPop ⟨0, by decide⟩ w]) := by
            dsimp only [e2, bmDec12Extract]
            rw [hwsC]
            simp only [hlt, ↓reduceIte, List.cons_append]
          rw [hEq]; dsimp only
          exact ⟨wr, rfl, by simp only [List.length_cons] at hws1L; omega, by omega, h4096 _, rfl⟩
      · rw [bmDec12WordCount, ite_eq_right hlt] at hws1L
        have hEq : e2 = (e1.2.1 &&& 0xfff#32, e1.2.1 >>> 12, e1.2.2.1 - 12, ws1 ++ rest, []) := by
          dsimp only [e2, bmDec12Extract]; simp only [hlt, ↓reduceIte]
        rw [hEq]; dsimp only
        exact ⟨ws1, rfl, hws1L, by omega, h4096 _, rfl⟩
    obtain ⟨ws2, hws2E, hws2L, hnb2, hc1Lt, hops2E⟩ := he2S
    obtain ⟨cJ, shJ, hJ, hsJ, hregJ, hpcJ, hJx1, hJrc, hJgp, hJev, hfJ, heJ, hfeJ⟩ :=
      c0_jal_exec (pcNat := 0x840) (sz := 4) (tgt := 0x088) (off := -1976) (rd := .x1)
        hs2 hreg2 hpc2 (Or.inr rfl) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
        (by decide) (c0_jal32_fd 0x840 (-1976) .x1 (by decide) (by decide) (by decide) (by decide))
        (by decide)
    have h2x11 : c2.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx) :=
      (h2rc .x11 (by decide) (by decide)).trans ((h1rc .x11 (by decide) (by decide)).trans
        ((hSrc .x11 (by decide) (by decide)).trans hx11'))
    have h2x12 : c2.regs.X12 = c0PolyABase + BitVec.ofNat 32 (4 * idx) :=
      (h2rc .x12 (by decide) (by decide)).trans ((h1rc .x12 (by decide) (by decide)).trans
        ((hSrc .x12 (by decide) (by decide)).trans hx12'))
    have h2x15 : c2.regs.X15 = mac :=
      (h2rc .x15 (by decide) (by decide)).trans ((h1rc .x15 (by decide) (by decide)).trans
        ((hSrc .x15 (by decide) (by decide)).trans hx15'))
    have h2x27 : c2.eventMask = BitVec.ofNat 32 idx := by
      rw [h2ev, h1ev, hevS, hSpres .x27 (by decide), c.toScratchRegFile_get_x27]; exact hx27'
    obtain ⟨cBm, shBm, hBm, hsBm, hregBm, hpcBm, hBmrc, hBmgp, hBmev, hfBm, heBm, hfeBm⟩ :=
      c0_bm_pair_exec (ra := 0x844#32) (mac := mac) (a0 := e1.1.toNat) (a1 := e2.1.toNat) (idx :=
        idx)
        hsJ hregJ hpcJ (by decide) hc0Lt hc1Lt (by omega)
        (hJx1 rfl) (by
          change cJ.regs.get .x10 =
            _; rw [hJrc .x10 (by decide) (by decide)]; change c2.regs.X10 =
            _; rw [h2x10]; exact BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt e2.1.isLt]))
        ((hJrc .x11 (by decide) (by decide)).trans h2x11)
        ((hJrc .x12 (by decide) (by decide)).trans h2x12)
        (by change cJ.regs.get .x14 =
          _; rw [hJrc .x14 (by decide) (by decide)]; change c2.regs.X14 =
            _; rw [h2x14]; exact BitVec.eq_of_toNat_eq (by
              simp only [Bool.false_eq_true,
                ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt e1.1.isLt]))
        ((hJrc .x15 (by decide) (by decide)).trans h2x15) (hJev.trans h2x27)
    have hpUpdEq : pA.set idx (if mac == 0#32 then
        bmPairWord e1.1.toNat e2.1.toNat (swarLo16 (vecBuf[idx]'(by omega)).toNat)
          (swarHi16 (vecBuf[idx]'(by omega)).toNat) idx
      else bmPairWord e1.1.toNat e2.1.toNat (swarLo16 (vecBuf[idx]'(by omega)).toNat)
          (swarHi16 (vecBuf[idx]'(by omega)).toNat) idx + pA[idx]'(by
            have :=
              hs.2.2.2.2.1; omega)) =
        bmPairUpdate mac e1.1.toNat e2.1.toNat idx pA vecBuf := by
      unfold bmPairUpdate
      rw [getElem_eq_getD_of_lt vecBuf idx 0#32 (by omega),
        getElem_eq_getD_of_lt pA idx 0#32 (by have := hs.2.2.2.2.1; omega)]
    rw [hpUpdEq] at hsBm
    let nxtPc : BitVec 32 := if idx + 1 != 128 then 0x7fc#32 else 0x854#32
    have hidx1 : BitVec.ofNat 32 idx + BitVec.setWidth 32 (Int64.toBitVec 1) =
      BitVec.ofNat 32 (idx + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (BitVec.setWidth 32 (Int64.toBitVec 1)).toNat = 1 by decide]; omega
    have hbneI : (BitVec.ofNat 32 (idx + 1) != 128#32) = (idx + 1 != 128) := by
      by_cases h : idx + 1 = 128
      · rw [h]; decide
      · rw [bne_iff_ne.mpr h, bne_iff_ne]; intro heq
        have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hn; omega
    obtain ⟨cN, shN, stN, pN, vbN, rfN, hStepN, hsN, hpcN, hregN, hgpN, hevN,
        ⟨hstN, hpN, hvbN, hNx11, hNx12, hNx27, hNpres⟩, hfN, heN, hfeN⟩ :=
      c0_lift_subr_pcs (lo := 0x844) (hi := 0x854) (pc₀ := 0x844) (ra := nxtPc)
        (L := [.fetch 0x844#32 4, .fetch 0x848#32 2, .fetch 0x84a#32 2, .fetch 0x84c#32 4,
               .fetch 0x850#32 4, .branch (idx + 1 != 128)])
        (fun rf st' p' vb' => st' = st ∧ p' = bmPairUpdate mac e1.1.toNat e2.1.toNat idx pA vecBuf ∧
          vb' = vecBuf ∧ rf.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
          rf.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
          rf.get .x27 = BitVec.ofNat 32 (idx + 1) ∧
          ∀ r : Reg, r.toNat ∉ [5, 11, 12, 27] → rf.get r = cBm.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc'' => List.all_eq_true.mp (by decide :
          ([0x844#32, 0x848#32, 0x84a#32, 0x84c#32, 0x850#32].all c0PcPure) = true) pc
          (by simpa [fetchPcsOfLeak] using hpc''))
        hsBm hpcBm
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
          have hx11'' : dr.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx) := by
            rw [hregs, cBm.toScratchRegFile_get_lt16 (by decide),
              hBmrc .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hJrc .x11 (by decide) (by decide)]; exact h2x11
          have hx12'' : dr.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * idx) := by
            rw [hregs, cBm.toScratchRegFile_get_lt16 (by decide),
              hBmrc .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hJrc .x12 (by decide) (by decide)]; exact h2x12
          have hx27'' : dr.get .x27 = BitVec.ofNat 32 idx := by
            rw [hregs, cBm.toScratchRegFile_get_x27, hBmev, hJev]; exact h2x27
          bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩; rw [hx11'', c0_vecBuf_step idx]
          bct_step ⟨.ADDI .x12 .x12 (.int64 4)⟩; rw [hx12'', c0PolyA_step_bv idx 1]
          bct_step ⟨.ADDI .x27 .x27 (.int64 1)⟩; rw [hx27'', hidx1]
          bct_step ⟨.ADDI .x5 .x0 (.int64 128)⟩
          rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 128) = 128#32 by decide]
          bct_step ⟨.BNE .x27 .x5 (.int64 (-84))⟩; rw [hbneI]
          by_cases hc : (idx + 1 != 128) = true
          · simp only [hc, ↓reduceIte]
            bct_jmp 0x850 0x854 (-84) 0x7fc
            refine .done _ ⟨by
              simp only [nxtPc, hc,
                ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x7fc (by decide)).symm,
              ⟨st, bmPairUpdate mac e1.1.toNat e2.1.toNat idx pA vecBuf, vecBuf, hs.2.2.2.1,
                by rw [bmPairUpdate_length]; exact hs.2.2.2.2.1, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, by simp⟩
          · have hcf : (idx + 1 != 128) = false := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            refine .done _ ⟨by
              simp only [nxtPc, hcf, Bool.false_eq_true,
                ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x854 (by decide)).symm,
              ⟨st, bmPairUpdate mac e1.1.toNat e2.1.toNat idx pA vecBuf, vecBuf, hs.2.2.2.1,
                by rw [bmPairUpdate_length]; exact hs.2.2.2.2.1, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩,
                      by simp⟩)
    rw [hstN, hpN, hvbN] at hsN
    have hNrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 11, 12, 27] → cN.regs.get r =
      cBm.regs.get r :=
      fun r hr hnm => by rw [hregN r hr, hNpres r hnm, cBm.toScratchRegFile_get_lt16 hr]
    have hregN' :=
      core0RegInv_of_pres hregBm hNrc (by decide) (by decide) (by decide) (by decide) (by decide)
    have hNb1Eq : e1.2.2.1 = if nb < 12 then nb + 20 else nb - 12 := by
      dsimp only [e1, bmDec12Extract]; split
      · cases hws' : ws' ++ rest with
        | nil => exact absurd hws' (hne1 (by assumption))
        | cons _ _ => rfl
      · rfl
    have hNb2Eq : e2.2.2.1 = if e1.2.2.1 < 12 then e1.2.2.1 + 20 else e1.2.2.1 - 12 := by
      dsimp only [e2, bmDec12Extract]; split
      · cases hws1' : ws1 ++ rest with
        | nil => exact absurd hws1' (hne2 (by assumption))
        | cons _ _ => rfl
      · rfl
    have hOne := (((((Core0HostExec.of_coreIoExec hSet14).trans hEx1).trans hEx2).trans
      (Core0HostExec.of_single hJ)).trans (Core0HostExec.of_coreIoExec hBm)).trans
      (Core0HostExec.of_coreIoExec hStepN)
    have hfN0 : (shN.fifos.get ⟨0, by decide⟩).entries = ws2 ++ rest := by
      rw [hfN, hfBm, hfJ, hf20, hws2E]
    have hfNOth : ∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shN.fifos.get fid = sh.fifos.get fid :=
      fun fid h0 => by rw [hfN, hfBm, hfJ, hf2Oth fid h0, hf1Oth fid h0, hfS]
    have hResStep : bmDec12Loop mac vecBuf (m + 1) idx pA bb nb (ws' ++ rest) =
        let r := bmDec12Loop mac vecBuf m (idx + 1)
          (bmPairUpdate mac e1.1.toNat e2.1.toNat idx pA vecBuf) e2.2.1 e2.2.2.1 (ws2 ++ rest)
        (r.1, e1.2.2.2.2 ++ e2.2.2.2.2 ++ r.2.1, r.2.2) := by
      conv => lhs; unfold bmDec12Loop
      dsimp only [e1, e2] at hws1E hws2E ⊢
      rw [hws1E, hws2E]
    rw [hResStep]
    cases m with
    | zero =>
      have hNil : ws2 = [] :=
        List.eq_nil_of_length_eq_zero (by simpa [bmDec12WordCount] using hws2L)
      subst hNil
      have hEnd : (idx + 1 != 128) = false := by rw [show idx + 1 = 128 by omega]; rfl
      refine ⟨cN, shN, ?_, by simpa [bmDec12Loop] using hsN, hregN',
        by simpa [nxtPc, hEnd] using hpcN, by simpa using hfN0, hfNOth,
        by rw [heN, heBm, heJ, he2, he1, heS], by rw [hfeN, hfeBm, hfeJ, hfe2, hfe1, hfeS]⟩
      rw [hops1E, hops2E]; simp only [List.map_nil, List.append_nil]
      have hPcs1 : bmDec12LoopPcs (mac == 0#32) 1 idx nb =
          [0x7fc#32] ++ bmDec12ExtPcs nb true ++ bmDec12ExtPcs e1.2.2.1 false ++
          [0x840#32] ++ fetchPcsOfLeak (bmPairLeak 0x844#32 idx (mac == 0#32)) ++
          [0x844#32, 0x848#32, 0x84a#32, 0x84c#32, 0x850#32] := by
        unfold bmDec12LoopPcs bmDec12LoopPcs; rw [← hNb1Eq]; simp only [List.append_nil]
      rw [hPcs1]
      simp only [fetchPcsOfLeak, List.append_nil, List.nil_append, List.append_assoc] at hOne ⊢
      exact hOne
    | succ m' =>
      have hCont : (idx + 1 != 128) = true := by simp only [bne_iff_ne, ne_eq]; omega
      obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hfE0, hfEOth, heE, hfeE⟩ :=
        ih (idx + 1) e2.2.2.1 _ ws2 e2.2.1 cN shN (by omega) (by omega) hnb2 hws2L hsN hregN'
          (by simpa [nxtPc, hCont] using hpcN) ((hregN .x11 (by decide)).trans hNx11)
          ((hregN .x12 (by decide)).trans hNx12)
          ((hNrc .x13 (by decide) (by decide)).trans ((hBmrc .x13 (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans ((hJrc .x13 (by decide)
              (by decide)).trans h2x13)))
          ((hNrc .x15 (by decide) (by decide)).trans ((hBmrc .x15 (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans ((hJrc .x15 (by decide)
              (by decide)).trans h2x15)))
          (by rw [hgpN, hNpres .x26 (by decide), cBm.toScratchRegFile_get_x26, hBmgp,
            hJgp]; exact h2x26)
          (hevN.trans hNx27) hfN0
      refine ⟨cE, shE, ?_, hsE, hregE, hpcE, hfE0,
        fun fid h0 => (hfEOth fid h0).trans (hfNOth fid h0),
        by rw [heE, heN, heBm, heJ, he2, he1, heS], by
          rw [hfeE, hfeN, hfeBm, hfeJ, hfe2, hfe1,
            hfeS]⟩
      have hAll := hOne.trans hRest
      rw [hops1E, hops2E]
      have hPcsS : bmDec12LoopPcs (mac == 0#32) (m' + 2) idx nb =
          [0x7fc#32] ++ bmDec12ExtPcs nb true ++ bmDec12ExtPcs e1.2.2.1 false ++
          [0x840#32] ++ fetchPcsOfLeak (bmPairLeak 0x844#32 idx (mac == 0#32)) ++
          [0x844#32, 0x848#32, 0x84a#32, 0x84c#32, 0x850#32] ++
          bmDec12LoopPcs (mac == 0#32) (m' + 1) (idx + 1) e2.2.2.1 := by
        conv => lhs; unfold bmDec12LoopPcs
        dsimp only
        rw [← hNb1Eq, ← hNb2Eq]
      rw [hPcsS]
      simp only [fetchPcsOfLeak, List.append_nil, List.nil_append, List.append_assoc] at hAll ⊢
      exact hAll

private theorem c0_bm_u16_loop_exec {st vecBuf rest : List (BitVec 32)} {flags : BitVec 32} :
    ∀ (n idx : Nat) (pA ws' : List (BitVec 32)) (c : BioCoreState) (sh : BioSharedState),
      idx + n = 128 → 1 ≤ n → ws'.length = n →
      (∀ w ∈ ws', (w &&& c0Mask16).toNat < 4096 ∧ (w >>> 16).toNat < 4096) →
      Core0SramState c sh st pA vecBuf → Core0RegInv c.regs → c.pc = 0x7d0#32 →
      c.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X12 = c0PolyABase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X15 = flags → c.eventMask = BitVec.ofNat 32 idx →
      (sh.fifos.get ⟨0, by decide⟩).entries = ws' ++ rest →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE (ws'.map (BioIoOp.fifoPop ⟨0, by decide⟩))
          (((List.range n).map fun j => bmU16IterPcs (flags == 0#32) (idx + j)).flatten) ∧
        Core0SramState cE shE st (bmU16Loop flags vecBuf idx pA ws') vecBuf ∧
        Core0RegInv cE.regs ∧ cE.pc = 0x7f0#32 ∧
        (shE.fifos.get ⟨0, by decide⟩).entries = rest ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shE.fifos.get fid = sh.fifos.get fid) ∧
        shE.eventBits = sh.eventBits ∧ shE.fifoEvents = sh.fifoEvents := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ h1; omega
  | succ m ih =>
    intro idx pA ws' c sh hsum _ hwl hbnd hs hreg hpc' hx11' hx12' hx15' hx27' hf0C
    have hvL := hs.2.2.2.2.2.1
    match ws', hwl, hbnd, hf0C with
    | [], hwl, _, _ => simp at hwl
    | w :: wr, hwl, hbnd, hf0C =>
      have ⟨ha0Lt, ha1Lt⟩ := hbnd w (List.mem_cons_self ..)
      obtain ⟨dW, hdecW, hszW, hopW, hwfW⟩ := c0_bioDecode_spec hs.2.2.1 0x7d0 4
        (.ADDI .x5 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
      rw [← hpc'] at hdecW
      let cW : BioCoreState := { setBioScratch c .x5 w with pc := 0x7d4#32 }
      let shW : BioSharedState :=
        { sh with fifos := sh.fifos.set ⟨0, by decide⟩ (sh.fifos.get ⟨0, by decide⟩).pop.2 }
      have hPopW : ∀ clk, CoreIoExec 0 c sh [clk] cW shW [.fifoPop ⟨0, by decide⟩ w] [0x7d0#32] :=
        fun clk => by
          have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x5) (isAdd := false) clk
            hs.1 hs.2.1 hdecW hwfW (by simpa [fifoReg] using hopW) (by decide) (by decide) hf0C
          rw [hpc', hszW, show ((0x7d0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
            0x7d4#32 by decide] at h
          exact h
      have hsW : Core0SramState cW shW st pA vecBuf :=
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
         hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
      obtain ⟨cA, shA, stA, pA', vbA, rfA, hPrep, hsA, hpcA, hregA, _, hevA,
          ⟨hstA, hpA', hvbA, hAx1, hAx10, hAx14, hApres⟩, hfA, heA, hfeA⟩ :=
        c0_lift_subr_pcs (lo := 0x7d4) (hi := 0x7e0) (pc₀ := 0x7d4) (ra := 0x088#32)
          (L := [.fetch 0x7d4#32 4, .fetch 0x7d8#32 4, .fetch 0x7dc#32 4, .jump])
          (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧
            rf.get .x1 = 0x7e0#32 ∧ rf.get .x10 = w >>> 16 ∧ rf.get .x14 = w &&& c0Mask16 ∧
            ∀ r : Reg, r.toNat ∉ [1, 10, 14] → rf.get r = cW.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc'' => List.all_eq_true.mp (by decide :
            ([0x7d4#32, 0x7d8#32, 0x7dc#32].all c0PcPure) = true) pc
            (by simpa [fetchPcsOfLeak] using hpc''))
          hsW rfl
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx5' : dr.get .x5 = w := by
              rw [hregs, cW.toScratchRegFile_get_lt16 (by decide)]
              rfl
            have hx9' : dr.get .x9 = c0Mask16 := by
              rw [hregs, cW.toScratchRegFile_get_lt16 (by decide)]
              exact hreg.2.2.2.2
            bct_step ⟨.AND .x14 .x5 .x9⟩; rw [hx5', hx9']
            bct_step ⟨.SRLI .x10 .x5 16⟩; rw [hx5']
            bct_step ⟨.JAL .x1 (.int64 (-1876))⟩
            bct_jmp 0x7dc 0x7e0 (-1876) 0x088
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x088 (by decide)).symm,
              ⟨st, pA, vecBuf, hs.2.2.2.1, hs.2.2.2.2.1, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)), hregs]⟩, rfl⟩)
      rw [hstA, hpA', hvbA] at hsA
      have hregW : Core0RegInv cW.regs := hreg
      have hArc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 10, 14] → cA.regs.get r = cW.regs.get r :=
        fun r hr hnm => by rw [hregA r hr, hApres r hnm, cW.toScratchRegFile_get_lt16 hr]
      have hregA' :=
        core0RegInv_of_pres hregW hArc (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨cBm, shBm, hBm, hsBm, hregBm, hpcBm, hBmrc, _, hBmev, hfBm, heBm, hfeBm⟩ :=
        c0_bm_pair_exec (ra := 0x7e0#32) (mac := flags) (a0 := (w &&& c0Mask16).toNat)
          (a1 := (w >>> 16).toNat) (idx := idx)
          hsA hregA' hpcA (by decide) ha0Lt ha1Lt (by omega)
          ((hregA .x1 (by decide)).trans hAx1)
          (by change cA.regs.get .x10 = _; rw [hregA .x10 (by decide),
            hAx10]; exact BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (w >>> 16).isLt]))
          ((hArc .x11 (by decide) (by decide)).trans hx11')
          ((hArc .x12 (by decide) (by decide)).trans hx12')
          (by change cA.regs.get .x14 = _; rw [hregA .x14 (by decide),
            hAx14]; exact BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w &&&
                c0Mask16).isLt]))
          ((hArc .x15 (by decide) (by decide)).trans hx15')
          (by rw [hevA, hApres .x27 (by decide), cW.toScratchRegFile_get_x27]; exact hx27')
      have hpUpdEq : pA.set idx (if flags == 0#32 then
          bmPairWord (w &&&
            c0Mask16).toNat (w >>> 16).toNat (swarLo16 (vecBuf[idx]'(by omega)).toNat)
            (swarHi16 (vecBuf[idx]'(by omega)).toNat) idx
        else bmPairWord (w &&&
          c0Mask16).toNat (w >>> 16).toNat (swarLo16 (vecBuf[idx]'(by omega)).toNat)
            (swarHi16 (vecBuf[idx]'(by omega)).toNat) idx + pA[idx]'(by
              have :=
                hs.2.2.2.2.1; omega)) =
          bmPairUpdate flags (w &&& c0Mask16).toNat (w >>> 16).toNat idx pA vecBuf := by
        unfold bmPairUpdate
        rw [getElem_eq_getD_of_lt vecBuf idx 0#32 (by omega),
          getElem_eq_getD_of_lt pA idx 0#32 (by have := hs.2.2.2.2.1; omega)]
      rw [hpUpdEq] at hsBm
      let nxtPc : BitVec 32 := if idx + 1 != 128 then 0x7d0#32 else 0x7f0#32
      have hidx1 : BitVec.ofNat 32 idx + BitVec.setWidth 32 (Int64.toBitVec 1) =
        BitVec.ofNat 32 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (BitVec.setWidth 32 (Int64.toBitVec 1)).toNat = 1 by decide]; omega
      have hbneI : (BitVec.ofNat 32 (idx + 1) != 128#32) = (idx + 1 != 128) := by
        by_cases h : idx + 1 = 128
        · rw [h]; decide
        · rw [bne_iff_ne.mpr h, bne_iff_ne]; intro heq
          have hn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at hn; omega
      obtain ⟨cN, shN, stN, pN, vbN, rfN, hStepN, hsN, hpcN, hregN, _, hevN,
          ⟨hstN, hpN, hvbN, hNx11, hNx12, hNx27, hNpres⟩, hfN, heN, hfeN⟩ :=
        c0_lift_subr_pcs (lo := 0x7e0) (hi := 0x7f0) (pc₀ := 0x7e0) (ra := nxtPc)
          (L := [.fetch 0x7e0#32 4, .fetch 0x7e4#32 2, .fetch 0x7e6#32 2, .fetch 0x7e8#32 4,
                 .fetch 0x7ec#32 4, .branch (idx + 1 != 128)])
          (fun rf st' p' vb' => st' = st ∧
            p' = bmPairUpdate flags (w &&& c0Mask16).toNat (w >>> 16).toNat idx pA vecBuf ∧
            vb' = vecBuf ∧ rf.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
            rf.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
            rf.get .x27 = BitVec.ofNat 32 (idx + 1) ∧
            ∀ r : Reg, r.toNat ∉ [5, 11, 12, 27] → rf.get r = cBm.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc'' => List.all_eq_true.mp (by decide :
            ([0x7e0#32, 0x7e4#32, 0x7e6#32, 0x7e8#32, 0x7ec#32].all c0PcPure) = true) pc
            (by simpa [fetchPcsOfLeak] using hpc''))
          hsBm hpcBm
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx11'' : dr.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx) := by
              rw [hregs, cBm.toScratchRegFile_get_lt16 (by decide),
                hBmrc .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hArc .x11 (by decide) (by decide)]; exact hx11'
            have hx12'' : dr.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * idx) := by
              rw [hregs, cBm.toScratchRegFile_get_lt16 (by decide),
                hBmrc .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hArc .x12 (by decide) (by decide)]; exact hx12'
            have hx27'' : dr.get .x27 = BitVec.ofNat 32 idx := by
              rw [hregs, cBm.toScratchRegFile_get_x27, hBmev, hevA, hApres .x27 (by decide),
                cW.toScratchRegFile_get_x27]; exact hx27'
            bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩; rw [hx11'', c0_vecBuf_step idx]
            bct_step ⟨.ADDI .x12 .x12 (.int64 4)⟩; rw [hx12'', c0PolyA_step_bv idx 1]
            bct_step ⟨.ADDI .x27 .x27 (.int64 1)⟩; rw [hx27'', hidx1]
            bct_step ⟨.ADDI .x5 .x0 (.int64 128)⟩
            rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 128) =
              128#32 by decide]
            bct_step ⟨.BNE .x27 .x5 (.int64 (-28))⟩; rw [hbneI]
            by_cases hc : (idx + 1 != 128) = true
            · simp only [hc, ↓reduceIte]
              bct_jmp 0x7ec 0x7f0 (-28) 0x7d0
              refine .done _ ⟨by
                simp only [nxtPc, hc,
                  ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x7d0 (by decide)).symm,
                ⟨st, bmPairUpdate flags (w &&& c0Mask16).toNat (w >>> 16).toNat idx pA vecBuf,
                  vecBuf,
                  hs.2.2.2.1,
                  by
                    rw [bmPairUpdate_length]
                    exact hs.2.2.2.2.1,
                  hvL, hmem, rfl, rfl, rfl,
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                    rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩,
                        by simp⟩
            · have hcf : (idx + 1 != 128) = false := Bool.eq_false_iff.mpr hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
              refine .done _ ⟨by
                simp only [nxtPc, hcf, Bool.false_eq_true,
                  ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x7f0 (by decide)).symm,
                ⟨st, bmPairUpdate flags (w &&& c0Mask16).toNat (w >>> 16).toNat idx pA vecBuf,
                  vecBuf,
                  hs.2.2.2.1,
                  by
                    rw [bmPairUpdate_length]
                    exact hs.2.2.2.2.1,
                  hvL, hmem, rfl, rfl, rfl,
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                    rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩,
                        by simp⟩)
      rw [hstN, hpN, hvbN] at hsN
      have hNrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 11, 12, 27] → cN.regs.get r =
        cBm.regs.get r :=
        fun r hr hnm => by rw [hregN r hr, hNpres r hnm, cBm.toScratchRegFile_get_lt16 hr]
      have hregN' :=
        core0RegInv_of_pres hregBm hNrc (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfN0 : (shN.fifos.get ⟨0, by decide⟩).entries = wr ++ rest := by
        rw [hfN, hfBm, hfA]; dsimp only [shW]; rw [Vec4.get_set_same]
        cases hf : sh.fifos.get ⟨0, by decide⟩ with
        | mk es lr => simp only [hf] at hf0C; simp [BioFifo.pop, hf0C]
      have hfNOth : ∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shN.fifos.get fid = sh.fifos.get fid :=
        fun fid h0 => by
          rw [hfN, hfBm, hfA]
          dsimp only [shW]
          exact Vec4.get_set_of_ne _ (Ne.symm h0) _
      have hOne : Core0HostExec c sh cN shN [.fifoPop ⟨0, by decide⟩ w]
          (bmU16IterPcs (flags == 0#32) idx) := by
        have h := (((Core0HostExec.of_single hPopW).trans (Core0HostExec.of_coreIoExec hPrep)).trans
          (Core0HostExec.of_coreIoExec hBm)).trans (Core0HostExec.of_coreIoExec hStepN)
        simp only [bmU16IterPcs, fetchPcsOfLeak, List.append_nil, List.append_assoc] at h ⊢
        exact h
      cases m with
      | zero =>
        have hNil : wr = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at hwl; omega)
        subst hNil
        have hEnd : (idx + 1 != 128) = false := by rw [show idx + 1 = 128 by omega]; rfl
        refine ⟨cN, shN, ?_, by simpa [bmU16Loop] using hsN, hregN',
          by simpa [nxtPc, hEnd] using hpcN, by simpa using hfN0, hfNOth,
          by rw [heN, heBm, heA], by rw [hfeN, hfeBm, hfeA]⟩
        have hP1 : ((List.range 1).map fun j => bmU16IterPcs (flags == 0#32) (idx + j)).flatten =
            bmU16IterPcs (flags == 0#32) idx := by
          simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero,
            List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [hP1]; exact hOne
      | succ m' =>
        have hCont : (idx + 1 != 128) = true := by simp only [bne_iff_ne, ne_eq]; omega
        obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hfE0, hfEOth, heE, hfeE⟩ :=
          ih (idx +
            1) _ wr cN shN (by omega) (by omega) (by simp only [List.length_cons] at hwl; omega)
            (fun w' hw' => hbnd w' (List.mem_cons_of_mem _ hw')) hsN hregN'
            (by simpa [nxtPc, hCont] using hpcN) ((hregN .x11 (by decide)).trans hNx11)
            ((hregN .x12 (by decide)).trans hNx12)
            ((hNrc .x15 (by decide) (by decide)).trans ((hBmrc .x15 (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)).trans ((hArc .x15 (by decide)
                (by decide)).trans hx15')))
            (hevN.trans hNx27) hfN0
        refine ⟨cE, shE, ?_, by simpa [bmU16Loop] using hsE, hregE, hpcE, hfE0,
          fun fid h0 => (hfEOth fid h0).trans (hfNOth fid h0),
          by rw [heE, heN, heBm, heA], by rw [hfeE, hfeN, hfeBm, hfeA]⟩
        have hAll := hOne.trans hRest
        have hPS : ((List.range (m' + 2)).map fun j => bmU16IterPcs (flags == 0#32) (idx +
          j)).flatten =
            bmU16IterPcs (flags == 0#32) idx ++
            ((List.range (m' + 1)).map fun j => bmU16IterPcs (flags == 0#32) (idx + 1 +
              j)).flatten := by
          rw [List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero,
            List.flatten_cons]
          congr 3
          funext x
          rw [show idx + (x + 1) = idx + 1 + x by omega]
        rw [hPS]
        simpa only [List.map_cons, List.cons_append, List.nil_append] using hAll

/-- **CMD 8 `.L_cmd_basemul_mac` (`0x7c0..0x858`) Full `Core0HostExec` Theorem:**
pops `flags` from `FIFO0`, then runs 128 `.L_bm_pair` base-multiplications (either `128`
packed-u16 words when `flags & 2 = 0`, or `96` 12-bit packed words when `flags & 2 ≠ 0`),
overwriting or SWAR-accumulating into `polyA`, and returns to `.L_cmd_loop` (`0x020`). -/
theorem c0_cmd_basemul_mac_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf ws rest : List (BitVec 32)} {flags : BitVec 32}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x7c0#32)
    (hws : ws.length = if (flags &&& 2#32) == 0#32 then 128 else 96)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = flags :: (ws ++ rest))
    (hbndU16 : (flags &&& 2#32) == 0#32 → ∀ w ∈ ws, (w &&& c0Mask16).toNat < 4096 ∧
      (w >>> 16).toNat < 4096) :
    let pOut :=
      if (flags &&& 2#32) == 0#32 then bmU16Loop flags vecBuf 0 polyA ws
      else (bmDec12Loop (flags &&& 1#32) vecBuf 128 0 polyA 0#32 0 (ws ++ rest)).1
    let ops := [.fifoPop ⟨0, by decide⟩ flags] ++ ws.map (BioIoOp.fifoPop ⟨0, by decide⟩)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops (c0CmdBasemulMacPcs flags) ∧
      Core0SramState c₁ sh₁ st pOut vecBuf ∧ Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs₀.2.2.1 0x7c0 2
    (.ADD .x15 .x0 .x16) (Or.inl rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cP : BioCoreState := { setBioScratch c₀ .x15 flags with pc := 0x7c2#32 }
  let shP : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop0 : ∀ clk, CoreIoExec 0 c₀ sh₀ [clk] cP shP [.fifoPop ⟨0, by decide⟩ flags] [0x7c0#32] :=
    fun clk => by
      have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x15) (isAdd := true) clk
        hs₀.1 hs₀.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
      rw [hpc, hsz0, show ((0x7c0#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
        0x7c2#32 by decide] at h
      exact h
  have hsP : Core0SramState cP shP st polyA vecBuf :=
    ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, hstL, hpL, hvL,
     hs₀.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.2⟩
  have hregP : Core0RegInv cP.regs := hreg₀
  let dispPc : BitVec 32 := if (flags &&& 2#32) == 0#32 then 0x7d0#32 else 0x7f4#32
  obtain ⟨cD, shD, stD, pD, vbD, rfD, hDisp, hsD, hpcD, hregD, _, hevD,
      ⟨hstD, hpD, hvbD, hDx11, hDx12, hDx27, hDpres⟩, hfD, heD, hfeD⟩ :=
    c0_lift_subr_pcs (lo := 0x7c2) (hi := 0x7d0) (pc₀ := 0x7c2) (ra := dispPc)
      (L := [.fetch 0x7c2#32 2, .fetch 0x7c4#32 2, .fetch 0x7c6#32 2, .fetch 0x7c8#32 4,
             .fetch 0x7cc#32 4, .branch (!((flags &&& 2#32) == 0#32))])
      (fun rf st' p' vb' => st' = st ∧ p' = polyA ∧ vb' = vecBuf ∧
        rf.get .x11 = c0VecBufBase ∧ rf.get .x12 = c0PolyABase ∧ rf.get .x27 = 0#32 ∧
        ∀ r : Reg, r.toNat ∉ [10, 11, 12, 27] → rf.get r = cP.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x7c2#32, 0x7c4#32, 0x7c6#32, 0x7c8#32, 0x7cc#32].all c0PcPure) = true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hsP rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
          exact hregP.1
        have hx15' : dr.get .x15 = flags := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
          rfl
        bct_step ⟨.ADDI .x11 .x2 (.int64 576)⟩
        rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 576) =
          c0VecBufBase by decide]
        bct_step ⟨.ADDI .x12 .x2 (.int64 64)⟩
        rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
        bct_step ⟨.ADDI .x27 .x0 (.int64 0)⟩
        bct_step ⟨.ANDI .x10 .x15 (.int64 2)⟩; rw [hx15']
        bct_step ⟨.BNE .x10 .x0 (.int64 40)⟩
        have hbne : (flags &&& 2#32 != 0#32) = !((flags &&& 2#32) == 0#32) := by
          cases h : ((flags &&& 2#32) == 0#32) <;> simp [bne, h]
        rw [hbne]
        cases h2 : ((flags &&& 2#32) == 0#32)
        · simp only [Bool.not_false, ↓reduceIte]
          bct_jmp 0x7cc 0x7d0 40 0x7f4
          refine .done _ ⟨by
            simp only [dispPc, h2, Bool.false_eq_true,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x7f4 (by decide)).symm,
            ⟨st, polyA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, by simp⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
            simp only [dispPc, h2,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x7d0 (by decide)).symm,
            ⟨st, polyA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, by simp⟩)
  rw [hstD, hpD, hvbD] at hsD
  have hDrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11, 12, 27] → cD.regs.get r =
    cP.regs.get r :=
    fun r hr hnm => by rw [hregD r hr, hDpres r hnm, cP.toScratchRegFile_get_lt16 hr]
  have hregD' :=
    core0RegInv_of_pres hregP hDrc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfD0 : (shD.fifos.get ⟨0, by decide⟩).entries = ws ++ rest := by
    rw [hfD]; dsimp only [shP]; rw [Vec4.get_set_same]
    cases hf : sh₀.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hf0; simp [BioFifo.pop, hf0]
  have hPreD := (Core0HostExec.of_single hPop0).trans (Core0HostExec.of_coreIoExec hDisp)
  cases h2 : ((flags &&& 2#32) == 0#32)
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hws ⊢
    obtain ⟨cI, shI, stI, pI, vbI, rfI, hInit, hsI, hpcI, hregI, hgpI, hevI,
        ⟨hstI, hpI, hvbI, hIx13, hIx15, hIx26, hIpres⟩, hfI, heI, hfeI⟩ :=
      c0_lift_subr_pcs (lo := 0x7f4) (hi := 0x7fc) (pc₀ := 0x7f4) (ra := 0x7fc#32)
        (L := [.fetch 0x7f4#32 4, .fetch 0x7f8#32 2, .fetch 0x7fa#32 2])
        (fun rf st' p' vb' => st' = st ∧ p' = polyA ∧ vb' = vecBuf ∧
          rf.get .x13 = 0#32 ∧ rf.get .x15 = flags &&& 1#32 ∧ rf.get .x26 = 0#32 ∧
          ∀ r : Reg, r.toNat ∉ [13, 15, 26] → rf.get r = cD.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide :
          ([0x7f4#32, 0x7f8#32, 0x7fa#32].all c0PcPure) =
            true) pc (by simpa [fetchPcsOfLeak] using hpc'))
        hsD (by simpa [dispPc, h2] using hpcD)
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
          have hx15' : dr.get .x15 = flags := by
            rw [hregs, cD.toScratchRegFile_get_lt16 (by decide), hDrc .x15 (by decide) (by decide)]
            rfl
          bct_step ⟨.ANDI .x15 .x15 (.int64 1)⟩
          rw [hx15', show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide]
          bct_step ⟨.ADDI .x13 .x0 (.int64 0)⟩
          bct_step ⟨.ADDI .x26 .x0 (.int64 0)⟩
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x7fc (by decide)).symm,
            ⟨st, polyA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, rfl⟩)
    rw [hstI, hpI, hvbI] at hsI
    have hIrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [13, 15, 26] → cI.regs.get r = cD.regs.get r :=
      fun r hr hnm => by rw [hregI r hr, hIpres r hnm, cD.toScratchRegFile_get_lt16 hr]
    have hregI' :=
      core0RegInv_of_pres hregD' hIrc (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨cL, shL, hLp, hsL, hregL, hpcL, hfL0, hfLOth, heL, hfeL⟩ :=
      c0_bm_dec12_loop_exec (mac := flags &&& 1#32) 128 0 0 polyA ws 0#32 cI shI rfl (by decide)
        (by decide) (by rw [show 2 * 128 = 256 by decide, bmDec12WordCount_256]; exact hws)
        hsI hregI' hpcI
        (by change cI.regs.get .x11 = _; rw [hIrc .x11 (by decide) (by decide),
          hregD .x11 (by decide), hDx11]; simp)
        (by change cI.regs.get .x12 = _; rw [hIrc .x12 (by decide) (by decide),
          hregD .x12 (by decide), hDx12]; simp)
        ((hregI .x13 (by decide)).trans hIx13) ((hregI .x15 (by decide)).trans hIx15)
        (hgpI.trans hIx26) (by rw [hevI, hIpres .x27 (by decide), cD.toScratchRegFile_get_x27,
          hevD, hDx27])
        (by rw [hfI]; exact hfD0)
    obtain ⟨cF, shF, hJend, hsF, hregF, hpcF, _, _, _, _, hfF, heF, hfeF⟩ :=
      c0_jal_exec (pcNat := 0x854) (sz := 4) (tgt := 0x020) (off := -2100) (rd := .x0)
        hsL hregL hpcL (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
        (by decide) (c0_jal32_fd 0x854 (-2100) .x0 (by decide) (by decide) (by decide) (by decide))
        (by decide)
    refine ⟨cF, shF, ?_, hsF, hregF, hpcF, by rw [hfF]; exact hfL0,
      fun fid h0 => by
        rw [hfF, hfLOth fid h0, hfI, hfD]
        dsimp only [shP]
        exact Vec4.get_set_of_ne _ (Ne.symm h0) _,
      by rw [heF, heL, heI, heD], by rw [hfeF, hfeL, hfeI, hfeD]⟩
    have hAll := ((hPreD.trans (Core0HostExec.of_coreIoExec hInit)).trans hLp).trans
      (Core0HostExec.of_single hJend)
    simp only [c0CmdBasemulMacPcs, h2, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak,
      List.append_nil, List.append_assoc] at hAll ⊢
    exact hAll
  · simp only [h2, ↓reduceIte] at hws hbndU16 ⊢
    obtain ⟨cL, shL, hLp, hsL, hregL, hpcL, hfL0, hfLOth, heL, hfeL⟩ :=
      c0_bm_u16_loop_exec 128 0 polyA ws cD shD rfl (by decide) hws (hbndU16 trivial) hsD hregD'
        (by simpa [dispPc, h2] using hpcD)
        (by change cD.regs.get .x11 = _; rw [hregD .x11 (by decide), hDx11]; simp)
        (by change cD.regs.get .x12 = _; rw [hregD .x12 (by decide), hDx12]; simp)
        (by change cD.regs.get .x15 = _; rw [hDrc .x15 (by decide) (by decide)])
        (by rw [hevD, hDx27]) hfD0
    obtain ⟨cF, shF, hJend, hsF, hregF, hpcF, _, _, _, _, hfF, heF, hfeF⟩ :=
      c0_jal_exec (pcNat := 0x7f0) (sz := 4) (tgt := 0x020) (off := -2000) (rd := .x0)
        hsL hregL hpcL (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
        (by decide) (c0_jal32_fd 0x7f0 (-2000) .x0 (by decide) (by decide) (by decide) (by decide))
        (by decide)
    refine ⟨cF, shF, ?_, hsF, hregF, hpcF, by rw [hfF]; exact hfL0,
      fun fid h0 => by
        rw [hfF, hfLOth fid h0, hfD]
        dsimp only [shP]
        exact Vec4.get_set_of_ne _ (Ne.symm h0) _,
      by rw [heF, heL, heD], by rw [hfeF, hfeL, hfeD]⟩
    have hAll := (hPreD.trans hLp).trans (Core0HostExec.of_single hJend)
    simp only [c0CmdBasemulMacPcs, h2, Nat.zero_add, ↓reduceIte, fetchPcsOfLeak, List.append_nil,
      List.append_assoc] at hAll ⊢
    exact hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
