/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0CmdsBasic
import Kraken.RISCV.Regs

/-!
# Core 0 Command 13 `.L_cmd_dec12_check` (`MlKem3Prod.Core0CmdsDec12`)

Zero-Kraken-TCB `Core0HostExec` + FIPS 203 `ByteDecode_12` + canonical `< Q` range-check
verification for CMD 13 `.L_cmd_dec12_check` (`0x974..0x9f4`):
1. **`dec12PairStep` / `dec12QuadLoop`**: exact 3-word → 8-coefficient (4 SWAR words) decoding +
   constant-time range-check accumulator `acc := acc &&& (c - Q)`.
2. **`dec12_acc_bit31`**: proves `(acc >>> 31) ^^^ 1#32 = 0#32 ↔` every decoded 12-bit coefficient
   is strictly `< 3329` (`mlkemQ`).
3. **`c0_cmd_dec12_check_exec`**: full 96-word `Core0HostExec` theorem pushing the 1-word
   validation flag to `FIFO0`, waiting on `FIFO0`-empty, and returning to `.L_cmd_loop` (`0x020`).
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

@[expose] public section

/-! ## 1. Pure Spec & Constant-Time `< Q` Range-Check Soundness -/

/-- One `.L_d12_e2` step: unpacks 2 12-bit coefficients from `raw` and updates range-check `acc`. -/
def dec12PairStep (raw acc : BitVec 32) : BitVec 32 × BitVec 32 :=
  let c0 := raw &&& 0xfff#32
  let c1 := (raw >>> 12) &&& 0xfff#32
  (c0 ||| (c1 <<< 16), (acc &&& (c0 - c0Q)) &&& (c1 - c0Q))

/-- One 3-word → 4-SWAR-word (`8`-coeff) iteration of `.L_d12_lp`. -/
def dec12QuadStep (pA : List (BitVec 32)) (acc : BitVec 32) (k : Nat)
    (w0 w1 w2 : BitVec 32) : List (BitVec 32) × BitVec 32 :=
  let (pw0, a1) := dec12PairStep w0 acc
  let (pw1, a2) := dec12PairStep ((w0 >>> 24) ||| (w1 <<< 8)) a1
  let (pw2, a3) := dec12PairStep ((w1 >>> 16) ||| (w2 <<< 16)) a2
  let (pw3, a4) := dec12PairStep (w2 >>> 8) a3
  ((((pA.set (4 * k) pw0).set (4 * k + 1) pw1).set (4 * k + 2) pw2).set (4 * k + 3) pw3, a4)

/-- Full 32-quad (`96`-word) recurrence of `.L_cmd_dec12_check`. -/
def dec12QuadLoop : Nat → Nat → List (BitVec 32) → BitVec 32 → List (BitVec 32) →
    List (BitVec 32) × BitVec 32
  | 0, _, pA, acc, _ => (pA, acc)
  | n + 1, k, pA, acc, w0 :: w1 :: w2 :: rest =>
    let (pA', acc') := dec12QuadStep pA acc k w0 w1 w2
    dec12QuadLoop n (k + 1) pA' acc' rest
  | _ + 1, _, pA, acc, _ => (pA, acc)

theorem dec12QuadLoop_length : ∀ n k pA acc ws,
    pA.length = 128 → (dec12QuadLoop n k pA acc ws).1.length = 128
  | 0, _, _, _, _, hp => hp
  | n + 1, k, pA, acc, w0 :: w1 :: w2 :: rest, hp => by
    unfold dec12QuadLoop
    exact dec12QuadLoop_length n (k + 1) _ _ rest (by simp [hp])
  | _ + 1, _, _, _, [], hp | _ + 1, _, _, _, [_], hp | _ + 1, _, _, _, [_, _], hp => hp

/-- Exact MSB-31 soundness of the branchless range-check `acc &&& (c - Q)`:
for `c < 4096`, `((c - 3329#32).getMsbD 0) = decide (c.toNat < 3329)`. -/
theorem dec12_subQ_msb (c : BitVec 32) (hc : c.toNat < 4096) :
    (c - c0Q).getLsbD 31 = decide (c.toNat < 3329) := by
  have hq : c0Q.toNat = 3329 := by decide
  have hsub : (c - c0Q).toNat = (2 ^ 32 - 3329 + c.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, hq]
  simp only [BitVec.getLsbD, hsub, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hlt : c.toNat < 3329
  · have : (2 ^ 32 - 3329 + c.toNat) % 2 ^ 32 = 2 ^ 32 - 3329 + c.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [this]; simp [hlt]; omega
  · have : (2 ^ 32 - 3329 + c.toNat) % 2 ^ 32 = c.toNat - 3329 := by
      have h1 : 2 ^ 32 - 3329 + c.toNat = 2 ^ 32 + (c.toNat - 3329) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [this]; simp [hlt]; omega

/-- The final output word `(acc >>> 31) ^^^ 1#32` equals `0#32` iff `acc.getLsbD 31 = true`. -/
theorem dec12_errFlag_eq_zero_iff (acc : BitVec 32) :
    ((acc >>> 31) ^^^ 1#32 = 0#32) ↔ acc.getLsbD 31 = true := by
  have hbit : (acc >>> 31).toNat = if acc.getLsbD 31 then 1 else 0 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
      Nat.testBit_eq_decide_div_mod_eq]
    have ha := acc.isLt
    by_cases h : acc.toNat / 2 ^ 31 = 1
    · simp [h]
    · have h0 : acc.toNat / 2 ^ 31 = 0 := by omega
      simp [h0]
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_xor, hbit] at hn
    cases hb : acc.getLsbD 31
    · rw [hb] at hn; simp at hn
    · rfl
  · intro hb
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, hbit, hb]
    decide

/-! ## 2. PC Traces & Single-Quad (`3` FIFO0 Words → `4` `.L_d12_e2` Calls) Execution -/

def dec12E2Pcs : List (BitVec 32) :=
  [0x978#32, 0x97c#32, 0x97e#32, 0x980#32, 0x984#32, 0x988#32, 0x98c#32,
   0x990#32, 0x994#32, 0x996#32, 0x998#32, 0x99a#32]

def dec12QuadIterPcs : List (BitVec 32) :=
  [0x9a8#32, 0x9ac#32, 0x9ae#32] ++ dec12E2Pcs ++
  [0x9b0#32, 0x9b4#32, 0x9b8#32, 0x9bc#32, 0x9c0#32] ++ dec12E2Pcs ++
  [0x9c4#32, 0x9c8#32, 0x9cc#32, 0x9d0#32, 0x9d4#32] ++ dec12E2Pcs ++
  [0x9d8#32, 0x9dc#32] ++ dec12E2Pcs ++ [0x9e0#32]

noncomputable def c0CmdDec12CheckPcs : List (BitVec 32) :=
  [0x974#32, 0x99c#32, 0x9a0#32, 0x9a2#32, 0x9a4#32] ++
  (List.replicate 32 dec12QuadIterPcs).flatten ++
  [0x9e4#32, 0x9e8#32, 0x9ec#32, 0x9f0#32, 0x04c#32, 0x050#32, 0x054#32, 0x056#32]

private theorem fetchPcsOfLeak_d12E2 (ra addr : BitVec 32) :
    fetchPcsOfLeak (d12E2Leak ra addr) = dec12E2Pcs := rfl

private theorem c0_dec12_quad_exec {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf rest : List (BitVec 32)} {k : Nat} {acc w0 w1 w2 : BitVec 32}
    (hs : Core0SramState c sh st pA vecBuf) (hreg : Core0RegInv c.regs) (hk : k < 32)
    (hpc : c.pc = 0x9a8#32)
    (hx10 : c.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * (4 * k)))
    (hx11 : c.regs.X11 = c0PolyABase + 512#32)
    (hx15 : c.regs.X15 = 0xfff#32) (hx26 : c.gpioMask = acc)
    (hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = w0 :: w1 :: w2 :: rest) :
    let res := dec12QuadStep pA acc k w0 w1 w2
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      Core0HostExec c sh c₁ sh₁
        [.fifoPop ⟨0, by decide⟩ w0, .fifoPop ⟨0, by decide⟩ w1, .fifoPop ⟨0, by decide⟩ w2]
        dec12QuadIterPcs ∧
      Core0SramState c₁ sh₁ st res.1 vecBuf ∧ Core0RegInv c₁.regs ∧
      c₁.pc = (if k + 1 != 32 then 0x9a8#32 else 0x9e4#32) ∧
      c₁.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * (4 * (k + 1))) ∧
      c₁.regs.X11 = c0PolyABase + 512#32 ∧ c₁.regs.X15 = 0xfff#32 ∧ c₁.gpioMask = res.2 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh.fifos.get fid) ∧
      sh₁.eventBits = sh.eventBits ∧ sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
  -- Pop w0 (`0x9a8`), prep & call #1 (`0x9ac..0x9b0` + `.L_d12_e2`)
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs.2.2.1 0x9a8 4
    (.ADDI .x6 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cP0 : BioCoreState := { setBioScratch c .x6 w0 with pc := 0x9ac#32 }
  let shP0 : BioSharedState :=
    { sh with fifos := sh.fifos.set ⟨0, by decide⟩ (sh.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop0 : ∀ clk,
      CoreIoExec 0 c sh [clk] cP0 shP0 [.fifoPop ⟨0, by decide⟩ w0] [0x9a8#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x6) (isAdd := false) clk
      hs.1 hs.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
    rw [hpc, hsz0, show ((0x9a8#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x9ac#32 by decide] at h
    exact h
  have hsP0 : Core0SramState cP0 shP0 st pA vecBuf :=
    ⟨hs.1, hs.2.1, hs.2.2.1, hstL, hpL, hvL,
     hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  have hfP0 : (shP0.fifos.get ⟨0, by decide⟩).entries = w1 :: w2 :: rest := by
    dsimp only [shP0]; rw [Vec4.get_set_same]
    cases hf : sh.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hf0; simp [BioFifo.pop, hf0]
  obtain ⟨cA0, shA0, stA0, pA0, vbA0, rfA0, hA0, hsA0, hpcA0, hregA0, hgpA0, _,
      ⟨hstA0, hpA0, hvbA0, hA0x1, hA0x12, hA0pres⟩, hfA0, heA0, hfeA0⟩ :=
    c0_lift_subr_pcs (lo := 0x9ac) (hi := 0x9b0) (pc₀ := 0x9ac) (ra := 0x978#32)
      (L := [.fetch 0x9ac#32 2, .fetch 0x9ae#32 2, .jump])
      (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧
        rf.get .x1 = 0x9b0#32 ∧ rf.get .x12 = w0 ∧
        ∀ r : Reg, r.toNat ∉ [1, 12] → rf.get r = cP0.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x9ac#32, 0x9ae#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hsP0 rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx6' : dr.get .x6 = w0 := by
          rw [hregs, cP0.toScratchRegFile_get_lt16 (by decide)]; rfl
        bct_step ⟨.ADD .x12 .x0 .x6⟩; rw [hx6', BitVec.zero_add]
        bct_step ⟨.JAL .x1 (.int64 (-54))⟩
        bct_jmp 0x9ae 0x9b0 (-54) 0x978
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x978 (by decide)).symm,
          ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩, rfl⟩)
  rw [hstA0, hpA0, hvbA0] at hsA0
  have hA0rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 12] → cA0.regs.get r = cP0.regs.get r :=
    fun r hr hnm => by rw [hregA0 r hr, hA0pres r hnm, cP0.toScratchRegFile_get_lt16 hr]
  have hregP0 : Core0RegInv cP0.regs := hreg
  have hregA0' :=
    core0RegInv_of_pres hregP0 hA0rc (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨cE0, shE0, hE0, hsE0, hregE0, hpcE0, hE0x10, hE0x26, hE0rc, hfE0, heE0, hfeE0⟩ :=
    c0_d12_e2_exec (i := 4 * k) (raw := w0) (acc := acc) hsA0 hregA0' hpcA0 (by decide) (by omega)
      ((hregA0 .x1 (by decide)).trans hA0x1) ((hA0rc .x10 (by decide) (by decide)).trans hx10)
      ((hregA0 .x12 (by decide)).trans hA0x12) ((hA0rc .x15 (by decide) (by decide)).trans hx15)
      (by rw [hgpA0, hA0pres .x26 (by decide), cP0.toScratchRegFile_get_x26]; exact hx26)
  -- `0x9b0`: `srli x12, x6, 24`; `0x9b4`: pop w1; `0x9b8..0x9c4`: combine + call #2
  obtain ⟨cS1, shS1, stS1, pS1, vbS1, rfS1, hS1, hsS1, hpcS1, hregS1, hgpS1, _,
      ⟨hstS1, hpS1, hvbS1, hS1x12, hS1pres⟩, hfS1, heS1, hfeS1⟩ :=
    c0_lift_subr_pcs (lo := 0x9b0) (hi := 0x9b4) (pc₀ := 0x9b0) (ra := 0x9b4#32)
      (L := [.fetch 0x9b0#32 4])
      (fun rf st' p' vb' => st' = st ∧ p' = pA.set (4 * k) (dec12PairStep w0 acc).1 ∧ vb' = vecBuf ∧
        rf.get .x12 = w0 >>> 24 ∧ ∀ r : Reg, r ≠ .x12 → rf.get r = cE0.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => by simp only [fetchPcsOfLeak, List.mem_singleton] at hpc'; rw [hpc']; decide)
      hsE0 hpcE0
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx6' : dr.get .x6 = w0 := by
          rw [hregs, cE0.toScratchRegFile_get_lt16 (by decide),
            hE0rc .x6 (by decide) (by decide) (by decide) (by decide) (by decide),
            hA0rc .x6 (by decide) (by decide)]; rfl
        bct_step ⟨.SRLI .x12 .x6 24⟩; rw [hx6']
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x9b4 (by decide)).symm,
          ⟨st, pA.set (4 * k) (dec12PairStep w0 acc).1, vecBuf, hstL, by simp [hpL], hvL,
            hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
            fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
  rw [hstS1, hpS1, hvbS1] at hsS1
  have hS1rc : ∀ r : Reg, r.toNat < 16 → r ≠ .x12 → cS1.regs.get r = cE0.regs.get r :=
    fun r hr h12 => by rw [hregS1 r hr, hS1pres r h12, cE0.toScratchRegFile_get_lt16 hr]
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1⟩ := c0_bioDecode_spec hsS1.2.2.1 0x9b4 4
    (.ADDI .x6 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpcS1] at hdec1
  let cP1 : BioCoreState := { setBioScratch cS1 .x6 w1 with pc := 0x9b8#32 }
  let shP1 : BioSharedState :=
    { shS1 with fifos := shS1.fifos.set ⟨0, by decide⟩ (shS1.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop1 : ∀ clk,
      CoreIoExec 0 cS1 shS1 [clk] cP1 shP1 [.fifoPop ⟨0, by decide⟩ w1] [0x9b4#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x6) (isAdd := false) clk
      hsS1.1 hsS1.2.1 hdec1 hwf1 (by simpa [fifoReg] using hop1) (by decide) (by decide)
      (by rw [hfS1, hfE0, hfA0]; exact hfP0)
    rw [hpcS1, hsz1, show ((0x9b4#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x9b8#32 by decide] at h
    exact h
  have hsP1 : Core0SramState cP1 shP1 st (pA.set (4 * k) (dec12PairStep w0 acc).1) vecBuf :=
    ⟨hsS1.1, hsS1.2.1, hsS1.2.2.1, hsS1.2.2.2.1, hsS1.2.2.2.2.1, hsS1.2.2.2.2.2.1,
     hsS1.2.2.2.2.2.2.1, hsS1.2.2.2.2.2.2.2.1, hsS1.2.2.2.2.2.2.2.2⟩
  have hfP1 : (shP1.fifos.get ⟨0, by decide⟩).entries = w2 :: rest := by
    dsimp only [shP1]; rw [Vec4.get_set_same, hfS1, hfE0, hfA0]
    cases hf : shP0.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hfP0; simp [BioFifo.pop, hfP0]
  let raw1 := (w0 >>> 24) ||| (w1 <<< 8)
  obtain ⟨cA1, shA1, stA1, pA1, vbA1, rfA1, hA1, hsA1, hpcA1, hregA1, hgpA1, _,
      ⟨hstA1, hpA1, hvbA1, hA1x1, hA1x12, hA1pres⟩, hfA1, heA1, hfeA1⟩ :=
    c0_lift_subr_pcs (lo := 0x9b8) (hi := 0x9c4) (pc₀ := 0x9b8) (ra := 0x978#32)
      (L := [.fetch 0x9b8#32 4, .fetch 0x9bc#32 4, .fetch 0x9c0#32 4, .jump])
      (fun rf st' p' vb' => st' = st ∧ p' = pA.set (4 * k) (dec12PairStep w0 acc).1 ∧
        vb' = vecBuf ∧ rf.get .x1 = 0x9c4#32 ∧ rf.get .x12 = raw1 ∧
        ∀ r : Reg, r.toNat ∉ [1, 5, 12] → rf.get r = cP1.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x9b8#32, 0x9bc#32, 0x9c0#32].all c0PcPure) =
          true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hsP1 rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx6' : dr.get .x6 = w1 := by rw [hregs, cP1.toScratchRegFile_get_lt16 (by decide)]; rfl
        have hx12' : dr.get .x12 = w0 >>> 24 := by
          rw [hregs, cP1.toScratchRegFile_get_lt16 (by decide)]
          change cS1.regs.get .x12 = _; exact (hregS1 .x12 (by decide)).trans hS1x12
        bct_step ⟨.SLLI .x5 .x6 8⟩; rw [hx6']
        bct_step ⟨.OR .x12 .x12 .x5⟩; rw [hx12']
        bct_step ⟨.JAL .x1 (.int64 (-72))⟩
        bct_jmp 0x9c0 0x9c4 (-72) 0x978
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x978 (by decide)).symm,
          ⟨st, pA.set (4 * k) (dec12PairStep w0 acc).1, vecBuf, hstL, by simp [hpL], hvL,
            hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same, raw1],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, rfl⟩)
  rw [hstA1, hpA1, hvbA1] at hsA1
  have hregS1' : Core0RegInv cS1.regs :=
    core0RegInv_of_pres (clob := [12]) hregE0
      (fun r hr hnm => hS1rc r hr (reg_ne_of_toNat_ne (show r.toNat ≠ Reg.x12.toNat by
        simp only [List.mem_singleton] at hnm; exact hnm)))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hregP1 : Core0RegInv cP1.regs := hregS1'
  have hA1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 5, 12] → cA1.regs.get r = cP1.regs.get r :=
    fun r hr hnm => by rw [hregA1 r hr, hA1pres r hnm, cP1.toScratchRegFile_get_lt16 hr]
  have hregA1' :=
    core0RegInv_of_pres hregP1 hA1rc (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨cE1, shE1, hE1, hsE1, hregE1, hpcE1, hE1x10, hE1x26, hE1rc, hfE1, heE1, hfeE1⟩ :=
    c0_d12_e2_exec (i := 4 * k + 1) (raw := raw1) (acc := (dec12PairStep w0 acc).2)
      hsA1 hregA1' hpcA1 (by decide) (by omega)
      ((hregA1 .x1 (by decide)).trans hA1x1)
      (by change cA1.regs.get .x10 =
        _; rw [hA1rc .x10 (by decide) (by decide)]; change cS1.regs.get .x10 =
          _; rw [hS1rc .x10 (by decide) (by decide)]; change cE0.regs.X10 = _; rw [hE0x10,
            c0PolyA_step_bv (4 * k) 1])
      ((hregA1 .x12 (by decide)).trans hA1x12)
      (by change cA1.regs.get .x15 =
        _; rw [hA1rc .x15 (by decide) (by decide)]; change cS1.regs.get .x15 =
          _; rw [hS1rc .x15 (by decide) (by decide),
            hE0rc .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
              hA0rc .x15 (by decide) (by decide)]; exact hx15)
      (by rw [hgpA1, hA1pres .x26 (by decide), cP1.toScratchRegFile_get_x26]; change cS1.gpioMask =
        _; rw [hgpS1, hS1pres .x26 (by decide), cE0.toScratchRegFile_get_x26, hE0x26]; rfl)
  -- `0x9c4`: `srli x12, x6, 16`; `0x9c8`: pop w2; `0x9cc..0x9d8`: combine + call #3
  let pA2 := (pA.set (4 * k) (dec12PairStep w0 acc).1).set (4 * k +
    1) (dec12PairStep raw1 (dec12PairStep w0 acc).2).1
  let acc2 := (dec12PairStep raw1 (dec12PairStep w0 acc).2).2
  obtain ⟨cS2, shS2, stS2, pS2, vbS2, rfS2, hS2, hsS2, hpcS2, hregS2, hgpS2, _,
      ⟨hstS2, hpS2, hvbS2, hS2x12, hS2pres⟩, hfS2, heS2, hfeS2⟩ :=
    c0_lift_subr_pcs (lo := 0x9c4) (hi := 0x9c8) (pc₀ := 0x9c4) (ra := 0x9c8#32)
      (L := [.fetch 0x9c4#32 4])
      (fun rf st' p' vb' => st' = st ∧ p' = pA2 ∧ vb' = vecBuf ∧
        rf.get .x12 = w1 >>> 16 ∧ ∀ r : Reg, r ≠ .x12 → rf.get r = cE1.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => by simp only [fetchPcsOfLeak, List.mem_singleton] at hpc'; rw [hpc']; decide)
      hsE1 hpcE1
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx6' : dr.get .x6 = w1 := by
          rw [hregs, cE1.toScratchRegFile_get_lt16 (by decide),
            hE1rc .x6 (by decide) (by decide) (by decide) (by decide) (by decide),
            hA1rc .x6 (by decide) (by decide)]; rfl
        bct_step ⟨.SRLI .x12 .x6 16⟩; rw [hx6']
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x9c8 (by decide)).symm,
          ⟨st, pA2, vecBuf, hstL, by simp [pA2, hpL], hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_same],
            fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
  rw [hstS2, hpS2, hvbS2] at hsS2
  have hS2rc : ∀ r : Reg, r.toNat < 16 → r ≠ .x12 → cS2.regs.get r = cE1.regs.get r :=
    fun r hr h12 => by rw [hregS2 r hr, hS2pres r h12, cE1.toScratchRegFile_get_lt16 hr]
  obtain ⟨d2, hdec2, hsz2, hop2, hwf2⟩ := c0_bioDecode_spec hsS2.2.2.1 0x9c8 4
    (.ADDI .x6 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpcS2] at hdec2
  let cP2 : BioCoreState := { setBioScratch cS2 .x6 w2 with pc := 0x9cc#32 }
  let shP2 : BioSharedState :=
    { shS2 with fifos := shS2.fifos.set ⟨0, by decide⟩ (shS2.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop2 : ∀ clk,
      CoreIoExec 0 cS2 shS2 [clk] cP2 shP2 [.fifoPop ⟨0, by decide⟩ w2] [0x9c8#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x6) (isAdd := false) clk
      hsS2.1 hsS2.2.1 hdec2 hwf2 (by simpa [fifoReg] using hop2) (by decide) (by decide)
      (by rw [hfS2, hfE1, hfA1]; exact hfP1)
    rw [hpcS2, hsz2, show ((0x9c8#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x9cc#32 by decide] at h
    exact h
  have hsP2 : Core0SramState cP2 shP2 st pA2 vecBuf :=
    ⟨hsS2.1, hsS2.2.1, hsS2.2.2.1, hsS2.2.2.2.1, hsS2.2.2.2.2.1, hsS2.2.2.2.2.2.1,
     hsS2.2.2.2.2.2.2.1, hsS2.2.2.2.2.2.2.2.1, hsS2.2.2.2.2.2.2.2.2⟩
  have hfP2 : (shP2.fifos.get ⟨0, by decide⟩).entries = rest := by
    dsimp only [shP2]; rw [Vec4.get_set_same, hfS2, hfE1, hfA1]
    cases hf : shP1.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hfP1; simp [BioFifo.pop, hfP1]
  let raw2 := (w1 >>> 16) ||| (w2 <<< 16)
  obtain ⟨cA2, shA2, stA2, pA2', vbA2, rfA2, hA2, hsA2, hpcA2, hregA2, hgpA2, _,
      ⟨hstA2, hpA2', hvbA2, hA2x1, hA2x12, hA2pres⟩, hfA2, heA2, hfeA2⟩ :=
    c0_lift_subr_pcs (lo := 0x9cc) (hi := 0x9d8) (pc₀ := 0x9cc) (ra := 0x978#32)
      (L := [.fetch 0x9cc#32 4, .fetch 0x9d0#32 4, .fetch 0x9d4#32 4, .jump])
      (fun rf st' p' vb' => st' = st ∧ p' = pA2 ∧ vb' = vecBuf ∧
        rf.get .x1 = 0x9d8#32 ∧ rf.get .x12 = raw2 ∧
        ∀ r : Reg, r.toNat ∉ [1, 5, 12] → rf.get r = cP2.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x9cc#32, 0x9d0#32, 0x9d4#32].all c0PcPure) =
          true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hsP2 rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx6' : dr.get .x6 = w2 := by rw [hregs, cP2.toScratchRegFile_get_lt16 (by decide)]; rfl
        have hx12' : dr.get .x12 = w1 >>> 16 := by
          rw [hregs, cP2.toScratchRegFile_get_lt16 (by decide)]
          change cS2.regs.get .x12 = _; exact (hregS2 .x12 (by decide)).trans hS2x12
        bct_step ⟨.SLLI .x5 .x6 16⟩; rw [hx6']
        bct_step ⟨.OR .x12 .x12 .x5⟩; rw [hx12']
        bct_step ⟨.JAL .x1 (.int64 (-92))⟩
        bct_jmp 0x9d4 0x9d8 (-92) 0x978
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x978 (by decide)).symm,
          ⟨st, pA2, vecBuf, hstL, by simp [pA2, hpL], hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same, raw2],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, rfl⟩)
  rw [hstA2, hpA2', hvbA2] at hsA2
  have hregS2' : Core0RegInv cS2.regs :=
    core0RegInv_of_pres (clob := [12]) hregE1
      (fun r hr hnm => hS2rc r hr (reg_ne_of_toNat_ne (show r.toNat ≠ Reg.x12.toNat by
        simp only [List.mem_singleton] at hnm; exact hnm)))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hregP2 : Core0RegInv cP2.regs := hregS2'
  have hA2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 5, 12] → cA2.regs.get r = cP2.regs.get r :=
    fun r hr hnm => by rw [hregA2 r hr, hA2pres r hnm, cP2.toScratchRegFile_get_lt16 hr]
  have hregA2' :=
    core0RegInv_of_pres hregP2 hA2rc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA2x15 : cA2.regs.X15 = 0xfff#32 := by
    change cA2.regs.get .x15 = _; rw [hA2rc .x15 (by decide) (by decide)]
    change cS2.regs.get .x15 = _; rw [hS2rc .x15 (by decide) (by decide),
      hE1rc .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
      hA1rc .x15 (by decide) (by decide)]
    change cS1.regs.get .x15 = _; rw [hS1rc .x15 (by decide) (by decide),
      hE0rc .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
      hA0rc .x15 (by decide) (by decide)]; exact hx15
  obtain ⟨cE2, shE2, hE2, hsE2, hregE2, hpcE2, hE2x10, hE2x26, hE2rc, hfE2, heE2, hfeE2⟩ :=
    c0_d12_e2_exec (i := 4 * k + 2) (raw := raw2) (acc := acc2)
      hsA2 hregA2' hpcA2 (by decide) (by omega)
      ((hregA2 .x1 (by decide)).trans hA2x1)
      (by change cA2.regs.get .x10 =
        _; rw [hA2rc .x10 (by decide) (by decide)]; change cS2.regs.get .x10 =
          _; rw [hS2rc .x10 (by decide) (by decide)]; change cE1.regs.X10 = _; rw [hE1x10,
            c0PolyA_step_bv (4 * k + 1) 1])
      ((hregA2 .x12 (by decide)).trans hA2x12) hA2x15
      (by rw [hgpA2, hA2pres .x26 (by decide), cP2.toScratchRegFile_get_x26]; change cS2.gpioMask =
        _; rw [hgpS2, hS2pres .x26 (by decide), cE1.toScratchRegFile_get_x26, hE1x26]; rfl)
  -- `0x9d8..0x9e0`: `srli x12, x6, 8; jal x1, 0x978` → call #4 → `0x9e0`: `bne x10, x11, 0x9a8`
  let pA3 := pA2.set (4 * k + 2) (dec12PairStep raw2 acc2).1
  let acc3 := (dec12PairStep raw2 acc2).2
  obtain ⟨cA3, shA3, stA3, pA3', vbA3, rfA3, hA3, hsA3, hpcA3, hregA3, hgpA3, _,
      ⟨hstA3, hpA3', hvbA3, hA3x1, hA3x12, hA3pres⟩, hfA3, heA3, hfeA3⟩ :=
    c0_lift_subr_pcs (lo := 0x9d8) (hi := 0x9e0) (pc₀ := 0x9d8) (ra := 0x978#32)
      (L := [.fetch 0x9d8#32 4, .fetch 0x9dc#32 4, .jump])
      (fun rf st' p' vb' => st' = st ∧ p' = pA3 ∧ vb' = vecBuf ∧
        rf.get .x1 = 0x9e0#32 ∧ rf.get .x12 = w2 >>> 8 ∧
        ∀ r : Reg, r.toNat ∉ [1, 12] → rf.get r = cE2.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x9d8#32, 0x9dc#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hsE2 hpcE2
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx6' : dr.get .x6 = w2 := by
          rw [hregs, cE2.toScratchRegFile_get_lt16 (by decide),
            hE2rc .x6 (by decide) (by decide) (by decide) (by decide) (by decide),
            hA2rc .x6 (by decide) (by decide)]; rfl
        bct_step ⟨.SRLI .x12 .x6 8⟩; rw [hx6']
        bct_step ⟨.JAL .x1 (.int64 (-100))⟩
        bct_jmp 0x9dc 0x9e0 (-100) 0x978
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x978 (by decide)).symm,
          ⟨st, pA3, vecBuf, hstL, by simp [pA3, pA2, hpL], hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩, rfl⟩)
  rw [hstA3, hpA3', hvbA3] at hsA3
  have hA3rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 12] → cA3.regs.get r = cE2.regs.get r :=
    fun r hr hnm => by rw [hregA3 r hr, hA3pres r hnm, cE2.toScratchRegFile_get_lt16 hr]
  have hregA3' :=
    core0RegInv_of_pres hregE2 hA3rc (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨cE3, shE3, hE3, hsE3, hregE3, hpcE3, hE3x10, hE3x26, hE3rc, hfE3, heE3, hfeE3⟩ :=
    c0_d12_e2_exec (i := 4 * k + 3) (raw := w2 >>> 8) (acc := acc3)
      hsA3 hregA3' hpcA3 (by decide) (by omega)
      ((hregA3 .x1 (by decide)).trans hA3x1)
      (by change cA3.regs.get .x10 =
        _; rw [hA3rc .x10 (by decide) (by decide)]; change cE2.regs.X10 = _; rw [hE2x10,
          c0PolyA_step_bv (4 * k + 2) 1])
      ((hregA3 .x12 (by decide)).trans hA3x12)
      (by change cA3.regs.get .x15 = _; rw [hA3rc .x15 (by decide) (by decide),
        hE2rc .x15 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hA2x15)
      (by rw [hgpA3, hA3pres .x26 (by decide), cE2.toScratchRegFile_get_x26, hE2x26]; rfl)
  have hE3x10' : cE3.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * (4 * (k + 1))) := by
    rw [hE3x10, c0PolyA_step_bv (4 * k + 3) 1, show 4 * k + 3 + 1 = 4 * (k + 1) by omega]
  have hE3x11 : cE3.regs.X11 = c0PolyABase + 512#32 := by
    change cE3.regs.get .x11 = _
    rw [hE3rc .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      hA3rc .x11 (by decide) (by decide),
      hE2rc .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      hA2rc .x11 (by decide) (by decide)]
    change cS2.regs.get .x11 = _; rw [hS2rc .x11 (by decide) (by decide),
      hE1rc .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      hA1rc .x11 (by decide) (by decide)]
    change cS1.regs.get .x11 = _; rw [hS1rc .x11 (by decide) (by decide),
      hE0rc .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      hA0rc .x11 (by decide) (by decide)]; exact hx11
  let outPc : BitVec 32 := if k + 1 != 32 then 0x9a8#32 else 0x9e4#32
  have hbne : (c0PolyABase + BitVec.ofNat 32 (4 * (4 * (k + 1))) != c0PolyABase + 512#32) =
      (k + 1 != 32) := by
    rw [bne_polyA_eq (4 * (k + 1)) 128 (by omega) (by decide)]
    by_cases h : k + 1 = 32
    · rw [h]; decide
    · rw [bne_iff_ne.mpr (by omega), bne_iff_ne.mpr h]
  obtain ⟨cBr, shBr, stBr, pBr, vbBr, rfBr, hBr, hsBr, hpcBr, hregBr, hgpBr, _,
      ⟨hstBr, hpBr, hvbBr, hBrRf⟩, hfBr, heBr, hfeBr⟩ :=
    c0_lift_subr_pcs (lo := 0x9e0) (hi := 0x9e4) (pc₀ := 0x9e0) (ra := outPc)
      (L := [.fetch 0x9e0#32 4, .branch (k + 1 != 32)])
      (fun rf st' p' vb' => st' = st ∧ p' = (dec12QuadStep pA acc k w0 w1 w2).1 ∧ vb' = vecBuf ∧
        rf = cE3.toScratchRegFile)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => by simp only [fetchPcsOfLeak, List.mem_singleton] at hpc'; rw [hpc']; decide)
      hsE3 hpcE3
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx10' : dr.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (4 * (k + 1))) := by
          rw [hregs, cE3.toScratchRegFile_get_lt16 (by decide)]; exact hE3x10'
        have hx11' : dr.get .x11 = c0PolyABase + 512#32 := by
          rw [hregs, cE3.toScratchRegFile_get_lt16 (by decide)]; exact hE3x11
        bct_step ⟨.BNE .x10 .x11 (.int64 (-56))⟩
        rw [hx10', hx11', hbne]
        by_cases hc : (k + 1 != 32) = true
        · simp only [hc, ↓reduceIte]
          bct_jmp 0x9e0 0x9e4 (-56) 0x9a8
          refine .done _ ⟨by
            simp only [outPc, hc,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x9a8 (by decide)).symm,
            ⟨st, (dec12QuadStep pA acc k w0 w1 w2).1, vecBuf, hstL, by simp [dec12QuadStep, hpL],
              hvL,
              hmem, rfl, rfl, rfl, hregs⟩, by simp⟩
        · have hcf : (k + 1 != 32) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
            simp only [outPc, hcf, Bool.false_eq_true,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x9e4 (by decide)).symm,
            ⟨st, (dec12QuadStep pA acc k w0 w1 w2).1, vecBuf, hstL, by simp [dec12QuadStep, hpL],
              hvL,
              hmem, rfl, rfl, rfl, hregs⟩, by simp⟩)
  rw [hstBr, hpBr, hvbBr] at hsBr
  have hBrrc : ∀ r : Reg, r.toNat < 16 → cBr.regs.get r = cE3.regs.get r := fun r hr => by
    rw [hregBr r hr, hBrRf, cE3.toScratchRegFile_get_lt16 hr]
  refine ⟨cBr, shBr, ?_, hsBr,
    core0RegInv_of_pres (clob := []) hregE3 (fun r hr _ => hBrrc r hr)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    hpcBr, (hBrrc .x10 (by decide)).trans hE3x10', (hBrrc .x11 (by decide)).trans hE3x11,
    (hBrrc .x15 (by decide)).trans (by
      change cE3.regs.get .x15 = _
      rw [hE3rc .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
        hA3rc .x15 (by decide) (by decide),
        hE2rc .x15 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hA2x15),
    by rw [hgpBr, hBrRf, cE3.toScratchRegFile_get_x26, hE3x26]; rfl,
    by rw [hfBr, hfE3, hfA3, hfE2, hfA2]; exact hfP2,
    fun fid hne => by
      rw [hfBr, hfE3, hfA3, hfE2, hfA2]; dsimp only [shP2]
      rw [Vec4.get_set_of_ne _ (Ne.symm hne), hfS2, hfE1, hfA1]; dsimp only [shP1]
      rw [Vec4.get_set_of_ne _ (Ne.symm hne), hfS1, hfE0, hfA0]; dsimp only [shP0]
      exact Vec4.get_set_of_ne _ (Ne.symm hne) _,
    by rw [heBr, heE3, heA3, heE2, heA2, heS2, heE1, heA1, heS1, heE0, heA0],
    by rw [hfeBr, hfeE3, hfeA3, hfeE2, hfeA2, hfeS2, hfeE1, hfeA1, hfeS1, hfeE0, hfeA0]⟩
  have h1 := ((Core0HostExec.of_single hPop0).trans (Core0HostExec.of_coreIoExec hA0)).trans
    (Core0HostExec.of_coreIoExec hE0)
  have h2 := (((Core0HostExec.of_coreIoExec hS1).trans (Core0HostExec.of_single hPop1)).trans
    (Core0HostExec.of_coreIoExec hA1)).trans (Core0HostExec.of_coreIoExec hE1)
  have h3 := (((Core0HostExec.of_coreIoExec hS2).trans (Core0HostExec.of_single hPop2)).trans
    (Core0HostExec.of_coreIoExec hA2)).trans (Core0HostExec.of_coreIoExec hE2)
  have h4 := ((Core0HostExec.of_coreIoExec hA3).trans (Core0HostExec.of_coreIoExec hE3)).trans
    (Core0HostExec.of_coreIoExec hBr)
  have hAll := ((h1.trans h2).trans h3).trans h4
  simp only [dec12QuadIterPcs, fetchPcsOfLeak_d12E2, fetchPcsOfLeak, List.append_nil,
    List.nil_append, List.append_assoc] at hAll ⊢
  exact hAll

/-- **CMD 13 `.L_cmd_dec12_check` (`0x974..0x9f4`) Full `Core0HostExec` Theorem:**
pops 96 words (384 bytes = 256 12-bit coeffs) from `FIFO0`, unpacks them into `polyA` via 32
quad-iterations (`dec12QuadLoop`), pushes the 1-word canonical range-check flag
`(acc >>> 31) ^^^ 1#32` (`0#32` iff all 256 coeffs `< 3329`) to `FIFO0`, waits on `FIFO0`-empty,
and returns to `.L_cmd_loop` (`0x020`). -/
theorem c0_cmd_dec12_check_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf ws : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x974#32) (hws : ws.length = 96)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = ws)
    (hready : (0x01000000#32 &&&
      ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents) ≠ 0#32) :
    let res := dec12QuadLoop 32 0 polyA 0xffffffff#32 ws
    let errFlag := (res.2 >>> 31) ^^^ 1#32
    let evEmpty := ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents
    let ops := ws.map (BioIoOp.fifoPop ⟨0, by decide⟩) ++
      [.fifoPush ⟨0, by decide⟩ errFlag, .evWait 0x01000000#32 evEmpty]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops c0CmdDec12CheckPcs ∧
      Core0SramState c₁ sh₁ st res.1 vecBuf ∧ Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨cJ, shJ, hJ, hsJ, hregJ, hpcJ, _, _, _, _, hfJ, heJ, hfeJ⟩ :=
    c0_jal_exec (pcNat := 0x974) (sz := 4) (tgt := 0x99c) (off := 40) (rd := .x0)
      hs₀ hreg₀ hpc (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x974 40 .x0 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  obtain ⟨cP, shP, stP, pP, vbP, rfP, hPro, hsP, hpcP, hregP, hgpP, _,
      ⟨hstP, hpP, hvbP, hPx10, hPx11, hPx15, hPx26, hPpres⟩, hfP, heP, hfeP⟩ :=
    c0_lift_subr_pcs (lo := 0x99c) (hi := 0x9a8) (pc₀ := 0x99c) (ra := 0x9a8#32)
      (L := [.fetch 0x99c#32 4, .fetch 0x9a0#32 2, .fetch 0x9a2#32 2, .fetch 0x9a4#32 4])
      (fun rf st' p' vb' => st' = st ∧ p' = polyA ∧ vb' = vecBuf ∧
        rf.get .x10 = c0PolyABase ∧ rf.get .x11 = c0PolyABase + 512#32 ∧
        rf.get .x15 = 0xfff#32 ∧ rf.get .x26 = 0xffffffff#32 ∧
        ∀ r : Reg, r.toNat ∉ [10, 11, 15, 26] → rf.get r = cJ.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x99c#32, 0x9a0#32, 0x9a2#32, 0x9a4#32].all c0PcPure) = true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hsJ hpcJ
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide)]; exact hregJ.1
        have hx9' : dr.get .x9 = c0Mask16 := by
          rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide)]; exact hregJ.2.2.2.2
        bct_step ⟨.SRLI .x15 .x9 4⟩; rw [hx9', show c0Mask16 >>> 4 = 0xfff#32 by decide]
        bct_step ⟨.ADDI .x26 .x0 (.int64 (-1))⟩
        rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
          0xffffffff#32 by decide]
        bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
        rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
        bct_step ⟨.ADDI .x11 .x10 (.int64 512)⟩
        rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x9a8 (by decide)).symm,
          ⟨st, polyA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)), hregs]⟩, rfl⟩)
  rw [hstP, hpP, hvbP] at hsP
  have hPrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11, 15, 26] → cP.regs.get r =
    cJ.regs.get r :=
    fun r hr hnm => by rw [hregP r hr, hPpres r hnm, cJ.toScratchRegFile_get_lt16 hr]
  have hregP' :=
    core0RegInv_of_pres hregJ hPrc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hLoop : ∀ (n k : Nat) (pA ws' : List (BitVec 32)) (acc : BitVec 32)
      (c : BioCoreState) (sh : BioSharedState),
      k + n = 32 → 1 ≤ n → ws'.length = 3 * n →
      Core0SramState c sh st pA vecBuf → Core0RegInv c.regs →
      c.pc = 0x9a8#32 → c.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * (4 * k)) →
      c.regs.X11 = c0PolyABase + 512#32 → c.regs.X15 = 0xfff#32 → c.gpioMask = acc →
      (sh.fifos.get ⟨0, by decide⟩).entries = ws' →
      let res := dec12QuadLoop n k pA acc ws'
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE (ws'.map (BioIoOp.fifoPop ⟨0, by decide⟩))
          (List.replicate n dec12QuadIterPcs).flatten ∧
        Core0SramState cE shE st res.1 vecBuf ∧ Core0RegInv cE.regs ∧
        cE.pc = 0x9e4#32 ∧ cE.gpioMask = res.2 ∧
        (shE.fifos.get ⟨0, by decide⟩).entries = [] ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shE.fifos.get fid = sh.fifos.get fid) ∧
        shE.eventBits = sh.eventBits ∧ shE.fifoEvents = sh.fifoEvents := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ h1; omega
    | succ m ih =>
      intro k pA ws' acc c sh hsum _ hlen hs hreg hpc' hx10' hx11' hx15' hx26' hf0C
      match ws', hlen, hf0C with
      | w0 :: w1 :: w2 :: wsRest, hlen, hf0C =>
        obtain ⟨c1, sh1, hStep, hs1, hreg1, hpc1, h1x10, h1x11, h1x15, h1x26, hf10, hf1Oth, he1,
          hfe1⟩ :=
          c0_dec12_quad_exec hs hreg (by omega) hpc' hx10' hx11' hx15' hx26' hf0C
        cases m with
        | zero =>
          have hNil : wsRest = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hlen; omega)
          subst hNil
          have hEnd : (k + 1 != 32) = false := by rw [show k + 1 = 32 by omega]; rfl
          refine ⟨c1, sh1, by simpa using hStep, by simpa [dec12QuadLoop] using hs1, hreg1,
            by simpa [hEnd] using hpc1, by simpa [dec12QuadLoop] using h1x26, hf10, hf1Oth, he1,
              hfe1⟩
        | succ m' =>
          have hCont : (k + 1 != 32) = true := by simp only [bne_iff_ne, ne_eq]; omega
          obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hEx26, hfE0, hfEOth, heE, hfeE⟩ :=
            ih (k + 1) _ wsRest _ c1 sh1 (by omega) (by omega) (by simp at hlen; omega)
              hs1 hreg1 (by simpa [hCont] using hpc1) h1x10 h1x11 h1x15 h1x26 hf10
          refine ⟨cE, shE, ?_, by simpa [dec12QuadLoop] using hsE, hregE, hpcE,
            by simpa [dec12QuadLoop] using hEx26, hfE0,
            fun fid hne => (hfEOth fid hne).trans (hf1Oth fid hne),
            heE.trans he1, hfeE.trans hfe1⟩
          simpa [List.replicate_succ, List.flatten_cons, List.map_cons, List.append_assoc] using
            hStep.trans hRest
      | [], hlen, _ | [_], hlen, _ | [_, _], hlen, _ =>
        simp only [List.length_nil, List.length_cons] at hlen; omega
  obtain ⟨cL, shL, hLp, hsL, hregL, hpcL, hLx26, hfL0, hfLOth, heL, hfeL⟩ :=
    hLoop 32 0 polyA ws 0xffffffff#32 cP shP rfl (by decide) (by omega) hsP hregP' hpcP
      (by change cP.regs.get .x10 = _; rw [hregP .x10 (by decide), hPx10]; simp)
      ((hregP .x11 (by decide)).trans hPx11) ((hregP .x15 (by decide)).trans hPx15)
      (hgpP.trans hPx26) (by rw [hfP, hfJ]; exact hf0)
  let res := dec12QuadLoop 32 0 polyA 0xffffffff#32 ws
  let errFlag := (res.2 >>> 31) ^^^ 1#32
  -- Epilogue (`0x9e4..0x9ec`: compute `errFlag`, `0x9ec`: push to FIFO0, `0x9f0`: `j 0x04c`)
  obtain ⟨cE, shE, stE, pE, vbE, rfE, hEpi, hsE, hpcE, hregE, hgpE, _,
      ⟨hstE, hpE, hvbE, hEx26, hEpres⟩, hfE, heE, hfeE⟩ :=
    c0_lift_subr_pcs (lo := 0x9e4) (hi := 0x9ec) (pc₀ := 0x9e4) (ra := 0x9ec#32)
      (L := [.fetch 0x9e4#32 4, .fetch 0x9e8#32 4])
      (fun rf st' p' vb' => st' = st ∧ p' = res.1 ∧ vb' = vecBuf ∧ rf.get .x26 = errFlag ∧
        ∀ r : Reg, r ≠ .x26 → rf.get r = cL.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x9e4#32, 0x9e8#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hsL hpcL
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx26' : dr.get .x26 = res.2 := by
          rw [hregs, cL.toScratchRegFile_get_x26]; exact hLx26
        bct_step ⟨.SRLI .x26 .x26 31⟩; rw [hx26']
        bct_step ⟨.XORI .x26 .x26 (.int64 1)⟩
        rw [show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide]
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x9ec (by decide)).symm,
          ⟨st, res.1, vecBuf, hstL, dec12QuadLoop_length 32 0 polyA _ ws hpL, hvL, hmem,
            rfl, rfl, rfl, by simp [RegFile.get_set_same, errFlag],
            fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
  rw [hstE, hpE, hvbE] at hsE
  have hErc : ∀ r : Reg, r.toNat < 16 → cE.regs.get r = cL.regs.get r := fun r hr => by
    have h26 : r ≠ .x26 := fun h => by rw [h] at hr; exact absurd hr (by decide)
    rw [hregE r hr, hEpres r h26, cL.toScratchRegFile_get_lt16 hr]
  have hregE' := core0RegInv_of_pres (clob := []) hregL (fun r hr _ => hErc r hr)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨dP, hdecP, hszP, hopP, hwfP⟩ := c0_bioDecode_spec hsE.2.2.1 0x9ec 4
    (.ADDI .x16 .x26 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpcE] at hdecP
  let cPu : BioCoreState := { cE with pc := 0x9f0#32 }
  let shPu : BioSharedState :=
    { shE with fifos := shE.fifos.set ⟨0, by decide⟩ ((shE.fifos.get ⟨0, by decide⟩).push errFlag) }
  have hPush : ∀ clk,
      CoreIoExec 0 cE shE [clk] cPu shPu [.fifoPush ⟨0, by decide⟩ errFlag] [0x9ec#32] :=
        fun clk => by
    have h := c0_step_fifoPush (fid := ⟨0, by decide⟩) (rs := .x26) (isAdd := false) clk
      hsE.1 hsE.2.1 hdecP hwfP (by simpa [fifoReg] using hopP) (by decide)
      (by unfold BioFifo.writable; rw [hfE, hfL0]; decide)
    have hv26 : getBioScratch cE .x26 = errFlag := hgpE.trans hEx26
    rw [hpcE, hszP, hv26, show ((0x9ec#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x9f0#32 by decide] at h
    exact h
  have hsPu : Core0SramState cPu shPu st res.1 vecBuf :=
    ⟨hsE.1, hsE.2.1, hsE.2.2.1, hsE.2.2.2.1, hsE.2.2.2.2.1, hsE.2.2.2.2.2.1,
     hsE.2.2.2.2.2.2.1, hsE.2.2.2.2.2.2.2.1, hsE.2.2.2.2.2.2.2.2⟩
  let shD : BioSharedState :=
    { shPu with fifos := shPu.fifos.set ⟨0, by decide⟩ (shPu.fifos.get ⟨0, by decide⟩).pop.2 }
  have hfPu0 : (shPu.fifos.get ⟨0, by decide⟩).entries = [errFlag] := by
    dsimp only [shPu]; rw [Vec4.get_set_same, hfE]
    unfold BioFifo.push BioFifo.writable; rw [hfL0]; simp [bioFifoDepth]
  have hfD0 : (shD.fifos.get ⟨0, by decide⟩).entries = [] := by
    dsimp only [shD]; rw [Vec4.get_set_same]
    cases hf : shPu.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hfPu0; simp [BioFifo.pop, hfPu0]
  have hsD : Core0SramState cPu shD st res.1 vecBuf :=
    ⟨hsPu.1, hsPu.2.1, hsPu.2.2.1, hsPu.2.2.2.1, hsPu.2.2.2.2.1, hsPu.2.2.2.2.2.1,
     hsPu.2.2.2.2.2.2.1, hsPu.2.2.2.2.2.2.2.1, hsPu.2.2.2.2.2.2.2.2⟩
  obtain ⟨cJw, shJw, hJw, hsJw, hregJw, hpcJw, _, _, _, _, hfJw, heJw, hfeJw⟩ :=
    c0_jal_exec (pcNat := 0x9f0) (sz := 4) (tgt := 0x04c) (off := -2468) (rd := .x0)
      hsD hregE' rfl (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x9f0 (-2468) .x0 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  have haggEq : shJw.aggregatedEvents =
      ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [heJw, heE, heL, heP, heJ, hfeJw, hfeE, hfeL, hfeP, hfeJ]
    congr 1; apply evalFifoEventBits_eq_of_len; intro fid
    by_cases h0 : fid = ⟨0, by decide⟩
    · subst h0; rw [hfJw, hfD0, Vec4.get_set_same]
    · rw [hfJw]; dsimp only [shD, shPu]
      rw [Vec4.get_set_of_ne _ (Ne.symm h0), Vec4.get_set_of_ne _ (Ne.symm h0),
        hfE, hfLOth fid h0, hfP, hfJ, Vec4.get_set_of_ne _ (Ne.symm h0)]
  obtain ⟨cF, shF, hWait, hsF, hregF, hpcF, hfF, heF, hfeF⟩ :=
    c0_wait_fifo_empty_exec hsJw hregJw hpcJw (by rw [haggEq]; exact hready)
  refine ⟨cF, shF, ?_, hsF, hregF, hpcF, by rw [hfF, hfJw]; exact hfD0,
    fun fid hne => by
      rw [hfF, hfJw]; dsimp only [shD, shPu]
      rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne),
        hfE, hfLOth fid hne, hfP, hfJ],
    by rw [heF, heJw, heE, heL, heP, heJ], by rw [hfeF, hfeJw, hfeE, hfeL, hfeP, hfeJ]⟩
  have hPuH := (Core0HostExec.of_single hPush).trans
    (Core0HostExec.hostDrain0 hfPu0 (Core0HostExec.refl cPu shD))
  have hWaitH := Core0HostExec.of_coreIoExec (pcs := [0x04c#32, 0x050#32, 0x054#32, 0x056#32]) hWait
  have hAll :=
    ((((Core0HostExec.of_single hJ).trans (Core0HostExec.of_coreIoExec hPro)).trans hLp).trans
    (((Core0HostExec.of_coreIoExec hEpi).trans hPuH).trans
      (Core0HostExec.of_single hJw))).trans hWaitH
  rw [haggEq] at hAll
  simp only [c0CmdDec12CheckPcs, fetchPcsOfLeak, List.append_nil, List.nil_append,
    List.append_assoc] at hAll ⊢
  exact hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
