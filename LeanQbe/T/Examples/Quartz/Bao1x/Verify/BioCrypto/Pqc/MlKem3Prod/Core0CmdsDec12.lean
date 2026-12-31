/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0CmdsBasic
import Kraken.RISCV.Regs

/-!
# Core 0 Command 13 `.L_cmd_dec12_check` (`MlKem3Prod.Core0CmdsDec12`)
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

local macro "r5 " h:ident r:term:max : term =>
  `($h $r (by decide) (by decide) (by decide) (by decide) (by decide))

local macro "purePcs " pcs:term:max : term =>
  `(fun pc hpc' => List.all_eq_true.mp (by decide : List.all $pcs c0PcPure = true) pc
    (by simpa [fetchPcsOfLeak] using hpc'))

local macro "regInv5 " hr:ident hrc:ident : term =>
  `(core0RegInv_of_pres $hr $hrc (by decide) (by decide) (by decide) (by decide) (by decide))

local macro "jal32 " pc:term:max tgt:term:max off:term:max rd:term:max hs:term:max hr:term:max
  hpc:term:max : term =>
  `(c0_jal_exec (pcNat := $pc) (sz := 4) (tgt := $tgt) (off := $off) (rd := $rd)
    $hs $hr $hpc (Or.inr rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (c0_jal32_fd $pc $off $rd (by decide) (by decide) (by decide) (by decide))
      (by decide))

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
  | n + 1, k, pA, acc, _ :: _ :: _ :: rest, hp => by
    unfold dec12QuadLoop
    exact dec12QuadLoop_length n (k + 1) _ _ rest (by simp [hp])
  | _ + 1, _, _, _, [], hp | _ + 1, _, _, _, [_], hp | _ + 1, _, _, _, [_, _], hp => hp

/-- Exact MSB-31 soundness of the branchless range-check `acc &&& (c - Q)`. -/
theorem dec12_subQ_msb (c : BitVec 32) (hc : c.toNat < 4096) :
    (c - c0Q).getLsbD 31 = decide (c.toNat < 3329) := by
  have hsub : (c - c0Q).toNat = (2 ^ 32 - 3329 + c.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, show c0Q.toNat = 3329 by decide]
  simp only [BitVec.getLsbD, hsub, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hlt : c.toNat < 3329
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [hlt]
    omega
  · rw [show 2 ^ 32 - 3329 + c.toNat = 2 ^ 32 + (c.toNat - 3329) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    simp [hlt]
    omega

/-- The final output word `(acc >>> 31) ^^^ 1#32` equals `0#32` iff `acc.getLsbD 31 = true`. -/
theorem dec12_errFlag_eq_zero_iff (acc : BitVec 32) :
    ((acc >>> 31) ^^^ 1#32 = 0#32) ↔ acc.getLsbD 31 = true := by
  have hbit : (acc >>> 31).toNat = if acc.getLsbD 31 then 1 else 0 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
      Nat.testBit_eq_decide_div_mod_eq]
    have := acc.isLt
    by_cases h : acc.toNat / 2 ^ 31 = 1
    · simp [h]
    · simp [show acc.toNat / 2 ^ 31 = 0 by omega]
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_xor, hbit] at hn
    cases hb : acc.getLsbD 31 <;> simp_all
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

private theorem dec12_pop0_x6 {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf rest : List (BitVec 32)} {w : BitVec 32} (pcNat : Nat)
    (hs : Core0SramState c sh st pA vecBuf) (hpc : c.pc = BitVec.ofNat 32 pcNat)
    (hdec : checkC0Decode pcNat 4 (.ADDI .x6 .x16 (.int64 0)) = true)
    (hbd : pcNat + 4 ≤ 2564) (hev : pcNat % 2 = 0)
    (hadv : ((BitVec.ofNat 32 pcNat &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      BitVec.ofNat 32 (pcNat + 4))
    (hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = w :: rest) :
    let cP : BioCoreState := { setBioScratch c .x6 w with pc := BitVec.ofNat 32 (pcNat + 4) }
    let shP : BioSharedState :=
      { sh with fifos := sh.fifos.set ⟨0, by decide⟩ (sh.fifos.get ⟨0, by decide⟩).pop.2 }
    (∀ clk, CoreIoExec 0 c sh [clk] cP shP [.fifoPop ⟨0, by decide⟩ w] [BitVec.ofNat 32 pcNat]) ∧
    Core0SramState cP shP st pA vecBuf ∧ (shP.fifos.get ⟨0, by decide⟩).entries = rest := by
  obtain ⟨_, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs.2.2.1 pcNat 4
    (.ADDI .x6 .x16 (.int64 0)) (Or.inr rfl) hbd hev hdec
  rw [← hpc] at hdec0
  refine ⟨fun clk => ?_,
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
     hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩, ?_⟩
  · have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x6) (isAdd := false) clk
      hs.1 hs.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
    rwa [hpc, hsz0, hadv] at h
  · dsimp only
    rw [Vec4.get_set_same]
    cases hf : sh.fifos.get ⟨0, by decide⟩ with
    | mk es lr =>
      simp only [hf] at hf0
      simp [BioFifo.pop, hf0]

private theorem dec12_srli_x12 {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf : List (BitVec 32)} {w : BitVec 32} (lo shamt : Nat)
    (hs : Core0SramState c sh st pA vecBuf) (hreg : Core0RegInv c.regs)
    (hpc : c.pc = BitVec.ofNat 32 lo) (hx6 : c.regs.get .x6 = w)
    (hlo : lo ≤ lo + 4) (hbd : lo + 4 ≤ 2564) (hloLt : lo < 2564) (hev1 : lo % 2 = 0)
    (hpure : c0PcPure (BitVec.ofNat 32 lo) = true)
    (hfd : fetchDecode Config.rv32imc (c0Subr lo (lo + 4)) (BitVec.ofNat 32 lo) (Int64.ofNat lo) =
      some (4, ⟨.SRLI .x12 .x6 shamt⟩))
    (hsh : shamt < 32) (_hloLt : lo + 4 < 2 ^ 32) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState),
      (∀ clk : BitVec 30, CoreIoExec 0 c sh [clk] c' sh' [] [BitVec.ofNat 32 lo]) ∧
      Core0SramState c' sh' st pA vecBuf ∧ Core0RegInv c'.regs ∧
      c'.pc = BitVec.ofNat 32 (lo + 4) ∧ c'.regs.get .x12 = w >>> shamt ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ .x12 → c'.regs.get r = c.regs.get r) ∧
      c'.gpioMask = c.gpioMask ∧
      sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits ∧ sh'.fifoEvents = sh.fifoEvents := by
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  obtain ⟨cS, shS, stS, pS, vbS, rfS, hS, hsS, hpcS, hregS, hgpS, _,
      ⟨hstS, hpS, hvbS, hSx12, hSpres⟩, hfS, heS, hfeS⟩ :=
    c0_lift_subr_pcs (lo := lo) (hi := lo + 4) (pc₀ := lo) (ra := BitVec.ofNat 32 (lo + 4))
      (L := [.fetch (BitVec.ofNat 32 lo) 4])
      (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧
        rf.get .x12 = w >>> shamt ∧ ∀ r : Reg, r ≠ .x12 → rf.get r = c.toScratchRegFile.get r)
      hlo hbd hloLt hev1
      (fun pc hpc' => by simp only [fetchPcsOfLeak, List.mem_singleton] at hpc'; rwa [hpc'])
      hs hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        refine byteStepCT_fetch_nat_step (sz :=
          4) (ins := ⟨.SRLI .x12 .x6 shamt⟩) rfl (by omega) hfd ?_
        bct_norm; rw [show decide (shamt < 32) = true by simp [hsh]]
        bct_norm
        rw [show dr.get .x6 = w by
              rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
              exact hx6]
        exact .done _ ⟨(int64_ofNat_eq_zeroExtend (lo + 4) (by omega)).symm,
          ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
            fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
  rw [hstS, hpS, hvbS] at hsS
  have hrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x12 → cS.regs.get r = c.regs.get r := fun r hr h12 => by
    rw [hregS r hr, hSpres r h12, c.toScratchRegFile_get_lt16 hr]
  exact ⟨cS, shS, fun clk => by simpa [fetchPcsOfLeak] using hS [clk] rfl, hsS,
    core0RegInv_of_pres (clob := [12]) hreg (fun r hr hnm => hrc r hr (reg_ne_of_toNat_ne
      (show r.toNat ≠ Reg.x12.toNat by simp only [List.mem_singleton] at hnm; exact hnm)))
      (by decide) (by decide) (by decide) (by decide) (by decide),
    hpcS, (hregS .x12 (by decide)).trans hSx12, hrc,
    by rw [hgpS, hSpres .x26 (by decide), c.toScratchRegFile_get_x26], hfS, heS, hfeS⟩

/-- Factored middle pair (`srli` + `pop0` + `slli`/`or`/`jal .L_d12_e2` + `.L_d12_e2`) shared by
Pairs 1 & 2. -/
private theorem dec12_mid_pair_exec {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf rest : List (BitVec 32)} {wPrev wCur acc : BitVec 32}
    (loS loP loC shR shL i : Nat) (jOff : Int64)
    (hs : Core0SramState c sh st pA vecBuf) (hreg : Core0RegInv c.regs) (hi : i < 128)
    (hpc : c.pc = BitVec.ofNat 32 loS)
    (hx6 : c.regs.get .x6 = wPrev) (hx10 : c.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * i))
    (hx15 : c.regs.X15 = 0xfff#32) (hx26 : c.gpioMask = acc)
    (hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = wCur :: rest)
    (hloP : loP = loS + 4) (hloC : loC = loP + 4)
    (hbd : loC + 12 ≤ 2564) (hev : loS % 2 = 0)
    (hpS : c0PcPure (BitVec.ofNat 32 loS) = true)
    (hpC : ([BitVec.ofNat 32 loC, BitVec.ofNat 32 (loC + 4),
      BitVec.ofNat 32 (loC + 8)].all c0PcPure) = true)
    (hfdS : fetchDecode Config.rv32imc (c0Subr loS (loS + 4)) (BitVec.ofNat 32 loS)
      (Int64.ofNat loS) =
      some (4, ⟨.SRLI .x12 .x6 shR⟩))
    (hdecP : checkC0Decode loP 4 (.ADDI .x6 .x16 (.int64 0)) = true)
    (hadvP : ((BitVec.ofNat 32 loP &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      BitVec.ofNat 32 (loP + 4))
    (hfdC0 : fetchDecode Config.rv32imc (c0Subr loC (loC + 12)) (BitVec.ofNat 32 loC)
      (Int64.ofNat loC) =
      some (4, ⟨.SLLI .x5 .x6 shL⟩))
    (hfdC1 : fetchDecode Config.rv32imc (c0Subr loC (loC + 12)) (BitVec.ofNat 32 loC)
      (Int64.ofNat (loC + 4)) =
      some (4, ⟨.OR .x12 .x12 .x5⟩))
    (hfdC2 : fetchDecode Config.rv32imc (c0Subr loC (loC + 12)) (BitVec.ofNat 32 loC)
      (Int64.ofNat (loC + 8)) =
      some (4, ⟨.JAL .x1 (.int64 jOff)⟩))
    (hshR : shR < 32) (hshL : shL < 32)
    (hjmp : @ConstExpr.evalBranchTarget ⟨fun _ => none⟩ (.int64 jOff)
      ⟨Int64.ofNat (loC + 8), Int64.ofNat (loC + 12)⟩ = Int64.ofNat 0x978)
    (hevenRet : (BitVec.ofNat 32 (loC + 12)).getLsbD 0 = false) :
    let raw := (wPrev >>> shR) ||| (wCur <<< shL)
    let pr := dec12PairStep raw acc
    let pcs := [BitVec.ofNat 32 loS, BitVec.ofNat 32 loP, BitVec.ofNat 32 loC,
      BitVec.ofNat 32 (loC + 4), BitVec.ofNat 32 (loC + 8)] ++ dec12E2Pcs
    ∃ (c' : BioCoreState) (sh' : BioSharedState),
      Core0HostExec c sh c' sh' [.fifoPop ⟨0, by decide⟩ wCur] pcs ∧
      Core0SramState c' sh' st (pA.set i pr.1) vecBuf ∧ Core0RegInv c'.regs ∧
      c'.pc = BitVec.ofNat 32 (loC + 12) ∧ c'.regs.get .x6 = wCur ∧
      c'.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      c'.regs.X15 = 0xfff#32 ∧ c'.gpioMask = pr.2 ∧
      (∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 5, 6, 10, 12, 13] →
        c'.regs.get r = c.regs.get r) ∧
      (sh'.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh'.fifos.get fid = sh.fifos.get fid) ∧
      sh'.eventBits = sh.eventBits ∧ sh'.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  obtain ⟨cS, shS, hS, hsS, hregS, hpcS, hSx12, hSrc, hgpS, hfS, heS, hfeS⟩ :=
    dec12_srli_x12 loS shR hs hreg hpc hx6 (by omega) (by omega) (by omega) hev hpS hfdS hshR
      (by omega)
  obtain ⟨hPop, hsP, hfP⟩ := dec12_pop0_x6 loP hsS (by rwa [hloP]) hdecP (by omega) (by omega) hadvP
    (by rw [hfS]; exact hf0)
  let cP : BioCoreState := { setBioScratch cS .x6 wCur with pc := BitVec.ofNat 32 (loP + 4) }
  let shP : BioSharedState :=
    { shS with fifos := shS.fifos.set ⟨0, by decide⟩ (shS.fifos.get ⟨0, by decide⟩).pop.2 }
  let raw := (wPrev >>> shR) ||| (wCur <<< shL)
  obtain ⟨cA, shA, stA, pA', vbA, rfA, hA, hsA, hpcA, hregA, hgpA, _,
      ⟨hstA, hpA', hvbA, hAx1, hAx12, hApres⟩, hfA, heA, hfeA⟩ :=
    c0_lift_subr_pcs (lo := loC) (hi := loC + 12) (pc₀ := loC) (ra := 0x978#32)
      (L := [.fetch (BitVec.ofNat 32 loC) 4, .fetch (BitVec.ofNat 32 (loC + 4)) 4,
             .fetch (BitVec.ofNat 32 (loC + 8)) 4, .jump])
      (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧
        rf.get .x1 = BitVec.ofNat 32 (loC + 12) ∧ rf.get .x12 = raw ∧
        ∀ r : Reg, r.toNat ∉ [1, 5, 12] → rf.get r = cP.toScratchRegFile.get r)
      (by omega) hbd (by omega) (by omega)
      (fun pc hpc' => List.all_eq_true.mp hpC pc (by simpa [fetchPcsOfLeak] using hpc'))
      hsP (by dsimp only [cP]; rw [hloC])
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        refine byteStepCT_fetch_nat_step (sz :=
          4) (ins := ⟨.SLLI .x5 .x6 shL⟩) rfl (by omega) hfdC0 ?_
        bct_norm; rw [show decide (shL < 32) = true by simp [hshL]]
        bct_norm
        rw [show dr.get .x6 = wCur by
              rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
              rfl]
        refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.OR .x12 .x12 .x5⟩) rfl (by omega)
          hfdC1 ?_
        bct_norm
        rw [show dr.get .x12 = wPrev >>> shR by
              rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
              exact hSx12]
        refine byteStepCT_fetch_nat_step (sz :=
          4) (ins := ⟨.JAL .x1 (.int64 jOff)⟩) rfl (by omega) hfdC2 ?_
        bct_norm
        simp only [show loC + 4 + 4 = loC + 8 by omega, show loC + 8 + 4 = loC + 12 by omega,
          hjmp, show (BitVec.setWidth 32 (Int64.ofNat 0x978).toBitVec).toNat % 2 = 0 by decide,
          ↓reduceIte,
            show Int64.ofBitVec
              (BitVec.zeroExtend 64 (BitVec.setWidth 32 (Int64.ofNat 0x978).toBitVec)) =
            Int64.ofNat 0x978 by decide, Kraken.Effects.All]
        exact .done _ ⟨(int64_ofNat_eq_zeroExtend 0x978 (by decide)).symm,
          ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
            by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
               apply BitVec.eq_of_toNat_eq
               simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
               change (BitVec.ofNat 64 (loC + 12)).toNat % 2 ^ 32 = _
               simp only [BitVec.toNat_ofNat]
               omega,
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same, raw],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, rfl⟩)
  rw [hstA, hpA', hvbA] at hsA
  have hArc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 5, 12] → cA.regs.get r = cP.regs.get r :=
    fun r hr hnm => by rw [hregA r hr, hApres r hnm, cP.toScratchRegFile_get_lt16 hr]
  have hregP : Core0RegInv cP.regs := hregS
  obtain ⟨cE, shE, hE, hsE, hregE, hpcE, hEx10, hEx26, hErc, hfE, heE, hfeE⟩ :=
    c0_d12_e2_exec (i := i) (raw := raw) (acc := acc) hsA (regInv5 hregP hArc) hpcA hevenRet hi
      ((hregA .x1 (by decide)).trans hAx1)
      (by change cA.regs.get .x10 = _; rw [hArc .x10 (by decide) (by decide)]
          change cS.regs.get .x10 = _; rw [hSrc .x10 (by decide) (by decide)]; exact hx10)
      ((hregA .x12 (by decide)).trans hAx12)
      (by change cA.regs.get .x15 = _; rw [hArc .x15 (by decide) (by decide)]
          change cS.regs.get .x15 = _; rw [hSrc .x15 (by decide) (by decide)]; exact hx15)
      (by rw [hgpA, hApres .x26 (by decide), cP.toScratchRegFile_get_x26]; exact hgpS.trans hx26)
  refine ⟨cE, shE, ?_, hsE, hregE, hpcE,
    by rw [r5 hErc .x6, hArc .x6 (by decide) (by decide)]; rfl,
    by rw [hEx10, c0PolyA_step_bv i 1],
    by change cE.regs.get .x15 = _; rw [r5 hErc .x15, hArc .x15 (by decide) (by decide)]
       change cS.regs.get .x15 = _; rw [hSrc .x15 (by decide) (by decide)]; exact hx15,
    hEx26, fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hErc r hr (reg_ne_of_toNat_ne hnm.2.1) (reg_ne_of_toNat_ne hnm.2.2.2.1)
          (reg_ne_of_toNat_ne hnm.2.2.2.2.1) (reg_ne_of_toNat_ne hnm.2.2.2.2.2),
        hArc r hr (by simp [hnm.1, hnm.2.1, hnm.2.2.2.2.1])]
      have hPc : cP.regs.get r = cS.regs.get r := by
        cases r <;> first | rfl | exact absurd rfl hnm.2.2.1 | exact absurd hr (by decide)
      rw [hPc, hSrc r hr (reg_ne_of_toNat_ne hnm.2.2.2.2.1)],
    by rw [hfE, hfA]; exact hfP,
    fun fid hne => by rw [hfE, hfA]; dsimp only [shP]; rw [Vec4.get_set_of_ne _ (Ne.symm hne), hfS],
    heE.trans (heA.trans heS), hfeE.trans (hfeA.trans hfeS)⟩
  have hAll := (((Core0HostExec.of_single hS).trans (Core0HostExec.of_single hPop)).trans
    (Core0HostExec.of_coreIoExec hA)).trans (Core0HostExec.of_coreIoExec hE)
  simpa only [fetchPcsOfLeak_d12E2, fetchPcsOfLeak, List.append_nil, List.nil_append,
    List.cons_append, List.append_assoc] using hAll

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
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  -- Pair 0 (`0x9a8..0x9b0` + `.L_d12_e2`)
  obtain ⟨hPop0, hsP0, hfP0⟩ :=
    dec12_pop0_x6 0x9a8 hs hpc (by decide) (by decide) (by decide) (by decide) hf0
  let cP0 : BioCoreState := { setBioScratch c .x6 w0 with pc := 0x9ac#32 }
  let shP0 : BioSharedState :=
    { sh with fifos := sh.fifos.set ⟨0, by decide⟩ (sh.fifos.get ⟨0, by decide⟩).pop.2 }
  obtain ⟨cA0, shA0, stA0, pA0, vbA0, rfA0, hA0, hsA0, hpcA0, hregA0, hgpA0, _,
      ⟨hstA0, hpA0, hvbA0, hA0x1, hA0x12, hA0pres⟩, hfA0, heA0, hfeA0⟩ :=
    c0_lift_subr_pcs (lo := 0x9ac) (hi := 0x9b0) (pc₀ := 0x9ac) (ra := 0x978#32)
      (L := [.fetch 0x9ac#32 2, .fetch 0x9ae#32 2, .jump])
      (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧ rf.get .x1 = 0x9b0#32 ∧
        rf.get .x12 = w0 ∧ ∀ r : Reg, r.toNat ∉ [1, 12] → rf.get r = cP0.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) (purePcs [0x9ac#32, 0x9ae#32]) hsP0 rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        bct_step ⟨.ADD .x12 .x0 .x6⟩
        rw [show dr.get .x6 = w0 by rw [hregs, cP0.toScratchRegFile_get_lt16 (by decide)]; rfl,
          BitVec.zero_add]
        bct_step ⟨.JAL .x1 (.int64 (-54))⟩
        bct_jmp 0x9ae 0x9b0 (-54) 0x978
        exact .done _ ⟨(int64_ofNat_eq_zeroExtend 0x978 (by decide)).symm,
          ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same], fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩, rfl⟩)
  rw [hstA0, hpA0, hvbA0] at hsA0
  have hA0rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 12] → cA0.regs.get r = cP0.regs.get r :=
    fun r hr hnm => by rw [hregA0 r hr, hA0pres r hnm, cP0.toScratchRegFile_get_lt16 hr]
  have hregP0 : Core0RegInv cP0.regs := hreg
  obtain ⟨cE0, shE0, hE0, hsE0, hregE0, hpcE0, hE0x10, hE0x26, hE0rc, hfE0, heE0, hfeE0⟩ :=
    c0_d12_e2_exec (i := 4 * k) (raw := w0) (acc := acc) hsA0 (regInv5 hregP0 hA0rc)
      hpcA0 (by decide) (by omega) ((hregA0 .x1 (by decide)).trans hA0x1)
      ((hA0rc .x10 (by decide) (by decide)).trans hx10) ((hregA0 .x12 (by decide)).trans hA0x12)
      ((hA0rc .x15 (by decide) (by decide)).trans hx15)
      (by rw [hgpA0, hA0pres .x26 (by decide), cP0.toScratchRegFile_get_x26]; exact hx26)
  -- Pairs 1 & 2 via shared helper `dec12_mid_pair_exec`
  obtain ⟨cE1, shE1, hM1, hsE1, hregE1, hpcE1, hE1x6, hE1x10, hE1x15, hE1x26, hE1rc, hfE1, hf1O,
    heE1, hfeE1⟩ :=
    dec12_mid_pair_exec 0x9b0 0x9b4 0x9b8 24 8 (4 * k + 1) (-72) hsE0 hregE0 (by omega) hpcE0
      (by rw [r5 hE0rc .x6, hA0rc .x6 (by decide) (by decide)])
      (by rw [hE0x10, c0PolyA_step_bv (4 * k) 1])
      (by change cE0.regs.get .x15 = _; rw [r5 hE0rc .x15,
        hA0rc .x15 (by decide) (by decide)]; exact hx15)
      hE0x26 (by rw [hfE0, hfA0]; exact hfP0) rfl rfl (by decide) (by decide) (by decide)
      (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
      (by decide) (by decide)
  obtain ⟨cE2, shE2, hM2, hsE2, hregE2, hpcE2, hE2x6, hE2x10, hE2x15, hE2x26, hE2rc, hfE2, hf2O,
    heE2, hfeE2⟩ :=
    dec12_mid_pair_exec 0x9c4 0x9c8 0x9cc 16 16 (4 * k + 2) (-92) hsE1 hregE1 (by omega) hpcE1
      hE1x6 hE1x10 hE1x15 hE1x26 hfE1 rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
      (by decide) (by decide)
  -- Pair 3 (`0x9d8..0x9e0` + `.L_d12_e2`) + loop branch (`0x9e0`)
  let pA3 := (((pA.set (4 * k) (dec12PairStep w0 acc).1).set (4 * k + 1)
    (dec12PairStep ((w0 >>> 24) ||| (w1 <<< 8)) (dec12PairStep w0 acc).2).1).set (4 * k + 2)
    (dec12PairStep ((w1 >>> 16) ||| (w2 <<< 16))
      (dec12PairStep ((w0 >>> 24) ||| (w1 <<< 8)) (dec12PairStep w0 acc).2).2).1)
  obtain ⟨cA3, shA3, stA3, pA3', vbA3, rfA3, hA3, hsA3, hpcA3, hregA3, hgpA3, _,
      ⟨hstA3, hpA3', hvbA3, hA3x1, hA3x12, hA3pres⟩, hfA3, heA3, hfeA3⟩ :=
    c0_lift_subr_pcs (lo := 0x9d8) (hi := 0x9e0) (pc₀ := 0x9d8) (ra := 0x978#32)
      (L := [.fetch 0x9d8#32 4, .fetch 0x9dc#32 4, .jump])
      (fun rf st' p' vb' => st' = st ∧ p' = pA3 ∧ vb' = vecBuf ∧ rf.get .x1 = 0x9e0#32 ∧
        rf.get .x12 = w2 >>> 8 ∧ ∀ r : Reg,
          r.toNat ∉ [1, 12] → rf.get r = cE2.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) (purePcs [0x9d8#32, 0x9dc#32]) hsE2 hpcE2
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        bct_step ⟨.SRLI .x12 .x6 8⟩
        rw [show dr.get .x6 = w2 by
              rw [hregs, cE2.toScratchRegFile_get_lt16 (by decide)]
              exact hE2x6]
        bct_step ⟨.JAL .x1 (.int64 (-100))⟩
        bct_jmp 0x9dc 0x9e0 (-100) 0x978
        exact .done _ ⟨(int64_ofNat_eq_zeroExtend 0x978 (by decide)).symm,
          ⟨st, pA3, vecBuf, hstL, by simp [pA3, hpL], hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_same], by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩, rfl⟩)
  rw [hstA3, hpA3', hvbA3] at hsA3
  have hA3rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 12] → cA3.regs.get r = cE2.regs.get r :=
    fun r hr hnm => by rw [hregA3 r hr, hA3pres r hnm, cE2.toScratchRegFile_get_lt16 hr]
  obtain ⟨cE3, shE3, hE3, hsE3, hregE3, hpcE3, hE3x10, hE3x26, hE3rc, hfE3, heE3, hfeE3⟩ :=
    c0_d12_e2_exec (i := 4 * k + 3) (raw := w2 >>> 8) (acc := _) hsA3 (regInv5 hregE2 hA3rc)
      hpcA3 (by decide) (by omega) ((hregA3 .x1 (by decide)).trans hA3x1)
      ((hA3rc .x10 (by decide) (by decide)).trans hE2x10) ((hregA3 .x12 (by decide)).trans hA3x12)
      ((hA3rc .x15 (by decide) (by decide)).trans hE2x15)
      (by rw [hgpA3, hA3pres .x26 (by decide), cE2.toScratchRegFile_get_x26, hE2x26])
  have hE3x10' : cE3.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * (4 * (k + 1))) := by
    rw [hE3x10, c0PolyA_step_bv (4 * k + 3) 1, show 4 * k + 3 + 1 = 4 * (k + 1) by omega]
  have hE3x11 : cE3.regs.X11 = c0PolyABase + 512#32 := by
    change cE3.regs.get .x11 = _
    rw [r5 hE3rc .x11, hA3rc .x11 (by decide) (by decide), hE2rc .x11 (by decide) (by decide),
      hE1rc .x11 (by decide) (by decide), r5 hE0rc .x11,
        hA0rc .x11 (by decide) (by decide)]
    exact hx11
  let outPc : BitVec 32 := if k + 1 != 32 then 0x9a8#32 else 0x9e4#32
  have hbne : (c0PolyABase + BitVec.ofNat 32 (4 * (4 * (k + 1))) != c0PolyABase + 512#32) =
    (k + 1 != 32) := by
    rw [bne_polyA_eq (4 * (k + 1)) 128 (by omega) (by decide)]
    by_cases h : k + 1 = 32
    · rw [h]
      decide
    · rw [bne_iff_ne.mpr (by omega), bne_iff_ne.mpr h]
  obtain ⟨cBr, shBr, stBr, pBr, vbBr, rfBr, hBr, hsBr, hpcBr, hregBr, hgpBr, _,
      ⟨hstBr, hpBr, hvbBr, hBrRf⟩, hfBr, heBr, hfeBr⟩ :=
    c0_lift_subr_pcs (lo := 0x9e0) (hi := 0x9e4) (pc₀ := 0x9e0) (ra := outPc)
      (L := [.fetch 0x9e0#32 4, .branch (k + 1 != 32)])
      (fun rf st' p' vb' => st' = st ∧ p' = (dec12QuadStep pA acc k w0 w1 w2).1 ∧ vb' = vecBuf ∧
        rf = cE3.toScratchRegFile)
      (by decide) (by decide) (by decide) (by decide) (purePcs [0x9e0#32]) hsE3 hpcE3
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        bct_step ⟨.BNE .x10 .x11 (.int64 (-56))⟩
        rw [show dr.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (4 * (k + 1))) by
              rw [hregs, cE3.toScratchRegFile_get_lt16 (by decide)]; exact hE3x10',
          show dr.get .x11 = c0PolyABase + 512#32 by
              rw [hregs, cE3.toScratchRegFile_get_lt16 (by decide)]; exact hE3x11, hbne]
        cases hc : (k + 1 != 32) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] <;>
          (try bct_jmp 0x9e0 0x9e4 (-56) 0x9a8) <;>
          exact .done _ ⟨by simp only [outPc, hc, Bool.false_eq_true, ↓reduceIte]
                            first | exact (int64_ofNat_eq_zeroExtend 0x9a8 (by decide)).symm
                                  | exact (int64_ofNat_eq_zeroExtend 0x9e4 (by decide)).symm,
            ⟨st, (dec12QuadStep pA acc k w0 w1 w2).1, vecBuf, hstL, by simp [dec12QuadStep, hpL],
              hvL, hmem, rfl, rfl, rfl, hregs⟩, by simp⟩)
  rw [hstBr, hpBr, hvbBr] at hsBr
  have hBrrc : ∀ r : Reg, r.toNat < 16 → cBr.regs.get r = cE3.regs.get r := fun r hr => by
    rw [hregBr r hr, hBrRf, cE3.toScratchRegFile_get_lt16 hr]
  refine ⟨cBr, shBr, ?_, hsBr,
    core0RegInv_of_pres (clob := []) hregE3 (fun r hr _ => hBrrc r hr)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    hpcBr, (hBrrc .x10 (by decide)).trans hE3x10', (hBrrc .x11 (by decide)).trans hE3x11,
    (hBrrc .x15 (by decide)).trans (by
      change cE3.regs.get .x15 = _; rw [r5 hE3rc .x15,
        hA3rc .x15 (by decide) (by decide)]; exact hE2x15),
    by rw [hgpBr, hBrRf, cE3.toScratchRegFile_get_x26, hE3x26]; rfl,
    by rw [hfBr, hfE3, hfA3]; exact hfE2,
    fun fid hne => by
      rw [hfBr, hfE3, hfA3, hf2O fid hne, hf1O fid hne, hfE0, hfA0]
      exact Vec4.get_set_of_ne _ (Ne.symm hne) _,
    by rw [heBr, heE3, heA3, heE2, heE1, heE0, heA0],
    by rw [hfeBr, hfeE3, hfeA3, hfeE2, hfeE1, hfeE0, hfeA0]⟩
  have hAll :=
    (((((Core0HostExec.of_single hPop0).trans (Core0HostExec.of_coreIoExec hA0)).trans
      (Core0HostExec.of_coreIoExec hE0)).trans hM1).trans hM2).trans
    (((Core0HostExec.of_coreIoExec hA3).trans (Core0HostExec.of_coreIoExec hE3)).trans
      (Core0HostExec.of_coreIoExec hBr))
  simp only [dec12QuadIterPcs, fetchPcsOfLeak_d12E2, fetchPcsOfLeak, List.append_nil,
    List.append_assoc] at hAll ⊢
  exact hAll

/-- **CMD 13 `.L_cmd_dec12_check` (`0x974..0x9f4`) Full `Core0HostExec` Theorem.** -/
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
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨cJ, shJ, hJ, hsJ, hregJ, hpcJ, _, _, _, _, hfJ, heJ, hfeJ⟩ :=
    jal32 0x974 0x99c 40 .x0 hs₀ hreg₀ hpc
  obtain ⟨cP, shP, stP, pP, vbP, rfP, hPro, hsP, hpcP, hregP, hgpP, _,
      ⟨hstP, hpP, hvbP, hPx10, hPx11, hPx15, hPx26, hPpres⟩, hfP, heP, hfeP⟩ :=
    c0_lift_subr_pcs (lo := 0x99c) (hi := 0x9a8) (pc₀ := 0x99c) (ra := 0x9a8#32)
      (L := [.fetch 0x99c#32 4, .fetch 0x9a0#32 2, .fetch 0x9a2#32 2, .fetch 0x9a4#32 4])
      (fun rf st' p' vb' => st' = st ∧ p' = polyA ∧ vb' = vecBuf ∧
        rf.get .x10 = c0PolyABase ∧ rf.get .x11 = c0PolyABase + 512#32 ∧
        rf.get .x15 = 0xfff#32 ∧ rf.get .x26 = 0xffffffff#32 ∧
        ∀ r : Reg, r.toNat ∉ [10, 11, 15, 26] → rf.get r = cJ.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (purePcs [0x99c#32, 0x9a0#32, 0x9a2#32, 0x9a4#32]) hsJ hpcJ
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        bct_step ⟨.SRLI .x15 .x9 4⟩
        rw [show dr.get .x9 = c0Mask16 by
              rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide)]
              exact hregJ.2.2.2.2,
          show c0Mask16 >>> 4 = 0xfff#32 by decide]
        bct_step ⟨.ADDI .x26 .x0 (.int64 (-1))⟩
        rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
          0xffffffff#32 by decide]
        bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
        rw [show dr.get .x2 = c0StackBase by
              rw [hregs, cJ.toScratchRegFile_get_lt16 (by decide)]
              exact hregJ.1,
          show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
        bct_step ⟨.ADDI .x11 .x10 (.int64 512)⟩
        rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
        exact .done _ ⟨(int64_ofNat_eq_zeroExtend 0x9a8 (by decide)).symm,
          ⟨st, polyA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)), hregs]⟩, rfl⟩)
  rw [hstP, hpP, hvbP] at hsP
  have hPrc : ∀ r : Reg,
    r.toNat < 16 → r.toNat ∉ [10, 11, 15, 26] → cP.regs.get r = cJ.regs.get r :=
    fun r hr hnm => by rw [hregP r hr, hPpres r hnm, cJ.toScratchRegFile_get_lt16 hr]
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
        cE.pc = 0x9e4#32 ∧ cE.gpioMask = res.2 ∧ (shE.fifos.get ⟨0, by decide⟩).entries = [] ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shE.fifos.get fid = sh.fifos.get fid) ∧
        shE.eventBits = sh.eventBits ∧ shE.fifoEvents = sh.fifoEvents := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _ _ _ h1
      omega
    | succ m ih =>
      intro k pA ws' acc c sh hsum _ hlen hs hreg hpc' hx10' hx11' hx15' hx26' hf0C
      match ws', hlen, hf0C with
      | w0 :: w1 :: w2 :: wsRest, hlen, hf0C =>
        obtain ⟨c1, sh1, hStep, hs1, hreg1, hpc1, h1x10, h1x11, h1x15, h1x26, hf10, hf1Oth, he1,
          hfe1⟩ := c0_dec12_quad_exec hs hreg (by omega) hpc' hx10' hx11' hx15' hx26' hf0C
        cases m with
        | zero =>
          have hNil : wsRest = [] :=
            List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
          subst hNil
          exact ⟨c1, sh1, by simpa using hStep, by simpa [dec12QuadLoop] using hs1, hreg1,
            by simpa [show (k + 1 != 32) = false by rw [show k + 1 = 32 by omega]; rfl] using hpc1,
            by simpa [dec12QuadLoop] using h1x26, hf10, hf1Oth, he1, hfe1⟩
        | succ m' =>
          obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hEx26, hfE0, hfEOth, heE, hfeE⟩ :=
            ih (k + 1) _ wsRest _ c1 sh1 (by omega) (by omega)
              (by simp only [List.length_cons] at hlen; omega)
              hs1 hreg1
              (by simpa [show (k + 1 != 32) = true by simp only [bne_iff_ne, ne_eq]; omega]
                using hpc1)
              h1x10 h1x11 h1x15 h1x26 hf10
          exact ⟨cE, shE,
            by simpa [List.replicate_succ, List.flatten_cons, List.map_cons,
              List.append_assoc] using hStep.trans hRest,
            by simpa [dec12QuadLoop] using hsE, hregE, hpcE, by simpa [dec12QuadLoop] using hEx26,
            hfE0, fun fid hne =>
              (hfEOth fid hne).trans (hf1Oth fid hne), heE.trans he1, hfeE.trans hfe1⟩
      | [], hlen, _ | [_], hlen, _ | [_, _], hlen, _ =>
          simp only [List.length_cons, List.length_nil] at hlen
          omega
  obtain ⟨cL, shL, hLp, hsL, hregL, hpcL, hLx26, hfL0, hfLOth, heL, hfeL⟩ :=
    hLoop 32 0 polyA ws 0xffffffff#32 cP shP rfl (by decide) (by omega) hsP (regInv5 hregJ hPrc)
      hpcP (by change cP.regs.get .x10 = _; rw [hregP .x10 (by decide), hPx10]; simp)
      ((hregP .x11 (by decide)).trans hPx11) ((hregP .x15 (by decide)).trans hPx15)
      (hgpP.trans hPx26) (by rw [hfP, hfJ]; exact hf0)
  let res := dec12QuadLoop 32 0 polyA 0xffffffff#32 ws
  let errFlag := (res.2 >>> 31) ^^^ 1#32
  obtain ⟨cE, shE, stE, pE, vbE, rfE, hEpi, hsE, hpcE, hregE, hgpE, _,
      ⟨hstE, hpE, hvbE, hEx26, hEpres⟩, hfE, heE, hfeE⟩ :=
    c0_lift_subr_pcs (lo := 0x9e4) (hi := 0x9ec) (pc₀ := 0x9e4) (ra := 0x9ec#32)
      (L := [.fetch 0x9e4#32 4, .fetch 0x9e8#32 4])
      (fun rf st' p' vb' => st' = st ∧ p' = res.1 ∧ vb' = vecBuf ∧ rf.get .x26 = errFlag ∧
        ∀ r : Reg, r ≠ .x26 → rf.get r = cL.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) (purePcs [0x9e4#32, 0x9e8#32]) hsL hpcL
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        bct_step ⟨.SRLI .x26 .x26 31⟩
        rw [show dr.get .x26 = res.2 by rw [hregs, cL.toScratchRegFile_get_x26]; exact hLx26]
        bct_step ⟨.XORI .x26 .x26 (.int64 1)⟩
        rw [show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide]
        exact .done _ ⟨(int64_ofNat_eq_zeroExtend 0x9ec (by decide)).symm,
          ⟨st, res.1, vecBuf, hstL, dec12QuadLoop_length 32 0 polyA _ ws hpL, hvL, hmem,
            rfl, rfl, rfl, by simp [RegFile.get_set_same, errFlag],
            fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
  rw [hstE, hpE, hvbE] at hsE
  have hErc : ∀ r : Reg, r.toNat < 16 → cE.regs.get r = cL.regs.get r := fun r hr => by
    rw [hregE r hr, hEpres r (fun h => by rw [h] at hr; exact absurd hr (by decide)),
      cL.toScratchRegFile_get_lt16 hr]
  have hregE' := core0RegInv_of_pres (clob := []) hregL (fun r hr _ => hErc r hr)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, hdecP, hszP, hopP, hwfP⟩ := c0_bioDecode_spec hsE.2.2.1 0x9ec 4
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
    rwa [hpcE, hszP, hv26,
      show ((0x9ec#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x9f0#32 by decide] at h
  let shD : BioSharedState :=
    { shPu with fifos := shPu.fifos.set ⟨0, by decide⟩ (shPu.fifos.get ⟨0, by decide⟩).pop.2 }
  have hfPu0 : (shPu.fifos.get ⟨0, by decide⟩).entries = [errFlag] := by
    dsimp only [shPu]
    rw [Vec4.get_set_same, hfE]
    unfold BioFifo.push BioFifo.writable
    rw [hfL0]
    simp [bioFifoDepth]
  have hfD0 : (shD.fifos.get ⟨0, by decide⟩).entries = [] := by
    dsimp only [shD]
    rw [Vec4.get_set_same]
    cases hf : shPu.fifos.get ⟨0, by decide⟩
    simp_all [BioFifo.pop]
  have hsD : Core0SramState cPu shD st res.1 vecBuf :=
    ⟨hsE.1, hsE.2.1, hsE.2.2.1, hsE.2.2.2.1, hsE.2.2.2.2.1, hsE.2.2.2.2.2.1,
     hsE.2.2.2.2.2.2.1, hsE.2.2.2.2.2.2.2.1, hsE.2.2.2.2.2.2.2.2⟩
  obtain ⟨cJw, shJw, hJw, hsJw, hregJw, hpcJw, _, _, _, _, hfJw, heJw, hfeJw⟩ :=
    jal32 0x9f0 0x04c (-2468) .x0 hsD hregE' rfl
  have haggEq : shJw.aggregatedEvents =
      ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [heJw, heE, heL, heP, heJ, hfeJw, hfeE, hfeL, hfeP, hfeJ]
    congr 1
    apply evalFifoEventBits_eq_of_len
    intro fid
    by_cases h0 : fid = ⟨0, by decide⟩
    · subst h0
      rw [hfJw, hfD0, Vec4.get_set_same]
    · rw [hfJw]
      dsimp only [shD, shPu]
      rw [Vec4.get_set_of_ne _ (Ne.symm h0), Vec4.get_set_of_ne _ (Ne.symm h0),
        hfE, hfLOth fid h0, hfP, hfJ, Vec4.get_set_of_ne _ (Ne.symm h0)]
  obtain ⟨cF, shF, hWait, hsF, hregF, hpcF, hfF, heF, hfeF⟩ :=
    c0_wait_fifo_empty_exec hsJw hregJw hpcJw (by rw [haggEq]; exact hready)
  refine ⟨cF, shF, ?_, hsF, hregF, hpcF, by rw [hfF, hfJw]; exact hfD0,
    fun fid hne => by
      rw [hfF, hfJw]
      dsimp only [shD, shPu]
      rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne),
        hfE, hfLOth fid hne, hfP, hfJ],
    by rw [heF, heJw, heE, heL, heP, heJ], by rw [hfeF, hfeJw, hfeE, hfeL, hfeP, hfeJ]⟩
  have hAll :=
    ((((Core0HostExec.of_single hJ).trans (Core0HostExec.of_coreIoExec hPro)).trans hLp).trans
    (((Core0HostExec.of_coreIoExec hEpi).trans ((Core0HostExec.of_single hPush).trans
      (Core0HostExec.hostDrain0 hfPu0 (Core0HostExec.refl cPu shD)))).trans
      (Core0HostExec.of_single hJw))).trans
    (Core0HostExec.of_coreIoExec (pcs := [0x04c#32, 0x050#32, 0x054#32, 0x056#32]) hWait)
  rw [haggEq] at hAll
  simpa only [c0CmdDec12CheckPcs, fetchPcsOfLeak, List.append_nil, List.nil_append,
    List.cons_append, List.append_assoc] using hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
