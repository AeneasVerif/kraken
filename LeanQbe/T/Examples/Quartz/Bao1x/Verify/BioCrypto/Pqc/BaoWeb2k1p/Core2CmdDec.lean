/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2DecSpec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 `.Lcmd_dec_decomp` Streaming `ByteDecode_d` + `Decompress_d` (`Core2CmdDec`)

Full streaming `Core2StreamExec` + FIPS 203 `ByteDecode_d` / `Decompress_d` + CT `ek_bad`
(`d = 12`) + optional `do_ntt` specification for `.Lcmd_dec_decomp` (`0x63c → 0x070`) of
`baoweb_2k1p_768_c2`, with 100% secret-independent PC trace `c2CmdDecPcs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-- Exact secret-independent PC trace of `.Lcmd_dec_decomp` (`0x63c → 0x070`). -/
noncomputable def c2CmdDecPcs (kind : Fin 4) (buf addMode clrFlag doNtt : Bool) :
    List (BitVec 32) :=
  let d := core2KindD kind
  [0x63c#32, 0x640#32] ++ (if clrFlag then [0x644#32] else []) ++
  [0x648#32, 0x64c#32, 0x650#32] ++ fetchPcsOfLeak (c2GetBufPtrLeak buf 0x654#32) ++
  [0x654#32, 0x658#32] ++ fetchPcsOfLeak (c2GetCtblLeak kind 0x65c#32) ++
  [0x65c#32, 0x660#32, 0x664#32, 0x668#32, 0x66c#32, 0x670#32, 0x674#32, 0x676#32,
   0x678#32, 0x67a#32, 0x67c#32, 0x680#32] ++
  ((List.range 256).map fun i =>
    [0x684#32] ++
    (if bitReaderNeedsPop d i then
      [0x688#32, 0x68c#32, 0x690#32, 0x694#32, 0x698#32, 0x69c#32, 0x6a0#32, 0x6a4#32, 0x6a8#32]
     else [0x6ac#32, 0x6b0#32, 0x6b4#32]) ++
    [0x6b8#32] ++
    (if kind.val = 3 then [0x6bc#32, 0x6c0#32, 0x6c4#32, 0x6c8#32]
     else [0x6cc#32, 0x6d0#32, 0x6d4#32]) ++
    [0x6d8#32] ++
    (if addMode then [0x6dc#32, 0x6e0#32] else []) ++
    [0x6e4#32, 0x6e8#32, 0x6ec#32]).flatten ++
  [0x6f0#32, 0x6f2#32, 0x6f4#32, 0x6f8#32] ++
  (if doNtt then [0x6fc#32, 0x700#32] ++ fetchPcsOfLeak (c2DoNttLeak buf 0x704#32) ++ [0x704#32]
   else [])

/-- Partial stack state after `m ≤ 256` iterations of `.Ldec_loop` (before writing `st[3]`). -/
private noncomputable def decStackAt (kind : Fin 4) (buf addMode : Bool)
    (ws : List (BitVec 32)) (st1 : Fin 392 → BitVec 32) (m : Nat) : Fin 392 → BitVec 32 :=
  let base := polyBufWordOff buf
  fun i =>
    if base ≤ i.val ∧ i.val < base + 128 then
      let k := i.val - base
      let oldW := st1 i
      let lo :=
        if 2 * k < m then
          if addMode then (core2DecVal kind ws (2 * k) + swarLo16 oldW.toNat) % 65536
          else core2DecVal kind ws (2 * k) % 65536
        else swarLo16 oldW.toNat
      let hi :=
        if 2 * k + 1 < m then
          if addMode then (core2DecVal kind ws (2 * k + 1) + swarHi16 oldW.toNat) % 65536
          else core2DecVal kind ws (2 * k + 1) % 65536
        else swarHi16 oldW.toNat
      BitVec.ofNat 32 (lo + 65536 * hi)
    else st1 i

private theorem decStackAt_zero (kind : Fin 4) (buf addMode : Bool)
    (ws : List (BitVec 32)) (st1 : Fin 392 → BitVec 32) :
    decStackAt kind buf addMode ws st1 0 = st1 := by
  funext i; unfold decStackAt
  split
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq; unfold swarLo16 swarHi16
    have := (st1 i).isLt; rw [BitVec.toNat_ofNat]; omega
  · rfl

private theorem decStackAt_step (kind : Fin 4) (buf addMode : Bool)
    (ws : List (BitVec 32)) (st1 : Fin 392 → BitVec 32) {m : Nat} (hm : m < 256)
    (v16 : BitVec 16)
    (hv16 : v16.toNat =
      if addMode then
        (core2DecVal kind ws m +
          (c2StackGet16 st1 ⟨2 * polyBufWordOff buf + m,
            by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true,
                 ↓reduceIte] <;> omega⟩).toNat) % 65536
      else core2DecVal kind ws m % 65536) :
    c2StackSet16 (decStackAt kind buf addMode ws st1 m)
      ⟨2 * polyBufWordOff buf + m,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩ v16 =
      decStackAt kind buf addMode ws st1 (m + 1) := by
  have hBaseLe : polyBufWordOff buf + 128 ≤ 392 :=
    (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  let wi : Fin 392 := ⟨polyBufWordOff buf + m / 2, by omega⟩
  have hdiv : (2 * polyBufWordOff buf + m) / 2 = polyBufWordOff buf + m / 2 := by omega
  have hmod : (2 * polyBufWordOff buf + m) % 2 = m % 2 := by omega
  have hGet16 : (c2StackGet16 st1 ⟨2 * polyBufWordOff buf + m, by omega⟩).toNat =
      if m % 2 = 0 then swarLo16 (st1 wi).toNat else swarHi16 (st1 wi).toNat := by
    unfold c2StackGet16; dsimp only; rw [hmod]
    have hfin : (⟨(2 * polyBufWordOff buf + m) / 2, by omega⟩ : Fin 392) = wi :=
      Fin.ext (by change (2 * polyBufWordOff buf + m) / 2 = polyBufWordOff buf + m / 2; omega)
    rw [hfin]
    by_cases he : m % 2 = 0
    · simp only [he, ↓reduceIte]; unfold swarLo16; wnf_omega
    · simp only [he, ↓reduceIte]; unfold swarHi16; wnf_omega
  funext i
  unfold c2StackSet16; dsimp only
  have hfinW : (⟨(2 * polyBufWordOff buf + m) / 2, by omega⟩ : Fin 392) = wi :=
    Fin.ext (by change (2 * polyBufWordOff buf + m) / 2 = polyBufWordOff buf + m / 2; omega)
  rw [hfinW]
  by_cases hi : i = wi
  · subst hi; rw [c2StackSet_same, hmod]
    unfold decStackAt
    have hin : polyBufWordOff buf ≤ wi.val ∧ wi.val < polyBufWordOff buf + 128 := by
      dsimp only [wi]; omega
    simp only [hin, and_self, ↓reduceIte,
      show wi.val - polyBufWordOff buf = m / 2 by dsimp only [wi]; omega]
    apply BitVec.eq_of_toNat_eq
    have hvLt : v16.toNat < 65536 := v16.isLt
    by_cases he : m % 2 = 0
    · have hm2 : 2 * (m / 2) = m := by omega
      have hne1 : ¬ (2 * (m / 2) + 1 < m) := by omega
      have hne2 : ¬ (2 * (m / 2) + 1 < m + 1) := by omega
      have hlt1 : ¬ (2 * (m / 2) < m) := by omega
      have hlt2 : 2 * (m / 2) < m + 1 := by omega
      simp only [he, ↓reduceIte, hne1, hne2, hlt1, hlt2]
      rw [hGet16] at hv16; simp only [he, ↓reduceIte] at hv16
      have hhiLt : swarHi16 (st1 wi).toNat < 65536 := by
        unfold swarHi16; have := (st1 wi).isLt; omega
      have hloLt : swarLo16 (st1 wi).toNat < 65536 := by unfold swarLo16; omega
      have hbv : (BitVec.extractLsb' 16 16
          (BitVec.ofNat 32 (swarLo16 (st1 wi).toNat + 65536 * swarHi16 (st1 wi).toNat)) ++
          v16).toNat = v16.toNat + 65536 * swarHi16 (st1 wi).toNat := by
        have hApp : ∀ (a b : BitVec 16), (a ++ b).toNat = 65536 * a.toNat + b.toNat :=
          fun a b => by wnf_omega
        rw [hApp]
        simp only [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
        omega
      rw [hbv, hm2, BitVec.toNat_ofNat, ← hv16, Nat.mod_eq_of_lt (by omega)]
    · have hm2 : 2 * (m / 2) + 1 = m := by omega
      have hlt0 : 2 * (m / 2) < m := by omega
      have hlt0' : 2 * (m / 2) < m + 1 := by omega
      have hne1 : ¬ (2 * (m / 2) + 1 < m) := by omega
      have hlt1 : 2 * (m / 2) + 1 < m + 1 := by omega
      simp only [he, ↓reduceIte, hlt0, hlt0', hne1, hlt1]
      rw [hGet16] at hv16; simp only [he, ↓reduceIte] at hv16
      let loV := if addMode = true then (core2DecVal kind ws (2 * (m / 2)) +
        swarLo16 (st1 wi).toNat) % 65536
        else core2DecVal kind ws (2 * (m / 2)) % 65536
      have hloLt : loV < 65536 := by dsimp only [loV]
                                     cases addMode <;> exact Nat.mod_lt _ (by decide)
      have hhiLt : swarHi16 (st1 wi).toNat < 65536 := by
        unfold swarHi16; have := (st1 wi).isLt; omega
      have hbv : (v16 ++ BitVec.extractLsb' 0 16
          (BitVec.ofNat 32 (loV + 65536 * swarHi16 (st1 wi).toNat))).toNat =
          loV + 65536 * v16.toNat := by
        have hApp : ∀ (a b : BitVec 16), (a ++ b).toNat = 65536 * a.toNat + b.toNat :=
          fun a b => by wnf_omega
        rw [hApp]
        simp only [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
        omega
      change (v16 ++ BitVec.extractLsb' 0 16
          (BitVec.ofNat 32 (loV + 65536 * swarHi16 (st1 wi).toNat))).toNat = _
      rw [hbv, hm2, BitVec.toNat_ofNat, ← hv16, Nat.mod_eq_of_lt (by omega)]
  · rw [c2StackSet_ne _ hi]
    have hneVal : i.val ≠ polyBufWordOff buf + m / 2 := fun h => hi (Fin.ext h)
    unfold decStackAt
    by_cases hin : polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128
    · simp only [hin, and_self, ↓reduceIte]
      have hneK : i.val - polyBufWordOff buf ≠ m / 2 := by omega
      have h0 : (2 * (i.val - polyBufWordOff buf) < m) ↔ (2 * (i.val - polyBufWordOff buf) <
        m + 1) := by omega
      have h1 : (2 * (i.val - polyBufWordOff buf) + 1 <
        m) ↔ (2 * (i.val - polyBufWordOff buf) + 1 < m + 1) := by omega
      simp only [h0, h1]
    · simp only [hin, ↓reduceIte]

private theorem dec_read_step {kind : Fin 4} {ws : List (BitVec 32)} {stI : Fin 392 → BitVec 32}
    {c : BioCoreState} {sh sh₀ : BioSharedState} {i : Nat} {rem : BitVec 32}
    (hws : ws.length = 8 * core2KindD kind) (hi : i < 256)
    (hntI : c.trapped = false) (hnpI : c.pendingWb = none) (hpcI : c.pc = 0x684#32)
    (h5I : c.regs.get .x5 = BitVec.ofNat 32 (core2KindD kind))
    (h6I : c.regs.get .x6 = (1#32 <<< core2KindD kind) - 1#32)
    (h8I : c.regs.get .x8 = rem)
    (h9I : c.regs.get .x9 = BitVec.ofNat 32 (bitReaderNbits (core2KindD kind) i))
    (hbrI : BitReaderInv (core2KindD kind) ws i rem)
    (himI : Core2ImemLoaded sh.imems)
    (hstI : readBioWords 2 sh 0x09e0#32 392 = List.ofFn stI)
    (hEmpI : (sh.fifos.get ⟨2, by decide⟩).entries = [])
    (hOthI : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh.fifos.get f' = sh₀.fifos.get f')
    (hevI : sh.eventBits = sh₀.eventBits) (hfevI : sh.fifoEvents = sh₀.fifoEvents) :
    let d := core2KindD kind
    let inI : Nat → List (FifoId × BitVec 32) := fun m =>
      if bitReaderNeedsPop d m then [(⟨2, by decide⟩, ws.getD (bitReaderWords d m) 0#32)] else []
    ∃ c1 sh1 rem' opsR,
      Core2StreamExec c sh c1 sh1 (inI i) [] opsR
        ([0x684#32] ++
          if bitReaderNeedsPop d i then
            [0x688#32, 0x68c#32, 0x690#32, 0x694#32, 0x698#32, 0x69c#32, 0x6a0#32, 0x6a4#32,
              0x6a8#32]
          else [0x6ac#32, 0x6b0#32, 0x6b4#32]) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x6b8#32 ∧
      c1.regs.get .x8 = rem' ∧
      c1.regs.get .x9 = BitVec.ofNat 32 (bitReaderNbits d (i + 1)) ∧
      c1.regs.get .x13 = BitVec.ofNat 32 (rawDecodeCoeff d ws i) ∧
      BitReaderInv d ws (i + 1) rem' ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        c1.regs.get r = c.regs.get r) ∧
      c1.gpioMask = c.gpioMask ∧ c1.eventMask = c.eventMask ∧
      Core2ImemLoaded sh1.imems ∧
      readBioWords 2 sh1 0x09e0#32 392 = List.ofFn stI ∧
      (sh1.fifos.get ⟨2, by decide⟩).entries = [] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh1.fifos.get f' = sh₀.fifos.get f') ∧
      sh1.eventBits = sh₀.eventBits ∧ sh1.fifoEvents = sh₀.fifoEvents := by
  intro d inI
  have hd1 : 1 ≤ d := (show ∀ k : Fin 4, 1 ≤ core2KindD k by decide) kind
  have hd12 : d ≤ 12 := (show ∀ k : Fin 4, core2KindD k ≤ 12 by decide) kind
  have hnb32 : bitReaderNbits d i < 32 := bitReaderNbits_lt32 d i
  have hbge : (!BitVec.slt (c.toScratchRegFile.get .x9) (c.toScratchRegFile.get .x5)) =
      !(bitReaderNeedsPop d i) := by
    rw [c.toScratchRegFile_get_lt16 (by decide), c.toScratchRegFile_get_lt16 (by decide), h9I, h5I]
    unfold bitReaderNeedsPop
    have hfin : ∀ (n : Fin 32) (k : Fin 4),
        BitVec.slt (BitVec.ofNat 32 n.val) (BitVec.ofNat 32 (core2KindD k)) =
          decide (n.val < core2KindD k) := by decide
    rw [hfin ⟨bitReaderNbits d i, hnb32⟩ kind]
  have b0 := c2_step_branch (d := ⟨c.toScratchRegFile, mkCore2Mem stI, {}⟩) (tgt := 0x6ac)
    (taken := !(bitReaderNeedsPop d i)) (by decide) (by decide) (by decide)
    (c2_fd 0x684 4 ⟨.BGE .x9 .x5 (.int64 40)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr ⟨.x9, .x5, rfl, hbge⟩))) (by decide)
  by_cases hPop : bitReaderNeedsPop d i = true
  · have hltD : bitReaderNbits d i < d := by unfold bitReaderNeedsPop at hPop; simpa using hPop
    have hBr := bitReader_step_refill hd1 hd12 hws hi hbrI hltD
    simp only [hPop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at b0
    obtain ⟨cA1, shA1, hExA1, hntA1, hnpA1, hpcA1, hregA1, h26A1, h27A1, himA1, hstA1, hfifA1,
        hevA1, hfevA1⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntI hnpI hpcI himI hstI b0
        (c2LeakSafe_check_events _ (by decide +kernel))
    let w := ws.getD (bitReaderWords d i) 0#32
    let shP : BioSharedState :=
      { shA1 with fifos := shA1.fifos.set ⟨2, by decide⟩ ((shA1.fifos.get ⟨2, by decide⟩).push w) }
    have hPush : Core2StreamExec cA1 shA1 cA1 shP [(⟨2, by decide⟩, w)] [] [] [] :=
      Core2StreamExec.peerPush (c := cA1) (sh := shA1) (fid := ⟨2, by decide⟩) (v := w)
        (by decide) (by rw [hfifA1, hEmpI]; decide)
    have hEntP : (shP.fifos.get ⟨2, by decide⟩).entries = [w] := by
      dsimp only [shP]; rw [Vec4.get_set_same]; unfold BioFifo.push BioFifo.writable
      rw [hfifA1, hEmpI]
      simp only [List.length_nil, bioFifoDepth, show 0 < 9 by decide, decide_true,
        ↓reduceIte, List.nil_append]
    have hPopIo := fun clk => core2_io_fifoPop (c := cA1) (sh := shP) (pc := 0x688) (sz := 4)
      (fid := ⟨2, by decide⟩) (rd := .x14) (v := w) (rest := [])
      (ins := ⟨.ADDI .x14 .x18 (.int64 0)⟩) clk hntA1 hnpA1 hpcA1 himA1
      (by decide +kernel) (Or.inl rfl) (by decide) (by decide) (by decide) hEntP
    let cB : BioCoreState :=
      { cA1 with pc := ((0x688#32 &&& ~~~1#32) + 4#32) &&& ~~~1#32, regs := cA1.regs.set .x14 w }
    let shB : BioSharedState :=
      { shP with fifos := shP.fifos.set ⟨2, by decide⟩ (shP.fifos.get ⟨2, by decide⟩).pop.2 }
    have hExPop : ∀ clks : List (BitVec 30), clks.length = ([0x688#32] : List (BitVec 32)).length →
        CoreIoExec 2 cA1 shP clks cB shB [.fifoPop ⟨2, by decide⟩ w] [0x688#32] := by
      intro clks hlen; rcases clks with _ | ⟨clk, rest⟩
      · simp at hlen
      · cases rest with
        | cons _ _ => simp at hlen
        | nil => simpa only [hpcA1] using (hPopIo clk).1
    have hSafePop : Core2SafeOps [.fifoPop ⟨2, by decide⟩ w] := (hPopIo 0#30).2.1
    have hpcB : cB.pc = 0x68c#32 := by dsimp only [cB]; decide
    have himB : Core2ImemLoaded shB.imems := by
      rw [(hPopIo 0#30).2.2.2.2.1]; exact himA1
    have hstB : readBioWords 2 shB 0x09e0#32 392 = List.ofFn stI := hstA1
    have hcBPres : ∀ r : Reg, r.toNat < 16 → r ≠ .x14 → cB.regs.get r = c.regs.get r := by
      intro r hlt h14; dsimp only [cB]; rw [BioRegs.get_set_of_ne _ h14.symm, hregA1 r hlt,
        c.toScratchRegFile_get_lt16 hlt]
    let nbits := bitReaderNbits d i
    let outV := (rem ||| (w <<< nbits)) &&& ((1#32 <<< d) - 1#32)
    let rem' := w >>> (d - nbits)
    have hOutEq : outV = BitVec.ofNat 32 (rawDecodeCoeff d ws i) := by
      apply BitVec.eq_of_toNat_eq; rw [hBr.1, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (rawDecodeCoeff_lt d ws i) (Nat.pow_lt_pow_right
          (by decide) (by omega)))]
    have r0 := c2_step_alu3 (d := ⟨cB.toScratchRegFile, mkCore2Mem stI, {}⟩) (rd := .x15)
      (v := w <<< nbits) (by decide) (c2_fd 0x68c 4 ⟨.SLL .x15 .x14 .x9⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x9, rfl, by
        rw [cB.toScratchRegFile_get_lt16 (by decide), cB.toScratchRegFile_get_lt16 (by decide),
          hcBPres .x9 (by decide) (by decide), h9I]
        dsimp only [cB]; rw [BioRegs.get_set_same _ (by decide) (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : nbits < 2 ^ 32), Nat.mod_eq_of_lt hnb32]⟩)))))))
    let rr1 := cB.toScratchRegFile.set .x15 (w <<< nbits)
    have r1 := c2_step_alu3 (d := ⟨rr1, mkCore2Mem stI, {}⟩) (rd := .x13)
      (v := rem ||| (w <<< nbits)) (by decide) (c2_fd 0x690 4 ⟨.OR .x13 .x8 .x15⟩
                                         (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, .x15, rfl, by
        dsimp only [rr1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), cB.toScratchRegFile_get_lt16 (by decide),
          hcBPres .x8 (by decide) (by decide), h8I]⟩)))))
    let rr2 := rr1.set .x13 (rem ||| (w <<< nbits))
    have r2 := c2_step_alu3 (d := ⟨rr2, mkCore2Mem stI, {}⟩) (rd := .x13) (v := outV) (by decide)
      (c2_fd 0x694 4 ⟨.AND .x13 .x13 .x6⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x6, rfl, by
        dsimp only [rr2, rr1, outV]; rw [RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          cB.toScratchRegFile_get_lt16 (by decide), hcBPres .x6 (by decide) (by decide), h6I]⟩))))))
    let rr3 := rr2.set .x13 outV
    have hSubDN : BitVec.ofNat 32 d - BitVec.ofNat 32 nbits = BitVec.ofNat 32 (d - nbits) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]; omega
    have r3 := c2_step_alu3 (d := ⟨rr3, mkCore2Mem stI, {}⟩) (rd := .x15)
      (v := BitVec.ofNat 32 (d - nbits)) (by decide)
      (c2_fd 0x698 4 ⟨.SUB .x15 .x5 .x9⟩ (by decide +kernel))
      (Or.inr (Or.inl ⟨.x5, .x9, rfl, by
        dsimp only [rr3, rr2, rr1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), cB.toScratchRegFile_get_lt16 (by decide),
          cB.toScratchRegFile_get_lt16 (by decide), hcBPres .x5 (by decide) (by decide),
          hcBPres .x9 (by decide) (by decide), h5I, h9I, hSubDN]⟩))
    let rr4 := rr3.set .x15 (BitVec.ofNat 32 (d - nbits))
    have r4 := c2_step_alu3 (d := ⟨rr4, mkCore2Mem stI, {}⟩) (rd := .x8) (v := rem') (by decide)
      (c2_fd 0x69c 4 ⟨.SRL .x8 .x14 .x15⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x15, rfl, by
        dsimp only [rr4, rr3, rr2, rr1, rem']; rw [RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          cB.toScratchRegFile_get_lt16 (by decide)]
        dsimp only [cB]; rw [BioRegs.get_set_same _ (by decide) (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : d - nbits < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : d - nbits < 32)]; rfl⟩))))))))
    let rr5 := rr4.set .x8 rem'
    have r5 := c2_step_imm (d := ⟨rr5, mkCore2Mem stI, {}⟩) (rd := .x9)
      (v := BitVec.ofNat 32 (nbits + 32)) (by decide)
      (c2_fd 0x6a0 4 ⟨.ADDI .x9 .x9 (.int64 32)⟩ (by decide +kernel))
      (Or.inl ⟨.x9, 32, rfl, by
        dsimp only [rr5, rr4, rr3, rr2, rr1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          cB.toScratchRegFile_get_lt16 (by decide), hcBPres .x9 (by decide) (by decide), h9I]
        have h32 : (BitVec.setWidth 32 (Int64.toBitVec 32)).toNat = 32 := by decide
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h32]
        dsimp only [nbits, d] at hnb32 hd12 hltD ⊢
        simp only [Nat.reducePow]
        omega⟩)
    let rr6 := rr5.set .x9 (BitVec.ofNat 32 (nbits + 32))
    have hnbNext : bitReaderNbits d (i + 1) = nbits + 32 - d := by
      rw [bitReaderNbits_succ d i hd1 hd12, hPop]; rfl
    have r6 := c2_step_alu3 (d := ⟨rr6, mkCore2Mem stI, {}⟩) (rd := .x9)
      (v := BitVec.ofNat 32 (bitReaderNbits d (i + 1))) (by decide)
      (c2_fd 0x6a4 4 ⟨.SUB .x9 .x9 .x5⟩ (by decide +kernel))
      (Or.inr (Or.inl ⟨.x9, .x5, rfl, by
        dsimp only [rr6, rr5, rr4, rr3, rr2, rr1]; rw [RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          cB.toScratchRegFile_get_lt16 (by decide), hcBPres .x5 (by decide) (by decide), h5I,
          hnbNext]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        dsimp only [nbits, d] at hnb32 hd1 hd12 hltD ⊢
        simp only [Nat.reducePow]
        omega⟩))
    let rr7 := rr6.set .x9 (BitVec.ofNat 32 (bitReaderNbits d (i + 1)))
    have r7 := c2_step_jal (d := ⟨rr7, mkCore2Mem stI, {}⟩) (tgt := 0x6b8) (by decide) (by decide)
      (by decide) (c2_fd 0x6a8 4 ⟨.JAL .x0 (.int64 16)⟩ (by decide +kernel)) (by decide)
    rw [RegFile.set_x0] at r7
    obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, h26_1, h27_1, him1, hst1M, hfif1, hev1,
      hfev1⟩ :=
      c2Reach_to_coreIoExec (core₀ := cB) (by decide) (by decide) (by decide) hntA1 hnpA1 hpcB
        himB hstB (((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7)
        (c2LeakSafe_check_events _ (by decide +kernel))
    have hrr7Pres : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x15 →
        rr7.get r = cB.toScratchRegFile.get r := by
      intro r h8 h9 h13 h15; dsimp only [rr7, rr6, rr5, rr4, rr3, rr2, rr1]
      rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h9.symm,
        RegFile.get_set_of_ne _ h8.symm, RegFile.get_set_of_ne _ h15.symm,
        RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h13.symm,
        RegFile.get_set_of_ne _ h15.symm]
    have hTot := ((Core2StreamExec.coreBurst hExA1 core2SafeOps_nil).trans hPush).trans
      ((Core2StreamExec.coreBurst hExPop hSafePop).trans
        (Core2StreamExec.coreBurst hEx1 core2SafeOps_nil))
    exact ⟨c1, sh1, rem', _,
      by simpa only [inI, hPop, ↓reduceIte, fetchPcsOfLeak_append, fetchPcsOfLeak,
        List.nil_append, List.append_nil, List.cons_append, List.append_assoc, w] using hTot,
      hnt1, hnp1, hpc1,
      by rw [hreg1 .x8 (by decide)]; dsimp only [rr7, rr6, rr5]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide)],
      by rw [hreg1 .x9 (by decide)]; dsimp only [rr7]; rw [RegFile.get_set_same _ (by decide)],
      by rw [hreg1 .x13 (by decide)]; dsimp only [rr7, rr6, rr5, rr4, rr3]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide), hOutEq],
      hBr.2,
      fun r hlt h8 h9 h13 h14 h15 => by
        rw [hreg1 r hlt, hrr7Pres r h8 h9 h13 h15, cB.toScratchRegFile_get_lt16 hlt,
          hcBPres r hlt h14],
      by rw [h26_1, hrr7Pres .x26 (by decide) (by decide) (by decide) (by decide),
          cB.toScratchRegFile_get_x26]; dsimp only [cB]; rw [h26A1, c.toScratchRegFile_get_x26],
      by rw [h27_1, hrr7Pres .x27 (by decide) (by decide) (by decide) (by decide),
          cB.toScratchRegFile_get_x27]; dsimp only [cB]; rw [h27A1, c.toScratchRegFile_get_x27],
      him1, hst1M, by rw [hfif1]; dsimp only [shB]; rw [Vec4.get_set_same, BioFifo.pop, hEntP],
      fun f' hf' => by
        rw [hfif1]; dsimp only [shB, shP]
        rw [Vec4.get_set_of_ne _ hf'.symm, Vec4.get_set_of_ne _ hf'.symm, hfifA1, hOthI f' hf'],
      hev1.trans (hevA1.trans hevI), hfev1.trans (hfevA1.trans hfevI)⟩
  · have hPopF : bitReaderNeedsPop d i = false := Bool.eq_false_iff.mpr hPop
    have hgeD : d ≤ bitReaderNbits d i := by
      unfold bitReaderNeedsPop at hPopF; simp only [decide_eq_false_iff_not, Nat.not_lt] at hPopF
      exact hPopF
    have hBr := bitReader_step_have hd1 hd12 hws hi hbrI hgeD
    simp only [hPopF, Bool.not_false, ↓reduceIte] at b0
    let outV := rem &&& ((1#32 <<< d) - 1#32)
    let rem' := rem >>> d
    have hOutEq : outV = BitVec.ofNat 32 (rawDecodeCoeff d ws i) := by
      apply BitVec.eq_of_toNat_eq; rw [hBr.1, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (rawDecodeCoeff_lt d ws i) (Nat.pow_lt_pow_right
          (by decide) (by omega)))]
    have r0 := c2_step_alu3 (d := ⟨c.toScratchRegFile, mkCore2Mem stI, {}⟩) (rd := .x13)
      (v := outV) (by decide) (c2_fd 0x6ac 4 ⟨.AND .x13 .x8 .x6⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, .x6, rfl, by
        rw [c.toScratchRegFile_get_lt16 (by decide), c.toScratchRegFile_get_lt16 (by decide),
          h8I, h6I]⟩))))))
    let rr1 := c.toScratchRegFile.set .x13 outV
    have hdMod : (BitVec.ofNat 32 d).toNat % 32 = d :=
      (show ∀ k : Fin 4, (BitVec.ofNat 32 (core2KindD k)).toNat % 32 = core2KindD k by decide) kind
    have r1 := c2_step_alu3 (d := ⟨rr1, mkCore2Mem stI, {}⟩) (rd := .x8) (v := rem') (by decide)
      (c2_fd 0x6b0 4 ⟨.SRL .x8 .x8 .x5⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, .x5, rfl, by
        dsimp only [rr1, rem']; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), c.toScratchRegFile_get_lt16 (by decide),
          c.toScratchRegFile_get_lt16 (by decide), h8I, h5I, hdMod]; rfl⟩))))))))
    let rr2 := rr1.set .x8 rem'
    have hnbNext : bitReaderNbits d (i + 1) = bitReaderNbits d i - d := by
      rw [bitReaderNbits_succ d i hd1 hd12, hPopF]; rfl
    have r2 := c2_step_alu3 (d := ⟨rr2, mkCore2Mem stI, {}⟩) (rd := .x9)
      (v := BitVec.ofNat 32 (bitReaderNbits d (i + 1))) (by decide)
      (c2_fd 0x6b4 4 ⟨.SUB .x9 .x9 .x5⟩ (by decide +kernel))
      (Or.inr (Or.inl ⟨.x9, .x5, rfl, by
        dsimp only [rr2, rr1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), c.toScratchRegFile_get_lt16 (by decide),
          c.toScratchRegFile_get_lt16 (by decide), h9I, h5I, hnbNext]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        dsimp only [d] at hnb32 hd1 hd12 hgeD ⊢
        simp only [Nat.reducePow]
        omega⟩))
    let rr3 := rr2.set .x9 (BitVec.ofNat 32 (bitReaderNbits d (i + 1)))
    obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, h26_1, h27_1, him1, hst1M, hfif1, hev1,
      hfev1⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntI hnpI hpcI himI hstI
        (((b0.trans r0).trans r1).trans r2) (c2LeakSafe_check_events _ (by decide +kernel))
    have hrr3Pres : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → rr3.get r = c.toScratchRegFile.get r := by
      intro r h8 h9 h13; dsimp only [rr3, rr2, rr1]
      rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h8.symm,
        RegFile.get_set_of_ne _ h13.symm]
    exact ⟨c1, sh1, rem', _,
      by simpa only [inI, hPopF, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak_append,
        fetchPcsOfLeak, List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
        using Core2StreamExec.coreBurst hEx1 core2SafeOps_nil,
      hnt1, hnp1, hpc1,
      by rw [hreg1 .x8 (by decide)]; dsimp only [rr3, rr2]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)],
      by rw [hreg1 .x9 (by decide)]; dsimp only [rr3]; rw [RegFile.get_set_same _ (by decide)],
      by rw [hreg1 .x13 (by decide)]; dsimp only [rr3, rr2, rr1]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide), hOutEq],
      hBr.2,
      fun r hlt h8 h9 h13 _ _ => by
        rw [hreg1 r hlt, hrr3Pres r h8 h9 h13, c.toScratchRegFile_get_lt16 hlt],
      by rw [h26_1, hrr3Pres .x26 (by decide) (by decide) (by decide), c.toScratchRegFile_get_x26],
      by rw [h27_1, hrr3Pres .x27 (by decide) (by decide) (by decide), c.toScratchRegFile_get_x27],
      him1, hst1M, by rw [hfif1, hEmpI], fun f' hf' => by rw [hfif1, hOthI f' hf'],
      hev1.trans hevI, hfev1.trans hfevI⟩

private theorem dec_body_step {kind : Fin 4} {buf addMode : Bool} {initFlag : BitVec 32}
    {ws : List (BitVec 32)} {st1 : Fin 392 → BitVec 32}
    {c c1 : BioCoreState} {sh sh1 sh₀ : BioSharedState} {i : Nat} {rem' : BitVec 32}
    {opsR : List BioIoOp}
    (hi : i < 256)
    (h2I : c.regs.get .x2 = 0x09e0#32) (h3I : c.regs.get .x3 = 3329#32)
    (h4I : c.regs.get .x4 = core2DecFlagAt kind initFlag ws i)
    (h5I : c.regs.get .x5 = BitVec.ofNat 32 (core2KindD kind))
    (h6I : c.regs.get .x6 = (1#32 <<< core2KindD kind) - 1#32)
    (h7I : c.regs.get .x7 = 1#32 <<< (core2KindD kind - 1))
    (h10I : c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + i)))
    (h11I : c.regs.get .x11 = polyBufAddr buf + 512#32)
    (h26I : (c.gpioMask == 0#32) = decide (kind.val = 3))
    (h27I : (c.eventMask == 0#32) = !addMode)
    (hnt1 : c1.trapped = false) (hnp1 : c1.pendingWb = none) (hpc1 : c1.pc = 0x6b8#32)
    (h8_1 : c1.regs.get .x8 = rem')
    (h9_1 : c1.regs.get .x9 = BitVec.ofNat 32 (bitReaderNbits (core2KindD kind) (i + 1)))
    (h13_1 : c1.regs.get .x13 = BitVec.ofNat 32 (rawDecodeCoeff (core2KindD kind) ws i))
    (hbr1 : BitReaderInv (core2KindD kind) ws (i + 1) rem')
    (hreg1 : ∀ r : Reg, r.toNat < 16 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      c1.regs.get r = c.regs.get r)
    (h26_1 : c1.gpioMask = c.gpioMask) (h27_1 : c1.eventMask = c.eventMask)
    (him1 : Core2ImemLoaded sh1.imems)
    (hst1M : readBioWords 2 sh1 0x09e0#32 392 = List.ofFn (decStackAt kind buf addMode ws st1 i))
    (hEmp1 : (sh1.fifos.get ⟨2, by decide⟩).entries = [])
    (hOth1 : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh1.fifos.get f' = sh₀.fifos.get f')
    (hev1 : sh1.eventBits = sh₀.eventBits) (hfev1 : sh1.fifoEvents = sh₀.fifoEvents)
    (hRunR : Core2StreamExec c sh c1 sh1
      (if bitReaderNeedsPop (core2KindD kind) i then
        [(⟨2, by decide⟩, ws.getD (bitReaderWords (core2KindD kind) i) 0#32)] else [])
      [] opsR
      ([0x684#32] ++
        if bitReaderNeedsPop (core2KindD kind) i then
          [0x688#32, 0x68c#32, 0x690#32, 0x694#32, 0x698#32, 0x69c#32, 0x6a0#32, 0x6a4#32, 0x6a8#32]
        else [0x6ac#32, 0x6b0#32, 0x6b4#32])) :
    let d := core2KindD kind
    let inI : Nat → List (FifoId × BitVec 32) := fun m =>
      if bitReaderNeedsPop d m then [(⟨2, by decide⟩, ws.getD (bitReaderWords d m) 0#32)] else []
    let pcsI : Nat → List (BitVec 32) := fun m =>
      [0x684#32] ++
      (if bitReaderNeedsPop d m then
        [0x688#32, 0x68c#32, 0x690#32, 0x694#32, 0x698#32, 0x69c#32, 0x6a0#32, 0x6a4#32, 0x6a8#32]
       else [0x6ac#32, 0x6b0#32, 0x6b4#32]) ++
      [0x6b8#32] ++
      (if kind.val = 3 then [0x6bc#32, 0x6c0#32, 0x6c4#32, 0x6c8#32]
       else [0x6cc#32, 0x6d0#32, 0x6d4#32]) ++
      [0x6d8#32] ++
      (if addMode then [0x6dc#32, 0x6e0#32] else []) ++
      [0x6e4#32, 0x6e8#32, 0x6ec#32]
    ∃ c2 sh2 opsI,
      (∃ rem2,
        c2.trapped = false ∧ c2.pendingWb = none ∧
        c2.pc = (if i + 1 = 256 then 0x6f0#32 else 0x684#32) ∧
        c2.regs.get .x2 = 0x09e0#32 ∧ c2.regs.get .x3 = 3329#32 ∧
        c2.regs.get .x4 = core2DecFlagAt kind initFlag ws (i + 1) ∧
        c2.regs.get .x5 = BitVec.ofNat 32 d ∧
        c2.regs.get .x6 = (1#32 <<< d) - 1#32 ∧
        c2.regs.get .x7 = 1#32 <<< (d - 1) ∧
        c2.regs.get .x8 = rem2 ∧
        c2.regs.get .x9 = BitVec.ofNat 32 (bitReaderNbits d (i + 1)) ∧
        c2.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + (i + 1))) ∧
        c2.regs.get .x11 = polyBufAddr buf + 512#32 ∧
        (c2.gpioMask == 0#32) = decide (kind.val = 3) ∧
        (c2.eventMask == 0#32) = !addMode ∧
        BitReaderInv d ws (i + 1) rem2 ∧
        Core2ImemLoaded sh2.imems ∧
        readBioWords 2 sh2 0x09e0#32 392 = List.ofFn (decStackAt kind buf addMode ws st1 (i + 1)) ∧
        (sh2.fifos.get ⟨2, by decide⟩).entries = [] ∧
        (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh2.fifos.get f' = sh₀.fifos.get f') ∧
        sh2.eventBits = sh₀.eventBits ∧ sh2.fifoEvents = sh₀.fifoEvents) ∧
      Core2StreamExec c sh c2 sh2 (inI i) [] opsI (pcsI i) := by
  intro d inI pcsI
  have hd1 : 1 ≤ d := (show ∀ k : Fin 4, 1 ≤ core2KindD k by decide) kind
  have hd12 : d ≤ 12 := (show ∀ k : Fin 4, core2KindD k ≤ 12 by decide) kind
  have hBaseLe : polyBufWordOff buf + 128 ≤ 392 :=
    (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  let stI := decStackAt kind buf addMode ws st1 i
  -- Part B: pure `C2Reach` from `0x6b8 → 0x684`/`0x6f0` (decompress/CT-check + optional add + `SH`
  -- + loop branch)
  have h26_1' : (c1.toScratchRegFile.get .x26 != c1.toScratchRegFile.get .x0) =
      !decide (kind.val = 3) := by
    rw [c1.toScratchRegFile_get_x26, h26_1, RegFile.get_x0]
    simp [bne, h26I]
  have d0 := c2_step_branch (d := ⟨c1.toScratchRegFile, mkCore2Mem stI, {}⟩) (tgt := 0x6cc)
    (taken := !decide (kind.val = 3)) (by decide) (by decide) (by decide)
    (c2_fd 0x6b8 4 ⟨.BNE .x26 .x0 (.int64 20)⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x26, .x0, rfl, h26_1'⟩)) (by decide)
  have hDecMid : ∃ rfD lkD,
      C2Reach ⟨⟨c1.toScratchRegFile, mkCore2Mem stI, {}⟩, Int64.ofNat 0x6b8⟩
        ⟨⟨rfD, mkCore2Mem stI, {}⟩, Int64.ofNat 0x6d8⟩ lkD ∧
      C2LeakSafe lkD ∧
      fetchPcsOfLeak lkD = [0x6b8#32] ++
        (if kind.val = 3 then [0x6bc#32, 0x6c0#32, 0x6c4#32, 0x6c8#32]
         else [0x6cc#32, 0x6d0#32, 0x6d4#32]) ∧
      rfD.get .x4 = core2DecFlagAt kind initFlag ws (i + 1) ∧
      rfD.get .x13 = BitVec.ofNat 32 (core2DecVal kind ws i) ∧
      (∀ r, r ≠ .x4 → r ≠ .x13 → r ≠ .x14 → rfD.get r = c1.toScratchRegFile.get r) := by
    by_cases h3 : kind.val = 3
    · simp only [h3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at d0 ⊢
      have hd12Eq : d = 12 := by dsimp only [d]; unfold core2KindD; simp [h3]
      have hrawLt : rawDecodeCoeff d ws i < 2 ^ 32 :=
        Nat.lt_trans (rawDecodeCoeff_lt d ws i) (Nat.pow_lt_pow_right (by decide) (by omega))
      have hsltu : (if BitVec.ult (BitVec.ofNat 32
        (rawDecodeCoeff d ws i)) 3329#32 then 1#32 else 0#32) =
          if rawDecodeCoeff 12 ws i < mlkemQ then 1#32 else 0#32 := by
        rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrawLt, hd12Eq]
        simp only [show (3329#32 : BitVec 32).toNat = mlkemQ from rfl, decide_eq_true_eq]
      have m0 := c2_step_alu3 (d := ⟨c1.toScratchRegFile, mkCore2Mem stI, {}⟩) (rd := .x14)
        (v := if rawDecodeCoeff 12 ws i < mlkemQ then 1#32 else 0#32) (by decide)
        (c2_fd 0x6bc 4 ⟨.SLTU .x14 .x13 .x3⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inl ⟨.x13, .x3, rfl, by
          rw [c1.toScratchRegFile_get_lt16 (by decide), c1.toScratchRegFile_get_lt16 (by decide),
            h13_1, hreg1 .x3 (by decide) (by decide) (by decide) (by
                                                                    decide) (by decide) (by decide),
            h3I, hsltu]⟩)))
      let rm1 := c1.toScratchRegFile.set .x14 (if rawDecodeCoeff 12 ws i <
        mlkemQ then 1#32 else 0#32)
      have hxor1 : (if rawDecodeCoeff 12 ws i < mlkemQ then 1#32 else 0#32) ^^^ 1#32 =
          if rawDecodeCoeff 12 ws i < mlkemQ then 0#32 else 1#32 := by
        split <;> decide
      have m1 := c2_step_imm (d := ⟨rm1, mkCore2Mem stI, {}⟩) (rd := .x14)
        (v := if rawDecodeCoeff 12 ws i < mlkemQ then 0#32 else 1#32) (by decide)
        (c2_fd 0x6c0 4 ⟨.XORI .x14 .x14 (.int64 1)⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, 1, rfl, by
          dsimp only [rm1]; rw [RegFile.get_set_same _ (by decide)]; exact hxor1.symm⟩))))
      let rm2 := rm1.set .x14 (if rawDecodeCoeff 12 ws i < mlkemQ then 0#32 else 1#32)
      have hFlagNext : core2DecFlagAt kind initFlag ws i |||
          (if rawDecodeCoeff 12 ws i < mlkemQ then 0#32 else 1#32) =
          core2DecFlagAt kind initFlag ws (i + 1) := by
        unfold core2DecFlagAt; simp only [h3, ↓reduceIte, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      have m2 := c2_step_alu3 (d := ⟨rm2, mkCore2Mem stI, {}⟩) (rd := .x4)
        (v := core2DecFlagAt kind initFlag ws (i + 1)) (by decide)
        (c2_fd 0x6c4 4 ⟨.OR .x4 .x4 .x14⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x4, .x14, rfl, by
          dsimp only [rm2, rm1]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            c1.toScratchRegFile_get_lt16 (by decide),
            hreg1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h4I, hFlagNext]⟩)))))
      let rm3 := rm2.set .x4 (core2DecFlagAt kind initFlag ws (i + 1))
      have m3 := c2_step_jal (d := ⟨rm3, mkCore2Mem stI, {}⟩) (tgt := 0x6d8) (by decide)
        (by decide) (by decide) (c2_fd 0x6c8 4 ⟨.JAL .x0 (.int64 16)⟩ (by decide +kernel))
        (by decide)
      rw [RegFile.set_x0] at m3
      refine ⟨rm3, _, (((d0.trans m0).trans m1).trans m2).trans m3,
        c2LeakSafe_check_events _ (by decide +kernel), by decide,
        RegFile.get_set_same _ (by decide) _,
        by dsimp only [rm3, rm2, rm1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          c1.toScratchRegFile_get_lt16 (by decide), h13_1]; unfold core2DecVal; simp [h3],
        fun r h4 h13 h14 => by
          dsimp only [rm3, rm2, rm1]; rw [RegFile.get_set_of_ne _ h4.symm,
            RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h14.symm]⟩
    · simp only [h3, decide_false, Bool.not_false, ↓reduceIte] at d0 ⊢
      have hd10 : d ≤ 10 := (show ∀ k : Fin 4, k.val ≠ 3 → core2KindD k ≤ 10 by decide) kind h3
      have hrawLt : rawDecodeCoeff d ws i < 2 ^ d := rawDecodeCoeff_lt d ws i
      have hrawBound : rawDecodeCoeff d ws i < 1024 :=
        Nat.lt_of_lt_of_le hrawLt (Nat.pow_le_pow_right (by decide) hd10)
      have hmul : BitVec.ofNat 32 (rawDecodeCoeff d ws i) * 3329#32 =
          BitVec.ofNat 32 (rawDecodeCoeff d ws i * 3329) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega : rawDecodeCoeff d ws i <
                                                                   2 ^ 32)]
      have hshHalf : (1#32 <<< (d - 1)).toNat = 2 ^ (d - 1) :=
        (show ∀ k : Fin 4, (1#32 <<< (core2KindD k - 1)).toNat =
          2 ^ (core2KindD k - 1) by decide) kind
      have hadd : BitVec.ofNat 32 (rawDecodeCoeff d ws i * 3329) + (1#32 <<< (d - 1)) =
          BitVec.ofNat 32 (rawDecodeCoeff d ws i * 3329 + 2 ^ (d - 1)) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          hshHalf, Nat.mod_eq_of_lt (by omega : rawDecodeCoeff d ws i * 3329 < 2 ^ 32)]
      have hdMod : (BitVec.ofNat 32 d).toNat % 32 = d :=
        (show ∀ k : Fin 4, (BitVec.ofNat 32 (core2KindD k)).toNat % 32 =
          core2KindD k by decide) kind
      have hdiv : BitVec.ofNat 32 (rawDecodeCoeff d ws i * 3329 + 2 ^ (d - 1)) >>> d =
          BitVec.ofNat 32 (core2DecVal kind ws i) := by
        have h2le : 2 ^ (d - 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
        apply BitVec.eq_of_toNat_eq; unfold core2DecVal; simp only [h3, ↓reduceIte]
        unfold decompress
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : rawDecodeCoeff d ws i * 3329 +
                                                            2 ^ (d - 1) < 2 ^ 32)]
        have hqLt : (rawDecodeCoeff d ws i * 3329 + 2 ^ (d - 1)) / 2 ^ d < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        exact (Nat.mod_eq_of_lt hqLt).symm
      have m0 := c2_step_alu3 (d := ⟨c1.toScratchRegFile, mkCore2Mem stI, {}⟩) (rd := .x13)
        (v := BitVec.ofNat 32 (rawDecodeCoeff d ws i * 3329)) (by decide)
        (c2_fd 0x6cc 4 ⟨.MUL .x13 .x13 .x3⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x3, rfl, by
          rw [c1.toScratchRegFile_get_lt16 (by decide), c1.toScratchRegFile_get_lt16 (by decide),
            h13_1, hreg1 .x3 (by decide) (by decide) (by decide) (by
                                                                    decide) (by decide) (by decide),
            h3I, hmul]⟩)))))))))
      let rm1 := c1.toScratchRegFile.set .x13 (BitVec.ofNat 32 (rawDecodeCoeff d ws i * 3329))
      have m1 := c2_step_alu3 (d := ⟨rm1, mkCore2Mem stI, {}⟩) (rd := .x13)
        (v := BitVec.ofNat 32 (rawDecodeCoeff d ws i * 3329 + 2 ^ (d - 1))) (by decide)
        (c2_fd 0x6d0 4 ⟨.ADD .x13 .x13 .x7⟩ (by decide +kernel))
        (Or.inl ⟨.x13, .x7, rfl, by
          dsimp only [rm1]; rw [RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), c1.toScratchRegFile_get_lt16 (by decide),
            hreg1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h7I, hadd]⟩)
      let rm2 := rm1.set .x13 (BitVec.ofNat 32 (rawDecodeCoeff d ws i * 3329 + 2 ^ (d - 1)))
      have m2 := c2_step_alu3 (d := ⟨rm2, mkCore2Mem stI, {}⟩) (rd := .x13)
        (v := BitVec.ofNat 32 (core2DecVal kind ws i)) (by decide)
        (c2_fd 0x6d4 4 ⟨.SRL .x13 .x13 .x5⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x5, rfl, by
          dsimp only [rm2, rm1]; rw [RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            c1.toScratchRegFile_get_lt16 (by decide),
            hreg1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h5I, hdMod]; exact hdiv.symm⟩))))))))
      let rm3 := rm2.set .x13 (BitVec.ofNat 32 (core2DecVal kind ws i))
      refine ⟨rm3, _, ((d0.trans m0).trans m1).trans m2,
        c2LeakSafe_check_events _ (by decide +kernel), by decide,
        by dsimp only [rm3, rm2, rm1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          c1.toScratchRegFile_get_lt16 (by decide),
          hreg1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4I]
           unfold core2DecFlagAt; simp [h3],
        RegFile.get_set_same _ (by decide) _,
        fun r _ h13 _ => by
          dsimp only [rm3, rm2, rm1]; rw [RegFile.get_set_of_ne _ h13.symm,
            RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h13.symm]⟩
  rcases hDecMid with ⟨rfD, lkD, hDR, hDS, hDPcs, hrfD4, hrfD13, hrfDPres⟩
  -- `.Ldec_st` (`0x6d8..0x6ec`): optional add + `SH` + `ADDI x10, 2` + `BNE`
  let hIdx : Fin 784 := ⟨2 * polyBufWordOff buf + i, by omega⟩
  have hOldEq : c2StackGet16 stI hIdx = c2StackGet16 st1 hIdx := by
    unfold c2StackGet16 stI decStackAt; dsimp only [hIdx]
    have hdiv : (2 * polyBufWordOff buf + i) / 2 = polyBufWordOff buf + i / 2 := by omega
    have hmod : (2 * polyBufWordOff buf + i) % 2 = i % 2 := by omega
    have hin : polyBufWordOff buf ≤ (2 * polyBufWordOff buf + i) / 2 ∧
        (2 * polyBufWordOff buf + i) / 2 < polyBufWordOff buf + 128 := by omega
    simp only [hin, and_self, ↓reduceIte, hmod,
      show (2 * polyBufWordOff buf + i) / 2 - polyBufWordOff buf = i / 2 by omega]
    by_cases he : i % 2 = 0
    · simp only [he, ↓reduceIte, show ¬ (2 * (i / 2) < i) by omega]
      let hiV := if 2 * (i / 2) + 1 < i then (if addMode then (core2DecVal kind ws (2 * (i / 2) +
        1) + swarHi16 (st1 ⟨(2 * polyBufWordOff buf + i) / 2,
          by omega⟩).toNat) % 65536 else core2DecVal kind ws (2 * (i / 2) +
               1) % 65536) else swarHi16 (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩).toNat
      have hloLt : swarLo16 (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩).toNat < 65536 := by
        unfold swarLo16; omega
      apply BitVec.eq_of_toNat_eq
      change (BitVec.extractLsb' 0 16 (BitVec.ofNat 32 (swarLo16 (st1 ⟨(2 * polyBufWordOff buf +
        i) / 2, by omega⟩).toNat + 65536 * hiV))).toNat =
        (BitVec.extractLsb' 0 16 (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩)).toNat
      simp only [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      unfold swarLo16; omega
    · simp only [he, ↓reduceIte, show ¬ (2 * (i / 2) + 1 < i) by omega]
      let loV := if 2 * (i / 2) < i then (if addMode then (core2DecVal kind ws (2 * (i / 2)) +
        swarLo16 (st1 ⟨(2 * polyBufWordOff buf + i) / 2,
          by omega⟩).toNat) % 65536 else core2DecVal kind ws (2 * (i / 2)) % 65536) else swarLo16
               (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩).toNat
      have hloLt : loV < 65536 := by
        dsimp only [loV]; split
        · cases addMode <;> exact Nat.mod_lt _ (by decide)
        · unfold swarLo16; omega
      have hhiLt : swarHi16 (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩).toNat < 65536 := by
        unfold swarHi16; have := (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩).isLt; omega
      apply BitVec.eq_of_toNat_eq
      change (BitVec.extractLsb' 16 16 (BitVec.ofNat 32 (loV +
        65536 * swarHi16 (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩).toNat))).toNat =
        (BitVec.extractLsb' 16 16 (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩)).toNat
      simp only [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      unfold swarHi16; have := (st1 ⟨(2 * polyBufWordOff buf + i) / 2, by omega⟩).isLt; omega
  have hrfD10 : rfD.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + i)) := by
    rw [hrfDPres .x10 (by decide) (by decide) (by decide), c1.toScratchRegFile_get_lt16 (by decide),
      hreg1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10I]
  have hrfD27 : (rfD.get .x27 == rfD.get .x0) = !addMode := by
    rw [hrfDPres .x27 (by decide) (by decide) (by decide), c1.toScratchRegFile_get_x27, h27_1,
      RegFile.get_x0, h27I]
  have st0 := c2_step_branch (d := ⟨rfD, mkCore2Mem stI, {}⟩) (tgt := 0x6e4) (taken := !addMode)
    (by decide) (by decide) (by decide)
    (c2_fd 0x6d8 4 ⟨.BEQ .x27 .x0 (.int64 12)⟩ (by decide +kernel))
    (Or.inl ⟨.x27, .x0, rfl, hrfD27⟩) (by decide)
  let val32 : BitVec 32 :=
    if addMode then BitVec.ofNat 32 (core2DecVal kind ws i) + (c2StackGet16 st1 hIdx).zeroExtend 32
    else BitVec.ofNat 32 (core2DecVal kind ws i)
  have hAddR : ∃ rfA lkA,
      C2Reach ⟨⟨rfD, mkCore2Mem stI, {}⟩, Int64.ofNat (if !addMode then 0x6e4 else 0x6dc)⟩
        ⟨⟨rfA, mkCore2Mem stI, {}⟩, Int64.ofNat 0x6e4⟩ lkA ∧
      C2LeakSafe lkA ∧
      fetchPcsOfLeak lkA = (if addMode then [0x6dc#32, 0x6e0#32] else []) ∧
      rfA.get .x13 = val32 ∧ (∀ r, r ≠ .x13 → r ≠ .x14 → rfA.get r = rfD.get r) := by
    by_cases hA : addMode = true
    · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, val32]
      have ad0 := c2_step_lhu_stack (regs := rfD) (st := stI) (csrs := {}) (h := hIdx) (by decide)
        (c2_fd 0x6dc 4 ⟨.LHU .x14 { base := .x10, offset := .int64 0 }⟩ (by decide +kernel))
        (by rw [hrfD10]; dsimp only [hIdx]; wnf_omega)
      rw [hOldEq] at ad0; let ra1 := rfD.set .x14 ((c2StackGet16 st1 hIdx).zeroExtend 32)
      have ad1 := c2_step_alu3 (d := ⟨ra1, mkCore2Mem stI, {}⟩) (rd := .x13)
        (v := BitVec.ofNat 32 (core2DecVal kind ws i) + (c2StackGet16 st1 hIdx).zeroExtend 32)
        (by decide) (c2_fd 0x6e0 4 ⟨.ADD .x13 .x13 .x14⟩ (by decide +kernel))
        (Or.inl ⟨.x13, .x14, rfl, by
          dsimp only [ra1]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), hrfD13]⟩)
      let ra2 := ra1.set .x13 (BitVec.ofNat 32 (core2DecVal kind ws i) +
        (c2StackGet16 st1 hIdx).zeroExtend 32)
      refine ⟨ra2, _, ad0.trans ad1,
        c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel)) c2LeakSafe_nil)),
        by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append],
        RegFile.get_set_same _ (by decide) _, fun r h13 h14 => by
          dsimp only [ra2, ra1]; rw [RegFile.get_set_of_ne _ h13.symm,
            RegFile.get_set_of_ne _ h14.symm]⟩
    · have hAF : addMode = false := Bool.eq_false_iff.mpr hA
      simp only [hAF, Bool.not_false, Bool.false_eq_true, ↓reduceIte, val32]
      exact ⟨rfD, [], C2Reach.refl _, c2LeakSafe_nil, rfl, hrfD13, fun _ _ _ => rfl⟩
  rcases hAddR with ⟨rfA, lkA, hAR, hAS, hAPcs, hrfA13, hrfAPres⟩
  have hv16 : (val32.setWidth 16).toNat =
      if addMode then (core2DecVal kind ws i + (c2StackGet16 st1 hIdx).toNat) % 65536
      else core2DecVal kind ws i % 65536 := by
    dsimp only [val32]
    cases addMode
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32)]
    · simp only [↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.zeroExtend]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32), Nat.add_mod,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32),
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32), ← Nat.add_mod]
  have st1S := c2_step_sh_stack (regs := rfA) (st := stI) (csrs := {}) (h := hIdx) (by decide)
    (c2_fd 0x6e4 4 ⟨.SH .x13 { base := .x10, offset := .int64 0 }⟩ (by decide +kernel))
    (by rw [hrfAPres .x10 (by decide) (by decide), hrfD10]; dsimp only [hIdx]; wnf_omega)
  rw [hrfA13, decStackAt_step kind buf addMode ws st1 hi (val32.setWidth 16) hv16] at st1S
  let stNext := decStackAt kind buf addMode ws st1 (i + 1)
  have st2S := c2_step_imm (d := ⟨rfA, mkCore2Mem stNext, {}⟩) (rd := .x10)
    (v := 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + (i + 1)))) (by decide)
    (c2_fd 0x6e8 4 ⟨.ADDI .x10 .x10 (.int64 2)⟩ (by decide +kernel))
    (Or.inl ⟨.x10, 2, rfl, by rw [hrfAPres .x10 (by decide) (by decide), hrfD10]; wnf_omega⟩)
  let rfF := rfA.set .x10 (0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + (i + 1))))
  have hbne : (rfF.get .x10 != rfF.get .x11) = decide (i + 1 ≠ 256) := by
    dsimp only [rfF]; rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hrfAPres .x11 (by decide) (by decide), hrfDPres .x11 (by decide) (by decide) (by decide),
      c1.toScratchRegFile_get_lt16 (by decide),
      hreg1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11I]
    dsimp only [polyBufAddr]
    by_cases he : i + 1 = 256
    · rw [he]; simp only [ne_eq, not_true_eq_false, decide_false]; cases buf <;> decide
    · have hne : 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + (i + 1))) ≠
          0x09e0#32 + BitVec.ofNat 32 (4 * polyBufWordOff buf) + 512#32 := by
        intro h; have h1 := congrArg BitVec.toNat h
        cases buf <;> (simp only [polyBufWordOff, BitVec.toNat_add,
          BitVec.toNat_ofNat] at h1; omega)
      simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
  have st3S := c2_step_branch (d := ⟨rfF, mkCore2Mem stNext, {}⟩) (tgt := 0x684)
    (taken := decide (i + 1 ≠ 256)) (by decide) (by decide) (by decide)
    (c2_fd 0x6ec 4 ⟨.BNE .x10 .x11 (.int64 (-104))⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x10, .x11, rfl, hbne⟩)) (by decide)
  have hPcN : (if decide (i + 1 ≠ 256) = true then 0x684 else 0x6ec + 4) =
      if i + 1 = 256 then 0x6f0 else 0x684 := by by_cases h : i + 1 = 256 <;> simp [h]
  rw [hPcN] at st3S
  have hStAddr : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (2 * hIdx.val)).toNat ∧
      (0x09e0#32 + BitVec.ofNat 32 (2 * hIdx.val)).toNat < 0x1000 := by
    dsimp only [hIdx]; constructor <;> wnf_omega
  obtain ⟨c2, sh2, hEx2, hnt2, hnp2, hpc2, hreg2, h26_2, h27_2, him2, hst2, hfif2, hev2, hfev2⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by by_cases h : i + 1 = 256 <;> simp [h])
      hnt1 hnp1 hpc1 him1 hst1M (((hDR.trans (st0.trans hAR)).trans st1S).trans (st2S.trans st3S))
      (c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append hDS
        (c2LeakSafe_append (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial c2LeakSafe_nil)) hAS))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons hStAddr c2LeakSafe_nil)))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial c2LeakSafe_nil))))
  have hpc2' : c2.pc = if i + 1 = 256 then 0x6f0#32 else 0x684#32 := by
    rw [hpc2]; by_cases h : i + 1 = 256 <;> simp [h]
  have hPres2 : ∀ r : Reg, r.toNat < 16 → r ≠ .x4 → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 →
      c2.regs.get r = c1.regs.get r := by
    intro r hlt h4 h10 h13 h14; rw [hreg2 r hlt]; dsimp only [rfF]
    rw [RegFile.get_set_of_ne _ h10.symm, hrfAPres r h13 h14, hrfDPres r h4 h13 h14,
      c1.toScratchRegFile_get_lt16 hlt]
  have hTot := hRunR.trans (Core2StreamExec.coreBurst hEx2 core2SafeOps_nil)
  exact ⟨c2, sh2, _, ⟨rem', hnt2, hnp2, hpc2',
    by rw [hPres2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hreg1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2I],
    by rw [hPres2 .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hreg1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3I],
    by rw [hreg2 .x4 (by decide)]; dsimp only [rfF]
       rw [RegFile.get_set_of_ne _ (by decide), hrfAPres .x4 (by decide) (by decide), hrfD4],
    by rw [hPres2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hreg1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5I],
    by rw [hPres2 .x6 (by decide) (by decide) (by decide) (by decide) (by decide),
        hreg1 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6I],
    by rw [hPres2 .x7 (by decide) (by decide) (by decide) (by decide) (by decide),
        hreg1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7I],
    by rw [hPres2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide), h8_1],
    by rw [hPres2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide), h9_1],
    by rw [hreg2 .x10 (by decide)]; dsimp only [rfF]; rw [RegFile.get_set_same _ (by decide)],
    by rw [hPres2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hreg1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11I],
    by rw [h26_2]; dsimp only [rfF]; rw [RegFile.get_set_of_ne _ (by decide),
        hrfAPres .x26 (by decide) (by decide), hrfDPres .x26 (by decide) (by decide) (by decide),
        c1.toScratchRegFile_get_x26, h26_1, h26I],
    by rw [h27_2]; dsimp only [rfF]; rw [RegFile.get_set_of_ne _ (by decide),
        hrfAPres .x27 (by decide) (by decide), hrfDPres .x27 (by decide) (by decide) (by decide),
        c1.toScratchRegFile_get_x27, h27_1, h27I],
    hbr1, him2, hst2, by rw [hfif2]; exact hEmp1, fun f' hf' => by rw [hfif2]; exact hOth1 f' hf',
    hev2.trans hev1, hfev2.trans hfev1⟩,
    by simpa only [pcsI, fetchPcsOfLeak_append, hDPcs, hAPcs, fetchPcsOfLeak, List.nil_append,
      List.append_nil, List.cons_append, List.append_assoc] using hTot⟩

/-- **Full `.Lcmd_dec_decomp` (`0x63c → 0x070`) `Core2StreamExec` + FIPS 203 Spec:**
Streams `8 * d` words `ws` from `FIFO2`, executes `ByteDecode_d` + `Decompress_d` (`d ∈ {1,4,10}`)
or `ByteDecode_12` + CT `< 3329` `ek_bad` check (`d = 12`), optional add into `buf`, writes
`ek_bad` to `st[3]`, and runs optional `do_ntt` (`doNtt`), preserving `FIFO3`, `eventBits`,
`Core2ImemLoaded`, and all stack slots outside `{3, 6} ∪ buf` with 100% secret-independent
PC trace `c2CmdDecPcs`. -/
theorem core2_cmd_dec_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32} {ws : List (BitVec 32)}
    (hws : ws.length = 8 * core2KindD ⟨(arg &&& 3#32).toNat, by wnf_omega⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x63c#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) (hst7 : st ⟨7, by decide⟩ = arg)
    (hBndNtt : ((arg &&& 32#32) != 0#32) = true →
      let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
      let buf := ((arg >>> 2) &&& 1#32) != 0#32
      let addMode := (arg &&& 8#32) != 0#32
      let clrFlag := (arg &&& 16#32) != 0#32
      let stL := core2DecLoopStack kind buf addMode clrFlag ws st
      ∀ (i : Nat) (hi : i < 128),
        let w := stL ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty : (sh₀.fifos.get ⟨2, by decide⟩).entries = []) :
    let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
    let buf := ((arg >>> 2) &&& 1#32) != 0#32
    let addMode := (arg &&& 8#32) != 0#32
    let clrFlag := (arg &&& 16#32) != 0#32
    let doNtt := (arg &&& 32#32) != 0#32
    let st' := swarCmdDecStack kind buf addMode clrFlag doNtt ws st
    ∃ c₁ sh₁ ops,
      Core2StreamExec c₀ sh₀ c₁ sh₁ (ws.map fun w => (⟨2, by decide⟩, w)) [] ops
        (c2CmdDecPcs kind buf addMode clrFlag doNtt) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x070#32 ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      (sh₁.fifos.get ⟨2, by decide⟩).entries = [] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro kind buf addMode clrFlag doNtt st'
  let d := core2KindD kind
  have hd1 : 1 ≤ d := (show ∀ k : Fin 4, 1 ≤ core2KindD k by decide) kind
  have hd12 : d ≤ 12 := (show ∀ k : Fin 4, core2KindD k ≤ 12 by decide) kind
  have hBaseGe : 8 ≤ polyBufWordOff buf := (show ∀ b : Bool, 8 ≤ polyBufWordOff b by decide) buf
  have hBaseLe : polyBufWordOff buf + 128 ≤ 392 :=
    (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  let initFlag := if clrFlag then 0#32 else st ⟨3, by decide⟩
  let st1 := c2StackSet (c2StackSet st ⟨3, by decide⟩ initFlag) ⟨6, by decide⟩ (polyBufAddr buf)
  -- 1. Prologue `0x63c → 0x684`
  obtain ⟨rP, lkP, hPro, hProS, hProPcs, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, hP11,
      hP26, hP27⟩ :=
    c2_dec_prologue_spec (regs := c₀.toScratchRegFile) (st := st) (csrs := {}) (arg := arg)
      (by rw [c₀.toScratchRegFile_get_lt16 (by decide), hx2])
      (by rw [c₀.toScratchRegFile_get_lt16 (by decide), hx3])
      (by rw [c₀.toScratchRegFile_get_lt16 (by decide), hx12]) hst4
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, h26A, h27A, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst hPro hProS
  -- 2. 256-iteration `.Ldec_loop` (`0x684 → 0x6f0`)
  let inI : Nat → List (FifoId × BitVec 32) := fun i =>
    if bitReaderNeedsPop d i then [(⟨2, by decide⟩, ws.getD (bitReaderWords d i) 0#32)] else []
  let pcsI : Nat → List (BitVec 32) := fun i =>
    [0x684#32] ++
    (if bitReaderNeedsPop d i then
      [0x688#32, 0x68c#32, 0x690#32, 0x694#32, 0x698#32, 0x69c#32, 0x6a0#32, 0x6a4#32, 0x6a8#32]
     else [0x6ac#32, 0x6b0#32, 0x6b4#32]) ++
    [0x6b8#32] ++
    (if kind.val = 3 then [0x6bc#32, 0x6c0#32, 0x6c4#32, 0x6c8#32]
     else [0x6cc#32, 0x6d0#32, 0x6d4#32]) ++
    [0x6d8#32] ++
    (if addMode then [0x6dc#32, 0x6e0#32] else []) ++
    [0x6e4#32, 0x6e8#32, 0x6ec#32]
  let Inv : Nat → BioCoreState → BioSharedState → Prop := fun i c sh =>
    ∃ rem,
      c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = (if i = 256 then 0x6f0#32 else 0x684#32) ∧
      c.regs.get .x2 = 0x09e0#32 ∧ c.regs.get .x3 = 3329#32 ∧
      c.regs.get .x4 = core2DecFlagAt kind initFlag ws i ∧
      c.regs.get .x5 = BitVec.ofNat 32 d ∧
      c.regs.get .x6 = (1#32 <<< d) - 1#32 ∧
      c.regs.get .x7 = 1#32 <<< (d - 1) ∧
      c.regs.get .x8 = rem ∧
      c.regs.get .x9 = BitVec.ofNat 32 (bitReaderNbits d i) ∧
      c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + i)) ∧
      c.regs.get .x11 = polyBufAddr buf + 512#32 ∧
      (c.gpioMask == 0#32) = decide (kind.val = 3) ∧
      (c.eventMask == 0#32) = !addMode ∧
      BitReaderInv d ws i rem ∧
      Core2ImemLoaded sh.imems ∧
      readBioWords 2 sh 0x09e0#32 392 = List.ofFn (decStackAt kind buf addMode ws st1 i) ∧
      (sh.fifos.get ⟨2, by decide⟩).entries = [] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh.fifos.get f' = sh₀.fifos.get f') ∧
      sh.eventBits = sh₀.eventBits ∧ sh.fifoEvents = sh₀.fifoEvents
  have hStep : ∀ i < 256, ∀ c sh, Inv i c sh →
      ∃ c' sh' opsI, Inv (i + 1) c' sh' ∧
        Core2StreamExec c sh c' sh' (inI i) [] opsI (pcsI i) := by
    intro i hi c sh ⟨rem, hntI, hnpI, hpcI, h2I, h3I, h4I, h5I, h6I, h7I, h8I, h9I, h10I, h11I,
      h26I, h27I, hbrI, himI, hstI, hEmpI, hOthI, hevI, hfevI⟩
    simp only [show i ≠ 256 by omega, ↓reduceIte] at hpcI
    let stI := decStackAt kind buf addMode ws st1 i
    obtain ⟨c1, sh1, rem', opsR, hRunR, hnt1, hnp1, hpc1, h8_1, h9_1, h13_1, hbr1,
        hreg1, h26_1, h27_1, him1, hst1M, hEmp1, hOth1, hev1, hfev1⟩ :=
      dec_read_step hws hi hntI hnpI hpcI h5I h6I h8I h9I hbrI himI hstI hEmpI hOthI hevI hfevI
    exact dec_body_step hi h2I h3I h4I h5I h6I h7I h10I h11I h26I h27I hnt1 hnp1 hpc1
      h8_1 h9_1 h13_1 hbr1 hreg1 h26_1 h27_1 him1 hst1M hEmp1 hOth1 hev1 hfev1 hRunR
  -- Run 256-iteration loop by induction
  have hLoopAll : ∀ m ≤ 256, ∃ cM shM opsM, Inv m cM shM ∧
      Core2StreamExec cA shA cM shM ((List.range m).map inI).flatten [] opsM
        ((List.range m).map pcsI).flatten := by
    intro m hm; induction m with
    | zero =>
      refine ⟨cA, shA, [], ⟨0#32, hntA, hnpA, hpcA,
        by rw [hregA .x2 (by decide), hP2], by rw [hregA .x3 (by decide), hP3],
        by rw [hregA .x4 (by decide), hP4]; unfold core2DecFlagAt
           by_cases h3 : kind.val = 3 <;> simp only [h3, ↓reduceIte] <;> rfl,
        by rw [hregA .x5 (by decide), hP5], by rw [hregA .x6 (by decide), hP6],
        by rw [hregA .x7 (by decide), hP7], by rw [hregA .x8 (by decide), hP8],
        by rw [hregA .x9 (by decide), hP9, bitReaderNbits_zero],
        by rw [hregA .x10 (by decide), hP10]; dsimp only [polyBufAddr]; wnf_omega,
        by rw [hregA .x11 (by decide), hP11],
        by rw [h26A, hP26], by rw [h27A, hP27], bitReaderInv_zero d ws, himA,
        by rw [hstA, decStackAt_zero], by rw [hfifA, hempty], fun f' _ => by rw [hfifA],
        hevA, hfevA⟩, Core2StreamExec.refl cA shA⟩
    | succ r ih =>
      obtain ⟨cM, shM, opsM, hInvM, hRunM⟩ := ih (by omega)
      obtain ⟨c', sh', opsR, hInv', hStepR⟩ := hStep r (by omega) cM shM hInvM
      refine ⟨c', sh', opsM ++ opsR, hInv', ?_⟩
      simpa only [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.nil_append] using hRunM.trans hStepR
  obtain ⟨cL, shL, opsL, ⟨_, hntL, hnpL, hpcL, h2L, h3L, h4L, _, _, _, _, _, _, _, _, _, _,
      himL, hstL, hEmpL, hOthL, hevL, hfevL⟩, hLoop⟩ := hLoopAll 256 (Nat.le_refl _)
  simp only [↓reduceIte] at hpcL
  -- 3. Epilogue (`0x6f0 → 0x070`, stores `ek_bad` to `st[3]` + optional `do_ntt`)
  let stMid := decStackAt kind buf addMode ws st1 256
  have hstMid4 : stMid ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [stMid, decStackAt, st1]; simp only [show ¬ (polyBufWordOff buf ≤ 4 ∧
      4 < polyBufWordOff buf + 128) by omega, ↓reduceIte]
    rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide), hst4]
  have hstMid6 : stMid ⟨6, by decide⟩ = polyBufAddr buf := by
    dsimp only [stMid, decStackAt, st1]; simp only [show ¬ (polyBufWordOff buf ≤ 6 ∧
      6 < polyBufWordOff buf + 128) by omega, ↓reduceIte]
    exact c2StackSet_same _ _ _
  have hstMid7 : stMid ⟨7, by decide⟩ = arg := by
    dsimp only [stMid, decStackAt, st1]; simp only [show ¬ (polyBufWordOff buf ≤ 7 ∧
      7 < polyBufWordOff buf + 128) by omega, ↓reduceIte]
    rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide), hst7]
  have hStAEq : c2StackSet stMid ⟨3, by decide⟩ (core2DecFlagAt kind initFlag ws 256) =
      core2DecLoopStack kind buf addMode clrFlag ws st := by
    funext i
    dsimp only [stMid, decStackAt, core2DecLoopStack, st1]
    by_cases h3 : i.val = 3
    · have hi3 : i = ⟨3, by decide⟩ := Fin.ext h3
      subst hi3; rw [c2StackSet_same]; simp only [↓reduceIte]; rfl
    · have hne3 : i ≠ ⟨3, by decide⟩ := fun h => h3 (congrArg Fin.val h)
      rw [c2StackSet_ne _ hne3]
      by_cases h6 : i.val = 6
      · have hi6 : i = ⟨6, by decide⟩ := Fin.ext h6
        subst hi6
        simp only [show (6 : Nat) ≠ 3 by decide,
                                           show ¬ (polyBufWordOff buf ≤ 6 ∧
                                             6 < polyBufWordOff buf + 128) by omega,
          ↓reduceIte, c2StackSet_same]
      · have hne6 : i ≠ ⟨6, by decide⟩ := fun h => h6 (congrArg Fin.val h)
        by_cases hin : polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128
        · simp only [h3, h6, hin, and_self, ↓reduceIte,
            show 2 * (i.val - polyBufWordOff buf) < 256 by omega,
            show 2 * (i.val - polyBufWordOff buf) + 1 < 256 by omega, c2StackSet_ne _ hne6,
                                                                 c2StackSet_ne _ hne3]
        · simp only [h3, h6, hin, ↓reduceIte, c2StackSet_ne _ hne6, c2StackSet_ne _ hne3]
  obtain ⟨rE, lkE, hEpR, hEpS, hEpPcs, hE2, hE3⟩ :=
    c2_dec_epilogue_spec (regs := cL.toScratchRegFile) (st := stMid) (csrs := {}) (buf := buf)
      (arg := arg) (endFlag := core2DecFlagAt kind initFlag ws 256)
      (by rw [cL.toScratchRegFile_get_lt16 (by decide), h2L])
      (by rw [cL.toScratchRegFile_get_lt16 (by decide), h3L])
      (by rw [cL.toScratchRegFile_get_lt16 (by decide), h4L])
      hstMid4 hstMid6 hstMid7 (fun hN => by rw [hStAEq]; exact hBndNtt hN)
  have hStFinEq : (if doNtt then swarDoNttStack buf 0x704#32
      (c2StackSet stMid ⟨3, by decide⟩ (core2DecFlagAt kind initFlag ws 256))
      else c2StackSet stMid ⟨3, by decide⟩ (core2DecFlagAt kind initFlag ws 256)) = st' := by
    rw [hStAEq]; rfl
  rw [hStFinEq] at hEpR
  obtain ⟨cE, shE, hExE, hntE, hnpE, hpcE, hregE, _, _, himE, hstE, hfifE, hevE, hfevE⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntL hnpL hpcL himL hstL hEpR hEpS
  -- Stream identity for `inI`
  have hInEq : ((List.range 256).map inI).flatten = ws.map fun w => (⟨2, by decide⟩, w) := by
    have hgo : ∀ m ≤ 256, ((List.range m).map inI).flatten =
        (ws.take (bitReaderWords d m)).map fun w => (⟨2, by decide⟩, w) := by
      intro m hm; induction m with
      | zero => simp [bitReaderWords_zero]
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, ih (by omega), bitReaderWords_succ d r hd1 hd12]
        dsimp only [inI]
        cases hP : bitReaderNeedsPop d r
        · simp
        · simp only [↓reduceIte]
          have hltD : bitReaderNbits d r < d := by unfold bitReaderNeedsPop at hP; simpa using hP
          have hltW : bitReaderWords d r < ws.length := by
            have hws' : ws.length = 8 * d := hws
            rw [hws']; unfold bitReaderNbits at hltD
            have hmul : d * (r + 1) ≤ d * 256 := Nat.mul_le_mul_left d (by omega)
            have hmul' : d * (r + 1) = d * r + d := Nat.mul_succ d r
            omega
          rw [List.take_add_one, List.getElem?_eq_getElem hltW, Option.toList_some, List.map_append,
            List.map_singleton]
          congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltW]
    rw [hgo 256 (Nat.le_refl _), bitReaderWords_256 d,
      List.take_of_length_le (by rw [hws]; exact Nat.le_refl _)]
  have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hLoop).trans
    (Core2StreamExec.coreBurst hExE core2SafeOps_nil)
  rw [hInEq] at hTot
  exact ⟨cE, shE, _,
    by simpa only [c2CmdDecPcs, pcsI, hProPcs, hEpPcs, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc] using hTot,
    hntE, hnpE, hpcE,
    by rw [hregE .x2 (by decide), hE2], by rw [hregE .x3 (by decide), hE3],
    himE, hstE, by rw [hfifE]; exact hEmpL, fun f' hf' => by rw [hfifE]; exact hOthL f' hf',
    hevE.trans hevL, hfevE.trans hfevL⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
