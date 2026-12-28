/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384CallKit
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proofs for `add_raw` and `sub_raw` (`P384RawArithProof`)

Exact machine-code lifting directly over `P384SafeSteps` (zero panic, zero OOB, full
callee-saved register & separation-logic memory framing):
1. `add_raw_spec` & `add_raw_self_spec` (`0x6009_0b06`, 80 B stack)
2. `sub_raw_spec` (`0x6009_0b96`, 80 B stack)
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 0. Single-Limb Carry, Borrow, & 20-Word Frame Splitting -/

private theorem bv32_add_carry_step (x y c : BitVec 32) (hc : c.toNat ≤ 1) :
    let s1 := x + c
    let c1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
    let s2 := y + s1
    let c2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
    let cout := c2 + (0#32 + c1)
    cout.toNat ≤ 1 ∧ s2.toNat + cout.toNat * 2 ^ 32 = x.toNat + y.toNat + c.toNat := by
  intro s1 c1 s2 c2 cout
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have hs1 : s1.toNat = (x.toNat + c.toNat) % 2 ^ 32 := BitVec.toNat_add x c
  have hs2 : s2.toNat = (y.toNat + s1.toNat) % 2 ^ 32 := BitVec.toNat_add y s1
  have hc1 : c1.toNat = if s1.toNat < c.toNat then 1 else 0 := by
    dsimp only [c1, BitVec.ult]; split <;> simp_all
  have hc2 : c2.toNat = if s2.toNat < s1.toNat then 1 else 0 := by
    dsimp only [c2, BitVec.ult]; split <;> simp_all
  have hcout : cout.toNat = (c2.toNat + c1.toNat) % 2 ^ 32 := by
    dsimp only [cout]; rw [BitVec.zero_add, BitVec.toNat_add]
  by_cases h1 : x.toNat + c.toNat < 2 ^ 32
  · have hs1' : s1.toNat = x.toNat + c.toNat := by rw [hs1, Nat.mod_eq_of_lt h1]
    have hc1' : c1.toNat = 0 := by
      rw [hc1, hs1']; simp [show ¬(x.toNat + c.toNat < c.toNat) by omega]
    by_cases h2 : y.toNat + s1.toNat < 2 ^ 32
    · have hs2' : s2.toNat = y.toNat + s1.toNat := by rw [hs2, Nat.mod_eq_of_lt h2]
      have hc2' : c2.toNat = 0 := by
        rw [hc2, hs2']; simp [show ¬(y.toNat + s1.toNat < s1.toNat) by omega]
      rw [hcout, hc1', hc2', hs2', hs1']; omega
    · have hs2' : s2.toNat = y.toNat + s1.toNat - 2 ^ 32 := by
        rw [hs2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hc2' : c2.toNat = 1 := by
        rw [hc2, hs2']; simp [show y.toNat + s1.toNat - 2 ^ 32 < s1.toNat by omega]
      rw [hcout, hc1', hc2', hs2', hs1']; omega
  · have hs1' : s1.toNat = 0 := by rw [hs1, show x.toNat + c.toNat = 2 ^ 32 by omega]
    have hc1' : c1.toNat = 1 := by rw [hc1, hs1']; simp [show 0 < c.toNat by omega]
    have hs2' : s2.toNat = y.toNat := by rw [hs2, hs1', Nat.add_zero, Nat.mod_eq_of_lt hy]
    have hc2' : c2.toNat = 0 := by rw [hc2, hs1']; simp
    rw [hcout, hc1', hc2', hs2']; omega

theorem frame20_split (spB : BitVec 32) (ws : Nat → BitVec 32)
    (hWrap : spB.toNat + 80 ≤ 2 ^ 32) :
    (P384Region.word spB 20 ws).asSep =
      (P384Region.word spB 2 ws).asSep ⋆
      (fe12Sep (spB + 8#32) (wordsToFe12 (fun i => ws (2 + i))) ⋆
      (P384Region.word (spB + 56#32) 6 (fun i => ws (14 + i))).asSep) := by
  have h1 := wordRegion_split_add spB 2 18 ws hWrap
  have h2 := wordRegion_split_add (spB + 8#32) 12 6 (fun i => ws (2 + i)) (by
    rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hTail : (P384Region.word (spB + 56#32) 6 (fun i => ws (2 + (12 + i)))).asSep =
      (P384Region.word (spB + 56#32) 6 (fun i => ws (14 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  change (P384Region.word spB (2 + 18) ws).asSep = _
  rw [h1, show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl]
  change _ ⋆ (P384Region.word (spB + 8#32) (12 + 6) (fun i => ws (2 + i))).asSep = _
  rw [h2, wordRegion_eq_fe12Sep,
    show spB + 8#32 + BitVec.ofNat 32 (4 * 12) = spB + 56#32 by rw [BitVec.add_assoc]; rfl,
    hTail]

theorem frame20_merge (spB : BitVec 32) (wsPad wsBuf wsSv : Nat → BitVec 32)
    (hWrap : spB.toNat + 80 ≤ 2 ^ 32) :
    (P384Region.word spB 2 wsPad).asSep ⋆
      (fe12Sep (spB + 8#32) (wordsToFe12 wsBuf) ⋆
      (P384Region.word (spB + 56#32) 6 wsSv).asSep) =
      (P384Region.word spB 20 (fun i =>
        if i < 2 then wsPad i else if i < 14 then wsBuf (i - 2) else wsSv (i - 14))).asSep := by
  let wsM : Nat → BitVec 32 :=
    fun i => if i < 2 then wsPad i else if i < 14 then wsBuf (i - 2) else wsSv (i - 14)
  have hA : (P384Region.word spB 2 wsM).asSep = (P384Region.word spB 2 wsPad).asSep :=
    wordRegion_congr (fun i hi => by simp [wsM, hi])
  have hB : fe12Sep (spB + 8#32) (wordsToFe12 (fun i => wsM (2 + i))) =
      fe12Sep (spB + 8#32) (wordsToFe12 wsBuf) := by
    unfold fe12Sep
    exact wordRegion_congr (fun i hi => by
      simp [fe12Words, wordsToFe12, wsM, hi, show ¬(2 + i < 2) by omega, show 2 + i < 14 by omega])
  have hC : (P384Region.word (spB + 56#32) 6 (fun i => wsM (14 + i))).asSep =
      (P384Region.word (spB + 56#32) 6 wsSv).asSep :=
    wordRegion_congr (fun i _ => by
      simp [wsM, show ¬(14 + i < 2) by omega, show ¬(14 + i < 14) by omega])
  rw [frame20_split spB wsM hWrap, hA, hB, hC]

/-! ## 1. `add_raw` (`0x6009_0b06`, 80 B stack) -/

private noncomputable abbrev trAddRawPrologue : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090b06#32, 2, .ADDI .sp .sp (.int64 (-80))),
    (0x60090b08#32, 2, .SW .ra ⟨.sp, .int64 76⟩),
    (0x60090b0a#32, 2, .SW .s0 ⟨.sp, .int64 72⟩),
    (0x60090b0c#32, 2, .SW .s1 ⟨.sp, .int64 68⟩),
    (0x60090b0e#32, 2, .SW .s2 ⟨.sp, .int64 64⟩),
    (0x60090b10#32, 2, .SW .s3 ⟨.sp, .int64 60⟩),
    (0x60090b12#32, 2, .SW .s4 ⟨.sp, .int64 56⟩),
    (0x60090b14#32, 2, .ADD .s3 .x0 .a2),
    (0x60090b16#32, 2, .ADD .s4 .x0 .a1),
    (0x60090b18#32, 2, .ADD .s2 .x0 .a0),
    (0x60090b1a#32, 2, .ADDI .a0 .sp (.int64 8)),
    (0x60090b1c#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x60090b20#32, 2, .ADDI .a1 .x0 (.int64 0)),
    (0x60090b22#32, 2, .ADDI .s0 .sp (.int64 8)) ]

private noncomputable abbrev trAddRawInit : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090b2c#32, 2, .ADDI .s1 .x0 (.int64 0)),
    (0x60090b2e#32, 2, .ADDI .a1 .x0 (.int64 0)),
    (0x60090b30#32, 2, .ADDI .a0 .x0 (.int64 12)) ]

private noncomputable abbrev trAddRawAlu : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090b3c#32, 2, .ADDI .s4 .s4 (.int64 4)),
    (0x60090b3e#32, 2, .ADD .a2 .a2 .s1),
    (0x60090b40#32, 2, .ADDI .s3 .s3 (.int64 4)),
    (0x60090b42#32, 4, .SLTU .a4 .a2 .s1),
    (0x60090b46#32, 2, .ADD .a3 .a3 .a2),
    (0x60090b48#32, 2, .ADD .a1 .a1 .a4),
    (0x60090b4a#32, 4, .SLTU .s1 .a3 .a2) ]

private noncomputable abbrev trAddRawTail : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090b50#32, 2, .ADDI .s0 .s0 (.int64 4)),
    (0x60090b52#32, 2, .ADD .s1 .s1 .a1),
    (0x60090b54#32, 2, .ADDI .a0 .a0 (.int64 (-1))),
    (0x60090b56#32, 2, .ADDI .a1 .x0 (.int64 0)) ]

private noncomputable abbrev trAddRawCopy : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090b5a#32, 2, .ADDI .a1 .sp (.int64 8)),
    (0x60090b5c#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x60090b60#32, 2, .ADD .a0 .x0 .s2) ]

private noncomputable abbrev trAddRawEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090b6a#32, 4, .SW .s1 ⟨.s2, .int64 48⟩),
    (0x60090b6e#32, 2, .LW .ra ⟨.sp, .int64 76⟩),
    (0x60090b70#32, 2, .LW .s0 ⟨.sp, .int64 72⟩),
    (0x60090b72#32, 2, .LW .s1 ⟨.sp, .int64 68⟩),
    (0x60090b74#32, 2, .LW .s2 ⟨.sp, .int64 64⟩),
    (0x60090b76#32, 2, .LW .s3 ⟨.sp, .int64 60⟩),
    (0x60090b78#32, 2, .LW .s4 ⟨.sp, .int64 56⟩),
    (0x60090b7a#32, 2, .ADDI .sp .sp (.int64 80)) ]

private theorem chk_addRaw_pro : p384CheckTrace trAddRawPrologue := by decide +kernel
private theorem chk_addRaw_init : p384CheckTrace trAddRawInit := by decide +kernel
private theorem chk_addRaw_alu : p384CheckTrace trAddRawAlu := by decide +kernel
private theorem chk_addRaw_tail : p384CheckTrace trAddRawTail := by decide +kernel
private theorem chk_addRaw_copy : p384CheckTrace trAddRawCopy := by decide +kernel
private theorem chk_addRaw_epi : p384CheckTrace trAddRawEpi := by decide +kernel

private theorem add_raw_epilogue {st0 st4 : MachineState 32}
    {ra sp pOut cFinal s0v s3v s4v : BitVec 32}
    {wsOut wsSp wsBuf wSv : Nat → BitVec 32} {r1 r2 : P384Region} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 80 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 52 ≤ 2 ^ 32)
    (hWSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s4)
    (hWSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s3)
    (hWSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s2)
    (hWSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s1)
    (hWSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s0)
    (hWSv5 : wSv 5 = ra)
    (hPc4 : st4.pc = p384Pc64 0x60090b5a#32)
    (hCal4 : p384CalleeOfRf st4.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 80#32, s0 := s0v, s1 := cFinal, s2 := pOut, s3 := s3v, s4 := s4v })
    (hMem4 : st4.data.dmem =⋆
      (P384Region.word ((sp - 80#32) + 8#32) 12 wsBuf).asSep ⋆
      ((P384Region.word (sp - 80#32) 2 wsSp).asSep ⋆
      ((P384Region.word ((sp - 80#32) + 56#32) 6 wSv).asSep ⋆
      ((P384Region.word pOut 13 wsOut).asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ frame)))))) :
    ∃ n stF wsSp', P384SafeSteps n st4 stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 20 wsSp' ⋆
        (fe12Sep pOut (wordsToFe12 wsBuf) ⋆
        ((P384Region.word (pOut + 48#32) 1 (fun _ => cFinal)).asSep ⋆
        (r1.asSep ⋆ (r2.asSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 80#32
  have hSpB : spB + 80#32 = sp := BitVec.sub_add_cancel sp 80#32
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) hSpGe
  have hSpBWrap : spB.toNat + 80 ≤ 2 ^ 32 := by
    have hSub : spB.toNat = sp.toNat - 80 := bv32_sub_toNat hSpGe
    have := sp.isLt; omega
  have hBufWrap : (spB + 8#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd24 : (spB + 56#32) + 24#32 = sp := by
    rw [BitVec.add_assoc, show (56#32 : BitVec 32) + 24#32 = 80#32 from rfl, hSpB]
  have hSvSub56 : (spB + 56#32) + (-56#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]; simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSp4 : st4.data.regs.get .sp = spB := congrArg P384Callee.sp hCal4
  have hS2_4 : st4.data.regs.get .s2 = pOut := congrArg P384Callee.s2 hCal4
  obtain ⟨regs5, st5a, hP5a, hPc5a, hRegs5a, hOut5a, hMem5aEq⟩ :=
    p384Trace_pure_checkpoint chk_addRaw_copy hPc4
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (0#32 + st4.data.regs.X18, st4.data.regs.X2 + 8#32, 0#32 + 48#32,
        p384CalleeOfRf st4.data.regs) rfl
  obtain ⟨st5, hCallCp, hPc5, hRa5, hRegs5b, hDmem5b⟩ :=
    p384Step_call_at 0x60090b62#32 PC_MEMCPY 0 1280 hPc5a
  have hP5 := hP5a.trans hCallCp
  have hCal5 : p384CalleeOfRf st5.data.regs = p384CalleeOfRf st4.data.regs := by
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs5b)]
    have h : p384CalleeOfSym regs5 = p384CalleeOfRf st4.data.regs :=
      congrArg (fun x => x.2.2.2) hOut5a
    unfold p384CalleeOfSym at h
    unfold p384CalleeOfRf
    rw [hRegs5a .sp, hRegs5a .gp, hRegs5a .tp, hRegs5a .s0, hRegs5a .s1, hRegs5a .s2,
        hRegs5a .s3, hRegs5a .s4, hRegs5a .s5, hRegs5a .s6, hRegs5a .s7, hRegs5a .s8,
        hRegs5a .s9, hRegs5a .s10, hRegs5a .s11]
    exact h
  have hOutSplit : (P384Region.word pOut 13 wsOut).asSep =
      fe12Sep pOut (wordsToFe12 wsOut) ⋆
      (P384Region.word (pOut + 48#32) 1 (fun i => wsOut (12 + i))).asSep := by
    have h := wordRegion_split_add pOut 12 1 wsOut hOutWrap
    rw [show (12 + 1 : Nat) = 13 by decide] at h
    rw [h, wordRegion_eq_fe12Sep]
  rw [hOutSplit, wordRegion_eq_fe12Sep] at hMem4
  have hMem5 : st5.data.dmem =⋆ fe12Sep pOut (wordsToFe12 wsOut) ⋆
      (fe12Sep (spB + 8#32) (wordsToFe12 wsBuf) ⋆
      ((P384Region.word (pOut + 48#32) 1 (fun i => wsOut (12 + i))).asSep ⋆
      ((P384Region.word spB 2 wsSp).asSep ⋆
      ((P384Region.word (spB + 56#32) 6 wSv).asSep ⋆
      (r1.asSep ⋆ (r2.asSep ⋆ frame)))))) := by
    rw [hDmem5b, hMem5aEq]; fperm
  have hA0_5 : st5.data.regs.get .a0 = pOut := by
    have h := (hRegs5b .a0 (by decide)).trans ((hRegs5a .a0).trans (congrArg Prod.fst hOut5a))
    have hs2 : st4.data.regs.X18 = pOut := hS2_4
    simpa [hs2] using h
  have hA1_5 : st5.data.regs.get .a1 = spB + 8#32 := by
    have h := (hRegs5b .a1 (by decide)).trans
      ((hRegs5a .a1).trans (congrArg (fun x => x.2.1) hOut5a))
    have hsp : st4.data.regs.X2 = spB := hSp4
    simpa [hsp] using h
  have hA2_5 : st5.data.regs.get .a2 = 48#32 := by
    simpa using (hRegs5b .a2 (by decide)).trans ((hRegs5a .a2).trans
      (congrArg (fun x => x.2.2.1) hOut5a))
  obtain ⟨nCp, st6, hCp, hPc6, _, _, hAbi6, hMem6⟩ :=
    memcpy_fe12_spec hPc5 hRa5 (by decide) hA0_5 hA1_5 hA2_5 (by omega) hBufWrap hMem5
  have hCal6 : p384CalleeOfRf st6.data.regs = p384CalleeOfRf st4.data.regs :=
    (p384CalleeOfRf_eq_of_abi hAbi6).trans hCal5
  have hSp6 : st6.data.regs.get .sp = spB := (congrArg P384Callee.sp hCal6).trans hSp4
  have hS1_6 : st6.data.regs.get .s1 = cFinal := congrArg P384Callee.s1 (hCal6.trans hCal4)
  have hS2_6 : st6.data.regs.get .s2 = pOut := (congrArg P384Callee.s2 hCal6).trans hS2_4
  let frEpi : Mem 32 → Prop :=
    (P384Region.word spB 2 wsSp).asSep ⋆
    (fe12Sep (spB + 8#32) (wordsToFe12 wsBuf) ⋆
    (fe12Sep pOut (wordsToFe12 wsBuf) ⋆ (r1.asSep ⋆ (r2.asSep ⋆ frame))))
  have hMem6' : st6.data.dmem =⋆
      (P384Region.word (spB + 56#32) 6 wSv).asSep ⋆
      ((P384Region.word (pOut + 48#32) 1 (fun i => wsOut (12 + i))).asSep ⋆ frEpi) := by
    dsimp only [frEpi]; fperm
  let m6 : P384Mem := { P384Mem.empty with
    r0 := .word (spB + 56#32) 6 wSv,
    r1 := .word (pOut + 48#32) 1 (fun i => wsOut (12 + i)) }
  have hS2Ptr : pOut + 48#32 + (-48#32 : BitVec 32) = pOut := by rw [BitVec.add_assoc]; simp
  let cr6 := (((CryptoRegsV2.ofRegFile st6.data.regs).set .sp (.ptr 0 (spB + 56#32) (-56#32))).set
    .s2 (.ptr 1 (pOut + 48#32) (-48#32))).set .s1 (.val cFinal)
  have hM6 : (⟨0x60090b6a#32, cr6, m6⟩ : P384SymState).Matches frEpi st6 :=
    ⟨hPc6,
      p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_ofRegFile m6 st6.data.regs)
        .sp (.ptr 0 (spB + 56#32) (-56#32)) rfl (by rw [hSp6]; exact hSvSub56.symm))
        .s2 (.ptr 1 (pOut + 48#32) (-48#32)) rfl (by rw [hS2_6]; exact hS2Ptr.symm))
        .s1 (.val cFinal) trivial hS1_6,
      p384Mem2_matches
        (bv32_word_valid_of_off (off := 14) (n := 6) (m := 20) hSpBAl hSpBWrap (by decide))
        (bv32_word_valid_of_off (off := 12) (n := 1) (m := 13) hOutAl hOutWrap (by decide))
        hMem6'⟩
  obtain ⟨regs7, wSv7, wCar7, st7, hP7, hPc7, hAg7, hMem7, hOut7⟩ :=
    p384Trace_mem2_checkpoint chk_addRaw_epi hM6
      (fun regs _ fc => (fc 0, (regs.get .ra).eval, p384CalleeOfSym regs))
      (cFinal, wSv 5,
        { p384CalleeOfRf st6.data.regs with
          sp := (spB + 56#32) + 24#32,
          s0 := wSv 4, s1 := wSv 3, s2 := wSv 2, s3 := wSv 1, s4 := wSv 0 }) rfl
  have hCar0 : wCar7 0 = cFinal := congrArg Prod.fst hOut7
  have hRa7 : st7.data.regs.get .ra = ra :=
    ((hAg7 .ra).1.trans (congrArg (fun x => x.2.1) hOut7)).trans hWSv5
  have hCal7 : p384CalleeOfRf st7.data.regs = c0 := by
    have hS7 : p384CalleeOfSym regs7 =
        { p384CalleeOfRf st6.data.regs with
          sp := (spB + 56#32) + 24#32,
          s0 := wSv 4, s1 := wSv 3, s2 := wSv 2, s3 := wSv 1, s4 := wSv 0 } :=
      congrArg (fun x => x.2.2) hOut7
    rw [p384CalleeOfRf_eq_of_agree hAg7, hS7, hCal6, hCal4, hSvAdd24,
      hWSv4, hWSv3, hWSv2, hWSv1, hWSv0]
    dsimp only [c0, p384CalleeOfRf]; rw [hSp]
  have hRet := p384Step_ret_at 0x60090b7c#32 2 hPc7 hRa7 hRaAl
  rw [wordRegion_congr (base := pOut + 48#32) (n := 1) (ws2 := fun _ => cFinal) (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0, hCar0])] at hMem7
  let wsSp' : Nat → BitVec 32 :=
    fun i => if i < 2 then wsSp i else if i < 14 then wsBuf (i - 2) else wSv7 (i - 14)
  refine ⟨_, _, wsSp', ((hP5.trans hCp).trans hP7).trans hRet,
    rfl, hRa7, p384AbiPreserved_of_calleeEq hCal7, ?_⟩
  have hM7' : st7.data.dmem =⋆
      ((P384Region.word spB 2 wsSp).asSep ⋆
      (fe12Sep (spB + 8#32) (wordsToFe12 wsBuf) ⋆
      (P384Region.word (spB + 56#32) 6 wSv7).asSep)) ⋆
      (fe12Sep pOut (wordsToFe12 wsBuf) ⋆
      ((P384Region.word (pOut + 48#32) 1 (fun _ => cFinal)).asSep ⋆
      (r1.asSep ⋆ (r2.asSep ⋆ frame)))) := by dsimp only [frEpi] at hMem7; fperm
  rw [frame20_merge spB wsSp wsBuf wSv7 hSpBWrap] at hM7'
  unfold stackSep; rw [show BitVec.ofNat 32 (4 * 20) = 80#32 from rfl]; exact hM7'

private theorem add_raw_gen {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {a b : Fe12} {wsOut wsSp : Nat → BitVec 32} {r1 r2 : P384Region} {tA tB : Nat}
    {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_ADD_RAW)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 80 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 52 ≤ 2 ^ 32)
    (hR1V : r1.Valid) (hR2V : r2.Valid)
    (hTagA : ({ P384Mem.empty with r1 := r1, r2 := r2 }).get tA =
      some (.word pA 12 (fe12Words a)))
    (hTagB : ({ P384Mem.empty with r1 := r1, r2 := r2 }).get tB =
      some (.word pB 12 (fe12Words b)))
    (htA : tA = 1 ∨ tA = 2) (htB : tB = 1 ∨ tB = 2)
    (hMem : st0.data.dmem =⋆ stackSep sp 20 wsSp ⋆
      ((P384Region.word pOut 13 wsOut).asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 20 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (addRawSpec (fe12Val a) (fe12Val b)).1) ⋆
        ((P384Region.word (pOut + 48#32) 1
            (fun _ => BitVec.ofNat 32 (addRawSpec (fe12Val a) (fe12Val b)).2)).asSep ⋆
        (r1.asSep ⋆ (r2.asSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 80#32
  have hSpB : spB + 80#32 = sp := BitVec.sub_add_cancel sp 80#32
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) hSpGe
  have hSpBWrap : spB.toNat + 80 ≤ 2 ^ 32 := by
    have hSub : spB.toNat = sp.toNat - 80 := bv32_sub_toNat hSpGe
    have := sp.isLt; omega
  have hBufWrap : (spB + 8#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvValid : (P384Region.word (spB + 56#32) 6 (fun i => wsSp (14 + i))).Valid :=
    bv32_word_valid_of_off (off := 14) (n := 6) (m := 20) hSpBAl hSpBWrap (by decide)
  have hSvAdd24 : (spB + 56#32) + 24#32 = sp := by
    rw [BitVec.add_assoc, show (56#32 : BitVec 32) + 24#32 = 80#32 from rfl, hSpB]
  have hSvSub56 : (spB + 56#32) + (-56#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]; simp
  have hSvSub48 : (spB + 56#32) + (-48#32 : BitVec 32) = spB + 8#32 := by
    rw [BitVec.add_assoc]; rfl
  let c0 := p384CalleeOfRf st0.data.regs
  unfold stackSep at hMem
  rw [show BitVec.ofNat 32 (4 * 20) = 80#32 from rfl, frame20_split spB wsSp hSpBWrap] at hMem
  let frPro : Mem 32 → Prop :=
    (P384Region.word spB 2 wsSp).asSep ⋆
    (fe12Sep (spB + 8#32) (wordsToFe12 (fun i => wsSp (2 + i))) ⋆
    ((P384Region.word pOut 13 wsOut).asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ frame))))
  have hMem0 : st0.data.dmem =⋆
      (P384Region.word (spB + 56#32) 6 (fun i => wsSp (14 + i))).asSep ⋆ frPro := by
    dsimp only [frPro]; fperm
  let m0 : P384Mem := { P384Mem.empty with r0 := .word (spB + 56#32) 6 (fun i => wsSp (14 + i)) }
  let cr0 := ((((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB + 56#32) 24#32)).set
    .ra (.val ra)).set .a0 (.val pOut)).set .a1 (.val pA) |>.set .a2 (.val pB)
  have hM0 : (⟨PC_ADD_RAW, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc,
      p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 56#32) 24#32) rfl (by rw [hSp]; exact hSvAdd24.symm))
        .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0)
        .a1 (.val pA) trivial hA1) .a2 (.val pB) trivial hA2,
      p384Mem1_matches hSvValid hMem0⟩
  let spM56 : BitVec 32 := (spB + 56#32) + (-56#32 : BitVec 32)
  let spM48 : BitVec 32 := (spB + 56#32) + (-48#32 : BitVec 32)
  let c1Raw : P384Callee :=
    { c0 with sp := spM56, s0 := spM48, s2 := 0#32 + pOut, s3 := 0#32 + pB, s4 := 0#32 + pA }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_addRaw_pro hM0
      (fun regs w => (w 0, w 1, w 2, w 3, w 4, w 5, (regs.get .a0).eval, (regs.get .a1).eval,
        (regs.get .a2).eval, p384CalleeOfSym regs))
      (c0.s4, c0.s3, c0.s2, c0.s1, c0.s0, ra,
        (spB + 56#32) + (-48#32 : BitVec 32), 0#32 + 0#32, 0#32 + 48#32, c1Raw) rfl
  have hWSv0 : wSv 0 = c0.s4 := congrArg Prod.fst hOut1
  have hWSv1 : wSv 1 = c0.s3 := congrArg (fun x => x.2.1) hOut1
  have hWSv2 : wSv 2 = c0.s2 := congrArg (fun x => x.2.2.1) hOut1
  have hWSv3 : wSv 3 = c0.s1 := congrArg (fun x => x.2.2.2.1) hOut1
  have hWSv4 : wSv 4 = c0.s0 := congrArg (fun x => x.2.2.2.2.1) hOut1
  have hWSv5 : wSv 5 = ra := congrArg (fun x => x.2.2.2.2.2.1) hOut1
  have hA0_1a : (regs1.get .a0).eval = spB + 8#32 :=
    (congrArg (fun x => x.2.2.2.2.2.2.1) hOut1).trans hSvSub48
  have hA1_1a : (regs1.get .a1).eval = 0#32 := by
    simpa using congrArg (fun x => x.2.2.2.2.2.2.2.1) hOut1
  have hA2_1a : (regs1.get .a2).eval = 48#32 := by
    simpa using congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hOut1
  have hCal1Eq : p384CalleeOfSym regs1 = c1Raw := congrArg (fun x => x.2.2.2.2.2.2.2.2.2) hOut1
  obtain ⟨st1, hCallMs, hPc1, hRa1, hRegs1a, hDmem1a⟩ :=
    p384Step_call_at 0x60090b24#32 PC_MEMSET 0 1364 hPc1a
  have hP1 := hP1a.trans hCallMs
  have hMem1' : st1.data.dmem =⋆ fe12Sep (spB + 8#32) (wordsToFe12 (fun i => wsSp (2 + i))) ⋆
      ((P384Region.word spB 2 wsSp).asSep ⋆
      ((P384Region.word (spB + 56#32) 6 wSv).asSep ⋆
      ((P384Region.word pOut 13 wsOut).asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ frame))))) := by
    rw [hDmem1a]; dsimp only [frPro] at hMem1a; fperm
  obtain ⟨nMs, st2, hMs, hPc2, _, _, hAbi2, hMem2⟩ :=
    memset_fe12_zero_spec hPc1 hRa1 (by decide)
      ((hRegs1a .a0 (by decide)).trans ((hAg1 .a0).1.trans hA0_1a))
      ((hRegs1a .a1 (by decide)).trans ((hAg1 .a1).1.trans hA1_1a))
      ((hRegs1a .a2 (by decide)).trans ((hAg1 .a2).1.trans hA2_1a)) hBufWrap hMem1'
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := spB + 8#32, s2 := pOut, s3 := pB, s4 := pA } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2,
      p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1a),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1Eq]
    dsimp only [c1Raw, spM56, spM48]; rw [hSvSub56, hSvSub48]; simp
  obtain ⟨regs3, st3, hP3, hPc3, hRegs3, hOut3, hMem3Eq⟩ :=
    p384Trace_pure_checkpoint chk_addRaw_init hPc2
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
      (0#32 + 12#32, 0#32 + 0#32, { p384CalleeOfRf st2.data.regs with s1 := 0#32 + 0#32 }) rfl
  have hA0_3 : st3.data.regs.get .a0 = 12#32 := by
    simpa using (hRegs3 .a0).trans (congrArg Prod.fst hOut3)
  have hA1_3 : st3.data.regs.get .a1 = 0#32 := by
    simpa using (hRegs3 .a1).trans (congrArg (fun x => x.2.1) hOut3)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := spB + 8#32, s1 := 0#32, s2 := pOut, s3 := pB, s4 := pA } := by
    have h : p384CalleeOfSym regs3 = { p384CalleeOfRf st2.data.regs with s1 := 0#32 + 0#32 } :=
      congrArg (fun x => x.2.2) hOut3
    unfold p384CalleeOfSym at h
    unfold p384CalleeOfRf
    rw [hRegs3 .sp, hRegs3 .gp, hRegs3 .tp, hRegs3 .s0, hRegs3 .s1, hRegs3 .s2,
        hRegs3 .s3, hRegs3 .s4, hRegs3 .s5, hRegs3 .s6, hRegs3 .s7, hRegs3 .s8,
        hRegs3 .s9, hRegs3 .s10, hRegs3 .s11, h, hCal2]
    rfl
  have hBr0 := p384Step_beq_at 0x60090b32#32 2 .a0 .x0 40 hPc3
  rw [hA0_3, RegFile.get_x0] at hBr0
  dsimp only [show (12#32 == 0#32) = false by decide, ite_false] at hBr0
  let frameLoop : Mem 32 → Prop :=
    (P384Region.word spB 2 wsSp).asSep ⋆
    ((P384Region.word (spB + 56#32) 6 wSv).asSep ⋆
    ((P384Region.word pOut 13 wsOut).asSep ⋆ frame))
  let I : Nat → MachineState 32 → Prop := fun rem st =>
    rem ≤ 12 ∧
    st.pc = p384Pc64 (if rem = 0 then 0x60090b5a#32 else 0x60090b34#32) ∧
    p384CalleeOfRf st.data.regs =
      { c0 with
        sp := spB,
        s0 := (spB + 8#32) + BitVec.ofNat 32 (4 * (12 - rem)),
        s1 := st.data.regs.get .s1,
        s2 := pOut,
        s3 := pB + BitVec.ofNat 32 (4 * (12 - rem)),
        s4 := pA + BitVec.ofNat 32 (4 * (12 - rem)) } ∧
    st.data.regs.get .a0 = BitVec.ofNat 32 rem ∧
    st.data.regs.get .a1 = 0#32 ∧
    (st.data.regs.get .s1).toNat ≤ 1 ∧
    ∃ wsBuf : Nat → BitVec 32,
      limbsVal wsBuf (12 - rem) + (st.data.regs.get .s1).toNat * 2 ^ (32 * (12 - rem)) =
        limbsVal (fe12Words a) (12 - rem) + limbsVal (fe12Words b) (12 - rem) ∧
      st.data.dmem =⋆ (P384Region.word (spB + 8#32) 12 wsBuf).asSep ⋆
        (r1.asSep ⋆ (r2.asSep ⋆ frameLoop))
  have hInit : I 12 ⟨st3.data, p384Pc64 0x60090b34#32⟩ := by
    have hS1_3 : st3.data.regs.get .s1 = 0#32 := congrArg P384Callee.s1 hCal3
    refine ⟨Nat.le_refl 12, rfl, ?_, hA0_3, hA1_3, by rw [hS1_3]; decide,
      fe12Words ZERO_FE, by simp [hS1_3, limbsVal], ?_⟩
    · simpa [hS1_3] using hCal3
    · rw [hMem3Eq]; unfold fe12Sep at hMem2; dsimp only [frameLoop]; fperm
  have hLoopStep : ∀ k st, I (k + 1) st → ∃ steps st', P384SafeSteps steps st st' ∧ I k st' := by
    intro k st ⟨hLe, hPcK, hCalK, hA0K, hA1K, hCarryLe, wsBuf, hValK, hMemK⟩
    have hPcK' : st.pc = p384Pc64 0x60090b34#32 := by simpa using hPcK
    let idx := 12 - (k + 1)
    have hIdxLt : idx < 12 := by omega
    let cIn := st.data.regs.get .s1
    let offI : BitVec 32 := BitVec.ofNat 32 (4 * idx)
    let mK : P384Mem := { P384Mem.empty with
      r0 := .word (spB + 8#32) 12 wsBuf, r1 := r1, r2 := r2 }
    have hBaseA : pA = mK.baseOf tA := by
      rcases htA with rfl | rfl
      · exact (congrArg P384Region.base (Option.some.inj hTagA)).symm
      · exact (congrArg P384Region.base (Option.some.inj hTagA)).symm
    have hBaseB : pB = mK.baseOf tB := by
      rcases htB with rfl | rfl
      · exact (congrArg P384Region.base (Option.some.inj hTagB)).symm
      · exact (congrArg P384Region.base (Option.some.inj hTagB)).symm
    have hGetA : mK.get tA = some (.word pA 12 (fe12Words a)) := by
      rcases htA with rfl | rfl <;> simpa [mK, P384Mem.get] using hTagA
    have hGetB : mK.get tB = some (.word pB 12 (fe12Words b)) := by
      rcases htB with rfl | rfl <;> simpa [mK, P384Mem.get] using hTagB
    have hOffMod : (4 * idx) % 4294967296 = 4 * idx := Nat.mod_eq_of_lt (by omega)
    have hOffAl : (4 * idx) % 4 = 0 := by omega
    have hOffBnd : 4 * idx + 4 ≤ 48 := by omega
    have hOffDiv : (4 * idx) / 4 = idx := by omega
    let x := fe12Words a idx
    let y := fe12Words b idx
    let crK := (((((CryptoRegsV2.ofRegFile st.data.regs).set .s0 (.ptr 0 (spB + 8#32) offI)).set
      .s4 (.ptr tA pA offI)).set .s3 (.ptr tB pB offI)).set .a1 (.val 0#32)).set
      .a0 (.val (BitVec.ofNat 32 (k + 1)))
    have hMK : (⟨0x60090b34#32, crK, mK⟩ : P384SymState).Matches frameLoop st :=
      ⟨hPcK',
        p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mK st.data.regs)
          .s0 (.ptr 0 (spB + 8#32) offI) rfl (congrArg P384Callee.s0 hCalK))
          .s4 (.ptr tA pA offI) hBaseA (congrArg P384Callee.s4 hCalK))
          .s3 (.ptr tB pB offI) hBaseB (congrArg P384Callee.s3 hCalK))
          .a1 (.val 0#32) trivial hA1K) .a0 (.val (BitVec.ofNat 32 (k + 1))) trivial hA0K,
        p384Mem3_matches ⟨bv32_add_align4 hSpBAl (by decide) (by omega), hBufWrap⟩ hR1V hR2V hMemK⟩
    have hLw1 : p384SymStep ⟨0x60090b34#32, crK, mK⟩ =
        some ⟨0x60090b38#32, crK.set .a2 (.val x), mK⟩ := by
      rw [p384SymStep_at 0x60090b34#32 4 (.LW .a2 ⟨.s4, .int64 0⟩)]
      simp [crK, mK, offI, x, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        hGetA, hOffMod, hOffAl, hOffBnd, hOffDiv]
    obtain ⟨stL1, hPL1, hML1⟩ := p384SymStep_sound hMK hLw1
    have hLw2 : p384SymStep ⟨0x60090b38#32, crK.set .a2 (.val x), mK⟩ =
        some ⟨0x60090b3c#32, (crK.set .a2 (.val x)).set .a3 (.val y), mK⟩ := by
      rw [p384SymStep_at 0x60090b38#32 4 (.LW .a3 ⟨.s3, .int64 0⟩)]
      simp [crK, mK, offI, y, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        hGetB, hOffMod, hOffAl, hOffBnd, hOffDiv]
    obtain ⟨stL2, hPL2, hML2⟩ := p384SymStep_sound hML1 hLw2
    let s1 := x + cIn
    let c1 : BitVec 32 := if s1.ult cIn then 1#32 else 0#32
    let s2 := y + s1
    let c2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
    let cOut := c2 + (0#32 + c1)
    let crAOut := (0x60090b4e#32, mK, RVal.ptr 0 (spB + 8#32) offI, (RVal.val s2),
      RVal.val (0#32 + c1), RVal.val c2, RVal.val (BitVec.ofNat 32 (k + 1)),
      { p384CalleeOfRf st.data.regs with
        s0 := (spB + 8#32) + offI, s1 := c2, s3 := pB + (offI + 4#32), s4 := pA + (offI + 4#32) })
    obtain ⟨csA, stA, hPA, hMA, hOutA⟩ := p384Trace_checkpoint chk_addRaw_alu hML2
      (fun cs => (cs.pc, cs.mem, cs.regs.get .s0, cs.regs.get .a3, cs.regs.get .a1,
        cs.regs.get .s1, cs.regs.get .a0, p384CalleeOfSym cs.regs))
      crAOut rfl
    let wsBuf' : Nat → BitVec 32 := fun j => if j == idx then s2 else wsBuf j
    let mK' : P384Mem := { mK with r0 := .word (spB + 8#32) 12 wsBuf' }
    have hS0A : csA.regs.get .s0 = .ptr 0 (spB + 8#32) offI := congrArg (fun z => z.2.2.1) hOutA
    have hA3A : csA.regs.get .a3 = .val s2 := congrArg (fun z => z.2.2.2.1) hOutA
    have hA1A : csA.regs.get .a1 = .val (0#32 + c1) := congrArg (fun z => z.2.2.2.2.1) hOutA
    have hS1A : csA.regs.get .s1 = .val c2 := congrArg (fun z => z.2.2.2.2.2.1) hOutA
    have hA0A : csA.regs.get .a0 = .val (BitVec.ofNat 32 (k + 1)) :=
      congrArg (fun z => z.2.2.2.2.2.2.1) hOutA
    have hCalA : p384CalleeOfSym csA.regs =
        { p384CalleeOfRf st.data.regs with
          s0 := (spB + 8#32) + offI, s1 := c2,
          s3 := pB + (offI + 4#32), s4 := pA + (offI + 4#32) } :=
      congrArg (fun z => z.2.2.2.2.2.2.2) hOutA
    have hSw : p384SymStep csA = some ⟨0x60090b50#32, csA.regs, mK'⟩ := by
      rcases csA with ⟨pcA, regsA, memA⟩
      have h1 : pcA = 0x60090b4e#32 := congrArg Prod.fst hOutA
      have h2 : memA = mK := congrArg (fun z => z.2.1) hOutA
      subst h1; subst h2
      rw [p384SymStep_at 0x60090b4e#32 2 (.SW .a3 ⟨.s0, .int64 0⟩)]
      simp [hS0A, hA3A, mK, mK', offI, wsBuf', p384SymOp, p384SymAlu, p384SymMem,
        P384Mem.get, P384Mem.set, RVal.eval, hOffMod, hOffAl, hOffBnd, hOffDiv]
    obtain ⟨stW, hPW, hMW⟩ := p384SymStep_sound hMA hSw
    have hSub1 : BitVec.ofNat 32 (k + 1) + 4294967295#32 = BitVec.ofNat 32 k :=
      bv32_ofNat_sub_one (by omega)
    let crT1 := csA.regs.set .s0 (.ptr 0 (spB + 8#32) (offI + 4#32))
    let crT2 := crT1.set .s1 (.val cOut)
    let crT3 := crT2.set .a0 (.val (BitVec.ofNat 32 k))
    let crT4 := crT3.set .a1 (.val 0#32)
    have hT1 : p384SymStep ⟨0x60090b50#32, csA.regs, mK'⟩ = some ⟨0x60090b52#32, crT1, mK'⟩ := by
      rw [p384SymStep_at 0x60090b50#32 2 (.ADDI .s0 .s0 (.int64 4))]
      simp [p384SymOp, p384SymAlu, hS0A, crT1]
    obtain ⟨stT1, hPT1, hMT1⟩ := p384SymStep_sound hMW hT1
    have hT2 : p384SymStep ⟨0x60090b52#32, crT1, mK'⟩ = some ⟨0x60090b54#32, crT2, mK'⟩ := by
      rw [p384SymStep_at 0x60090b52#32 2 (.ADD .s1 .s1 .a1)]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hS1A, hA1A, crT1, crT2, cOut]
    obtain ⟨stT2, hPT2, hMT2⟩ := p384SymStep_sound hMT1 hT2
    have hT3 : p384SymStep ⟨0x60090b54#32, crT2, mK'⟩ = some ⟨0x60090b56#32, crT3, mK'⟩ := by
      rw [p384SymStep_at 0x60090b54#32 2 (.ADDI .a0 .a0 (.int64 (-1)))]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hA0A, hSub1, crT1, crT2, crT3]
    obtain ⟨stT3, hPT3, hMT3⟩ := p384SymStep_sound hMT2 hT3
    have hT4 : p384SymStep ⟨0x60090b56#32, crT3, mK'⟩ = some ⟨0x60090b58#32, crT4, mK'⟩ := by
      rw [p384SymStep_at 0x60090b56#32 2 (.ADDI .a1 .x0 (.int64 0))]
      have hX0 : crT3.get .x0 = .val 0#32 := rfl
      simp [p384SymOp, p384SymAlu, hX0, crT4]
    obtain ⟨stE, hPT4, hME⟩ := p384SymStep_sound hMT3 hT4
    have hA0E : stE.data.regs.get .a0 = BitVec.ofNat 32 k := by
      have h := (hME.2.1 .a0).1
      simpa [crT4, crT3, CryptoRegsV2.get_set, RVal.eval] using h
    have hA1E : stE.data.regs.get .a1 = 0#32 := by
      have h := (hME.2.1 .a1).1
      simpa [crT4, CryptoRegsV2.get_set, RVal.eval] using h
    have hS1E : stE.data.regs.get .s1 = cOut := by
      have h := (hME.2.1 .s1).1
      simpa [crT4, crT3, crT2, CryptoRegsV2.get_set, RVal.eval] using h
    have hBrE := p384Step_bne_at 0x60090b58#32 2 .a0 .x0 (-36) hME.1
    rw [hA0E, RegFile.get_x0, bv32_ofNat_ne_zero_iff (by omega)] at hBrE
    have hNextPc : (if (k != 0) = true then 0x60090b58#32 + (-36 : Int64).toBitVec.setWidth 32
        else 0x60090b58#32 + BitVec.ofNat 32 2) =
        (if k = 0 then 0x60090b5a#32 else 0x60090b34#32) := by
      by_cases hk0 : k = 0 <;> simp [hk0]
    rw [hNextPc] at hBrE
    obtain ⟨hCoutLe, hStepArith⟩ := bv32_add_carry_step x y cIn hCarryLe
    have hIdx1 : 12 - k = idx + 1 := by omega
    have hAdd4 : offI + 4#32 = BitVec.ofNat 32 (4 * (idx + 1)) := bv32_ofNat_add_four
    have hCalE : p384CalleeOfRf stE.data.regs =
        { c0 with
        sp := spB,
          s0 := (spB + 8#32) + BitVec.ofNat 32 (4 * (12 - k)),
          s1 := cOut, s2 := pOut,
          s3 := pB + BitVec.ofNat 32 (4 * (12 - k)),
          s4 := pA + BitVec.ofNat 32 (4 * (12 - k)) } := by
      rw [p384CalleeOfRf_eq_of_agree hME.2.1]
      have hS0E : (crT4.get .s0).eval = (spB + 8#32) + BitVec.ofNat 32 (4 * (12 - k)) := by
        simp [crT4, crT3, crT2, crT1, CryptoRegsV2.get_set, RVal.eval, hAdd4, hIdx1]
      have hS1E' : (crT4.get .s1).eval = cOut := by
        simp [crT4, crT3, crT2, CryptoRegsV2.get_set, RVal.eval]
      have hOther : ∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .a0 → r ≠ .a1 →
          (crT4.get r).eval = (csA.regs.get r).eval := fun r h1 h2 h3 h4 => by
        simp [crT4, crT3, crT2, crT1, CryptoRegsV2.get_set, Ne.symm h1, Ne.symm h2, Ne.symm h3,
          Ne.symm h4]
      unfold p384CalleeOfSym
      rw [hOther .sp (by decide) (by decide) (by decide) (by decide),
          hOther .gp (by decide) (by decide) (by decide) (by decide),
          hOther .tp (by decide) (by decide) (by decide) (by decide), hS0E, hS1E',
          hOther .s2 (by decide) (by decide) (by decide) (by decide),
          hOther .s3 (by decide) (by decide) (by decide) (by decide),
          hOther .s4 (by decide) (by decide) (by decide) (by decide),
          hOther .s5 (by decide) (by decide) (by decide) (by decide),
          hOther .s6 (by decide) (by decide) (by decide) (by decide),
          hOther .s7 (by decide) (by decide) (by decide) (by decide),
          hOther .s8 (by decide) (by decide) (by decide) (by decide),
          hOther .s9 (by decide) (by decide) (by decide) (by decide),
          hOther .s10 (by decide) (by decide) (by decide) (by decide),
          hOther .s11 (by decide) (by decide) (by decide) (by decide)]
      have hC : p384CalleeOfSym csA.regs =
          { c0 with
            sp := spB, s0 := (spB + 8#32) + offI, s1 := c2, s2 := pOut,
            s3 := pB + BitVec.ofNat 32 (4 * (12 - k)),
            s4 := pA + BitVec.ofNat 32 (4 * (12 - k)) } := by
        rw [hCalA, hCalK, hAdd4, hIdx1]
      change { p384CalleeOfSym csA.regs with
        s0 := (spB + 8#32) + BitVec.ofNat 32 (4 * (12 - k)), s1 := cOut } = _
      rw [hC]
    refine ⟨1 + 1 + 7 + 1 + 1 + 1 + 1 + 1 + 1, _,
      (((((((hPL1.trans hPL2).trans hPA).trans hPW).trans hPT1).trans hPT2).trans hPT3).trans
        hPT4).trans hBrE,
      by omega, rfl, by rw [hS1E]; exact hCalE, hA0E, hA1E, by rw [hS1E]; exact hCoutLe,
      wsBuf', ?_, p384Mem3_unmatch hME.2.2⟩
    rw [hIdx1, hS1E]
    have hPrevEq : limbsVal wsBuf' idx = limbsVal wsBuf idx :=
      limbsVal_congr (fun j hj => by simp [wsBuf', Nat.ne_of_lt hj])
    have hCurEq : wsBuf' idx = s2 := by simp [wsBuf']
    simp only [limbsVal, hPrevEq, hCurEq]
    have hPow : 2 ^ (32 * (idx + 1)) = 2 ^ 32 * 2 ^ (32 * idx) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hPow, ← Nat.mul_assoc]
    have hM : s2.toNat * 2 ^ (32 * idx) + (cOut.toNat * 2 ^ 32) * 2 ^ (32 * idx) =
        (fe12Words a idx).toNat * 2 ^ (32 * idx) + (fe12Words b idx).toNat * 2 ^ (32 * idx) +
        cIn.toNat * 2 ^ (32 * idx) := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact congrArg (· * 2 ^ (32 * idx)) hStepArith
    have hValK' : limbsVal wsBuf idx + cIn.toNat * 2 ^ (32 * idx) =
        limbsVal (fe12Words a) idx + limbsVal (fe12Words b) idx := hValK
    omega
  obtain ⟨nLoop, st4, hLoop, ⟨_, hPc4, hCal4, _, _, _, wsBuf, hVal4, hMem4⟩⟩ :=
    p384Loop_ind I hLoopStep 12 _ hInit
  simp only [↓reduceIte, Nat.sub_zero] at hPc4 hVal4
  let cFinal := st4.data.regs.get .s1
  have hOutEq : wordsToFe12 wsBuf = fe12OfNat (addRawSpec (fe12Val a) (fe12Val b)).1 ∧
      cFinal = BitVec.ofNat 32 (addRawSpec (fe12Val a) (fe12Val b)).2 := by
    have hFeW : limbsVal wsBuf 12 = fe12Val (wordsToFe12 wsBuf) := by
      unfold fe12Val; exact limbsVal_congr (fun i hi => by simp [wordsToFe12, hi])
    rw [hFeW] at hVal4
    have hLt := fe12Val_lt (wordsToFe12 wsBuf)
    have hSum : fe12Val (wordsToFe12 wsBuf) + cFinal.toNat * R384 = fe12Val a + fe12Val b := hVal4
    have hMod : (fe12Val a + fe12Val b) % R384 = fe12Val (wordsToFe12 wsBuf) := by
      rw [← hSum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLt]
    have hDiv : (fe12Val a + fe12Val b) / R384 = cFinal.toNat := by
      rw [← hSum, Nat.add_mul_div_right _ _ R384_pos, Nat.div_eq_of_lt hLt, Nat.zero_add]
    refine ⟨fe12Val_injective (by
        dsimp only [addRawSpec]
        rw [fe12Val_fe12OfNat_of_lt (Nat.mod_lt _ R384_pos), hMod]),
      BitVec.eq_of_toNat_eq (by dsimp only [addRawSpec]; rw [hDiv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt cFinal.isLt])⟩
  obtain ⟨nEpi, st7, wsSp', hEpi, hPc7, hRa7, hAbi7, hMem7⟩ :=
    add_raw_epilogue (st0 := st0) (st4 := st4) (ra := ra) (sp := sp) (pOut := pOut)
      (cFinal := cFinal) (wsOut := wsOut) (wsSp := wsSp) (wsBuf := wsBuf) (wSv := wSv)
      (r1 := r1) (r2 := r2) (frame := frame)
      hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hWSv0 hWSv1 hWSv2 hWSv3 hWSv4 hWSv5
      hPc4 hCal4 (by dsimp only [frameLoop] at hMem4; fperm)
  rw [hOutEq.1, hOutEq.2] at hMem7
  exact ⟨_, st7, wsSp', ((((hP1.trans hMs).trans hP3).trans hBr0).trans hLoop).trans hEpi,
    hPc7, hRa7, hAbi7, hMem7⟩

/-- Exact RV32IMAC lifting of `add_raw(out, a, b)` (`0x6009_0b06`, 80 B stack) for disjoint
`a` and `b`. -/
theorem add_raw_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {a b : Fe12} {wsOut wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_ADD_RAW)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 80 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 52 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 20 wsSp ⋆
      ((P384Region.word pOut 13 wsOut).asSep ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 20 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (addRawSpec (fe12Val a) (fe12Val b)).1) ⋆
        ((P384Region.word (pOut + 48#32) 1
            (fun _ => BitVec.ofNat 32 (addRawSpec (fe12Val a) (fe12Val b)).2)).asSep ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))) :=
  add_raw_gen (r1 := .word pA 12 (fe12Words a)) (r2 := .word pB 12 (fe12Words b))
    (tA := 1) (tB := 2) hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutAl hOutWrap
    ⟨hAAl, hAWrap⟩ ⟨hBAl, hBWrap⟩ rfl rfl (Or.inl rfl) (Or.inr rfl) hMem

/-- Exact RV32IMAC lifting of `add_raw(out, a, a)` (`0x6009_0b06`, 80 B stack) for aliased
inputs. -/
theorem add_raw_self_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32}
    {a : Fe12} {wsOut wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_ADD_RAW)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 80 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pA)
    (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 52 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 20 wsSp ⋆
      ((P384Region.word pOut 13 wsOut).asSep ⋆ (fe12Sep pA a ⋆ frame))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 20 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (addRawSpec (fe12Val a) (fe12Val a)).1) ⋆
        ((P384Region.word (pOut + 48#32) 1
            (fun _ => BitVec.ofNat 32 (addRawSpec (fe12Val a) (fe12Val a)).2)).asSep ⋆
        (fe12Sep pA a ⋆ frame))) := by
  have hMem' : st0.data.dmem =⋆ stackSep sp 20 wsSp ⋆
      ((P384Region.word pOut 13 wsOut).asSep ⋆
      (fe12Sep pA a ⋆ (P384Region.empty.asSep ⋆ frame))) := by
    change _ =⋆ _ ⋆ (_ ⋆ (_ ⋆ (Std.ExtHashMap.emp ⋆ _)))
    rw [Std.ExtHashMap.emp_sep]; exact hMem
  obtain ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    add_raw_gen (r1 := .word pA 12 (fe12Words a)) (r2 := .empty)
      (tA := 1) (tB := 1) hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutAl hOutWrap
      ⟨hAAl, hAWrap⟩ trivial rfl rfl (Or.inl rfl) (Or.inl rfl) hMem'
  refine ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, ?_⟩
  change _ =⋆ _ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (Std.ExtHashMap.emp ⋆ _)))) at hMem1
  rw [Std.ExtHashMap.emp_sep] at hMem1
  exact hMem1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
