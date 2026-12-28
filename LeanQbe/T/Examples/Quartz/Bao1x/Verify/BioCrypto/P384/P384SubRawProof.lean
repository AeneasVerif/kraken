/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384RawArithProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `sub_raw` (`P384SubRawProof`)

Exact machine-code lifting of `sub_raw` (`0x6009_0b96`, 80 B stack) directly over `P384SafeSteps`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

private theorem bv32_sub_borrow_step (x y br : BitVec 32) (hbr : br.toNat ≤ 1) :
    let y1 := y + br
    let b1 : BitVec 32 := if y1.ult br then 1#32 else 0#32
    let b2 : BitVec 32 := if x.ult y1 then 1#32 else 0#32
    let d := x - y1
    let s1 : BitVec 32 := if (0#32 : BitVec 32).ult (0#32 + b1) then 1#32 else 0#32
    let bout := s1 ||| b2
    bout.toNat ≤ 1 ∧ d.toNat + y.toNat + br.toNat = x.toNat + bout.toNat * 2 ^ 32 := by
  intro y1 b1 b2 d s1 bout
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have hy1 : y1.toNat = (y.toNat + br.toNat) % 2 ^ 32 := BitVec.toNat_add y br
  have hd : d.toNat = (2 ^ 32 - y1.toNat + x.toNat) % 2 ^ 32 := by
    dsimp only [d]; rw [BitVec.toNat_sub]
  by_cases h1 : y.toNat + br.toNat < 2 ^ 32
  · have hy1' : y1.toNat = y.toNat + br.toNat := by rw [hy1, Nat.mod_eq_of_lt h1]
    have hb1 : b1 = 0#32 := by
      simp only [b1, BitVec.ult, hy1', show ¬(y.toNat + br.toNat < br.toNat) by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
    have hs1 : s1 = 0#32 := by simp [s1, hb1, BitVec.ult]
    have hbout : bout = b2 := by simp [bout, hs1]
    rw [hbout]
    by_cases h2 : x.toNat < y1.toNat
    · have hb2 : b2 = 1#32 := by simp [b2, BitVec.ult, h2]
      have hd' : d.toNat = 2 ^ 32 - y1.toNat + x.toNat := by
        rw [hd, Nat.mod_eq_of_lt (by omega)]
      rw [hb2, hd']; simp only [BitVec.toNat_ofNat]; omega
    · have hb2 : b2 = 0#32 := by simp [b2, BitVec.ult, h2]
      have hd' : d.toNat = x.toNat - y1.toNat := by
        rw [hd, show 2 ^ 32 - y1.toNat + x.toNat = (x.toNat - y1.toNat) + 2 ^ 32 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hb2, hd']; simp only [BitVec.toNat_ofNat]; omega
  · have hy1' : y1.toNat = 0 := by rw [hy1, show y.toNat + br.toNat = 2 ^ 32 by omega]
    have hy1z : y1 = 0#32 := BitVec.eq_of_toNat_eq hy1'
    have hb1 : b1 = 1#32 := by
      simp only [b1, BitVec.ult, hy1', show 0 < br.toNat by omega, decide_true, ↓reduceIte]
    have hb2 : b2 = 0#32 := by simp [b2, BitVec.ult, hy1']
    have hs1 : s1 = 1#32 := by simp [s1, hb1, BitVec.ult]
    have hbout : bout = 1#32 := by simp [bout, hs1, hb2]
    have hd' : d.toNat = x.toNat := by simp [d, hy1z]
    rw [hbout, hd']; simp only [BitVec.toNat_ofNat]; omega


/-! ## 2. `sub_raw` (`0x6009_0b96`, 80 B stack) -/

private noncomputable abbrev trSubRawPrologue : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090b96#32, 2, .ADDI .sp .sp (.int64 (-80))),
    (0x60090b98#32, 2, .SW .ra ⟨.sp, .int64 76⟩),
    (0x60090b9a#32, 2, .SW .s0 ⟨.sp, .int64 72⟩),
    (0x60090b9c#32, 2, .SW .s1 ⟨.sp, .int64 68⟩),
    (0x60090b9e#32, 2, .SW .s2 ⟨.sp, .int64 64⟩),
    (0x60090ba0#32, 2, .SW .s3 ⟨.sp, .int64 60⟩),
    (0x60090ba2#32, 2, .SW .s4 ⟨.sp, .int64 56⟩),
    (0x60090ba4#32, 2, .ADD .s3 .x0 .a2),
    (0x60090ba6#32, 2, .ADD .s4 .x0 .a1),
    (0x60090ba8#32, 2, .ADD .s2 .x0 .a0),
    (0x60090baa#32, 2, .ADDI .a0 .sp (.int64 8)),
    (0x60090bac#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x60090bb0#32, 2, .ADDI .a1 .x0 (.int64 0)),
    (0x60090bb2#32, 2, .ADDI .s1 .sp (.int64 8)) ]

private noncomputable abbrev trSubRawInit : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090bbc#32, 2, .ADDI .s0 .x0 (.int64 0)),
    (0x60090bbe#32, 2, .ADDI .a1 .x0 (.int64 0)),
    (0x60090bc0#32, 2, .ADDI .a0 .x0 (.int64 12)) ]

private noncomputable abbrev trSubRawAlu : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090bcc#32, 2, .ADD .a2 .a2 .s0),
    (0x60090bce#32, 4, .SLTU .a4 .a2 .s0),
    (0x60090bd2#32, 4, .SLTU .a5 .a3 .a2),
    (0x60090bd6#32, 2, .SUB .a3 .a3 .a2),
    (0x60090bd8#32, 2, .ADDI .s4 .s4 (.int64 4)),
    (0x60090bda#32, 2, .ADDI .s3 .s3 (.int64 4)),
    (0x60090bdc#32, 2, .ADD .a1 .a1 .a4) ]

private noncomputable abbrev trSubRawCopy : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090bee#32, 2, .ADDI .a1 .sp (.int64 8)),
    (0x60090bf0#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x60090bf4#32, 2, .ADD .a0 .x0 .s2) ]

private noncomputable abbrev trSubRawEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090bfe#32, 4, .SW .s0 ⟨.s2, .int64 48⟩),
    (0x60090c02#32, 2, .LW .ra ⟨.sp, .int64 76⟩),
    (0x60090c04#32, 2, .LW .s0 ⟨.sp, .int64 72⟩),
    (0x60090c06#32, 2, .LW .s1 ⟨.sp, .int64 68⟩),
    (0x60090c08#32, 2, .LW .s2 ⟨.sp, .int64 64⟩),
    (0x60090c0a#32, 2, .LW .s3 ⟨.sp, .int64 60⟩),
    (0x60090c0c#32, 2, .LW .s4 ⟨.sp, .int64 56⟩),
    (0x60090c0e#32, 2, .ADDI .sp .sp (.int64 80)) ]

private theorem chk_subRaw_pro : p384CheckTrace trSubRawPrologue := by decide +kernel
private theorem chk_subRaw_init : p384CheckTrace trSubRawInit := by decide +kernel
private theorem chk_subRaw_alu : p384CheckTrace trSubRawAlu := by decide +kernel
private theorem chk_subRaw_copy : p384CheckTrace trSubRawCopy := by decide +kernel
private theorem chk_subRaw_epi : p384CheckTrace trSubRawEpi := by decide +kernel

private theorem sub_raw_epilogue {st0 st4 : MachineState 32}
    {ra sp pOut bFinal s1v s3v s4v : BitVec 32}
    {a b : Fe12} {pA pB : BitVec 32} {wsOut wsSp wsBuf wSv : Nat → BitVec 32}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 80 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 52 ≤ 2 ^ 32)
    (hWSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s4)
    (hWSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s3)
    (hWSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s2)
    (hWSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s1)
    (hWSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s0)
    (hWSv5 : wSv 5 = ra)
    (hPc4 : st4.pc = p384Pc64 0x60090bee#32)
    (hCal4 : p384CalleeOfRf st4.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 80#32, s0 := bFinal, s1 := s1v, s2 := pOut, s3 := s3v, s4 := s4v })
    (hMem4 : st4.data.dmem =⋆
      (P384Region.word ((sp - 80#32) + 8#32) 12 wsBuf).asSep ⋆
      ((P384Region.word (sp - 80#32) 2 wsSp).asSep ⋆
      ((P384Region.word ((sp - 80#32) + 56#32) 6 wSv).asSep ⋆
      ((P384Region.word pOut 13 wsOut).asSep ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))))) :
    ∃ n stF wsSp', P384SafeSteps n st4 stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 20 wsSp' ⋆
        (fe12Sep pOut (wordsToFe12 wsBuf) ⋆
        ((P384Region.word (pOut + 48#32) 1 (fun _ => bFinal)).asSep ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))) := by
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
    p384Trace_pure_checkpoint chk_subRaw_copy hPc4
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (0#32 + st4.data.regs.X18, st4.data.regs.X2 + 8#32, 0#32 + 48#32,
        p384CalleeOfRf st4.data.regs) rfl
  obtain ⟨st5, hCallCp, hPc5, hRa5, hRegs5b, hDmem5b⟩ :=
    p384Step_call_at 0x60090bf6#32 PC_MEMCPY 0 1132 hPc5a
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
      (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))))) := by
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
  have hS0_6 : st6.data.regs.get .s0 = bFinal := congrArg P384Callee.s0 (hCal6.trans hCal4)
  have hS2_6 : st6.data.regs.get .s2 = pOut := (congrArg P384Callee.s2 hCal6).trans hS2_4
  let frEpi : Mem 32 → Prop :=
    (P384Region.word spB 2 wsSp).asSep ⋆
    (fe12Sep (spB + 8#32) (wordsToFe12 wsBuf) ⋆
    (fe12Sep pOut (wordsToFe12 wsBuf) ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame))))
  have hMem6' : st6.data.dmem =⋆
      (P384Region.word (spB + 56#32) 6 wSv).asSep ⋆
      ((P384Region.word (pOut + 48#32) 1 (fun i => wsOut (12 + i))).asSep ⋆ frEpi) := by
    dsimp only [frEpi]; fperm
  let m6 : P384Mem := { P384Mem.empty with
    r0 := .word (spB + 56#32) 6 wSv,
    r1 := .word (pOut + 48#32) 1 (fun i => wsOut (12 + i)) }
  have hS2Ptr : pOut + 48#32 + (-48#32 : BitVec 32) = pOut := by rw [BitVec.add_assoc]; simp
  let cr6 := (((CryptoRegsV2.ofRegFile st6.data.regs).set .sp (.ptr 0 (spB + 56#32) (-56#32))).set
    .s2 (.ptr 1 (pOut + 48#32) (-48#32))).set .s0 (.val bFinal)
  have hM6 : (⟨0x60090bfe#32, cr6, m6⟩ : P384SymState).Matches frEpi st6 :=
    ⟨hPc6,
      p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_ofRegFile m6 st6.data.regs)
        .sp (.ptr 0 (spB + 56#32) (-56#32)) rfl (by rw [hSp6]; exact hSvSub56.symm))
        .s2 (.ptr 1 (pOut + 48#32) (-48#32)) rfl (by rw [hS2_6]; exact hS2Ptr.symm))
        .s0 (.val bFinal) trivial hS0_6,
      p384Mem2_matches
        (bv32_word_valid_of_off (off := 14) (n := 6) (m := 20) hSpBAl hSpBWrap (by decide))
        (bv32_word_valid_of_off (off := 12) (n := 1) (m := 13) hOutAl hOutWrap (by decide))
        hMem6'⟩
  obtain ⟨regs7, wSv7, wBor7, st7, hP7, hPc7, hAg7, hMem7, hOut7⟩ :=
    p384Trace_mem2_checkpoint chk_subRaw_epi hM6
      (fun regs _ fc => (fc 0, (regs.get .ra).eval, p384CalleeOfSym regs))
      (bFinal, wSv 5,
        { p384CalleeOfRf st6.data.regs with
          sp := (spB + 56#32) + 24#32,
          s0 := wSv 4, s1 := wSv 3, s2 := wSv 2, s3 := wSv 1, s4 := wSv 0 }) rfl
  have hBor0 : wBor7 0 = bFinal := congrArg Prod.fst hOut7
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
  have hRet := p384Step_ret_at 0x60090c10#32 2 hPc7 hRa7 hRaAl
  rw [wordRegion_congr (base := pOut + 48#32) (n := 1) (ws2 := fun _ => bFinal) (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0, hBor0])] at hMem7
  let wsSp' : Nat → BitVec 32 :=
    fun i => if i < 2 then wsSp i else if i < 14 then wsBuf (i - 2) else wSv7 (i - 14)
  refine ⟨_, _, wsSp', ((hP5.trans hCp).trans hP7).trans hRet,
    rfl, hRa7, p384AbiPreserved_of_calleeEq hCal7, ?_⟩
  have hM7' : st7.data.dmem =⋆
      ((P384Region.word spB 2 wsSp).asSep ⋆
      (fe12Sep (spB + 8#32) (wordsToFe12 wsBuf) ⋆
      (P384Region.word (spB + 56#32) 6 wSv7).asSep)) ⋆
      (fe12Sep pOut (wordsToFe12 wsBuf) ⋆
      ((P384Region.word (pOut + 48#32) 1 (fun _ => bFinal)).asSep ⋆
      (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))) := by dsimp only [frEpi] at hMem7; fperm
  rw [frame20_merge spB wsSp wsBuf wSv7 hSpBWrap] at hM7'
  unfold stackSep; rw [show BitVec.ofNat 32 (4 * 20) = 80#32 from rfl]; exact hM7'

/-- Exact RV32IMAC lifting of `sub_raw(out, a, b)` (`0x6009_0b96`, 80 B stack). -/
theorem sub_raw_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {a b : Fe12} {wsOut wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_SUB_RAW)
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
        (fe12Sep pOut (fe12OfNat (subRawSpec (fe12Val a) (fe12Val b)).1) ⋆
        ((P384Region.word (pOut + 48#32) 1
            (fun _ => BitVec.ofNat 32 (subRawSpec (fe12Val a) (fe12Val b)).2)).asSep ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))) := by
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
    ((P384Region.word pOut 13 wsOut).asSep ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame))))
  have hMem0 : st0.data.dmem =⋆
      (P384Region.word (spB + 56#32) 6 (fun i => wsSp (14 + i))).asSep ⋆ frPro := by
    dsimp only [frPro]; fperm
  let m0 : P384Mem := { P384Mem.empty with r0 := .word (spB + 56#32) 6 (fun i => wsSp (14 + i)) }
  let cr0 := ((((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB + 56#32) 24#32)).set
    .ra (.val ra)).set .a0 (.val pOut)).set .a1 (.val pA) |>.set .a2 (.val pB)
  have hM0 : (⟨PC_SUB_RAW, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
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
    { c0 with sp := spM56, s1 := spM48, s2 := 0#32 + pOut, s3 := 0#32 + pB, s4 := 0#32 + pA }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_subRaw_pro hM0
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
    p384Step_call_at 0x60090bb4#32 PC_MEMSET 0 1220 hPc1a
  have hP1 := hP1a.trans hCallMs
  have hMem1' : st1.data.dmem =⋆ fe12Sep (spB + 8#32) (wordsToFe12 (fun i => wsSp (2 + i))) ⋆
      ((P384Region.word spB 2 wsSp).asSep ⋆
      ((P384Region.word (spB + 56#32) 6 wSv).asSep ⋆
      ((P384Region.word pOut 13 wsOut).asSep ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame))))) := by
    rw [hDmem1a]; dsimp only [frPro] at hMem1a; fperm
  obtain ⟨nMs, st2, hMs, hPc2, _, _, hAbi2, hMem2⟩ :=
    memset_fe12_zero_spec hPc1 hRa1 (by decide)
      ((hRegs1a .a0 (by decide)).trans ((hAg1 .a0).1.trans hA0_1a))
      ((hRegs1a .a1 (by decide)).trans ((hAg1 .a1).1.trans hA1_1a))
      ((hRegs1a .a2 (by decide)).trans ((hAg1 .a2).1.trans hA2_1a)) hBufWrap hMem1'
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s1 := spB + 8#32, s2 := pOut, s3 := pB, s4 := pA } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2,
      p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1a),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1Eq]
    dsimp only [c1Raw, spM56, spM48]; rw [hSvSub56, hSvSub48]; simp
  obtain ⟨regs3, st3, hP3, hPc3, hRegs3, hOut3, hMem3Eq⟩ :=
    p384Trace_pure_checkpoint chk_subRaw_init hPc2
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
      (0#32 + 12#32, 0#32 + 0#32, { p384CalleeOfRf st2.data.regs with s0 := 0#32 + 0#32 }) rfl
  have hA0_3 : st3.data.regs.get .a0 = 12#32 := by
    simpa using (hRegs3 .a0).trans (congrArg Prod.fst hOut3)
  have hA1_3 : st3.data.regs.get .a1 = 0#32 := by
    simpa using (hRegs3 .a1).trans (congrArg (fun x => x.2.1) hOut3)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := 0#32, s1 := spB + 8#32, s2 := pOut, s3 := pB, s4 := pA } := by
    have h : p384CalleeOfSym regs3 = { p384CalleeOfRf st2.data.regs with s0 := 0#32 + 0#32 } :=
      congrArg (fun x => x.2.2) hOut3
    unfold p384CalleeOfSym at h
    unfold p384CalleeOfRf
    rw [hRegs3 .sp, hRegs3 .gp, hRegs3 .tp, hRegs3 .s0, hRegs3 .s1, hRegs3 .s2,
        hRegs3 .s3, hRegs3 .s4, hRegs3 .s5, hRegs3 .s6, hRegs3 .s7, hRegs3 .s8,
        hRegs3 .s9, hRegs3 .s10, hRegs3 .s11, h, hCal2]
    rfl
  have hBr0 := p384Step_beq_at 0x60090bc2#32 2 .a0 .x0 44 hPc3
  rw [hA0_3, RegFile.get_x0] at hBr0
  dsimp only [show (12#32 == 0#32) = false by decide, ite_false] at hBr0
  let frameLoop : Mem 32 → Prop :=
    (P384Region.word spB 2 wsSp).asSep ⋆
    ((P384Region.word (spB + 56#32) 6 wSv).asSep ⋆
    ((P384Region.word pOut 13 wsOut).asSep ⋆ frame))
  let I : Nat → MachineState 32 → Prop := fun rem st =>
    rem ≤ 12 ∧
    st.pc = p384Pc64 (if rem = 0 then 0x60090bee#32 else 0x60090bc4#32) ∧
    p384CalleeOfRf st.data.regs =
      { c0 with
        sp := spB,
        s0 := st.data.regs.get .s0,
        s1 := (spB + 8#32) + BitVec.ofNat 32 (4 * (12 - rem)),
        s2 := pOut,
        s3 := pB + BitVec.ofNat 32 (4 * (12 - rem)),
        s4 := pA + BitVec.ofNat 32 (4 * (12 - rem)) } ∧
    st.data.regs.get .a0 = BitVec.ofNat 32 rem ∧
    st.data.regs.get .a1 = 0#32 ∧
    (st.data.regs.get .s0).toNat ≤ 1 ∧
    ∃ wsBuf : Nat → BitVec 32,
      limbsVal wsBuf (12 - rem) + limbsVal (fe12Words b) (12 - rem) =
        limbsVal (fe12Words a) (12 - rem) + (st.data.regs.get .s0).toNat * 2 ^ (32 * (12 - rem)) ∧
      st.data.dmem =⋆ (P384Region.word (spB + 8#32) 12 wsBuf).asSep ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frameLoop))
  have hInit : I 12 ⟨st3.data, p384Pc64 0x60090bc4#32⟩ := by
    have hS0_3 : st3.data.regs.get .s0 = 0#32 := congrArg P384Callee.s0 hCal3
    refine ⟨Nat.le_refl 12, rfl, ?_, hA0_3, hA1_3, by rw [hS0_3]; decide,
      fe12Words ZERO_FE, by simp [hS0_3, limbsVal], ?_⟩
    · simpa [hS0_3] using hCal3
    · rw [hMem3Eq]; unfold fe12Sep at hMem2 ⊢; dsimp only [frameLoop]; fperm
  have hLoopStep : ∀ k st, I (k + 1) st → ∃ steps st', P384SafeSteps steps st st' ∧ I k st' := by
    intro k st ⟨hLe, hPcK, hCalK, hA0K, hA1K, hBrLe, wsBuf, hValK, hMemK⟩
    have hPcK' : st.pc = p384Pc64 0x60090bc4#32 := by simpa using hPcK
    let idx := 12 - (k + 1)
    have hIdxLt : idx < 12 := by omega
    let brIn := st.data.regs.get .s0
    let offI : BitVec 32 := BitVec.ofNat 32 (4 * idx)
    let mK : P384Mem := { P384Mem.empty with
      r0 := .word (spB + 8#32) 12 wsBuf,
      r1 := .word pA 12 (fe12Words a),
      r2 := .word pB 12 (fe12Words b) }
    have hOffMod : (4 * idx) % 4294967296 = 4 * idx := Nat.mod_eq_of_lt (by omega)
    have hOffAl : (4 * idx) % 4 = 0 := by omega
    have hOffBnd : 4 * idx + 4 ≤ 48 := by omega
    have hOffDiv : (4 * idx) / 4 = idx := by omega
    let x := fe12Words a idx
    let y := fe12Words b idx
    let crK := (((((CryptoRegsV2.ofRegFile st.data.regs).set .s1 (.ptr 0 (spB + 8#32) offI)).set
      .s4 (.ptr 1 pA offI)).set .s3 (.ptr 2 pB offI)).set .a1 (.val 0#32)).set
      .a0 (.val (BitVec.ofNat 32 (k + 1)))
    have hMK : (⟨0x60090bc4#32, crK, mK⟩ : P384SymState).Matches frameLoop st :=
      ⟨hPcK',
        p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mK st.data.regs)
          .s1 (.ptr 0 (spB + 8#32) offI) rfl (congrArg P384Callee.s1 hCalK))
          .s4 (.ptr 1 pA offI) rfl (congrArg P384Callee.s4 hCalK))
          .s3 (.ptr 2 pB offI) rfl (congrArg P384Callee.s3 hCalK))
          .a1 (.val 0#32) trivial hA1K) .a0 (.val (BitVec.ofNat 32 (k + 1))) trivial hA0K,
        p384Mem3_matches ⟨bv32_add_align4 hSpBAl (by decide) (by omega), hBufWrap⟩
          ⟨hAAl, hAWrap⟩ ⟨hBAl, hBWrap⟩ hMemK⟩
    have hLw1 : p384SymStep ⟨0x60090bc4#32, crK, mK⟩ =
        some ⟨0x60090bc8#32, crK.set .a2 (.val y), mK⟩ := by
      rw [p384SymStep_at 0x60090bc4#32 4 (.LW .a2 ⟨.s3, .int64 0⟩)]
      simp [crK, mK, offI, y, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffMod, hOffAl, hOffBnd, hOffDiv]
    obtain ⟨stL1, hPL1, hML1⟩ := p384SymStep_sound hMK hLw1
    have hLw2 : p384SymStep ⟨0x60090bc8#32, crK.set .a2 (.val y), mK⟩ =
        some ⟨0x60090bcc#32, (crK.set .a2 (.val y)).set .a3 (.val x), mK⟩ := by
      rw [p384SymStep_at 0x60090bc8#32 4 (.LW .a3 ⟨.s4, .int64 0⟩)]
      simp [crK, mK, offI, x, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffMod, hOffAl, hOffBnd, hOffDiv]
    obtain ⟨stL2, hPL2, hML2⟩ := p384SymStep_sound hML1 hLw2
    let y1 := y + brIn
    let b1 : BitVec 32 := if y1.ult brIn then 1#32 else 0#32
    let b2 : BitVec 32 := if x.ult y1 then 1#32 else 0#32
    let d := x - y1
    let s1v' : BitVec 32 := if (0#32 : BitVec 32).ult (0#32 + b1) then 1#32 else 0#32
    let bOut := s1v' ||| b2
    let crAOut := (0x60090bde#32, mK, RVal.ptr 0 (spB + 8#32) offI, RVal.val d,
      RVal.val (0#32 + b1), RVal.val b2, RVal.val (BitVec.ofNat 32 (k + 1)),
      { p384CalleeOfRf st.data.regs with
        s1 := (spB + 8#32) + offI, s3 := pB + (offI + 4#32), s4 := pA + (offI + 4#32) })
    obtain ⟨csA, stA, hPA, hMA, hOutA⟩ := p384Trace_checkpoint chk_subRaw_alu hML2
      (fun cs => (cs.pc, cs.mem, cs.regs.get .s1, cs.regs.get .a3, cs.regs.get .a1,
        cs.regs.get .a5, cs.regs.get .a0, p384CalleeOfSym cs.regs))
      crAOut rfl
    let wsBuf' : Nat → BitVec 32 := fun j => if j == idx then d else wsBuf j
    let mK' : P384Mem := { mK with r0 := .word (spB + 8#32) 12 wsBuf' }
    have hS1A : csA.regs.get .s1 = .ptr 0 (spB + 8#32) offI := congrArg (fun z => z.2.2.1) hOutA
    have hA3A : csA.regs.get .a3 = .val d := congrArg (fun z => z.2.2.2.1) hOutA
    have hA1A : csA.regs.get .a1 = .val (0#32 + b1) := congrArg (fun z => z.2.2.2.2.1) hOutA
    have hA5A : csA.regs.get .a5 = .val b2 := congrArg (fun z => z.2.2.2.2.2.1) hOutA
    have hA0A : csA.regs.get .a0 = .val (BitVec.ofNat 32 (k + 1)) :=
      congrArg (fun z => z.2.2.2.2.2.2.1) hOutA
    have hCalA : p384CalleeOfSym csA.regs =
        { p384CalleeOfRf st.data.regs with
          s1 := (spB + 8#32) + offI, s3 := pB + (offI + 4#32), s4 := pA + (offI + 4#32) } :=
      congrArg (fun z => z.2.2.2.2.2.2.2) hOutA
    have hSw : p384SymStep csA = some ⟨0x60090be0#32, csA.regs, mK'⟩ := by
      rcases csA with ⟨pcA, regsA, memA⟩
      have h1 : pcA = 0x60090bde#32 := congrArg Prod.fst hOutA
      have h2 : memA = mK := congrArg (fun z => z.2.1) hOutA
      subst h1; subst h2
      rw [p384SymStep_at 0x60090bde#32 2 (.SW .a3 ⟨.s1, .int64 0⟩)]
      simp [hS1A, hA3A, mK, mK', offI, wsBuf', p384SymOp, p384SymAlu, p384SymMem,
        P384Mem.get, P384Mem.set, RVal.eval, hOffMod, hOffAl, hOffBnd, hOffDiv]
    obtain ⟨stW, hPW, hMW⟩ := p384SymStep_sound hMA hSw
    have hSub1 : BitVec.ofNat 32 (k + 1) + 4294967295#32 = BitVec.ofNat 32 k :=
      bv32_ofNat_sub_one (by omega)
    let crT1 := csA.regs.set .s0 (.val s1v')
    let crT2 := crT1.set .s1 (.ptr 0 (spB + 8#32) (offI + 4#32))
    let crT3 := crT2.set .s0 (.val bOut)
    let crT4 := crT3.set .a0 (.val (BitVec.ofNat 32 k))
    let crT5 := crT4.set .a1 (.val 0#32)
    have hT1 : p384SymStep ⟨0x60090be0#32, csA.regs, mK'⟩ = some ⟨0x60090be4#32, crT1, mK'⟩ := by
      rw [p384SymStep_at 0x60090be0#32 4 (.SLTU .s0 .x0 .a1)]
      have hX0 : csA.regs.get .x0 = .val 0#32 := rfl
      simp [p384SymOp, p384SymAlu, hX0, hA1A, crT1, s1v', RVal.eval]
    obtain ⟨stT1, hPT1, hMT1⟩ := p384SymStep_sound hMW hT1
    have hT2 : p384SymStep ⟨0x60090be4#32, crT1, mK'⟩ = some ⟨0x60090be6#32, crT2, mK'⟩ := by
      rw [p384SymStep_at 0x60090be4#32 2 (.ADDI .s1 .s1 (.int64 4))]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hS1A, crT1, crT2]
    obtain ⟨stT2, hPT2, hMT2⟩ := p384SymStep_sound hMT1 hT2
    have hT3 : p384SymStep ⟨0x60090be6#32, crT2, mK'⟩ = some ⟨0x60090be8#32, crT3, mK'⟩ := by
      rw [p384SymStep_at 0x60090be6#32 2 (.OR .s0 .s0 .a5)]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hA5A, crT1, crT2, crT3, bOut, RVal.eval]
    obtain ⟨stT3, hPT3, hMT3⟩ := p384SymStep_sound hMT2 hT3
    have hT4 : p384SymStep ⟨0x60090be8#32, crT3, mK'⟩ = some ⟨0x60090bea#32, crT4, mK'⟩ := by
      rw [p384SymStep_at 0x60090be8#32 2 (.ADDI .a0 .a0 (.int64 (-1)))]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hA0A, hSub1, crT1, crT2, crT3, crT4]
    obtain ⟨stT4, hPT4, hMT4⟩ := p384SymStep_sound hMT3 hT4
    have hT5 : p384SymStep ⟨0x60090bea#32, crT4, mK'⟩ = some ⟨0x60090bec#32, crT5, mK'⟩ := by
      rw [p384SymStep_at 0x60090bea#32 2 (.ADDI .a1 .x0 (.int64 0))]
      have hX0 : crT4.get .x0 = .val 0#32 := rfl
      simp [p384SymOp, p384SymAlu, hX0, crT5]
    obtain ⟨stE, hPT5, hME⟩ := p384SymStep_sound hMT4 hT5
    have hA0E : stE.data.regs.get .a0 = BitVec.ofNat 32 k := by
      have h := (hME.2.1 .a0).1
      simpa [crT5, crT4, CryptoRegsV2.get_set, RVal.eval] using h
    have hA1E : stE.data.regs.get .a1 = 0#32 := by
      have h := (hME.2.1 .a1).1
      simpa [crT5, CryptoRegsV2.get_set, RVal.eval] using h
    have hS0E : stE.data.regs.get .s0 = bOut := by
      have h := (hME.2.1 .s0).1
      simpa [crT5, crT4, crT3, CryptoRegsV2.get_set, RVal.eval] using h
    have hBrE := p384Step_bne_at 0x60090bec#32 2 .a0 .x0 (-40) hME.1
    rw [hA0E, RegFile.get_x0, bv32_ofNat_ne_zero_iff (by omega)] at hBrE
    have hNextPc : (if (k != 0) = true then 0x60090bec#32 + (-40 : Int64).toBitVec.setWidth 32
        else 0x60090bec#32 + BitVec.ofNat 32 2) =
        (if k = 0 then 0x60090bee#32 else 0x60090bc4#32) := by
      by_cases hk0 : k = 0 <;> simp [hk0]
    rw [hNextPc] at hBrE
    obtain ⟨hBoutLe, hStepArith⟩ := bv32_sub_borrow_step x y brIn hBrLe
    have hIdx1 : 12 - k = idx + 1 := by omega
    have hAdd4 : offI + 4#32 = BitVec.ofNat 32 (4 * (idx + 1)) := bv32_ofNat_add_four
    have hCalE : p384CalleeOfRf stE.data.regs =
        { c0 with
          sp := spB, s0 := bOut,
          s1 := (spB + 8#32) + BitVec.ofNat 32 (4 * (12 - k)), s2 := pOut,
          s3 := pB + BitVec.ofNat 32 (4 * (12 - k)),
          s4 := pA + BitVec.ofNat 32 (4 * (12 - k)) } := by
      rw [p384CalleeOfRf_eq_of_agree hME.2.1]
      have hS0E' : (crT5.get .s0).eval = bOut := by
        simp [crT5, crT4, crT3, CryptoRegsV2.get_set, RVal.eval]
      have hS1E' : (crT5.get .s1).eval = (spB + 8#32) + BitVec.ofNat 32 (4 * (12 - k)) := by
        simp [crT5, crT4, crT3, crT2, CryptoRegsV2.get_set, RVal.eval, hAdd4, hIdx1]
      have hOther : ∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .a0 → r ≠ .a1 →
          (crT5.get r).eval = (csA.regs.get r).eval := fun r h1 h2 h3 h4 => by
        simp [crT5, crT4, crT3, crT2, crT1, CryptoRegsV2.get_set, Ne.symm h1, Ne.symm h2,
          Ne.symm h3, Ne.symm h4]
      unfold p384CalleeOfSym
      rw [hOther .sp (by decide) (by decide) (by decide) (by decide),
          hOther .gp (by decide) (by decide) (by decide) (by decide),
          hOther .tp (by decide) (by decide) (by decide) (by decide), hS0E', hS1E',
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
            sp := spB, s0 := brIn, s1 := (spB + 8#32) + offI, s2 := pOut,
            s3 := pB + BitVec.ofNat 32 (4 * (12 - k)),
            s4 := pA + BitVec.ofNat 32 (4 * (12 - k)) } := by
        rw [hCalA, hCalK, hAdd4, hIdx1]
      change { p384CalleeOfSym csA.regs with
        s0 := bOut, s1 := (spB + 8#32) + BitVec.ofNat 32 (4 * (12 - k)) } = _
      rw [hC]
    refine ⟨1 + 1 + 7 + 1 + 1 + 1 + 1 + 1 + 1 + 1, _,
      ((((((((hPL1.trans hPL2).trans hPA).trans hPW).trans hPT1).trans hPT2).trans hPT3).trans
        hPT4).trans hPT5).trans hBrE,
      by omega, rfl, by rw [hS0E]; exact hCalE, hA0E, hA1E, by rw [hS0E]; exact hBoutLe,
      wsBuf', ?_, p384Mem3_unmatch hME.2.2⟩
    rw [hIdx1, hS0E]
    have hPrevEq : limbsVal wsBuf' idx = limbsVal wsBuf idx :=
      limbsVal_congr (fun j hj => by simp [wsBuf', Nat.ne_of_lt hj])
    have hCurEq : wsBuf' idx = d := by simp [wsBuf']
    simp only [limbsVal, hPrevEq, hCurEq]
    have hPow : 2 ^ (32 * (idx + 1)) = 2 ^ 32 * 2 ^ (32 * idx) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hPow, ← Nat.mul_assoc]
    have hM : d.toNat * 2 ^ (32 * idx) + (fe12Words b idx).toNat * 2 ^ (32 * idx) +
        brIn.toNat * 2 ^ (32 * idx) =
        (fe12Words a idx).toNat * 2 ^ (32 * idx) + (bOut.toNat * 2 ^ 32) * 2 ^ (32 * idx) := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact congrArg (· * 2 ^ (32 * idx)) hStepArith
    have hValK' : limbsVal wsBuf idx + limbsVal (fe12Words b) idx =
        limbsVal (fe12Words a) idx + brIn.toNat * 2 ^ (32 * idx) := hValK
    omega
  obtain ⟨nLoop, st4, hLoop, ⟨_, hPc4, hCal4, _, _, hB4Le, wsBuf, hVal4, hMem4⟩⟩ :=
    p384Loop_ind I hLoopStep 12 _ hInit
  simp only [↓reduceIte, Nat.sub_zero] at hPc4 hVal4
  let bFinal := st4.data.regs.get .s0
  have hOutEq : wordsToFe12 wsBuf = fe12OfNat (subRawSpec (fe12Val a) (fe12Val b)).1 ∧
      bFinal = BitVec.ofNat 32 (subRawSpec (fe12Val a) (fe12Val b)).2 := by
    have hFeW : limbsVal wsBuf 12 = fe12Val (wordsToFe12 wsBuf) := by
      unfold fe12Val; exact limbsVal_congr (fun i hi => by simp [wordsToFe12, hi])
    rw [hFeW] at hVal4
    have hLt := fe12Val_lt (wordsToFe12 wsBuf)
    have hALt := fe12Val_lt a
    have hBLt := fe12Val_lt b
    have hSum : fe12Val (wordsToFe12 wsBuf) + fe12Val b = fe12Val a + bFinal.toNat * R384 := hVal4
    have hB4Le' : bFinal.toNat ≤ 1 := hB4Le
    have hB01 : bFinal.toNat = 0 ∨ bFinal.toNat = 1 := by omega
    by_cases hle : fe12Val b ≤ fe12Val a
    · have hb0 : bFinal.toNat = 0 := by
        rcases hB01 with h0 | h1
        · exact h0
        · rw [h1, Nat.one_mul] at hSum; omega
      rw [hb0, Nat.zero_mul, Nat.add_zero] at hSum
      have hwEq : fe12Val (wordsToFe12 wsBuf) = fe12Val a - fe12Val b := by omega
      refine ⟨fe12Val_injective ?_, BitVec.eq_of_toNat_eq ?_⟩
      · simp [subRawSpec, hle, hwEq,
        fe12Val_fe12OfNat_of_lt (by omega : fe12Val a - fe12Val b < R384)]
      · simp [subRawSpec, hle, hb0]
    · have hb1 : bFinal.toNat = 1 := by
        rcases hB01 with h0 | h1
        · rw [h0, Nat.zero_mul, Nat.add_zero] at hSum; omega
        · exact h1
      rw [hb1, Nat.one_mul] at hSum
      have hwEq : fe12Val (wordsToFe12 wsBuf) = R384 + fe12Val a - fe12Val b := by omega
      refine ⟨fe12Val_injective ?_, BitVec.eq_of_toNat_eq ?_⟩
      · simp [subRawSpec, hle, hwEq,
          fe12Val_fe12OfNat_of_lt (by omega : R384 + fe12Val a - fe12Val b < R384)]
      · simp [subRawSpec, hle, hb1]
  obtain ⟨nEpi, st7, wsSp', hEpi, hPc7, hRa7, hAbi7, hMem7⟩ :=
    sub_raw_epilogue (st0 := st0) (st4 := st4) (ra := ra) (sp := sp) (pOut := pOut)
      (bFinal := bFinal) (a := a) (b := b) (pA := pA) (pB := pB)
      (wsOut := wsOut) (wsSp := wsSp) (wsBuf := wsBuf) (wSv := wSv) (frame := frame)
      hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hWSv0 hWSv1 hWSv2 hWSv3 hWSv4 hWSv5
      hPc4 hCal4 (by dsimp only [frameLoop] at hMem4; fperm)
  rw [hOutEq.1, hOutEq.2] at hMem7
  exact ⟨_, st7, wsSp', ((((hP1.trans hMs).trans hP3).trans hBr0).trans hLoop).trans hEpi,
    hPc7, hRa7, hAbi7, hMem7⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
