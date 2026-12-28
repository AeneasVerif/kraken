/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNLoops
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Core 2 `fe_mul_mod_n` & Mod-N `CoreIoExec` Lifts (`Ecdsa4Bio.Core2ModNIo`)

Full CT + separation proof of `fe_mul_mod_n` (`0x06fc`) linked to `P256FieldMath.feMulModN_spec`
(`ordMontMul`), plus `CoreIoExec` lifts for all four Core-2 mod-N subroutines (`csub_n0`,
`cneg_n`, `add_mod_n`, `fe_mul_mod_n`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem c2ModNMul_slice' {h0 : Nat} {pre mid post : List (Nat × Instr)}
    (hall : checkHalfInsnStream ((wordsToHalfwords c2ModNWords).drop 94) (pre ++ mid ++
      post) = true)
    (hh0 : 94 + pre.foldl (fun acc p => acc + p.1 / 2) 0 = h0) :
    checkHalfInsnStream ((wordsToHalfwords c2ModNWords).drop h0) mid = true := by
  have hr := checkHalfInsnStream_append_right (b1 := pre) (b2 := mid ++ post)
    (by simpa [List.append_assoc] using hall)
  rw [List.drop_drop, hh0] at hr
  exact checkHalfInsnStream_append_left hr

/-! ## 1. `fe_mul_mod_n` (`0x06fc`) Full CT & Separation Spec (`ordMontMul`) -/

private theorem feMulModN_chks :
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x118) mn2PreBody = true ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x124) mn2ZeroBody = true ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x12c) =
      some (2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩) ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x12e) [(2, ⟨.ADDI .x26 .x0 (.int64 8)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x130) mn2Outer1Body = true ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x13c) =
      some (2, ⟨.JAL .ra (.int64 (-128))⟩) ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x13e) mn2Outer2Body = true ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x178) =
      some (2, ⟨.JAL .ra (.int64 (-188))⟩) ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x17a) mn2Outer3Body = true ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x18c) =
      some (4, ⟨.BNE .x26 .x0 (.int64 (-92))⟩) ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x190) mn2CopyInitBody = true ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x196) mn2CopyBody = true ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x1a0) =
      some (2, ⟨.BNE .a5 .x0 (.int64 (-10))⟩) ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x1a2) mn2EpilBody = true ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x1aa) =
      some (2, ⟨.JAL .x0 (.int64 (-356))⟩) := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]
    decide
  let preToMul : List (Nat × Instr) :=
    mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body ++
    [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩)]
  let preToO1 := preToMul ++ mn2PreBody ++ mn2ZeroBody ++
    [(2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩), (2, ⟨.ADDI .x26 .x0 (.int64 8)⟩)]
  let preToO3 := preToO1 ++ mn2Outer1Body ++ [(2, ⟨.JAL .ra (.int64 (-128))⟩)] ++
    mn2Outer2Body ++ [(2, ⟨.JAL .ra (.int64 (-188))⟩)]
  let preToCI := preToO3 ++ mn2Outer3Body ++ [(4, ⟨.BNE .x26 .x0 (.int64 (-92))⟩)]
  exact ⟨
    checkStraightLineBlock_of_halfStream (h0 := 140) hfit (by decide)
      (c2ModNMul_slice' (pre := preToMul) (mid := mn2PreBody)
        (by simpa [preToMul, List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 146) hfit (by decide)
      (c2ModNMul_slice' (pre := preToMul ++ mn2PreBody) (mid := mn2ZeroBody)
        (by simpa [preToMul, List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    fetchDecode_of_halfStream_single (h0 := 150) hfit (by decide)
      (c2ModNMul_slice' (pre := preToMul ++ mn2PreBody ++ mn2ZeroBody)
        (mid := [(2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩)])
        (by simpa [preToMul, List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 151) hfit (by decide)
      (c2ModNMul_slice' (pre := preToMul ++ mn2PreBody ++ mn2ZeroBody ++
          [(2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩)])
        (mid := [(2, ⟨.ADDI .x26 .x0 (.int64 8)⟩)])
        (by simpa [preToMul, List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 152) hfit (by decide)
      (c2ModNMul_slice' (pre := preToO1) (mid := mn2Outer1Body)
        (by simpa [preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    fetchDecode_of_halfStream_single (h0 := 158) hfit (by decide)
      (c2ModNMul_slice' (pre := preToO1 ++ mn2Outer1Body)
        (mid := [(2, ⟨.JAL .ra (.int64 (-128))⟩)])
        (by simpa [preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 159) hfit (by decide)
      (c2ModNMul_slice' (pre := preToO1 ++ mn2Outer1Body ++ [(2, ⟨.JAL .ra (.int64 (-128))⟩)])
        (mid := mn2Outer2Body)
        (by simpa [preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    fetchDecode_of_halfStream_single (h0 := 188) hfit (by decide)
      (c2ModNMul_slice' (pre := preToO1 ++ mn2Outer1Body ++ [(2, ⟨.JAL .ra (.int64 (-128))⟩)] ++
          mn2Outer2Body) (mid := [(2, ⟨.JAL .ra (.int64 (-188))⟩)])
        (by simpa [preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 189) hfit (by decide)
      (c2ModNMul_slice' (pre := preToO3) (mid := mn2Outer3Body)
        (by simpa [preToO3, preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok)
        (by decide)),
    fetchDecode_of_halfStream_single (h0 := 198) hfit (by decide)
      (c2ModNMul_slice' (pre := preToO3 ++ mn2Outer3Body)
        (mid := [(4, ⟨.BNE .x26 .x0 (.int64 (-92))⟩)])
        (by simpa [preToO3, preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok)
        (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 200) hfit (by decide)
      (c2ModNMul_slice' (pre := preToCI) (mid := mn2CopyInitBody)
        (by
          simpa [preToCI, preToO3, preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok)
        (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 203) hfit (by decide)
      (c2ModNMul_slice' (pre := preToCI ++ mn2CopyInitBody) (mid := mn2CopyBody)
        (by
          simpa [preToCI, preToO3, preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok)
        (by decide)),
    fetchDecode_of_halfStream_single (h0 := 208) hfit (by decide)
      (c2ModNMul_slice' (pre := preToCI ++ mn2CopyInitBody ++ mn2CopyBody)
        (mid := [(2, ⟨.BNE .a5 .x0 (.int64 (-10))⟩)])
        (by
          simpa [preToCI, preToO3, preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok)
        (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 209) hfit (by decide)
      (c2ModNMul_slice' (pre := preToCI ++ mn2CopyInitBody ++ mn2CopyBody ++
          [(2, ⟨.BNE .a5 .x0 (.int64 (-10))⟩)]) (mid := mn2EpilBody)
        (by
          simpa [preToCI, preToO3, preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok)
        (by decide)),
    fetchDecode_of_halfStream_single (h0 := 213) hfit (by decide)
      (c2ModNMul_slice' (pre := preToCI ++ mn2CopyInitBody ++ mn2CopyBody ++
          [(2, ⟨.BNE .a5 .x0 (.int64 (-10))⟩)] ++ mn2EpilBody)
        (mid := [(2, ⟨.JAL .x0 (.int64 (-356))⟩)])
        (by
          simpa [preToCI, preToO3, preToO1, preToMul, List.append_assoc] using c2ModNMul_stream_ok)
        (by decide))⟩

/-- **`fe_mul_mod_n` (`0x06fc`) Full CT & Separation Spec (`ordMontMul`, aliasing-safe `aPtr =
outPtr`).** -/
theorem feMulModN_ct {sp outPtr aPtr bPtr ra : BitVec 32}
    {oldWs as_ bs oldStk : List (BitVec 32)} {R : Mem 32 → Prop}
    (hspAl : isAligned .W32 sp = true) (hoAl : isAligned .W32 outPtr = true)
    (haAl : isAligned .W32 aPtr = true) (hbAl : isAligned .W32 bPtr = true)
    (hraEv : ra.getLsbD 0 = false)
    (hoL : oldWs.length = 8) (haL : as_.length = 8) (hbL : bs.length = 8)
    (hstkL : oldStk.length = 12)
    (hAlt : evalWords32 as_ < n256) (hBlt : evalWords32 bs < n256)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (hsp : rf0.get .sp = sp) (ha0 : rf0.get .a0 = outPtr)
    (ha1 : rf0.get .a1 = aPtr) (ha2 : rf0.get .a2 = bPtr) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      WordsAt (sp - 48#32) oldStk ⋆ R)
    (haAli : (aPtr = outPtr ∧ as_ = oldWs) ∨ ∃ Ra, R = WordsAt aPtr as_ ⋆ Ra) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ (res newStk : List (BitVec 32)), res.length = 8 ∧ newStk.length = 12 ∧
          evalWords32 res = ordMontMul (evalWords32 as_) (evalWords32 bs) ∧
          evalWords32 res < n256 ∧
          (st.ms.data.dmem =⋆ WordsAt outPtr res ⋆ WordsAt bPtr bs ⋆
            WordsAt 0x0a90#32 constNWords ⋆ WordsAt (sp - 48#32) newStk ⋆ R)) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ feMulModNPcs)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x118⟩, tr0⟩ := by
  obtain ⟨hPreChk, hZeroChk, hZeroBne, hInitX26Chk, hO1Chk, hJal1, hO2Chk, hJal2,
      hO3Chk, hO3Bne, hCIChk, hCopyChk, hCopyBne, hEpilChk, hTailJal⟩ := feMulModN_chks
  let sp' := sp - 48#32
  have hsp'Eq : sp + (-48 : Int64).toBitVec.setWidth 32 = sp' := by
    dsimp only [sp']
    rw [BitVec.sub_eq_add_neg]
    rfl
  have hsp'Back : sp' + (48 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp']
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    simp
  have hsp'Al : isAligned .W32 sp' = true := by
    rw [← hsp'Eq]
    have h48 : ((-48 : Int64).toBitVec.setWidth 32) = BitVec.ofNat 32 (2 ^ 32 - 48) := by decide
    rw [h48]
    exact isAligned_w32_add hspAl (2 ^ 32 - 48) (by decide)
  have hsp'36 : sp' + (36 : Int64).toBitVec.setWidth 32 = sp' + 36#32 := rfl
  have hsp'40 : sp' + (40 : Int64).toBitVec.setWidth 32 = sp' + 40#32 := rfl
  have hsp'44 : sp' + (44 : Int64).toBitVec.setWidth 32 = sp' + 44#32 := rfl
  have hsp'32 : sp' + (32 : Int64).toBitVec.setWidth 32 = sp' + 32#32 := rfl
  have hStkSplit : ∃ (old9 : List (BitVec 32)) (s9 s10 s11 : BitVec 32),
      old9.length = 9 ∧ oldStk = old9 ++ [s9, s10, s11] := by
    refine ⟨oldStk.take 9, oldStk.getD 9 0#32, oldStk.getD 10 0#32, oldStk.getD 11 0#32,
      by simp [hstkL], ?_⟩
    match oldStk, hstkL with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ => rfl
  rcases hStkSplit with ⟨old9, s9, s10, s11, ho9L, rfl⟩
  have hStkUnfold : WordsAt sp' (old9 ++ [s9, s10, s11]) =
      WordsAt sp' old9 ⋆ Eq ((UInt32.ofBitVec s9).At (sp' + 36#32)) ⋆
      Eq ((UInt32.ofBitVec s10).At (sp' + 40#32)) ⋆
      Eq ((UInt32.ofBitVec s11).At (sp' + 44#32)) := by
    rw [show old9 ++ [s9, s10, s11] = ((old9 ++ [s9]) ++ [s10]) ++ [s11] by simp,
        wordsAt_append_singleton sp' _ s11 (by simp [ho9L]),
        wordsAt_append_singleton sp' _ s10 (by simp [ho9L]),
        wordsAt_append_singleton sp' _ s9 (by simp [ho9L])]
    simp only [List.length_append, List.length_singleton, ho9L]
  rw [show sp - 48#32 = sp' from rfl, hStkUnfold] at hmem
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hPreChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x124 ∧
      (st.ms.data.dmem =⋆ WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt sp' old9 ⋆ Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
        Eq ((UInt32.ofBitVec outPtr).At (sp' + 40#32)) ⋆
        Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆ R) ∧
      st.ms.data.regs.get .sp = sp' ∧ st.ms.data.regs.get .a0 = sp' ∧
      st.ms.data.regs.get .a5 = 9#32 ∧ st.ms.data.regs.get .a1 = aPtr ∧
      st.ms.data.regs.get .ra = ra ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
        [0x06fc#32, 0x06fe#32, 0x0700#32, 0x0702#32, 0x0704#32, 0x0706#32]) ?_) ?_
  · unfold mn2PreBody
    refine sl_addi (v := sp') (by rw [hsp]; exact hsp'Eq) fun r1 hr1 => ?_
    have h1_36 : r1.get .sp + (36 : Int64).toBitVec.setWidth 32 = sp' + 36#32 := by
      rw [hr1]
      rget_simp
      exact hsp'36
    refine sl_sw (old := UInt32.ofBitVec s9)
      (R := WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt sp' old9 ⋆ Eq ((UInt32.ofBitVec s10).At (sp' + 40#32)) ⋆
        Eq ((UInt32.ofBitVec s11).At (sp' + 44#32)) ⋆ R)
      (by rw [h1_36]; exact (congrFun (by ac_rfl) dm0).mp hmem)
      (by rw [h1_36]; exact isAligned_w32_add hsp'Al 36 (by decide)) fun d1 hd1 => ?_
    rw [h1_36, show r1.get .ra = ra by rw [hr1]; rget_simp; exact hra] at hd1
    have h1_40 : r1.get .sp + (40 : Int64).toBitVec.setWidth 32 = sp' + 40#32 := by
      rw [hr1]
      rget_simp
      exact hsp'40
    refine sl_sw (old := UInt32.ofBitVec s10)
      (R := WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt sp' old9 ⋆ Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
        Eq ((UInt32.ofBitVec s11).At (sp' + 44#32)) ⋆ R)
      (by rw [h1_40]; exact (congrFun (by ac_rfl) d1).mp hd1)
      (by rw [h1_40]; exact isAligned_w32_add hsp'Al 40 (by decide)) fun d2 hd2 => ?_
    rw [h1_40, show r1.get .a0 = outPtr by rw [hr1]; rget_simp; exact ha0] at hd2
    have h1_44 : r1.get .sp + (44 : Int64).toBitVec.setWidth 32 = sp' + 44#32 := by
      rw [hr1]
      rget_simp
      exact hsp'44
    refine sl_sw (old := UInt32.ofBitVec s11)
      (R := WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt sp' old9 ⋆ Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
        Eq ((UInt32.ofBitVec outPtr).At (sp' + 40#32)) ⋆ R)
      (by rw [h1_44]; exact (congrFun (by ac_rfl) d2).mp hd2)
      (by rw [h1_44]; exact isAligned_w32_add hsp'Al 44 (by decide)) fun d3 hd3 => ?_
    rw [h1_44, show r1.get .a2 = bPtr by rw [hr1]; rget_simp; exact ha2] at hd3
    refine sl_add (v := sp') (by rw [hr1]; rget_simp) fun r2 hr2 => ?_
    refine sl_addi (v := 9#32) (by rw [hr2, hr1]; rget_simp; rfl) fun r3 hr3 => ?_
    exact execStraightLineCT_nil ⟨rfl, (congrFun (by ac_rfl) d3).mp hd3,
      (by rw [hr3, hr2, hr1]; rget_simp), (by rw [hr3, hr2]; rget_simp),
      (by rw [hr3]; rget_simp), (by rw [hr3, hr2, hr1]; rget_simp; exact ha1),
      (by rw [hr3, hr2, hr1]; rget_simp; exact hra),
      by repeat rw [fetchPcsOfLeak_append]
         simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]
         rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, hd1, hsp_1, ha0_1, ha5_1, ha1_1, _, htr1⟩
    refine eventually_trans _ _ _ _
      (mn2ZeroLoop_ct hZeroChk hZeroBne 9 (by decide) (by decide) sp' old9
        (WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆
          Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
          Eq ((UInt32.ofBitVec outPtr).At (sp' + 40#32)) ⋆
          Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆ R)
        hsp'Al ho9L rf1 dm1 cs1 tr1 ha0_1 ha5_1 ((congrFun (by ac_rfl) dm1).mp hd1)) ?_
    rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩ ⟨rfl, hd2, hsp_2, ha1_2, _, htr2⟩
    rw [hsp_1] at hsp_2
    rw [ha1_1] at ha1_2
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hInitX26Chk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0x130 ∧ st.ms.data.dmem = dm2 ∧
        st.ms.data.regs.get .sp = sp' ∧ st.ms.data.regs.get .a1 = aPtr ∧
        st.ms.data.regs.get .x26 = 8#32 ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr2 ++ [0x0712#32]) ?_) ?_
    · refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
      exact execStraightLineCT_nil ⟨rfl, rfl, (by rw [hr1]; rget_simp; exact hsp_2),
        (by rw [hr1]; rget_simp; exact ha1_2), (by rw [hr1]; rget_simp),
        by rw [fetchPcsOfLeak_append]; rfl⟩
    · rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩ ⟨rfl, rfl, hsp_3, ha1_3, hx26_3, htr3⟩
      have hZ9 : WordsAt sp' (List.replicate 9 0#32) =
          WordsAt sp' (List.replicate 8 0#32) ⋆ Eq ((UInt32.ofBitVec 0#32).At (sp' + 32#32)) := by
        have hr9 : List.replicate 9 (0#32 : BitVec 32) = List.replicate 8 0#32 ++ [0#32] := rfl
        rw [hr9, wordsAt_append_singleton sp' (List.replicate 8 0#32) 0#32 (by decide)]
        rfl
      rw [hZ9] at hd2
      have hOuter : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
          (fun st =>
            st.ms.pc = pcAt 0x05e4#32 0x190 ∧
            (∃ (tsF : List (BitVec 32)) (t8F : BitVec 32),
              tsF.length = 8 ∧
              evalWords32 tsF + 2 ^ 256 * t8F.toNat =
                ciosLoop32N 8 0 (evalWords32 as_) (evalWords32 bs) ∧
              evalWords32 tsF + 2 ^ 256 * t8F.toNat < 2 * n256 ∧
              (st.ms.data.dmem =⋆ WordsAt sp' tsF ⋆ Eq ((UInt32.ofBitVec t8F).At (sp' + 32#32)) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
                Eq ((UInt32.ofBitVec outPtr).At (sp' + 40#32)) ⋆
                Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
                WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)) ∧
            st.ms.data.regs.get .sp = sp' ∧
            fetchPcsOfLeak st.leak = fetchPcsOfLeak tr3 ++ mn2OuterLoopPcs 8)
          ⟨⟨⟨rf3, dm3, cs3⟩, pcAt 0x05e4#32 0x130⟩, tr3⟩ := by
        have hZ0 : evalWords32 (List.replicate 8 0#32) + 2 ^ 256 * (0#32 : BitVec 32).toNat = 0 :=
          by
          rw [evalWords32_zero8]
          rfl
        rcases haAli with ⟨rfl, rfl⟩ | ⟨Ra, hRa⟩
        · refine eventually_trans _ _ _ _
            (mn2OuterLoop_ct (raS := ra) (outS := aPtr)
              hO1Chk hJal1 hO2Chk hJal2 hO3Chk hO3Bne hsp'Al hbAl hbL hBlt
              8 (by decide) (by decide) aPtr as_ (List.replicate 8 0#32) 0#32 R
              haAl haL (by decide) (by rw [hZ0]; exact Nat.mul_pos (by decide) n256_pos)
              rf3 dm3 cs3 tr3 hsp_3 ha1_3 hx26_3 ((congrFun (by ac_rfl) dm3).mp hd2)) ?_
          rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, ⟨tsF, t8F, hFL, hFE, hFLt, hdF⟩, hspF, htrF⟩
          rw [hZ0] at hFE
          exact .done _ ⟨rfl, ⟨tsF, t8F, hFL, hFE, hFLt, hdF⟩, hspF, htrF⟩
        · rw [hRa] at hd2 ⊢
          refine eventually_trans _ _ _ _
            (mn2OuterLoop_ct (raS := ra) (outS := outPtr)
              hO1Chk hJal1 hO2Chk hJal2 hO3Chk hO3Bne hsp'Al hbAl hbL hBlt
              8 (by decide) (by decide) aPtr as_ (List.replicate 8 0#32) 0#32
              (WordsAt outPtr oldWs ⋆ Ra)
              haAl haL (by decide) (by rw [hZ0]; exact Nat.mul_pos (by decide) n256_pos)
              rf3 dm3 cs3 tr3 hsp_3 ha1_3 hx26_3 ((congrFun (by ac_rfl) dm3).mp hd2)) ?_
          rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, ⟨tsF, t8F, hFL, hFE, hFLt, hdF⟩, hspF, htrF⟩
          rw [hZ0] at hFE
          exact .done _ ⟨rfl, ⟨tsF, t8F, hFL, hFE, hFLt, (congrFun (by ac_rfl) dF.dmem).mp hdF⟩,
            hspF, htrF⟩
      refine eventually_trans _ _ _ _ hOuter ?_
      rintro ⟨⟨⟨rf4, dm4, cs4⟩, pc4⟩, tr4⟩ ⟨rfl, ⟨tsF, t8F, hFL, hFE, hFLt, hd4⟩, hsp_4, htr4⟩
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hCIChk
        (Q := fun st =>
          st.ms.pc = pcAt 0x05e4#32 0x196 ∧ st.ms.data.dmem = dm4 ∧
          st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .a1 = sp' ∧
          st.ms.data.regs.get .a5 = 8#32 ∧ st.ms.data.regs.get .sp = sp' ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr4 ++ [0x0774#32, 0x0776#32, 0x0778#32]) ?_) ?_
      · unfold mn2CopyInitBody
        refine sl_lw (v := outPtr)
          (R := WordsAt sp' tsF ⋆ Eq ((UInt32.ofBitVec t8F).At (sp' + 32#32)) ⋆
            Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
            Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
            WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)
          (by rw [hsp_4, hsp'40]; exact (congrFun (by ac_rfl) dm4).mp hd4)
          (by rw [hsp_4, hsp'40]; exact isAligned_w32_add hsp'Al 40 (by decide)) fun r1 hr1 => ?_
        refine sl_add (v := sp') (by rw [hr1]; rget_simp; exact hsp_4) fun r2 hr2 => ?_
        refine sl_addi (v := 8#32) (by rw [hr2, hr1]; rget_simp; rfl) fun r3 hr3 => ?_
        exact execStraightLineCT_nil ⟨rfl, rfl, (by rw [hr3, hr2, hr1]; rget_simp),
          (by rw [hr3, hr2]; rget_simp), (by rw [hr3]; rget_simp),
          (by rw [hr3, hr2, hr1]; rget_simp; exact hsp_4),
          by repeat rw [fetchPcsOfLeak_append]
             simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]
             rfl⟩
      · rintro ⟨⟨⟨rf5, dm5, cs5⟩, pc5⟩, tr5⟩ ⟨rfl, rfl, ha0_5, ha1_5, ha5_5, hsp_5, htr5⟩
        refine eventually_trans _ _ _ _
          (mn2CopyLoop_ct hCopyChk hCopyBne 8 (by decide) (by decide) outPtr sp' oldWs tsF
            (Eq ((UInt32.ofBitVec t8F).At (sp' + 32#32)) ⋆
              Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
              Eq ((UInt32.ofBitVec outPtr).At (sp' + 40#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)
            hoAl hsp'Al hoL hFL rf5 dm5 cs5 tr5 ha0_5 ha1_5 ha5_5
            ((congrFun (by ac_rfl) dm5).mp hd4)) ?_
        rintro ⟨⟨⟨rf6, dm6, cs6⟩, pc6⟩, tr6⟩ ⟨rfl, hd6, hsp_6, htr6⟩
        rw [hsp_5] at hsp_6
        refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hEpilChk
          (Q := fun st =>
            st.ms.pc = pcAt 0x05e4#32 0x1aa ∧ st.ms.data.dmem = dm6 ∧
            st.ms.data.regs.get .ra = ra ∧ st.ms.data.regs.get .a0 = outPtr ∧
            st.ms.data.regs.get .a1 = t8F ∧ st.ms.data.regs.get .sp = sp ∧
            fetchPcsOfLeak st.leak = fetchPcsOfLeak tr6 ++
              [0x0786#32, 0x0788#32, 0x078a#32, 0x078c#32]) ?_) ?_
        · unfold mn2EpilBody
          refine sl_lw (v := ra)
            (R := WordsAt outPtr tsF ⋆ WordsAt sp' tsF ⋆
              Eq ((UInt32.ofBitVec t8F).At (sp' + 32#32)) ⋆
              Eq ((UInt32.ofBitVec outPtr).At (sp' + 40#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)
            (by rw [hsp_6, hsp'36]; exact (congrFun (by ac_rfl) dm6).mp hd6)
            (by rw [hsp_6, hsp'36]; exact isAligned_w32_add hsp'Al 36 (by decide)) fun r1 hr1 => ?_
          have hsp1_40 : r1.get .sp + (40 : Int64).toBitVec.setWidth 32 = sp' + 40#32 := by
            rw [hr1]
            rget_simp
            rw [hsp_6, hsp'40]
          refine sl_lw (v := outPtr)
            (R := WordsAt outPtr tsF ⋆ WordsAt sp' tsF ⋆
              Eq ((UInt32.ofBitVec t8F).At (sp' + 32#32)) ⋆
              Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)
            (by rw [hsp1_40]; exact (congrFun (by ac_rfl) dm6).mp hd6)
            (by rw [hsp1_40]; exact isAligned_w32_add hsp'Al 40 (by decide)) fun r2 hr2 => ?_
          have hsp2_32 : r2.get .sp + (32 : Int64).toBitVec.setWidth 32 = sp' + 32#32 := by
            rw [hr2, hr1]
            rget_simp
            rw [hsp_6, hsp'32]
          refine sl_lw (v := t8F)
            (R := WordsAt outPtr tsF ⋆ WordsAt sp' tsF ⋆
              Eq ((UInt32.ofBitVec ra).At (sp' + 36#32)) ⋆
              Eq ((UInt32.ofBitVec outPtr).At (sp' + 40#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)
            (by rw [hsp2_32]; exact (congrFun (by ac_rfl) dm6).mp hd6)
            (by rw [hsp2_32]; exact isAligned_w32_add hsp'Al 32 (by decide)) fun r3 hr3 => ?_
          refine sl_addi (v := sp)
            (by rw [hr3, hr2, hr1]; rget_simp; rw [hsp_6]; exact hsp'Back) fun r4 hr4 => ?_
          exact execStraightLineCT_nil ⟨rfl, rfl, (by rw [hr4, hr3, hr2, hr1]; rget_simp),
            (by rw [hr4, hr3, hr2]; rget_simp), (by rw [hr4, hr3]; rget_simp),
            (by rw [hr4]; rget_simp),
            by repeat rw [fetchPcsOfLeak_append]
               simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]
               rfl⟩
        · rintro ⟨⟨⟨rf7, dm7, cs7⟩, pc7⟩, tr7⟩ ⟨rfl, rfl, hra_7, ha0_7, ha1_7, hsp_7, htr7⟩
          refine byteStepCT_jal_step hTailJal (tgtOff := 0x46) (by decide) (by decide) ?_
          have ht8_01 : t8F = 0#32 ∨ t8F = 1#32 := by
            have h2n : 2 * n256 < 2 * 2 ^ 256 := by decide
            have hmulLt : 2 ^ 256 * t8F.toNat < 2 * 2 ^ 256 :=
              Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans hFLt h2n)
            have hle : t8F.toNat ≤ 1 := by omega
            by_cases h0 : t8F.toNat = 0
            · left
              apply BitVec.eq_of_toNat_eq
              exact h0
            · right
              apply BitVec.eq_of_toNat_eq
              change t8F.toNat = 1
              omega
          have hsp16 : sp' + 32#32 = sp - 16#32 := by
            dsimp only [sp']
            rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
            rfl
          have hsp12 : sp' + 36#32 = sp - 12#32 := by
            dsimp only [sp']
            rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
            rfl
          have hsp8 : sp' + 40#32 = sp - 8#32 := by
            dsimp only [sp']
            rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
            rfl
          have hsp4 : sp' + 44#32 = sp - 4#32 := by
            dsimp only [sp']
            rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
            rfl
          rw [hsp16, hsp12, hsp8, hsp4] at hd6
          dsimp only [sp'] at hd6
          have hlt' : evalWords32 tsF + t8F.toNat * 2 ^ 256 < 2 * n256 := by
            rw [Nat.mul_comm]
            exact hFLt
          refine eventually_trans _ _ _ _
            (csubN_ct (oRa := t8F) (oA0 := ra) (oA1 := outPtr)
              (R := Eq ((UInt32.ofBitVec bPtr).At (sp - 4#32)) ⋆ WordsAt bPtr bs ⋆ R)
              hspAl hoAl hraEv hFL hFL ht8_01 hlt'
              (rf7.set .x0 _) dm7 cs7 _
              (by rget_simp; exact hsp_7) (by rget_simp; exact ha0_7)
              (by rget_simp; exact ha1_7) (by rget_simp; exact hra_7)
              ((congrFun (by ac_rfl) dm7).mp hd6)) ?_
          rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, ⟨res, cand, hresL, hcandL, hresE, hdF⟩, ha0F, hspF, hraF,
            htrF⟩
          have hresSpec : evalWords32 res = ordMontMul (evalWords32 as_) (evalWords32 bs) ∧
              evalWords32 res < n256 := by
            have h1 : evalWords32 res = feMulModN (evalWords32 as_) (evalWords32 bs) := by
              rw [hresE, Nat.mul_comm t8F.toNat, hFE]
              rfl
            rw [h1]
            exact feMulModN_spec hAlt hBlt
          have hStkPack : WordsAt (sp - 48#32) (cand ++ [ra, outPtr, t8F, bPtr]) =
              WordsAt (sp - 48#32) cand ⋆ Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
              Eq ((UInt32.ofBitVec outPtr).At (sp - 12#32)) ⋆
              Eq ((UInt32.ofBitVec t8F).At (sp - 8#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp - 4#32)) := by
            rw [show cand ++ [ra, outPtr, t8F, bPtr] =
                  (((cand ++ [ra]) ++ [outPtr]) ++ [t8F]) ++ [bPtr] by simp,
                wordsAt_append_singleton (sp - 48#32) _ bPtr (by simp [hcandL]),
                wordsAt_append_singleton (sp - 48#32) _ t8F (by simp [hcandL]),
                wordsAt_append_singleton (sp - 48#32) _ outPtr (by simp [hcandL]),
                wordsAt_append_singleton (sp - 48#32) _ ra (by simp [hcandL])]
            simp only [List.length_append, List.length_singleton, hcandL]
            rw [show sp - 48#32 + 32#32 = sp - 16#32 from hsp16,
                show sp - 48#32 + 36#32 = sp - 12#32 from hsp12,
                show sp - 48#32 + 40#32 = sp - 8#32 from hsp8,
                show sp - 48#32 + 44#32 = sp - 4#32 from hsp4]
          refine .done _ ⟨rfl, ⟨res, cand ++ [ra, outPtr, t8F, bPtr], hresL, by simp [hcandL],
            hresSpec.1, hresSpec.2, ?_⟩, ha0F, hspF, hraF, ?_⟩
          · rw [hStkPack]
            exact (congrFun (by ac_rfl) dF.dmem).mp hdF
          · dsimp only at htrF htr7 htr6 htr5 htr4 htr3 htr2 htr1
            rw [htrF, fetchPcsOfLeak_append, htr7, htr6, htr5, htr4, htr3, htr2, htr1]
            simp only [fetchPcsOfLeak, feMulModNPcs, List.append_assoc, List.cons_append,
              List.nil_append]
            rfl

/-! ## 2. Reachable-PC Purity of `c2ModNImg` & `CoreIoExec` Lifts for All 4 Mod-N Ops -/

private noncomputable def sortedSub : List (BitVec 32) → List (BitVec 32) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xr, y :: yr => if x == y then sortedSub xr yr else sortedSub (x :: xr) yr

private theorem mem_of_sortedSub {xs ys : List (BitVec 32)}
    (h : sortedSub xs ys = true) {z : BitVec 32} (hz : z ∈ xs) : z ∈ ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => cases hz
    | cons _ _ => cases h
  | cons y yr ih =>
    cases xs with
    | nil => cases hz
    | cons x xr =>
      simp only [sortedSub] at h
      split at h
      · next hxy =>
        rcases List.mem_cons.mp hz with rfl | hzr
        · rw [beq_iff_eq.mp hxy]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih h hzr)
      · exact List.mem_cons_of_mem y (ih h hz)

private theorem mem_rep_append {α : Type} {f : Nat → List α} {step : List α}
    (h0 : f 0 = []) (hs : ∀ k, f (k + 1) = step ++ f k) {n : Nat} {x : α} (hx : x ∈ f n) :
    x ∈ step := by
  induction n with
  | zero => rw [h0] at hx; cases hx
  | succ k ih =>
    rw [hs, List.mem_append] at hx
    exact hx.elim id ih

private theorem mem_mn2MacPcs {n : Nat} {x : BitVec 32} (hx : x ∈ mn2MacPcs n) :
    x ∈ mn2MacPcs 2 := by
  match n with
  | 0 => cases hx
  | 1 => exact mem_of_sortedSub (xs := mn2MacPcs 1) (ys := mn2MacPcs 2) rfl hx
  | 2 => exact hx
  | k + 3 =>
    unfold mn2MacPcs at hx
    rw [List.mem_append] at hx
    rcases hx with h1 | h2
    · exact mem_of_sortedSub (ys := mn2MacPcs 2) rfl h1
    · exact mem_mn2MacPcs h2

private theorem c2ModNBase_pure_at {pc : BitVec 32}
    (hmem : pc ∈ csubN0Pcs ∨ pc ∈ cnegNPcs ∨ pc ∈ addModNPcs) :
    BioFetchPureAt c2ModNImg 0x05e4#32 pc := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]
    decide
  have hBasePure := bioFetchPureAt_of_halfStream (h0 := 0) hfit (by decide) c2ModNBase_stream_ok
  let baseBlock := blockPcs 0x05e4#32 (2 * 0)
    (sub8InitBody ++ sub8LoopBody ++
     [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
      (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)] ++
     csel8LoopBody ++
     [(2, ⟨.BNE .a5 .x0 (.int64 (-20))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
      (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩)] ++
     csubNPreBody ++ [(2, ⟨.JAL .ra (.int64 (-88))⟩)] ++ csubNMidBody ++
     csnFin1Body ++ [(2, ⟨.JAL .ra (.int64 (-64))⟩)] ++ csnFin2Body ++
     [(2, ⟨.JALR .x0 .ra (.int64 0)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] ++
     cnegNPreBody ++ [(2, ⟨.JAL .ra (.int64 (-134))⟩)] ++ cnegNMidBody ++
     [(2, ⟨.JAL .x0 (.int64 (-42))⟩)] ++
     addModNInitBody ++ addModNLoopBody ++
     [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.ADD .a1 .x0 .t0⟩),
      (2, ⟨.JAL .x0 (.int64 (-114))⟩)])
  let baseAll : List (BitVec 32) :=
    [0x05e4#32, 0x05e6#32] ++ sub8LoopPcs 1 ++ [0x0608#32] ++
    [0x060c#32] ++ csel8LoopPcs 1 ++ [0x0624#32] ++ [0x0628#32] ++
    [0x062a#32, 0x062c#32, 0x062e#32, 0x0630#32, 0x0632#32, 0x0634#32, 0x0636#32, 0x0638#32,
     0x063c#32] ++ [0x063e#32, 0x0640#32, 0x0644#32] ++
    [0x0648#32, 0x064a#32, 0x064c#32] ++ [0x064e#32, 0x0650#32, 0x0652#32, 0x0654#32] ++
    [0x0658#32, 0x065a#32, 0x065c#32, 0x065e#32, 0x0660#32, 0x0662#32, 0x0664#32, 0x0666#32,
     0x066a#32] ++ [0x066c#32, 0x066e#32, 0x0672#32] ++
    [0x0674#32, 0x0676#32, 0x0678#32] ++ addModNLoopPcs 1 ++ [0x069a#32, 0x069c#32]
  have hBaseAll : ∀ q ∈ baseAll, q ∈ baseBlock := fun _ hq =>
    mem_of_sortedSub (by decide +kernel) hq
  have hSub8 : ∀ q ∈ sub8BufPcs, q ∈ baseAll := fun q hq => by
    simp only [sub8BufPcs, List.mem_append] at hq
    simp only [baseAll, List.mem_append]
    rcases hq with (h | h) | h
    · simp only [h, true_or]
    · have h1 := mem_rep_append (f := sub8LoopPcs) rfl (fun _ => rfl) h
      have h2 : q ∈ sub8LoopPcs 1 := by simp only [sub8LoopPcs, List.append_nil]; exact h1
      simp only [h2, true_or, or_true]
    · simp only [h, true_or, or_true]
  have hCsel8 : ∀ q ∈ csel8Pcs, q ∈ baseAll := fun q hq => by
    simp only [csel8Pcs, List.mem_append] at hq
    simp only [baseAll, List.mem_append]
    rcases hq with (h | h) | h
    · simp only [h, true_or, or_true]
    · have h1 := mem_rep_append (f := csel8LoopPcs) rfl (fun _ => rfl) h
      have h2 : q ∈ csel8LoopPcs 1 := by simp only [csel8LoopPcs, List.append_nil]; exact h1
      simp only [h2, true_or, or_true]
    · simp only [h, true_or, or_true]
  have hCsnFin : ∀ q ∈ csnFinPcs, q ∈ baseAll := fun q hq => by
    simp only [csnFinPcs, List.mem_append] at hq
    rcases hq with (h | h) | h
    · simp only [baseAll, List.mem_append, h, true_or, or_true]
    · exact hCsel8 q h
    · simp only [baseAll, List.mem_append, h, true_or, or_true]
  have hCsubN : ∀ q ∈ csubNPcs, q ∈ baseAll := fun q hq => by
    simp only [csubNPcs, List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · simp only [baseAll, List.mem_append, h, true_or, or_true]
    · exact hSub8 q h
    · simp only [baseAll, List.mem_append, h, true_or, or_true]
    · exact hCsnFin q h
  refine hBasePure pc (hBaseAll pc ?_)
  rcases hmem with h | h | h
  · simp only [csubN0Pcs, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [baseAll, List.mem_append, List.mem_singleton, true_or, or_true]
    · exact hCsubN pc h
  · simp only [cnegNPcs, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · simp only [baseAll, List.mem_append, h, true_or, or_true]
    · exact hSub8 pc h
    · simp only [baseAll, List.mem_append, h, true_or, or_true]
    · exact hCsnFin pc h
  · simp only [addModNPcs, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · simp only [baseAll, List.mem_append, h, true_or, or_true]
    · have h1 := mem_rep_append (f := addModNLoopPcs) rfl (fun _ => rfl) h
      have h2 : pc ∈ addModNLoopPcs 1 := by simp only [addModNLoopPcs, List.append_nil]; exact h1
      simp only [baseAll, List.mem_append, h2, true_or, or_true]
    · simp only [baseAll, List.mem_append, h, or_true]
    · exact hCsubN pc h

theorem c2ModNImg_pure_at {pc : BitVec 32}
    (hmem : pc ∈ csubN0Pcs ∨ pc ∈ cnegNPcs ∨ pc ∈ addModNPcs ∨ pc ∈ feMulModNPcs) :
    BioFetchPureAt c2ModNImg 0x05e4#32 pc := by
  rcases hmem with h | h | h | h
  · exact c2ModNBase_pure_at (Or.inl h)
  · exact c2ModNBase_pure_at (Or.inr (Or.inl h))
  · exact c2ModNBase_pure_at (Or.inr (Or.inr h))
  · have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
      rw [c2ModNWords_length]
      decide
    have hMulPure := bioFetchPureAt_of_halfStream (h0 := 94) hfit (by decide) c2ModNMul_stream_ok
    let mulBlock := blockPcs 0x05e4#32 (2 * 94)
      (mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body ++
       [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩)] ++
       mn2PreBody ++ mn2ZeroBody ++
       [(2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩), (2, ⟨.ADDI .x26 .x0 (.int64 8)⟩)] ++
       mn2Outer1Body ++ [(2, ⟨.JAL .ra (.int64 (-128))⟩)] ++
       mn2Outer2Body ++ [(2, ⟨.JAL .ra (.int64 (-188))⟩)] ++
       mn2Outer3Body ++ [(4, ⟨.BNE .x26 .x0 (.int64 (-92))⟩)] ++
       mn2CopyInitBody ++ mn2CopyBody ++ [(2, ⟨.BNE .a5 .x0 (.int64 (-10))⟩)] ++
       mn2EpilBody ++ [(2, ⟨.JAL .x0 (.int64 (-356))⟩)])
    let mulAll : List (BitVec 32) :=
      mn2MacPcs 2 ++
      [0x06fc#32, 0x06fe#32, 0x0700#32, 0x0702#32, 0x0704#32, 0x0706#32] ++
      mn2ZeroPcs 1 ++ [0x0712#32] ++
      [0x0714#32, 0x0716#32, 0x0718#32, 0x071a#32, 0x071c#32, 0x071e#32, 0x0720#32] ++
      [0x0722#32, 0x0724#32, 0x0726#32, 0x072a#32, 0x072c#32, 0x072e#32, 0x0732#32, 0x0736#32,
       0x073a#32, 0x073c#32, 0x0740#32, 0x0742#32, 0x0746#32, 0x074a#32, 0x074c#32, 0x074e#32,
       0x0752#32, 0x0754#32, 0x0756#32, 0x0758#32, 0x075a#32, 0x075c#32] ++
      [0x075e#32, 0x0760#32, 0x0762#32, 0x0766#32, 0x0768#32, 0x076a#32, 0x076c#32, 0x076e#32,
       0x0770#32] ++
      [0x0774#32, 0x0776#32, 0x0778#32] ++
      mn2CopyPcs 1 ++ [0x0786#32, 0x0788#32, 0x078a#32, 0x078c#32, 0x078e#32]
    have hMulAll : ∀ q ∈ mulAll, q ∈ mulBlock := fun _ hq => mem_of_sortedSub (by decide +kernel) hq
    simp only [feMulModNPcs, List.mem_append] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact hMulPure pc (hMulAll pc (by simp only [mulAll, List.mem_append, h, true_or, or_true]))
    · have h1 := mem_rep_append (f := mn2ZeroPcs) rfl (fun _ => rfl) h
      have h2 : pc ∈ mn2ZeroPcs 1 := by simp only [mn2ZeroPcs, List.append_nil]; exact h1
      exact hMulPure pc (hMulAll pc (by simp only [mulAll, List.mem_append, h2, true_or, or_true]))
    · exact hMulPure pc (hMulAll pc (by simp only [mulAll, List.mem_append, h, true_or, or_true]))
    · have h1 := mem_rep_append (f := mn2OuterLoopPcs) rfl (fun _ => rfl) h
      simp only [mn2OuterIterPcs, List.mem_append] at h1
      refine hMulPure pc (hMulAll pc ?_)
      rcases h1 with (((h1 | h1) | h1) | h1) | h1
      · simp only [mulAll, List.mem_append, h1, true_or, or_true]
      · have h2 := mem_mn2MacPcs h1
        simp only [mulAll, List.mem_append, h2, true_or]
      · simp only [mulAll, List.mem_append, h1, true_or, or_true]
      · have h2 := mem_mn2MacPcs h1
        simp only [mulAll, List.mem_append, h2, true_or]
      · simp only [mulAll, List.mem_append, h1, true_or, or_true]
    · exact hMulPure pc (hMulAll pc (by simp only [mulAll, List.mem_append, h, true_or, or_true]))
    · have h1 := mem_rep_append (f := mn2CopyPcs) rfl (fun _ => rfl) h
      have h2 : pc ∈ mn2CopyPcs 1 := by simp only [mn2CopyPcs, List.append_nil]; exact h1
      exact hMulPure pc (hMulAll pc (by simp only [mulAll, List.mem_append, h2, true_or, or_true]))
    · exact hMulPure pc (hMulAll pc (by simp only [mulAll, List.mem_append, h, or_true]))
    · exact c2ModNBase_pure_at (Or.inl (List.mem_cons_of_mem _ h))

/-- **`csub_n0` (`0x0628`) `CoreIoExec` Lift on Core 2.** -/
theorem csubN0_io {sp valPtr ra : BitVec 32} {xs oldCand : List (BitVec 32)}
    {oRa oA0 oA1 : BitVec 32} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x05e4#32 0x44)
    (hspAl : isAligned .W32 sp = true) (hvAl : isAligned .W32 valPtr = true)
    (hraEv : ra.getLsbD 0 = false) (hxL : xs.length = 8) (hoL : oldCand.length = 8)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = valPtr)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      WordsAt (sp - 48#32) oldCand ⋆
      Eq ((UInt32.ofBitVec oRa).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec oA0).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (sp - 8#32)) ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = csubN0Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] csubN0Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (∃ (res cand : List (BitVec 32)), res.length = 8 ∧ cand.length = 8 ∧
        evalWords32 res = csubN (evalWords32 xs) ∧
        (ks'.data.dmem =⋆ WordsAt valPtr res ⋆ WordsAt 0x0a90#32 constNWords ⋆
          WordsAt (sp - 48#32) cand ⋆
          Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec valPtr).At (sp - 12#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp - 8#32)) ⋆ R)) ∧
      ks'.data.regs.get .a0 = valPtr ∧ ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = ra ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  have hev := csubN0_ct hspAl hvAl hraEv hxL hoL ks₀.data.regs ks₀.data.dmem ks₀.data.csrs []
    hsp ha0 hra hmem
  have hsub : SubImageAt (c23TextBytes 2) c2ModNImg 0#32 0x05e4#32 := c2ModNImg_subimage_text
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (∃ (res cand : List (BitVec 32)), res.length = 8 ∧ cand.length = 8 ∧
      evalWords32 res = csubN (evalWords32 xs) ∧
      (ms.data.dmem =⋆ WordsAt valPtr res ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt (sp - 48#32) cand ⋆
        Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec valPtr).At (sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp - 8#32)) ⋆ R)) ∧
    ms.data.regs.get .a0 = valPtr ∧ ms.data.regs.get .sp = sp ∧
    ms.data.regs.get .ra = ra ∧ fetchPcsOfLeak L = csubN0Pcs
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt c2ModNImg 0x05e4#32 pc) ∧ P st.ms L) ⟨ks₀, []⟩ :=
          by
    have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0x05e4#32 0x44⟩, []⟩ :
        MachineStateCT 32) = ⟨ks₀, []⟩ := by
      rcases ks₀ with ⟨⟨r, d, c⟩, pc⟩
      dsimp only at hpc₀
      subst hpc₀
      rfl
    rw [hks] at hev
    refine eventually_trans _ _ _ _ hev ?_
    rintro st ⟨hpc, hres, ha0', hsp', hra', htr⟩
    simp only [fetchPcsOfLeak, List.nil_append] at htr
    exact .done st ⟨st.leak, (List.nil_append _).symm,
      fun pc hp => c2ModNImg_pure_at (Or.inl (htr ▸ hp)), hpc, hres, ha0', hsp', hra', htr⟩
  obtain ⟨L, c', sh', ks', hEx, hrel', ⟨hpc', hres', ha0', hsp', hra', hLpc⟩, hdom', hoff'⟩ :=
    coreIoExec_of_eventually_subimage_fetchPure (P := P) hsub hrel₀ hlocal₀ hev'
  rw [hLpc] at hEx
  exact ⟨c', sh', ks', hEx, hrel', hpc', hres', ha0', hsp', hra', hdom', hoff'⟩

/-- **`cneg_n` (`0x0658`) `CoreIoExec` Lift on Core 2 (`neg ? n256 - x : x`).** -/
theorem cnegN_io {sp valPtr ra : BitVec 32} {xs oldCand : List (BitVec 32)}
    {oRa oA0 oA1 : BitVec 32} {R : Mem 32 → Prop} (neg : Bool)
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x05e4#32 0x74)
    (hspAl : isAligned .W32 sp = true) (hvAl : isAligned .W32 valPtr = true)
    (hraEv : ra.getLsbD 0 = false) (hxL : xs.length = 8) (hoL : oldCand.length = 8)
    (hlt : evalWords32 xs < n256)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = valPtr)
    (ha1 : ks₀.data.regs.get .a1 = if neg then BitVec.allOnes 32 else 0#32)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      WordsAt (sp - 48#32) oldCand ⋆
      Eq ((UInt32.ofBitVec oRa).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec oA0).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (sp - 8#32)) ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = cnegNPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] cnegNPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (∃ (res cand : List (BitVec 32)), res.length = 8 ∧ cand.length = 8 ∧
        evalWords32 res = (if neg then n256 - evalWords32 xs else evalWords32 xs) ∧
        (ks'.data.dmem =⋆ WordsAt valPtr res ⋆ WordsAt 0x0a90#32 constNWords ⋆
          WordsAt (sp - 48#32) cand ⋆
          Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec valPtr).At (sp - 12#32)) ⋆
          Eq ((UInt32.ofBitVec (if neg then BitVec.allOnes 32 else 0#32)).At (sp - 8#32)) ⋆ R)) ∧
      ks'.data.regs.get .a0 = valPtr ∧ ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = ra ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  have hev := cnegN_ct neg hspAl hvAl hraEv hxL hoL hlt
    ks₀.data.regs ks₀.data.dmem ks₀.data.csrs [] hsp ha0 ha1 hra hmem
  have hsub : SubImageAt (c23TextBytes 2) c2ModNImg 0#32 0x05e4#32 := c2ModNImg_subimage_text
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (∃ (res cand : List (BitVec 32)), res.length = 8 ∧ cand.length = 8 ∧
      evalWords32 res = (if neg then n256 - evalWords32 xs else evalWords32 xs) ∧
      (ms.data.dmem =⋆ WordsAt valPtr res ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt (sp - 48#32) cand ⋆
        Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec valPtr).At (sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec (if neg then BitVec.allOnes 32 else 0#32)).At (sp - 8#32)) ⋆ R)) ∧
    ms.data.regs.get .a0 = valPtr ∧ ms.data.regs.get .sp = sp ∧
    ms.data.regs.get .ra = ra ∧ fetchPcsOfLeak L = cnegNPcs
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt c2ModNImg 0x05e4#32 pc) ∧ P st.ms L) ⟨ks₀, []⟩ :=
          by
    have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0x05e4#32 0x74⟩, []⟩ :
        MachineStateCT 32) = ⟨ks₀, []⟩ := by
      rcases ks₀ with ⟨⟨r, d, c⟩, pc⟩
      dsimp only at hpc₀
      subst hpc₀
      rfl
    rw [hks] at hev
    refine eventually_trans _ _ _ _ hev ?_
    rintro st ⟨hpc, hres, ha0', hsp', hra', htr⟩
    simp only [fetchPcsOfLeak, List.nil_append] at htr
    exact .done st ⟨st.leak, (List.nil_append _).symm,
      fun pc hp => c2ModNImg_pure_at (Or.inr (Or.inl (htr ▸ hp))),
      hpc, hres, ha0', hsp', hra', htr⟩
  obtain ⟨L, c', sh', ks', hEx, hrel', ⟨hpc', hres', ha0', hsp', hra', hLpc⟩, hdom', hoff'⟩ :=
    coreIoExec_of_eventually_subimage_fetchPure (P := P) hsub hrel₀ hlocal₀ hev'
  rw [hLpc] at hEx
  exact ⟨c', sh', ks', hEx, hrel', hpc', hres', ha0', hsp', hra', hdom', hoff'⟩

/-- **`add_mod_n` (`0x0674`) `CoreIoExec` Lift on Core 2.** -/
theorem addModN_io {sp outPtr xPtr yPtr ra : BitVec 32}
    {oldWs xs ys oldCand : List (BitVec 32)} {oRa oA0 oA1 : BitVec 32} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x05e4#32 0x90)
    (hspAl : isAligned .W32 sp = true) (hoAl : isAligned .W32 outPtr = true)
    (hxAl : isAligned .W32 xPtr = true) (hyAl : isAligned .W32 yPtr = true)
    (hraEv : ra.getLsbD 0 = false)
    (hoL : oldWs.length = 8) (hxL : xs.length = 8) (hyL : ys.length = 8) (hcL : oldCand.length = 8)
    (hsumLt : evalWords32 xs + evalWords32 ys < 2 * n256)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = outPtr)
    (ha1 : ks₀.data.regs.get .a1 = xPtr) (ha2 : ks₀.data.regs.get .a2 = yPtr)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt outPtr oldWs ⋆ WordsAt xPtr xs ⋆
      WordsAt 0x0a90#32 constNWords ⋆ WordsAt (sp - 48#32) oldCand ⋆
      Eq ((UInt32.ofBitVec oRa).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec oA0).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (sp - 8#32)) ⋆ R)
    (hyAli : (yPtr = outPtr ∧ ys = oldWs) ∨ ∃ Ry, R = WordsAt yPtr ys ⋆ Ry) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = addModNPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] addModNPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (∃ (res cand : List (BitVec 32)) (cOut : BitVec 32), res.length = 8 ∧ cand.length = 8 ∧
        evalWords32 res = (evalWords32 xs + evalWords32 ys) % n256 ∧
        (ks'.data.dmem =⋆ WordsAt outPtr res ⋆ WordsAt xPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
          WordsAt (sp - 48#32) cand ⋆
          Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec outPtr).At (sp - 12#32)) ⋆
          Eq ((UInt32.ofBitVec cOut).At (sp - 8#32)) ⋆ R)) ∧
      ks'.data.regs.get .a0 = outPtr ∧ ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = ra ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  have hev := addModN_ct hspAl hoAl hxAl hyAl hraEv hoL hxL hyL hcL hsumLt
    ks₀.data.regs ks₀.data.dmem ks₀.data.csrs [] hsp ha0 ha1 ha2 hra hmem hyAli
  have hsub : SubImageAt (c23TextBytes 2) c2ModNImg 0#32 0x05e4#32 := c2ModNImg_subimage_text
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (∃ (res cand : List (BitVec 32)) (cOut : BitVec 32), res.length = 8 ∧ cand.length = 8 ∧
      evalWords32 res = (evalWords32 xs + evalWords32 ys) % n256 ∧
      (ms.data.dmem =⋆ WordsAt outPtr res ⋆ WordsAt xPtr xs ⋆
        WordsAt 0x0a90#32 constNWords ⋆ WordsAt (sp - 48#32) cand ⋆
        Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec outPtr).At (sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec cOut).At (sp - 8#32)) ⋆ R)) ∧
    ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .sp = sp ∧
    ms.data.regs.get .ra = ra ∧ fetchPcsOfLeak L = addModNPcs
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt c2ModNImg 0x05e4#32 pc) ∧ P st.ms L) ⟨ks₀, []⟩ :=
          by
    have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0x05e4#32 0x90⟩, []⟩ :
        MachineStateCT 32) = ⟨ks₀, []⟩ := by
      rcases ks₀ with ⟨⟨r, d, c⟩, pc⟩
      dsimp only at hpc₀
      subst hpc₀
      rfl
    rw [hks] at hev
    refine eventually_trans _ _ _ _ hev ?_
    rintro st ⟨hpc, hres, ha0', hsp', hra', htr⟩
    simp only [fetchPcsOfLeak, List.nil_append] at htr
    exact .done st ⟨st.leak, (List.nil_append _).symm,
      fun pc hp => c2ModNImg_pure_at (Or.inr (Or.inr (Or.inl (htr ▸ hp)))),
      hpc, hres, ha0', hsp', hra', htr⟩
  obtain ⟨L, c', sh', ks', hEx, hrel', ⟨hpc', hres', ha0', hsp', hra', hLpc⟩, hdom', hoff'⟩ :=
    coreIoExec_of_eventually_subimage_fetchPure (P := P) hsub hrel₀ hlocal₀ hev'
  rw [hLpc] at hEx
  exact ⟨c', sh', ks', hEx, hrel', hpc', hres', ha0', hsp', hra', hdom', hoff'⟩

/-- **`fe_mul_mod_n` (`0x06fc`) `CoreIoExec` Lift on Core 2 (`ordMontMul`).** -/
theorem feMulModN_io {sp outPtr aPtr bPtr ra : BitVec 32}
    {oldWs as_ bs oldStk : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x05e4#32 0x118)
    (hspAl : isAligned .W32 sp = true) (hoAl : isAligned .W32 outPtr = true)
    (haAl : isAligned .W32 aPtr = true) (hbAl : isAligned .W32 bPtr = true)
    (hraEv : ra.getLsbD 0 = false)
    (hoL : oldWs.length = 8) (haL : as_.length = 8) (hbL : bs.length = 8)
    (hstkL : oldStk.length = 12)
    (hAlt : evalWords32 as_ < n256) (hBlt : evalWords32 bs < n256)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = outPtr)
    (ha1 : ks₀.data.regs.get .a1 = aPtr) (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt outPtr oldWs ⋆ WordsAt bPtr bs ⋆
      WordsAt 0x0a90#32 constNWords ⋆ WordsAt (sp - 48#32) oldStk ⋆ R)
    (haAli : (aPtr = outPtr ∧ as_ = oldWs) ∨ ∃ Ra, R = WordsAt aPtr as_ ⋆ Ra) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = feMulModNPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] feMulModNPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (∃ (res newStk : List (BitVec 32)), res.length = 8 ∧ newStk.length = 12 ∧
        evalWords32 res = ordMontMul (evalWords32 as_) (evalWords32 bs) ∧
        evalWords32 res < n256 ∧
        (ks'.data.dmem =⋆ WordsAt outPtr res ⋆ WordsAt bPtr bs ⋆
          WordsAt 0x0a90#32 constNWords ⋆ WordsAt (sp - 48#32) newStk ⋆ R)) ∧
      ks'.data.regs.get .a0 = outPtr ∧ ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = ra ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  have hev := feMulModN_ct hspAl hoAl haAl hbAl hraEv hoL haL hbL hstkL hAlt hBlt
    ks₀.data.regs ks₀.data.dmem ks₀.data.csrs [] hsp ha0 ha1 ha2 hra hmem haAli
  have hsub : SubImageAt (c23TextBytes 2) c2ModNImg 0#32 0x05e4#32 := c2ModNImg_subimage_text
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (∃ (res newStk : List (BitVec 32)), res.length = 8 ∧ newStk.length = 12 ∧
      evalWords32 res = ordMontMul (evalWords32 as_) (evalWords32 bs) ∧
      evalWords32 res < n256 ∧
      (ms.data.dmem =⋆ WordsAt outPtr res ⋆ WordsAt bPtr bs ⋆
        WordsAt 0x0a90#32 constNWords ⋆ WordsAt (sp - 48#32) newStk ⋆ R)) ∧
    ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .sp = sp ∧
    ms.data.regs.get .ra = ra ∧ fetchPcsOfLeak L = feMulModNPcs
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt c2ModNImg 0x05e4#32 pc) ∧ P st.ms L) ⟨ks₀, []⟩ :=
          by
    have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0x05e4#32 0x118⟩, []⟩ :
        MachineStateCT 32) = ⟨ks₀, []⟩ := by
      rcases ks₀ with ⟨⟨r, d, c⟩, pc⟩
      dsimp only at hpc₀
      subst hpc₀
      rfl
    rw [hks] at hev
    refine eventually_trans _ _ _ _ hev ?_
    rintro st ⟨hpc, hres, ha0', hsp', hra', htr⟩
    simp only [fetchPcsOfLeak, List.nil_append] at htr
    exact .done st ⟨st.leak, (List.nil_append _).symm,
      fun pc hp => c2ModNImg_pure_at (Or.inr (Or.inr (Or.inr (htr ▸ hp)))),
      hpc, hres, ha0', hsp', hra', htr⟩
  obtain ⟨L, c', sh', ks', hEx, hrel', ⟨hpc', hres', ha0', hsp', hra', hLpc⟩, hdom', hoff'⟩ :=
    coreIoExec_of_eventually_subimage_fetchPure (P := P) hsub hrel₀ hlocal₀ hev'
  rw [hLpc] at hEx
  exact ⟨c', sh', ks', hEx, hrel', hpc', hres', ha0', hsp', hra', hdom', hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
