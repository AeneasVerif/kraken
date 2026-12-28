/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384Sec1CompProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `parse_sec1_pubkey` (`P384Sec1Proof`)

Exact machine-code lifting directly over `P384SafeSteps` (`0x6009_0336`, 784 B = 196 words stack):
- `parse_sec1_pubkey_spec`: exact strict SEC1 v2.0 public-key decoder matching
  `parseSec1PubkeySpec` across uncompressed (`0x04`, 97 B), compressed (`0x02`/`0x03`, 49 B),
  and all malformed / off-curve / non-canonical inputs!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 5. Uncompressed SEC1 (`0x04`) & Other-Tag Helpers (`0x6009_03ec..0x6009_049e`) -/

private theorem parse_sec1_uncomp_curve {st0 st4 : MachineState 32}
    {ra sp pOut pSec oldTag : BitVec 32} {oldX oldY : Fe12} {xNat yNat : Nat}
    {bs : Nat → UInt8} {ws2 wPad0 wSv : Nat → BitVec 32} {vals2 : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hXLt : xNat < p384) (hYLt : yNat < p384)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hV0 : vals2 0 = fe12OfNat xNat) (hV1 : vals2 1 = fe12OfNat yNat)
    (hPc4 : st4.pc = p384Pc64 0x60090440#32)
    (hCal4 : p384CalleeOfRf st4.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := sp - 400#32, s0 := pOut, s1 := pSec + 49#32 })
    (hMem4' : st4.data.dmem =⋆ stackSep (sp - 400#32) 96 ws2 ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆
      (fe12Arr (sp - 400#32) 8 vals2 ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n stF wsSp', P384SafeSteps n st4 stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      parseSec1Post sp pOut pSec 97 oldX oldY bs wsSp' frame stF.data.dmem
        (if montSqr (montMul yNat p384R2) = curveRhsMont (montMul xNat p384R2)
         then some (montMul xNat p384R2, montMul yNat p384R2) else none) := by
  let spB : BitVec 32 := sp - 400#32
  have hSpBToNat : spB.toNat = sp.toNat - 400 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 400 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrWrap : spB.toNat + 48 * 8 ≤ 2 ^ 32 := by omega
  have hXVal : fe12Val (fe12OfNat xNat) = xNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hXLt p384_lt_R384)
  have hYVal : fe12Val (fe12OfNat yNat) = yNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hYLt p384_lt_R384)
  let c5Raw : P384Callee := { p384CalleeOfRf st4.data.regs with s1 := RO_R2_MOD_P }
  obtain ⟨r5a, st5a, hP5a, hPc5a, hR5a, hOut5a, hDm5a⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x60090440#32, 4, .LUI .s1 (.int64 393361)),
        (0x60090444#32, 4, .ADDI .s1 .s1 (.int64 388)),
        (0x60090448#32, 2, .ADDI .a0 .sp (.int64 96)),
        (0x6009044a#32, 2, .ADD .a1 .x0 .sp),
        (0x6009044c#32, 2, .ADD .a2 .x0 .s1) ])
      (by decide +kernel) hPc4
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st4.data.regs.X2 + 96#32, 0#32 + st4.data.regs.X2, 0#32 + RO_R2_MOD_P, c5Raw) rfl
  obtain ⟨st5c, hCallM1, hPc5c, hRa5c, hR5c, hDm5c⟩ :=
    p384Step_call_at 0x6009044e#32 PC_FE_MUL 0 1068 hPc5a
  have hCal5c : p384CalleeOfRf st5c.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := RO_R2_MOD_P } := by
    have hEq : p384CalleeOfSym r5a = c5Raw := congrArg (fun q => q.2.2.2) hOut5a
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR5c)]
    unfold p384CalleeOfRf
    rw [hR5a .sp, hR5a .gp, hR5a .tp, hR5a .s0, hR5a .s1, hR5a .s2, hR5a .s3, hR5a .s4,
        hR5a .s5, hR5a .s6, hR5a .s7, hR5a .s8, hR5a .s9, hR5a .s10, hR5a .s11]
    change p384CalleeOfSym r5a = _
    rw [hEq]
    dsimp only [c5Raw]
    rw [hCal4]
    rfl
  obtain ⟨r20, hOp20, hCl20⟩ :=
    fe12Arr_open2 (base := spB) (n := 8) (dst := 2) (src := 0) (vals := vals2)
      (by omega) (by omega) (by omega)
  rw [show BitVec.ofNat 32 (48 * 2) = 96#32 from rfl,
    show BitVec.ofNat 32 (48 * 0) = 0#32 from rfl, BitVec.add_zero] at hOp20 hCl20
  obtain ⟨roPR2, hRoPR2⟩ := rodata_pull_P_R2P
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  have hSp5c : st5c.data.regs.get .sp = spB := congrArg P384Callee.sp hCal5c
  have hStk5 := stackSep_borrow spB 40 56 ws2 (by omega)
  obtain ⟨nM1, st5, ws5a, hM1, hPc5, _, hAbi5, hMem5⟩ :=
    fe_mul_p_spec (wsSp := fun i => ws2 (40 + i)) (old := vals2 2) (a := vals2 0)
      (b := R2_MOD_P_FE)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 56)) 40 ws2 ⋆
        ((P384Region.word spB 0 wPad0).asSep ⋆ (r20 ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 97 bs).asSep ⋆ (roPR2 ⋆ frame))))))))
      hPc5c hRa5c (by decide) hSp5c hSpBAl (by omega)
      (by
        simpa [hSp4] using ((hR5c .a0 (by decide)).trans
          ((hR5a .a0).trans (congrArg Prod.fst hOut5a))))
      (by
        simpa [hSp4] using ((hR5c .a1 (by decide)).trans
          ((hR5a .a1).trans (congrArg (fun q => q.2.1) hOut5a))))
      (by
        simpa using ((hR5c .a2 (by decide)).trans
          ((hR5a .a2).trans (congrArg (fun q => q.2.2.1) hOut5a))))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) hSpBAl (by omega) (by decide) (by decide)
      (by rw [hV0, hXVal]; exact hXLt) (by rw [fe12Val_R2_MOD_P]; exact p384R2_lt)
      (by
        rw [hDm5c, hDm5a]
        dsimp only [spB] at hStk5 hOp20 hMem4' ⊢
        rw [show (96 : Nat) = 40 + 56 from rfl, hStk5, hOp20, hRoPR2] at hMem4'
        fperm)
  rw [hV0, hXVal, fe12Val_R2_MOD_P] at hMem5
  rw [hV0] at hCl20
  let xmNat := montMul xNat p384R2
  let xmFe : Fe12 := fe12OfNat xmNat
  have hXmVal : fe12Val xmFe = xmNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montMul_lt _ _) p384_lt_R384)
  let vals3 := fe12Upd vals2 2 xmFe
  obtain ⟨ws5, hMem5'⟩ := stackSep_return (spB := spB) (nDrop := 40) (nUse := 56) (by omega)
    (dmem := st5.data.dmem)
    (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals3 ⋆
      ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
    (by rw [← hCl20 xmFe, hRoPR2]; fperm)
  rw [show (40 + 56 : Nat) = 96 from rfl] at hMem5'
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := RO_R2_MOD_P } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi5, hCal5c]
  obtain ⟨st5c2, hC6, hPc5c2, hRa5c2, hA0_6, hA1_6, hA2_6, hAbi5c2, hDm5c2⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090456#32, 2, .ADDI .a0 .sp (.int64 144)),
        (0x60090458#32, 2, .ADDI .a1 .sp (.int64 48)),
        (0x6009045a#32, 2, .ADD .a2 .x0 .s1) ])
      (by decide +kernel) hPc5 (pcCall := 0x6009045c#32) (target := PC_FE_MUL)
      (hi := 0) (lo := 1054)
      (vA0 := st5.data.regs.X2 + 144#32) (vA1 := st5.data.regs.X2 + 48#32)
      (vA2 := 0#32 + st5.data.regs.X9) rfl
  obtain ⟨r31, hOp31, hCl31⟩ :=
    fe12Arr_open2 (base := spB) (n := 8) (dst := 3) (src := 1) (vals := vals3)
      (by omega) (by omega) (by omega)
  rw [show BitVec.ofNat 32 (48 * 3) = 144#32 from rfl,
    show BitVec.ofNat 32 (48 * 1) = 48#32 from rfl] at hOp31 hCl31
  have hv3_1 : vals3 1 = fe12OfNat yNat := by simp [vals3, hV1, fe12Upd]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  have hS1_5 : st5.data.regs.X9 = RO_R2_MOD_P := congrArg P384Callee.s1 hCal5
  have hStk6 := stackSep_borrow spB 40 56 ws5 (by omega)
  obtain ⟨nM2, st6, ws6a, hM2, hPc6, _, hAbi6, hMem6⟩ :=
    fe_mul_p_spec (wsSp := fun i => ws5 (40 + i)) (old := vals3 3) (a := vals3 1)
      (b := R2_MOD_P_FE)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 56)) 40 ws5 ⋆
        ((P384Region.word spB 0 wPad0).asSep ⋆ (r31 ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 97 bs).asSep ⋆ (roPR2 ⋆ frame))))))))
      hPc5c2 hRa5c2 (by decide) ((hAbi5c2 .sp rfl).trans hSp5) hSpBAl (by omega)
      (by simpa [hSp5] using hA0_6) (by simpa [hSp5] using hA1_6)
      (by simpa [hS1_5] using hA2_6)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by decide) (by decide)
      (by rw [hv3_1, hYVal]; exact hYLt) (by rw [fe12Val_R2_MOD_P]; exact p384R2_lt)
      (by
        rw [hDm5c2]
        rw [show (96 : Nat) = 40 + 56 from rfl, hStk6, hOp31, hRoPR2] at hMem5'
        fperm)
  rw [hv3_1, hYVal, fe12Val_R2_MOD_P] at hMem6
  rw [hv3_1] at hCl31
  let ymNat := montMul yNat p384R2
  let ymFe : Fe12 := fe12OfNat ymNat
  have hYmVal : fe12Val ymFe = ymNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montMul_lt _ _) p384_lt_R384)
  let vals4 := fe12Upd vals3 3 ymFe
  obtain ⟨ws6, hMem6'⟩ := stackSep_return (spB := spB) (nDrop := 40) (nUse := 56) (by omega)
    (dmem := st6.data.dmem)
    (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals4 ⋆
      ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
    (by rw [← hCl31 ymFe, hRoPR2]; fperm)
  rw [show (40 + 56 : Nat) = 96 from rfl] at hMem6'
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := RO_R2_MOD_P } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c2.trans hAbi6), hCal5]
  obtain ⟨st6c, hC7, hPc6c, hRa6c, hA0_7, hA1_7, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090464#32, 2, .ADDI .a0 .sp (.int64 192)),
        (0x60090466#32, 2, .ADDI .a1 .sp (.int64 144)) ])
      (by decide +kernel) hPc6 (pcCall := 0x60090468#32) (target := PC_FE_SQR)
      (hi := 0) (lo := 1060)
      (vA0 := st6.data.regs.X2 + 192#32) (vA1 := st6.data.regs.X2 + 144#32) rfl
  have hv4_3 : vals4 3 = ymFe := by simp [vals4]
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  obtain ⟨nSq, st7, ws7, hSq, hPc7, hAbi7, hMem7⟩ :=
    arr_fe_sqr_slot (base := spB) (nCal := 96) (n := 8) (dst := 4) (src := 3)
      (vals := vals4) (wsSp := ws6)
      (frame := (P384Region.word spB 0 wPad0).asSep ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 97 bs).asSep ⋆ frame)))))
      (by omega) (by omega) (by omega) (by omega) (by omega) hSpBAl hArrWrap
      hPc6c hRa6c (by decide) ((hAbi6c .sp rfl).trans hSp6) hSpBAl
      (by simpa [hSp6] using hA0_7) (by simpa [hSp6] using hA1_7)
      (by rw [hv4_3, hYmVal]; exact montMul_lt _ _) (by rw [hDm6c]; fperm)
  rw [hv4_3, hYmVal] at hMem7
  let lhsFe : Fe12 := fe12OfNat (montSqr ymNat)
  have hLhsVal : fe12Val lhsFe = montSqr ymNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montSqr_lt _) p384_lt_R384)
  let vals5 := fe12Upd vals4 4 lhsFe
  have hCal7 : p384CalleeOfRf st7.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := RO_R2_MOD_P } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  obtain ⟨st7c, hC8, hPc7c, hRa7c, hA0_8, hA1_8, hAbi7c, hDm7c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090470#32, 2, .ADDI .a0 .sp (.int64 240)),
        (0x60090472#32, 2, .ADDI .a1 .sp (.int64 96)) ])
      (by decide +kernel) hPc7 (pcCall := 0x60090474#32) (target := PC_CURVE_RHS)
      (hi := 1) (lo := -1650)
      (vA0 := st7.data.regs.X2 + 240#32) (vA1 := st7.data.regs.X2 + 96#32) rfl
  obtain ⟨r52, hOp52, hCl52⟩ :=
    fe12Arr_open2 (base := spB) (n := 8) (dst := 5) (src := 2) (vals := vals5)
      (by omega) (by omega) (by omega)
  rw [show BitVec.ofNat 32 (48 * 5) = 240#32 from rfl,
    show BitVec.ofNat 32 (48 * 2) = 96#32 from rfl] at hOp52 hCl52
  have hv5_2 : vals5 2 = xmFe := by simp [vals5, vals4, vals3, fe12Upd]
  have hSp7 : st7.data.regs.X2 = spB := congrArg P384Callee.sp hCal7
  obtain ⟨nRhs, st8, ws8, hRhs, hPc8, _, hAbi8, hMem8⟩ :=
    curve_rhs_spec (wsSp := ws7) (old := vals5 5) (x := vals5 2)
      (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (r52 ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 97 bs).asSep ⋆ frame))))))
      hPc7c hRa7c (by decide) ((hAbi7c .sp rfl).trans hSp7) hSpBAl (by omega)
      (by simpa [hSp7] using hA0_8) (by simpa [hSp7] using hA1_8)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hv5_2, hXmVal]; exact montMul_lt _ _)
      (by rw [hDm7c]; rw [hOp52] at hMem7; fperm)
  rw [hv5_2, hXmVal] at hMem8
  rw [hv5_2] at hCl52
  let rhsFe : Fe12 := fe12OfNat (curveRhsMont xmNat)
  have hRhsVal : fe12Val rhsFe = curveRhsMont xmNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (curveRhsMont_lt _) p384_lt_R384)
  let vals6 := fe12Upd vals5 5 rhsFe
  have hMem8' : st8.data.dmem =⋆ stackSep spB 96 ws8 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
      (fe12Arr spB 8 vals6 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))) := by
    rw [← hCl52 rhsFe]
    fperm
  have hCal8 : p384CalleeOfRf st8.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := RO_R2_MOD_P } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi7c.trans hAbi8), hCal7]
  obtain ⟨st8c, hC9, hPc8c, hRa8c, hA0_9, hA1_9, hAbi8c, hDm8c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x6009047c#32, 2, .ADDI .a0 .sp (.int64 192)),
        (0x6009047e#32, 2, .ADDI .a1 .sp (.int64 240)) ])
      (by decide +kernel) hPc8 (pcCall := 0x60090480#32) (target := PC_FE_NE)
      (hi := 1) (lo := -1132)
      (vA0 := st8.data.regs.X2 + 192#32) (vA1 := st8.data.regs.X2 + 240#32) rfl
  obtain ⟨r45, hOp45, _⟩ :=
    fe12Arr_open2 (base := spB) (n := 8) (dst := 4) (src := 5) (vals := vals6)
      (by omega) (by omega) (by omega)
  rw [show BitVec.ofNat 32 (48 * 4) = 192#32 from rfl,
    show BitVec.ofNat 32 (48 * 5) = 240#32 from rfl] at hOp45
  have hv6_4 : vals6 4 = lhsFe := by simp [vals6, vals5, fe12Upd]
  have hv6_5 : vals6 5 = rhsFe := by simp [vals6]
  have hSp8 : st8.data.regs.X2 = spB := congrArg P384Callee.sp hCal8
  have hStk9 := stackSep_borrow spB 92 4 ws8 (by omega)
  obtain ⟨nNe, st9, ws9a, hNe, hPc9, _, hA0_ne, hAbi9, hMem9⟩ :=
    fe_ne_spec (a := lhsFe) (b := rhsFe) (wsSp := fun i => ws8 (92 + i))
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 4)) 92 ws8 ⋆
        ((P384Region.word spB 0 wPad0).asSep ⋆ (r45 ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))))
      hPc8c hRa8c (by decide) ((hAbi8c .sp rfl).trans hSp8) hSpBAl (by omega)
      (by simpa [hSp8] using hA0_9) (by simpa [hSp8] using hA1_9)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by
        rw [hDm8c]
        rw [show (96 : Nat) = 92 + 4 from rfl, hStk9, hOp45, hv6_4, hv6_5] at hMem8'
        fperm)
  rw [hLhsVal, hRhsVal] at hA0_ne
  obtain ⟨ws9, hMem9'⟩ := stackSep_return (spB := spB) (nDrop := 92) (nUse := 4) (by omega)
    (dmem := st9.data.dmem)
    (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals6 ⋆
      ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
    (by rw [hOp45, hv6_4, hv6_5]; fperm)
  rw [show (92 + 4 : Nat) = 96 from rfl] at hMem9'
  have hCal9 : p384CalleeOfRf st9.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := RO_R2_MOD_P } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi8c.trans hAbi9), hCal8]
  have hBrEq := p384Step_bne_at 0x60090488#32 2 .a0 .x0 66 hPc9
  have hX0_9 : st9.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_ne, hX0_9] at hBrEq
  have hPref :=
    (((((hP5a.trans hCallM1).trans hM1).trans (hC6.trans hM2)).trans
      ((hC7.trans hSq).trans (hC8.trans hRhs))).trans (hC9.trans hNe))
  by_cases hCurve : montSqr ymNat = curveRhsMont xmNat
  · have hCurve' : montSqr (montMul yNat p384R2) = curveRhsMont (montMul xNat p384R2) := hCurve
    simp only [hCurve', ↓reduceIte]
    simp only [hCurve, ne_eq, not_true_eq_false, show (0#32 != 0#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at hBrEq
    rw [show 0x60090488#32 + BitVec.ofNat 32 2 = 0x6009048a#32 by decide] at hBrEq
    obtain ⟨st9c, hC10, hPc9c, hRa9c, hA0_10, hA1_10, hA2_10, hAbi9c, hDm9c⟩ :=
      p384Pure_then_call3 (tr :=
        [ (0x6009048a#32, 2, .ADDI .a0 .sp (.int64 288)),
          (0x6009048c#32, 2, .ADDI .a1 .sp (.int64 96)),
          (0x6009048e#32, 4, .ADDI .a2 .x0 (.int64 48)) ])
        (by decide +kernel)
        (show (⟨st9.data, p384Pc64 0x6009048a#32⟩ : MachineState 32).pc =
          p384Pc64 0x6009048a#32 from rfl)
        (pcCall := 0x60090492#32) (target := PC_MEMCPY) (hi := 1) (lo := -1072)
        (vA0 := st9.data.regs.X2 + 288#32) (vA1 := st9.data.regs.X2 + 96#32)
        (vA2 := 0#32 + 48#32) rfl
    obtain ⟨r62, hOp62, hCl62⟩ :=
      fe12Arr_open2 (base := spB) (n := 8) (dst := 6) (src := 2) (vals := vals6)
        (by omega) (by omega) (by omega)
    rw [show BitVec.ofNat 32 (48 * 6) = 288#32 from rfl,
      show BitVec.ofNat 32 (48 * 2) = 96#32 from rfl] at hOp62 hCl62
    have hv6_2 : vals6 2 = xmFe := by simp [vals6, hv5_2, fe12Upd]
    have hSp9 : st9.data.regs.X2 = spB := congrArg P384Callee.sp hCal9
    obtain ⟨nCp, st10, hCp, hPc10, _, _, hAbi10, hMem10⟩ :=
      memcpy_fe12_spec (xDst := vals6 6) (xSrc := vals6 2)
        (frame := stackSep spB 96 ws9 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆ (r62 ⋆
          ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))))
        hPc9c hRa9c (by decide)
        (by simpa [hSp9] using hA0_10) (by simpa [hSp9] using hA1_10) (by simpa using hA2_10)
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [hDm9c]; rw [hOp62] at hMem9'; fperm)
    rw [hv6_2] at hMem10 hCl62
    let vals7 := fe12Upd vals6 6 xmFe
    have hMem10' : st10.data.dmem =⋆ stackSep spB 96 ws9 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        (fe12Arr spB 8 vals7 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))) := by
      rw [← hCl62 xmFe]
      fperm
    have hCal10 : p384CalleeOfRf st10.data.regs =
        { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := RO_R2_MOD_P } := by
      rw [p384CalleeOfRf_eq_of_abi (hAbi9c.trans hAbi10), hCal9]
    obtain ⟨r11, st11a, hP11a, hPc11a, hR11a, hOut11a, hDm11a⟩ :=
      p384Trace_pure_checkpoint (tr :=
        [ (0x6009049a#32, 2, .ADDI .a0 .sp (.int64 336)),
          (0x6009049c#32, 2, .ADDI .a1 .sp (.int64 144)) ])
        (by decide +kernel) hPc10
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
        (st10.data.regs.X2 + 336#32, st10.data.regs.X2 + 144#32,
          p384CalleeOfRf st10.data.regs) rfl
    obtain ⟨st11, hJmp, hPc11, hR11, hDm11⟩ :=
      p384Step_j_at 0x6009049e#32 0x60090518#32 2 122 hPc11a
    have hSp10 : st10.data.regs.X2 = spB := congrArg P384Callee.sp hCal10
    have hCal11 : p384CalleeOfRf st11.data.regs =
        { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := RO_R2_MOD_P } := by
      rw [hR11, ← hCal10]
      have hEq := congrArg (fun q => q.2.2) hOut11a
      unfold p384CalleeOfRf
      rw [hR11a .sp, hR11a .gp, hR11a .tp, hR11a .s0, hR11a .s1, hR11a .s2, hR11a .s3,
          hR11a .s4, hR11a .s5, hR11a .s6, hR11a .s7, hR11a .s8, hR11a .s9,
          hR11a .s10, hR11a .s11]
      exact hEq
    obtain ⟨nOk, stF, wsSp', hOk, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_sec1_ok_518 (stOk := st11) (dstSlot := 7) (srcSlot := 3) (valsOk := vals7)
        (xmFe := xmFe) (ymFe := ymFe)
        (frame := (P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3
        (by omega) (by omega) (by omega)
        (by simp [vals7, fe12Upd]) (by simp [vals7, vals6, vals5, hv4_3, fe12Upd]) hPc11
        (congrArg P384Callee.sp hCal11) (congrArg P384Callee.s0 hCal11)
        (by
          rw [hR11]
          have h1 := (hR11a .a0).trans (congrArg Prod.fst hOut11a)
          simpa [hSp10, spB] using h1)
        (by
          rw [hR11]
          have h1 := (hR11a .a1).trans (congrArg (fun q => q.2.1) hOut11a)
          simpa [hSp10, spB] using h1)
        (by
          have hS1' : st11.data.regs.get .s1 = RO_R2_MOD_P := congrArg P384Callee.s1 hCal11
          have hS2' : st11.data.regs.get .s2 = (p384CalleeOfRf st0.data.regs).s2 :=
            congrArg P384Callee.s2 hCal11
          change p384CalleeOfRf st11.data.regs = _
          rw [hCal11, hS1', hS2'])
        (by rw [hDm11, hDm11a]; dsimp only [spB] at hMem10' ⊢; exact hMem10')
    exact ⟨_, stF, wsSp',
      ((hPref.trans hBrEq).trans (hC10.trans hCp)).trans ((hP11a.trans hJmp).trans hOk),
      hPcF, hRaF, hAbiF, (parseSec1Post_some ..).mpr hMemF⟩
  · have hCurve' : montSqr (montMul yNat p384R2) ≠ curveRhsMont (montMul xNat p384R2) := hCurve
    simp only [hCurve', ↓reduceIte]
    simp only [hCurve, ne_eq, not_false_eq_true, show (1#32 != 0#32) = true by decide,
      ↓reduceIte] at hBrEq
    rw [show 0x60090488#32 + (66 : Int64).toBitVec.setWidth 32 = 0x600904ca#32 by decide] at hBrEq
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_sec1_err (stE := ⟨st9.data, p384Pc64 0x600904ca#32⟩) (valsE := vals6)
        (frame := affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 rfl
        (congrArg P384Callee.sp hCal9) (congrArg P384Callee.s0 hCal9)
        (by
          have hS1' : st9.data.regs.get .s1 = RO_R2_MOD_P := congrArg P384Callee.s1 hCal9
          have hS2' : st9.data.regs.get .s2 = (p384CalleeOfRf st0.data.regs).s2 :=
            congrArg P384Callee.s2 hCal9
          change p384CalleeOfRf st9.data.regs = _
          rw [hCal9, hS1', hS2'])
        (by dsimp only [spB] at hMem9' ⊢; exact hMem9')
    exact ⟨_, stF, wsSp', (hPref.trans hBrEq).trans hE, hPcF, hRaF, hAbiF,
      (parseSec1Post_none ..).mpr hMemF⟩

private theorem parse_sec1_err_cal {st0 stE : MachineState 32}
    {ra sp pOut oldTag s1v : BitVec 32}
    {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hCal : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := sp - 400#32, s0 := pOut, s1 := s1v })
    (hMem : stE.data.dmem =⋆ stackSep (sp - 400#32) 96 wsCal ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆ (fe12Arr (sp - 400#32) 8 valsE ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ frame))))) :
    ∃ nE stF wsSp', P384SafeSteps nE ⟨stE.data, p384Pc64 0x600904ca#32⟩ stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
        ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆ frame) :=
  parse_sec1_err (stE := ⟨stE.data, p384Pc64 0x600904ca#32⟩) (valsE := valsE)
    hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 rfl
    (congrArg P384Callee.sp hCal) (congrArg P384Callee.s0 hCal)
    (by
      have hS1' : stE.data.regs.get .s1 = s1v := congrArg P384Callee.s1 hCal
      have hS2' : stE.data.regs.get .s2 = (p384CalleeOfRf st0.data.regs).s2 :=
        congrArg P384Callee.s2 hCal
      change p384CalleeOfRf stE.data.regs = _
      rw [hCal, hS1', hS2'])
    hMem

private theorem parse_sec1_uncomp {st0 stU : MachineState 32}
    {ra sp pOut pSec oldTag : BitVec 32} {secLen : Nat} {oldX oldY : Fe12}
    {bs : Nat → UInt8} {wsCal wPad0 wSv : Nat → BitVec 32} {vals0 : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSecPos : 0 < secLen) (hSecWrap : pSec.toNat + secLen < 2 ^ 32)
    (hNot23 : ¬(bs 0 = 0x02 ∨ bs 0 = 0x03))
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hPcU : stU.pc = p384Pc64 0x600903ec#32)
    (hCalU : p384CalleeOfRf stU.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 400#32, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32 })
    (hA1U : stU.data.regs.get .a1 = pSec)
    (hA2U : stU.data.regs.get .a2 = BitVec.ofNat 32 secLen)
    (hMemU : stU.data.dmem =⋆ stackSep (sp - 400#32) 96 wsCal ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆
      (fe12Arr (sp - 400#32) 8 vals0 ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n stF wsSp', P384SafeSteps n stU stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      parseSec1Post sp pOut pSec secLen oldX oldY bs wsSp' frame stF.data.dmem
        (parseSec1PubkeySpec ((List.range secLen).map bs)) := by
  let spB : BitVec 32 := sp - 400#32
  have hSpBToNat : spB.toNat = sp.toNat - 400 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 400 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrWrap : spB.toNat + 48 * 8 ≤ 2 ^ 32 := by omega
  have hCons : (List.range secLen).map bs =
      bs 0 :: (List.range (secLen - 1)).map (fun i => bs (1 + i)) := by
    cases secLen with
    | zero => omega
    | succ m =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp, Nat.add_comm]
  rw [hCons]
  unfold parseSec1PubkeySpec
  -- `0x6009_03ec: li a0, 4; bne s1, a0, +220` (`0x6009_04ca`)
  obtain ⟨r0, st0a, hP0a, hPc0a, hR0a, hOut0a, hDm0a⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x600903ec#32, 2, .ADDI .a0 .x0 (.int64 4))])
      (by decide +kernel) hPcU
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (0#32 + 4#32, stU.data.regs.X11, stU.data.regs.X12, p384CalleeOfRf stU.data.regs) rfl
  have hCal0a : p384CalleeOfRf st0a.data.regs = p384CalleeOfRf stU.data.regs := by
    have hEq := congrArg (fun q => q.2.2.2) hOut0a
    unfold p384CalleeOfRf
    rw [hR0a .sp, hR0a .gp, hR0a .tp, hR0a .s0, hR0a .s1, hR0a .s2, hR0a .s3, hR0a .s4, hR0a .s5,
        hR0a .s6, hR0a .s7, hR0a .s8, hR0a .s9, hR0a .s10, hR0a .s11]
    exact hEq
  have hA0_0a : st0a.data.regs.get .a0 = 4#32 := by
    simpa using (hR0a .a0).trans (congrArg Prod.fst hOut0a)
  have hA1_0a : st0a.data.regs.get .a1 = pSec :=
    ((hR0a .a1).trans (congrArg (fun q => q.2.1) hOut0a)).trans hA1U
  have hA2_0a : st0a.data.regs.get .a2 = BitVec.ofNat 32 secLen :=
    ((hR0a .a2).trans (congrArg (fun q => q.2.2.1) hOut0a)).trans hA2U
  have hBr4 := p384Step_bne_at 0x600903ee#32 4 .s1 .a0 220 hPc0a
  have hS1_0a : st0a.data.regs.get .s1 = (bs 0).toBitVec.zeroExtend 32 :=
    congrArg P384Callee.s1 (hCal0a.trans hCalU)
  rw [hS1_0a, hA0_0a] at hBr4
  have hNe4 : ((bs 0).toBitVec.zeroExtend 32 != 4#32) = decide (bs 0 ≠ 0x04) := by
    by_cases h : bs 0 = 0x04
    · rw [h]; decide
    · simp only [h, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
      intro hEq
      have hN := congrArg BitVec.toNat hEq
      rw [u8_zeroExtend_toNat] at hN
      exact h (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hN))
  rw [hNe4] at hBr4
  by_cases hTag4 : bs 0 = 0x04
  · simp only [hTag4, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
    ↓reduceIte] at hBr4 ⊢
    rw [show 0x600903ee#32 + BitVec.ofNat 32 4 = 0x600903f2#32 by decide] at hBr4
    unfold parseSec1Uncomp
    simp only [List.length_map, List.length_range]
    -- `0x6009_03f2: addi a0, a2, -97; bnez a0, +212` (`0x6009_04ca`)
    obtain ⟨r0b, st0b, hP0b, hPc0b, hR0b, hOut0b, hDm0b⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x600903f2#32, 4, .ADDI .a0 .a2 (.int64 (-97)))])
        (by decide +kernel)
        (show (⟨st0a.data, p384Pc64 0x600903f2#32⟩ : MachineState 32).pc =
          p384Pc64 0x600903f2#32 from rfl)
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
        (st0a.data.regs.X12 + (-97 : Int64).toBitVec.setWidth 32, st0a.data.regs.X11,
          p384CalleeOfRf st0a.data.regs) rfl
    have hCal0b : p384CalleeOfRf st0b.data.regs = p384CalleeOfRf stU.data.regs := by
      rw [← hCal0a]
      have hEq := congrArg (fun q => q.2.2) hOut0b
      unfold p384CalleeOfRf
      rw [hR0b .sp, hR0b .gp, hR0b .tp, hR0b .s0, hR0b .s1, hR0b .s2, hR0b .s3, hR0b .s4, hR0b .s5,
          hR0b .s6, hR0b .s7, hR0b .s8, hR0b .s9, hR0b .s10, hR0b .s11]
      exact hEq
    have hA0_0b : st0b.data.regs.get .a0 =
        BitVec.ofNat 32 secLen + (-97 : Int64).toBitVec.setWidth 32 :=
      ((hR0b .a0).trans (congrArg Prod.fst hOut0b)).trans (congrArg (· + _) hA2_0a)
    have hA1_0b : st0b.data.regs.get .a1 = pSec :=
      ((hR0b .a1).trans (congrArg (fun q => q.2.1) hOut0b)).trans hA1_0a
    have hBr97 := p384Step_bne_at 0x600903f6#32 2 .a0 .x0 212 hPc0b
    have hX0_0b : st0b.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_0b, hX0_0b] at hBr97
    have hNe97 : (BitVec.ofNat 32 secLen + (-97 : Int64).toBitVec.setWidth 32 != 0#32) =
        decide (secLen - 1 ≠ 96) := by
      by_cases h : secLen - 1 = 96
      · have h97 : secLen = 97 := by omega
        rw [h97]; decide
      · simp only [h, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro hEq
        have hEq97 : BitVec.ofNat 32 secLen = 97#32 := by
          have := congrArg (· + 97#32) hEq
          simpa [BitVec.add_assoc] using this
        have hN := congrArg BitVec.toNat hEq97
        have hSecLt : secLen < 2 ^ 32 := by omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSecLt] at hN
        change secLen = 97 at hN
        omega
    rw [hNe97] at hBr97
    by_cases hLen96 : secLen - 1 = 96
    · simp only [hLen96, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hBr97 ⊢
      rw [show 0x600903f6#32 + BitVec.ofNat 32 2 = 0x600903f8#32 by decide] at hBr97
      have hSec97 : secLen = 97 := by omega
      subst hSec97
      have hSecSp1 := byteRegion_split pSec 97 1 bs (by omega) (by omega)
      rw [show BitVec.ofNat 32 1 = 1#32 from rfl] at hSecSp1
      have hSecSp2 := byteRegion_split (pSec + 1#32) 96 48 (fun i => bs (1 + i)) (by omega)
        (by rw [bv32_add_toNat_of_le (by change pSec.toNat + 1 < 2 ^ 32; omega)]; omega)
      rw [show BitVec.ofNat 32 48 = 48#32 from rfl,
        show (pSec + 1#32) + 48#32 = pSec + 49#32 by rw [BitVec.add_assoc]; rfl] at hSecSp2
      let c1Raw : P384Callee :=
        { p384CalleeOfRf st0b.data.regs with s1 := st0b.data.regs.X11 + 49#32 }
      obtain ⟨r1a, st1a, hP1a, hPc1a, hR1a, hOut1a, hDm1a⟩ :=
        p384Trace_pure_checkpoint (tr :=
          [ (0x600903f8#32, 4, .ADDI .a2 .a1 (.int64 1)),
            (0x600903fc#32, 4, .ADDI .s1 .a1 (.int64 49)),
            (0x60090400#32, 2, .ADD .a0 .x0 .sp),
            (0x60090402#32, 2, .ADD .a1 .x0 .a2) ])
          (by decide +kernel)
          (show (⟨st0b.data, p384Pc64 0x600903f8#32⟩ : MachineState 32).pc =
            p384Pc64 0x600903f8#32 from rfl)
          (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
          (0#32 + st0b.data.regs.X2, 0#32 + (st0b.data.regs.X11 + 1#32), c1Raw) rfl
      obtain ⟨st1c, hCallBe1, hPc1c, hRa1c, hR1c, hDm1c⟩ :=
        p384Step_call_at 0x60090404#32 PC_FE_FROM_BE_BYTES 0 (-288) hPc1a
      have hSp0b : st0b.data.regs.X2 = spB := congrArg P384Callee.sp (hCal0b.trans hCalU)
      have hCal1c : p384CalleeOfRf st1c.data.regs =
          { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := pSec + 49#32 } := by
        have hEq : p384CalleeOfSym r1a = c1Raw := congrArg (fun q => q.2.2) hOut1a
        rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1c)]
        unfold p384CalleeOfRf
        rw [hR1a .sp, hR1a .gp, hR1a .tp, hR1a .s0, hR1a .s1, hR1a .s2, hR1a .s3, hR1a .s4,
          hR1a .s5,
            hR1a .s6, hR1a .s7, hR1a .s8, hR1a .s9, hR1a .s10, hR1a .s11]
        change p384CalleeOfSym r1a = _
        rw [hEq]
        dsimp only [c1Raw]
        rw [hCal0b, hCalU]
        have hA1' : st0b.data.regs.X11 = pSec := hA1_0b
        rw [hA1']
        rfl
      obtain ⟨r0s, hOp0s, hCl0s⟩ :=
        fe12Arr_open1 (base := spB) (n := 8) (j := 0) (vals := vals0) (by omega)
      rw [show BitVec.ofNat 32 (48 * 0) = 0#32 from rfl, BitVec.add_zero] at hOp0s hCl0s
      have hSp1c : st1c.data.regs.get .sp = spB := congrArg P384Callee.sp hCal1c
      have hA1_0b' : st0b.data.regs.X11 = pSec := hA1_0b
      have hStk1 := stackSep_borrow spB 92 4 wsCal (by omega)
      obtain ⟨nBe1, st1, ws1a, hBe1, hPc1, _, hAbi1, hMem1⟩ :=
        fe_from_be_bytes_spec (old := vals0 0) (bs := fun i => bs (1 + i))
          (wsSp := fun i => wsCal (92 + i))
          (frame := stackSep (spB - BitVec.ofNat 32 (4 * 4)) 92 wsCal ⋆
            ((P384Region.word spB 0 wPad0).asSep ⋆ (r0s ⋆
            ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
            ((P384Region.byte pSec 1 bs).asSep ⋆
            ((P384Region.byte (pSec + 49#32) 48 (fun i => bs (1 + (48 + i)))).asSep ⋆
            (P384RodataSep ⋆ frame)))))))))
          hPc1c hRa1c (by decide) hSp1c hSpBAl (by omega)
          (by
            simpa [hSp0b] using ((hR1c .a0 (by decide)).trans
              ((hR1a .a0).trans (congrArg Prod.fst hOut1a))))
          (by
            simpa [hA1_0b'] using ((hR1c .a1 (by decide)).trans
              ((hR1a .a1).trans (congrArg (fun q => q.2.1) hOut1a))))
          hSpBAl (by omega)
          (by rw [bv32_add_toNat_of_le (by change pSec.toNat + 1 < 2 ^ 32; omega)]; omega)
          (by
            rw [hDm1c, hDm1a, hDm0b, hDm0a]
            dsimp only [spB] at hStk1 hOp0s hMemU ⊢
            rw [show (96 : Nat) = 92 + 4 from rfl, hStk1, hOp0s, hSecSp1, hSecSp2] at hMemU
            fperm)
      let xNat := beBytesVal ((List.range 48).map (fun i => bs (1 + i)))
      let xFe : Fe12 := fe12OfNat xNat
      have hXVal : fe12Val xFe = xNat := fe12Val_fe12OfNat_of_lt (beBytesVal_lt_R384_of_len48 _)
      let vals1 := fe12Upd vals0 0 xFe
      obtain ⟨ws1, hMem1'⟩ := stackSep_return (spB := spB) (nDrop := 92) (nUse := 4) (by omega)
        (dmem := st1.data.dmem)
        (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals1 ⋆
          ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
        (by rw [← hCl0s xFe, hSecSp1, hSecSp2]; fperm)
      rw [show (92 + 4 : Nat) = 96 from rfl] at hMem1'
      have hCal1 : p384CalleeOfRf st1.data.regs =
          { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := pSec + 49#32 } := by
        rw [p384CalleeOfRf_eq_of_abi hAbi1, hCal1c]
      obtain ⟨st1c2, hC2, hPc1c2, hRa1c2, hA0_2, hA1_2, hAbi1c2, hDm1c2⟩ :=
        p384Pure_then_call2 (tr :=
          [ (0x6009040c#32, 2, .ADDI .a0 .sp (.int64 48)),
            (0x6009040e#32, 2, .ADD .a1 .x0 .s1) ])
          (by decide +kernel) hPc1 (pcCall := 0x60090410#32) (target := PC_FE_FROM_BE_BYTES)
          (hi := 0) (lo := -300)
          (vA0 := st1.data.regs.X2 + 48#32) (vA1 := 0#32 + st1.data.regs.X9) rfl
      obtain ⟨r1s, hOp1s, hCl1s⟩ :=
        fe12Arr_open1 (base := spB) (n := 8) (j := 1) (vals := vals1) (by omega)
      rw [show BitVec.ofNat 32 (48 * 1) = 48#32 from rfl] at hOp1s hCl1s
      have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
      have hS1_1 : st1.data.regs.X9 = pSec + 49#32 := congrArg P384Callee.s1 hCal1
      have hStk2 := stackSep_borrow spB 92 4 ws1 (by omega)
      obtain ⟨nBe2, st2, ws2a, hBe2, hPc2, _, hAbi2, hMem2⟩ :=
        fe_from_be_bytes_spec (old := vals1 1) (bs := fun i => bs (1 + (48 + i)))
          (wsSp := fun i => ws1 (92 + i))
          (frame := stackSep (spB - BitVec.ofNat 32 (4 * 4)) 92 ws1 ⋆
            ((P384Region.word spB 0 wPad0).asSep ⋆ (r1s ⋆
            ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
            ((P384Region.byte pSec 1 bs).asSep ⋆
            ((P384Region.byte (pSec + 1#32) 48 (fun i => bs (1 + i))).asSep ⋆
            (P384RodataSep ⋆ frame)))))))))
          hPc1c2 hRa1c2 (by decide) ((hAbi1c2 .sp rfl).trans hSp1) hSpBAl (by omega)
          (by simpa [hSp1] using hA0_2) (by simpa [hS1_1] using hA1_2)
          (bv32_add_align4 hSpBAl (by decide) (by omega))
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by rw [bv32_add_toNat_of_le (by change pSec.toNat + 49 < 2 ^ 32; omega)]; omega)
          (by
            rw [hDm1c2]
            rw [show (96 : Nat) = 92 + 4 from rfl, hStk2, hOp1s, hSecSp1, hSecSp2] at hMem1'
            fperm)
      let yNat := beBytesVal ((List.range 48).map (fun i => bs (1 + (48 + i))))
      let yFe : Fe12 := fe12OfNat yNat
      have hYVal : fe12Val yFe = yNat := fe12Val_fe12OfNat_of_lt (beBytesVal_lt_R384_of_len48 _)
      let vals2 := fe12Upd vals1 1 yFe
      obtain ⟨ws2, hMem2'⟩ := stackSep_return (spB := spB) (nDrop := 92) (nUse := 4) (by omega)
        (dmem := st2.data.dmem)
        (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals2 ⋆
          ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
        (by rw [← hCl1s yFe, hSecSp1, hSecSp2]; fperm)
      rw [show (92 + 4 : Nat) = 96 from rfl] at hMem2'
      have hCal2 : p384CalleeOfRf st2.data.regs =
          { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := pSec + 49#32 } := by
        rw [p384CalleeOfRf_eq_of_abi (hAbi1c2.trans hAbi2), hCal1]
      -- Equate `take 48` / `drop 48` of `rest` with `xNat` / `yNat`
      have hTake48 : ((List.range 96).map (fun i => bs (1 + i))).take 48 =
          (List.range 48).map (fun i => bs (1 + i)) := by
        have hL := list_range_map_add 48 48 (fun i => bs (1 + i))
        rw [show (48 + 48 : Nat) = 96 from rfl] at hL
        have hLen : ((List.range 48).map (fun i => bs (1 + i))).length = 48 := by simp
        rw [hL, List.take_append_of_le_length (by rw [hLen]; exact Nat.le_refl 48),
          List.take_of_length_le (by rw [hLen]; exact Nat.le_refl 48)]
      have hDrop48 : ((List.range 96).map (fun i => bs (1 + i))).drop 48 =
          (List.range 48).map (fun i => bs (1 + (48 + i))) := by
        have hL := list_range_map_add 48 48 (fun i => bs (1 + i))
        rw [show (48 + 48 : Nat) = 96 from rfl] at hL
        have hLen : ((List.range 48).map (fun i => bs (1 + i))).length = 48 := by simp
        rw [hL, List.drop_append_of_le_length (by rw [hLen]; exact Nat.le_refl 48),
          List.drop_of_length_le (by rw [hLen]; exact Nat.le_refl 48), List.nil_append]
      rw [hTake48, hDrop48]
      -- Call 3: `ge(slot 0, RO_P)`
      obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hAbi2c, hDm2c⟩ :=
        p384Pure_then_call2 (tr :=
          [ (0x60090418#32, 4, .LUI .a1 (.int64 393361)),
            (0x6009041c#32, 4, .ADDI .a1 .a1 (.int64 340)),
            (0x60090420#32, 2, .ADD .a0 .x0 .sp) ])
          (by decide +kernel) hPc2 (pcCall := 0x60090422#32) (target := PC_GE) (hi := 0) (lo := 942)
          (vA0 := 0#32 + st2.data.regs.X2) (vA1 := RO_P) rfl
      obtain ⟨r0g, hOp0g, _⟩ :=
        fe12Arr_open1 (base := spB) (n := 8) (j := 0) (vals := vals2) (by omega)
      rw [show BitVec.ofNat 32 (48 * 0) = 0#32 from rfl, BitVec.add_zero] at hOp0g
      obtain ⟨roP1, hRoP1⟩ := rodata_pull_P
      have hv2_0 : vals2 0 = xFe := by simp [vals2, vals1, fe12Upd]
      have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
      obtain ⟨nGe1, st3, hGe1, hPc3, _, hA0_ge1, hAbi3, hMem3⟩ :=
        ge_spec (a := xFe) (b := P_FE)
          (frame := stackSep spB 96 ws2 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆ (r0g ⋆
            ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
            (affSep (pOut + 4#32) oldX oldY ⋆ ((P384Region.byte pSec 97 bs).asSep ⋆
            (roP1 ⋆ frame))))))))
          hPc2c hRa2c (by decide) (by simpa [hSp2] using hA0_3) hA1_3 hSpBAl (by omega)
          (by decide) (by decide)
          (by
            rw [hDm2c]
            rw [hOp0g, hv2_0, hRoP1] at hMem2'
            fperm)
      rw [hXVal, fe12Val_P] at hA0_ge1
      have hMem3' : st3.data.dmem =⋆ stackSep spB 96 ws2 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
          (fe12Arr spB 8 vals2 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))) := by
        rw [hOp0g, hv2_0, hRoP1]
        fperm
      have hCal3 : p384CalleeOfRf st3.data.regs =
          { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := pSec + 49#32 } := by
        rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
      have hBrGe1 := p384Step_bne_at 0x6009042a#32 2 .a0 .x0 160 hPc3
      have hX0_3 : st3.data.regs.get .x0 = 0#32 := rfl
      rw [hA0_ge1, hX0_3] at hBrGe1
      by_cases hGeX : p384 ≤ xNat
      · have hGeX' : p384 ≤ beBytesVal ((List.range 48).map (fun i => bs (1 + i))) := hGeX
        simp only [hGeX', true_or, ↓reduceIte]
        simp only [hGeX, show (1#32 != 0#32) = true by decide, ↓reduceIte] at hBrGe1
        rw [show 0x6009042a#32 + (160 : Int64).toBitVec.setWidth 32 =
          0x600904ca#32 by decide] at hBrGe1
        obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
          parse_sec1_err_cal (stE := st3) (valsE := vals2)
            (frame := affSep (pOut + 4#32) oldX oldY ⋆
              ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))
            hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hCal3
            (by dsimp only [spB] at hMem3' ⊢; exact hMem3')
        exact ⟨_, stF, wsSp',
          (((((((hP0a.trans hBr4).trans (hP0b.trans hBr97)).trans
            ((hP1a.trans hCallBe1).trans hBe1)).trans (hC2.trans hBe2)).trans
            (hC3.trans hGe1)).trans hBrGe1).trans hE),
          hPcF, hRaF, hAbiF, (parseSec1Post_none ..).mpr hMemF⟩
      · have hGeX' : ¬(p384 ≤ beBytesVal ((List.range 48).map (fun i => bs (1 + i)))) := hGeX
        simp only [hGeX', false_or]
        simp only [hGeX, show (0#32 != 0#32) = false by decide, Bool.false_eq_true,
          ↓reduceIte] at hBrGe1
        rw [show 0x6009042a#32 + BitVec.ofNat 32 2 = 0x6009042c#32 by decide] at hBrGe1
        have hXLt : xNat < p384 := by omega
        -- Call 4: `ge(slot 1, RO_P)`
        obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hAbi3c, hDm3c⟩ :=
          p384Pure_then_call2 (tr :=
            [ (0x6009042c#32, 4, .LUI .a1 (.int64 393361)),
              (0x60090430#32, 4, .ADDI .a1 .a1 (.int64 340)),
              (0x60090434#32, 2, .ADDI .a0 .sp (.int64 48)) ])
            (by decide +kernel)
            (show (⟨st3.data, p384Pc64 0x6009042c#32⟩ : MachineState 32).pc =
              p384Pc64 0x6009042c#32 from rfl)
            (pcCall := 0x60090436#32) (target := PC_GE) (hi := 0) (lo := 922)
            (vA0 := st3.data.regs.X2 + 48#32) (vA1 := RO_P) rfl
        obtain ⟨r1g, hOp1g, _⟩ :=
          fe12Arr_open1 (base := spB) (n := 8) (j := 1) (vals := vals2) (by omega)
        rw [show BitVec.ofNat 32 (48 * 1) = 48#32 from rfl] at hOp1g
        have hv2_1 : vals2 1 = yFe := by simp [vals2]
        have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
        obtain ⟨nGe2, st4, hGe2, hPc4, _, hA0_ge2, hAbi4, hMem4⟩ :=
          ge_spec (a := yFe) (b := P_FE)
            (frame := stackSep spB 96 ws2 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆ (r1g ⋆
              ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
              ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
              (affSep (pOut + 4#32) oldX oldY ⋆ ((P384Region.byte pSec 97 bs).asSep ⋆
              (roP1 ⋆ frame))))))))
            hPc3c hRa3c (by decide) (by simpa [hSp3] using hA0_4) hA1_4
            (bv32_add_align4 hSpBAl (by decide) (by omega))
            (by rw [bv32_add_toNat_of_le (by omega)]; omega)
            (by decide) (by decide)
            (by rw [hDm3c]; rw [hOp1g, hv2_1, hRoP1] at hMem3'; fperm)
        rw [hYVal, fe12Val_P] at hA0_ge2
        have hMem4' : st4.data.dmem =⋆ stackSep spB 96 ws2 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
            (fe12Arr spB 8 vals2 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
            ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))) := by
          rw [hOp1g, hv2_1, hRoP1]; fperm
        have hCal4 : p384CalleeOfRf st4.data.regs =
            { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := pSec + 49#32 } := by
          rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
        have hBrGe2 := p384Step_bne_at 0x6009043e#32 2 .a0 .x0 140 hPc4
        have hX0_4 : st4.data.regs.get .x0 = 0#32 := rfl
        rw [hA0_ge2, hX0_4] at hBrGe2
        by_cases hGeY : p384 ≤ yNat
        · have hGeY' : p384 ≤ beBytesVal ((List.range 48).map (fun i => bs (1 + (48 + i)))) := hGeY
          simp only [hGeY', ↓reduceIte]
          simp only [hGeY, show (1#32 != 0#32) = true by decide, ↓reduceIte] at hBrGe2
          rw [show 0x6009043e#32 + (140 : Int64).toBitVec.setWidth 32 =
            0x600904ca#32 by decide] at hBrGe2
          obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
            parse_sec1_err_cal (stE := st4) (valsE := vals2)
              (frame := affSep (pOut + 4#32) oldX oldY ⋆
                ((P384Region.byte pSec 97 bs).asSep ⋆ (P384RodataSep ⋆ frame)))
              hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hCal4
              (by dsimp only [spB] at hMem4' ⊢; exact hMem4')
          exact ⟨_, stF, wsSp',
            ((((((((hP0a.trans hBr4).trans (hP0b.trans hBr97)).trans
              ((hP1a.trans hCallBe1).trans hBe1)).trans (hC2.trans hBe2)).trans
              (hC3.trans hGe1)).trans hBrGe1).trans ((hC4.trans hGe2).trans hBrGe2)).trans hE),
            hPcF, hRaF, hAbiF, (parseSec1Post_none ..).mpr hMemF⟩
        · have hGeY' : ¬(p384 ≤ beBytesVal ((List.range 48).map (fun i => bs (1 + (48 + i))))) :=
          hGeY
          simp only [hGeY', ↓reduceIte]
          simp only [hGeY, show (0#32 != 0#32) = false by decide, Bool.false_eq_true,
            ↓reduceIte] at hBrGe2
          rw [show 0x6009043e#32 + BitVec.ofNat 32 2 = 0x60090440#32 by decide] at hBrGe2
          have hYLt : yNat < p384 := by omega
          obtain ⟨nCv, stF, wsSp', hCv, hPcF, hRaF, hAbiF, hMemF⟩ :=
            parse_sec1_uncomp_curve (st4 := ⟨st4.data, p384Pc64 0x60090440#32⟩)
              (xNat := xNat) (yNat := yNat) (ws2 := ws2) (vals2 := vals2)
              hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hXLt hYLt hSv0 hSv1 hSv2 hSv3
              hv2_0 hv2_1 rfl hCal4 (by dsimp only [spB] at hMem4' ⊢; exact hMem4')
          rw [have2_uncomp_beta]
          dsimp only [xNat, yNat] at hMemF
          refine ⟨_, stF, wsSp',
            ((((((((hP0a.trans hBr4).trans (hP0b.trans hBr97)).trans
              ((hP1a.trans hCallBe1).trans hBe1)).trans (hC2.trans hBe2)).trans
              (hC3.trans hGe1)).trans hBrGe1).trans ((hC4.trans hGe2).trans hBrGe2)).trans hCv),
            hPcF, hRaF, hAbiF, ?_⟩
          exact hMemF
    · simp only [hLen96, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hBr97 ⊢
      rw [show 0x600903f6#32 + (212 : Int64).toBitVec.setWidth 32 =
        0x600904ca#32 by decide] at hBr97
      obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_sec1_err_cal (stE := st0b) (valsE := vals0)
          (frame := affSep (pOut + 4#32) oldX oldY ⋆
            ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 (hCal0b.trans hCalU)
          (by rw [hDm0b, hDm0a]; exact hMemU)
      exact ⟨_, stF, wsSp', ((hP0a.trans hBr4).trans (hP0b.trans hBr97)).trans hE,
        hPcF, hRaF, hAbiF, (parseSec1Post_none ..).mpr hMemF⟩
  · simp only [hTag4, hNot23, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hBr4 ⊢
    rw [show 0x600903ee#32 + (220 : Int64).toBitVec.setWidth 32 = 0x600904ca#32 by decide] at hBr4
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_sec1_err_cal (stE := st0a) (valsE := vals0)
        (frame := affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 (hCal0a.trans hCalU)
        (by rw [hDm0a]; exact hMemU)
    exact ⟨_, stF, wsSp', (hP0a.trans hBr4).trans hE, hPcF, hRaF, hAbiF,
      (parseSec1Post_none ..).mpr hMemF⟩

/-! ## 6. Main Lifting Theorem: `parse_sec1_pubkey_spec` (`0x6009_0336`, 784 B = 196 words) -/

/-- Exact RV32IMAC lifting of `parse_sec1_pubkey(out, sec1_ptr, sec1_len)` (`0x6009_0336`,
784 B = 196 words stack) matching `parseSec1PubkeySpec` across all valid and invalid inputs! -/
theorem parse_sec1_pubkey_spec {st0 : MachineState 32} {ra sp pOut pSec : BitVec 32}
    {secLen : Nat} {oldTag : BitVec 32} {oldX oldY : Fe12}
    {bs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_PARSE_SEC1_PUBKEY)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pSec)
    (hA2 : st0.data.regs.get .a2 = BitVec.ofNat 32 secLen)
    (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSecWrap : pSec.toNat + secLen < 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 196 wsSp ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      match parseSec1PubkeySpec ((List.range secLen).map bs) with
      | none =>
        st1.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
          ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))
      | some (xm, ym) =>
        st1.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
          ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
          (affSep (pOut + 4#32) (fe12OfNat xm) (fe12OfNat ym) ⋆
          ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 400#32
  have hSpB : spB + 400#32 = sp := BitVec.sub_add_cancel sp 400#32
  have hSpBToNat : spB.toNat = sp.toNat - 400 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 400 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd16 : (spB + 384#32) + 16#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub384 : (spB + 384#32) + (-384#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit := frameFe12Arr_split sp 96 0 8 4 wsSp (by omega)
  dsimp only at hSpSplit
  rw [show (96 + (0 + 12 * 8 + 4)) = 196 from rfl,
    show BitVec.ofNat 32 (4 * (0 + 12 * 8 + 4)) = 400#32 from rfl,
    show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero,
    show BitVec.ofNat 32 (4 * (0 + 12 * 8)) = 384#32 from rfl] at hSpSplit
  rw [hSpSplit] at hMem
  let vals0 : Nat → Fe12 := fun j => wordsToFe12 (fun i => wsSp (96 + 0 + 12 * j + i))
  let wPad0 : Nat → BitVec 32 := fun i => wsSp (96 + i)
  let frPro : Mem 32 → Prop :=
    stackSep spB 96 wsSp ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals0 ⋆
    ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
    ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))))
  let m0 : P384Mem :=
    { P384Mem.empty with r0 := .word (spB + 384#32) 4 (fun i => wsSp (96 + 0 + 12 * 8 + i)) }
  let cr0 := ((((CryptoRegsV2.ofRegFile st0.data.regs).set .sp
    (.ptr 0 (spB + 384#32) 16#32)).set .ra (.val ra)).set .a0 (.val pOut)).set
    .a1 (.val pSec) |>.set .a2 (.val (BitVec.ofNat 32 secLen))
  have hM0 : (⟨PC_PARSE_SEC1_PUBKEY, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
      (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 384#32) 16#32) rfl (by rw [hSp]; exact hSvAdd16.symm))
      .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pSec) trivial hA1)
      .a2 (.val (BitVec.ofNat 32 secLen)) trivial hA2,
      p384Mem1_matches (bv32_word_valid_of_off (off := 96) (n := 4) (m := 100) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frPro, vals0, wPad0, spB]; fperm)⟩
  let spM384 : BitVec 32 := (spB + 384#32) + (-384#32 : BitVec 32)
  let c1Raw : P384Callee := { c0 with sp := spM384, s0 := 0#32 + pOut }
  obtain ⟨r1, wSv, st1, hP1, hPc1, hAg1, hMem1, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_secPro hM0
      (fun r w => (w 0, w 1, w 2, w 3, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (c0.s2, c0.s1, c0.s0, ra, pSec, BitVec.ofNat 32 secLen, c1Raw) rfl
  have hSv0 : wSv 0 = c0.s2 := congrArg Prod.fst hOut1
  have hSv1 : wSv 1 = c0.s1 := congrArg (fun q => q.2.1) hOut1
  have hSv2 : wSv 2 = c0.s0 := congrArg (fun q => q.2.2.1) hOut1
  have hSv3 : wSv 3 = ra := congrArg (fun q => q.2.2.2.1) hOut1
  have hA1_1 : st1.data.regs.get .a1 = pSec :=
    (hAg1 .a1).1.trans (congrArg (fun q => q.2.2.2.2.1) hOut1)
  have hA2_1 : st1.data.regs.get .a2 = BitVec.ofNat 32 secLen :=
    (hAg1 .a2).1.trans (congrArg (fun q => q.2.2.2.2.2.1) hOut1)
  have hCal1 : p384CalleeOfRf st1.data.regs = { c0 with sp := spB, s0 := pOut } := by
    have hEq : p384CalleeOfSym r1 = c1Raw := congrArg (fun q => q.2.2.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_agree hAg1, hEq]
    dsimp only [c1Raw, spM384]
    rw [hSvSub384]
    simp
  -- Check `secLen = 0` (`0x6009_0348: beqz a2, +386` -> `0x6009_04ca`)
  have hBr0 := p384Step_beq_at 0x60090348#32 4 .a2 .x0 386 hPc1
  have hX0_1 : st1.data.regs.get .x0 = 0#32 := rfl
  have hSecLt : secLen < 2 ^ 32 := by omega
  rw [hA2_1, hX0_1, bv32_ofNat_eq_zero_iff hSecLt] at hBr0
  by_cases hLen0 : secLen = 0
  · subst hLen0
    simp only [List.range_zero, List.map_nil, parseSec1PubkeySpec, beq_self_eq_true,
      ↓reduceIte] at hBr0 ⊢
    rw [show 0x60090348#32 + (386 : Int64).toBitVec.setWidth 32 = 0x600904ca#32 by decide] at hBr0
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_sec1_err (stE := ⟨st1.data, p384Pc64 0x600904ca#32⟩) (valsE := vals0)
        (frame := affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 0 bs).asSep ⋆ (P384RodataSep ⋆ frame)))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 rfl
        (congrArg P384Callee.sp hCal1) (congrArg P384Callee.s0 hCal1)
        (by
          have hS1' : st1.data.regs.get .s1 = c0.s1 := congrArg P384Callee.s1 hCal1
          have hS2' : st1.data.regs.get .s2 = c0.s2 := congrArg P384Callee.s2 hCal1
          change p384CalleeOfRf st1.data.regs = _
          rw [hCal1, hS1', hS2'])
        (by dsimp only [frPro, spB] at hMem1 ⊢; fperm)
    exact ⟨_, stF, wsSp', (hP1.trans hBr0).trans hE, hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [beq_false_of_ne hLen0, Bool.false_eq_true, ↓reduceIte] at hBr0
    rw [show 0x60090348#32 + BitVec.ofNat 32 4 = 0x6009034c#32 by decide] at hBr0
    -- `0x6009_034c: lbu s1, 0(a1); addi a0, s1, -2; li a3, 2; bgeu a0, a3, +150` (`0x6009_03ec`)
    obtain ⟨st2a, hLd, hPc2a, hS1_2a, hR2a, hMem2a⟩ :=
      p384Step_lbu_byte (st0 := ⟨st1.data, p384Pc64 0x6009034c#32⟩) (pc := 0x6009034c#32)
        (base := pSec) (sz := 4) (n := secLen) (rd := .s1) (breg := .a1) (imm := 0) (bs := bs)
        (frame := stackSep spB 96 wsSp ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
          (fe12Arr spB 8 vals0 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))))))
        (by decide) (by decide) (by decide +kernel) (by decide) rfl hA1_1 (by omega)
        (by simp; omega) (by dsimp only [frPro] at hMem1; fperm)
    have hS1_2a' : st2a.data.regs.get .s1 = (bs 0).toBitVec.zeroExtend 32 := by simpa using hS1_2a
    have hCal2a : p384CalleeOfRf st2a.data.regs =
        { c0 with sp := spB, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32 } := by
      unfold p384CalleeOfRf
      rw [hR2a .sp (by decide), hR2a .gp (by decide), hR2a .tp (by decide),
          hR2a .s0 (by decide), hS1_2a', hR2a .s2 (by decide), hR2a .s3 (by decide),
          hR2a .s4 (by decide), hR2a .s5 (by decide), hR2a .s6 (by decide),
          hR2a .s7 (by decide), hR2a .s8 (by decide), hR2a .s9 (by decide),
          hR2a .s10 (by decide), hR2a .s11 (by decide)]
      have hSp' := congrArg P384Callee.sp hCal1
      have hGp' := congrArg P384Callee.gp hCal1
      have hTp' := congrArg P384Callee.tp hCal1
      have hS0' := congrArg P384Callee.s0 hCal1
      have hS2' := congrArg P384Callee.s2 hCal1
      have hS3' := congrArg P384Callee.s3 hCal1
      have hS4' := congrArg P384Callee.s4 hCal1
      have hS5' := congrArg P384Callee.s5 hCal1
      have hS6' := congrArg P384Callee.s6 hCal1
      have hS7' := congrArg P384Callee.s7 hCal1
      have hS8' := congrArg P384Callee.s8 hCal1
      have hS9' := congrArg P384Callee.s9 hCal1
      have hS10' := congrArg P384Callee.s10 hCal1
      have hS11' := congrArg P384Callee.s11 hCal1
      dsimp only [p384CalleeOfRf] at hSp' hGp' hTp' hS0' hS2' hS3' hS4'
      dsimp only [p384CalleeOfRf] at hS5' hS6' hS7' hS8' hS9' hS10' hS11'
      simp [hSp', hGp', hTp', hS0', hS2', hS3', hS4', hS5', hS6', hS7', hS8', hS9', hS10', hS11']
    obtain ⟨r2, st2, hP2, hPc2, hR2, hOut2, hDm2⟩ :=
      p384Trace_pure_checkpoint (tr :=
        [ (0x60090350#32, 4, .ADDI .a0 .s1 (.int64 (-2))),
          (0x60090354#32, 2, .ADDI .a3 .x0 (.int64 2)) ])
        (by decide +kernel) (by simpa using hPc2a)
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, (r.get .a3).eval,
          p384CalleeOfSym r))
        (st2a.data.regs.X9 + (-2 : Int64).toBitVec.setWidth 32, st2a.data.regs.X11,
          st2a.data.regs.X12, 0#32 + 2#32, p384CalleeOfRf st2a.data.regs) rfl
    have hCal2 : p384CalleeOfRf st2.data.regs =
        { c0 with sp := spB, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32 } := by
      rw [← hCal2a]
      have hEq := congrArg (fun q => q.2.2.2.2) hOut2
      unfold p384CalleeOfRf
      rw [hR2 .sp, hR2 .gp, hR2 .tp, hR2 .s0, hR2 .s1, hR2 .s2, hR2 .s3, hR2 .s4, hR2 .s5,
          hR2 .s6, hR2 .s7, hR2 .s8, hR2 .s9, hR2 .s10, hR2 .s11]
      exact hEq
    have hA0_2 : st2.data.regs.get .a0 =
        (bs 0).toBitVec.zeroExtend 32 + (-2 : Int64).toBitVec.setWidth 32 :=
      ((hR2 .a0).trans (congrArg Prod.fst hOut2)).trans (congrArg (· + _) hS1_2a')
    have hA1_2 : st2.data.regs.get .a1 = pSec :=
      ((hR2 .a1).trans (congrArg (fun q => q.2.1) hOut2)).trans ((hR2a .a1 (by decide)).trans hA1_1)
    have hA2_2 : st2.data.regs.get .a2 = BitVec.ofNat 32 secLen :=
      ((hR2 .a2).trans (congrArg (fun q => q.2.2.1) hOut2)).trans
        ((hR2a .a2 (by decide)).trans hA2_1)
    have hA3_2 : st2.data.regs.get .a3 = 2#32 := by
      simpa using (hR2 .a3).trans (congrArg (fun q => q.2.2.2.1) hOut2)
    have hBrTag := p384Step_bgeu_at 0x60090356#32 4 .a0 .a3 150 hPc2
    rw [hA0_2, hA3_2, u8_sec1_tag_comp_check] at hBrTag
    by_cases hTag23 : bs 0 = 0x02 ∨ bs 0 = 0x03
    · rw [decide_eq_false (fun h => h hTag23)] at hBrTag
      simp only [Bool.false_eq_true, ↓reduceIte] at hBrTag
      rw [show 0x60090356#32 + BitVec.ofNat 32 4 = 0x6009035a#32 by decide] at hBrTag
      obtain ⟨nC, stF, wsSp', hC, hPcF, hRaF, hAbiF, hResF⟩ :=
        parse_sec1_comp (stC := ⟨st2.data, p384Pc64 0x6009035a#32⟩)
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap (by omega) hSecWrap hTag23
          hSv0 hSv1 hSv2 hSv3 rfl hCal2 hA1_2 hA2_2 (by rw [hDm2]; fperm)
      exact ⟨_, stF, wsSp', ((((hP1.trans hBr0).trans hLd).trans hP2).trans hBrTag).trans hC,
        hPcF, hRaF, hAbiF, parseSec1Post_to_match _ hResF⟩
    · rw [decide_eq_true hTag23] at hBrTag
      simp only [↓reduceIte] at hBrTag
      rw [show 0x60090356#32 + (150 : Int64).toBitVec.setWidth 32 =
        0x600903ec#32 by decide] at hBrTag
      obtain ⟨nU, stF, wsSp', hU, hPcF, hRaF, hAbiF, hResF⟩ :=
        parse_sec1_uncomp (stU := ⟨st2.data, p384Pc64 0x600903ec#32⟩)
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap (by omega) hSecWrap hTag23
          hSv0 hSv1 hSv2 hSv3 rfl hCal2 hA1_2 hA2_2 (by rw [hDm2]; fperm)
      exact ⟨_, stF, wsSp', ((((hP1.trans hBr0).trans hLd).trans hP2).trans hBrTag).trans hU,
        hPcF, hRaF, hAbiF, parseSec1Post_to_match _ hResF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
