/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384JacAffineProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `pt_double` (`P384PtDoubleProof`)

Exact machine-code lifting directly over `P384SafeSteps` (`0x6009_0e6c`, 1072 B = 268 words stack):
- `pt_double_spec`: exact Montgomery-domain Jacobian point doubling `ptDoubleMont`
  (EFD `dbl-2001-b`)
  including the `Z = 0 ∨ Y = 0 → JacPt.inf` branch via tail-call to `memset(pOut, 0, 144)`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Straight-Line Traces for `pt_double` (`0x6009_0e6c`) -/

private noncomputable abbrev trDblPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e6c#32, 4, .ADDI .sp .sp (.int64 (-848))),
    (0x60090e70#32, 2, .ADDI .a2 .sp (.int64 768)),
    (0x60090e72#32, 4, .SW .ra ⟨.a2, .int64 76⟩),
    (0x60090e76#32, 2, .SW .s0 ⟨.a2, .int64 72⟩),
    (0x60090e78#32, 2, .SW .s1 ⟨.a2, .int64 68⟩),
    (0x60090e7a#32, 4, .SW .s2 ⟨.a2, .int64 64⟩),
    (0x60090e7e#32, 4, .SW .s3 ⟨.a2, .int64 60⟩),
    (0x60090e82#32, 2, .ADD .s0 .x0 .a1),
    (0x60090e84#32, 2, .ADD .s3 .x0 .a0),
    (0x60090e86#32, 4, .ADDI .s1 .a1 (.int64 96)),
    (0x60090e8a#32, 2, .ADD .a0 .x0 .s1) ]

private noncomputable abbrev trDblChkY : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e96#32, 4, .ADDI .s2 .s0 (.int64 48)),
    (0x60090e9a#32, 2, .ADD .a0 .x0 .s2) ]

private noncomputable abbrev trDblInf : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090ea6#32, 4, .ADDI .a2 .x0 (.int64 144)),
    (0x60090eaa#32, 2, .ADD .a0 .x0 .s3),
    (0x60090eac#32, 2, .ADDI .a1 .x0 (.int64 0)),
    (0x60090eae#32, 2, .ADDI .a3 .sp (.int64 768)),
    (0x60090eb0#32, 4, .LW .ra ⟨.a3, .int64 76⟩),
    (0x60090eb4#32, 2, .LW .s0 ⟨.a3, .int64 72⟩),
    (0x60090eb6#32, 2, .LW .s1 ⟨.a3, .int64 68⟩),
    (0x60090eb8#32, 4, .LW .s2 ⟨.a3, .int64 64⟩),
    (0x60090ebc#32, 4, .LW .s3 ⟨.a3, .int64 60⟩),
    (0x60090ec0#32, 4, .ADDI .sp .sp (.int64 848)) ]

private noncomputable abbrev trDblEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090ffc#32, 2, .ADDI .a0 .sp (.int64 768)),
    (0x60090ffe#32, 4, .LW .ra ⟨.a0, .int64 76⟩),
    (0x60091002#32, 2, .LW .s0 ⟨.a0, .int64 72⟩),
    (0x60091004#32, 2, .LW .s1 ⟨.a0, .int64 68⟩),
    (0x60091006#32, 4, .LW .s2 ⟨.a0, .int64 64⟩),
    (0x6009100a#32, 4, .LW .s3 ⟨.a0, .int64 60⟩),
    (0x6009100e#32, 4, .ADDI .sp .sp (.int64 848)) ]

private theorem chk_dblPro : p384CheckTrace trDblPro := by decide +kernel
private theorem chk_dblChkY : p384CheckTrace trDblChkY := by decide +kernel
private theorem chk_dblInf : p384CheckTrace trDblInf := by decide +kernel
private theorem chk_dblEpi : p384CheckTrace trDblEpi := by decide +kernel

private theorem dblSlot_addr (spB : BitVec 32) (j : Nat) :
    (spB + 12#32) + BitVec.ofNat 32 (48 * j) = spB + BitVec.ofNat 32 (12 + 48 * j) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem fe12Val_fe12OfNat_p384 {v : Nat} (hv : v < p384) :
    fe12Val (fe12OfNat v) = v :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans hv p384_lt_R384)

/-! ## 2. Non-INF Body Part 1 (`0x6009_0ecc..0x6009_0f36`: `delta, gamma, beta, t1, t2, t3,
alpha`) -/

private theorem pt_double_part1 {st0 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP : BitVec 32} {x y z : Fe12}
    {ws0 : Nat → BitVec 32} {vals0 : Nat → Fe12} {restF : Mem 32 → Prop}
    (hPc0 : st0.pc = p384Pc64 0x60090ecc#32)
    (hCal0 : p384CalleeOfRf st0.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 224 ≤ spB.toNat)
    (hArrAl : (spB + 12#32).toNat % 4 = 0) (hArrWrap : (spB + 12#32).toNat + 48 * 17 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hPYAl : (pP + 48#32).toNat % 4 = 0) (hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hPZAl : (pP + 96#32).toNat % 4 = 0) (hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hMem0 : st0.data.dmem =⋆ stackSep spB 56 ws0 ⋆
      (fe12Arr (spB + 12#32) 17 vals0 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))) :
    let delta := montSqr (fe12Val z)
    let gamma := montSqr (fe12Val y)
    let beta := montMul (fe12Val x) gamma
    let t3 := montMul (fpSub (fe12Val x) delta) (fpAdd (fe12Val x) delta)
    let alpha := fpAdd (fpAdd t3 t3) t3
    ∃ n st8 ws8 vals8, P384SafeSteps n st0 st8 ∧
      st8.pc = p384Pc64 0x60090f36#32 ∧
      p384CalleeOfRf st8.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } ∧
      vals8 1 = fe12OfNat gamma ∧
      vals8 2 = fe12OfNat beta ∧
      vals8 6 = fe12OfNat alpha ∧
      st8.data.dmem =⋆ stackSep spB 56 ws8 ⋆
        (fe12Arr (spB + 12#32) 17 vals8 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF))) := by
  let base := spB + 12#32
  have hPXWrap : pP.toNat + 48 ≤ 2 ^ 32 := by omega
  -- Call 1: `fe_sqr(slot 0, s1 = &p.z)` -> `delta`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090ecc#32, 2, .ADDI .a0 .sp (.int64 12)),
        (0x60090ece#32, 2, .ADD .a1 .x0 .s1) ])
      (by decide +kernel) hPc0 (pcCall := 0x60090ed0#32) (target := PC_FE_SQR)
      (hi := 0) (lo := -1604)
      (vA0 := st0.data.regs.X2 + 12#32) (vA1 := 0#32 + st0.data.regs.X9) rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal0
  have hS1_0 : st0.data.regs.X9 = pP + 96#32 := congrArg P384Callee.s1 hCal0
  obtain ⟨n1, st1, ws1, h1, hPc1, hAbi1, hMem1⟩ :=
    arr_fe_sqr_ext (base := base) (nCal := 56) (n := 17) (dst := 0) (vals := vals0)
      (wsSp := ws0) (a := z) (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ restF))
      (by omega) (by omega) (by omega) hArrWrap hPc0c hRa0c (by decide)
      ((hAbi0c .sp rfl).trans hSp0) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp0] using hA0_1) (by simpa [hS1_0] using hA1_1)
      hPZAl hPZWrap hZLt (by rw [hDm0c]; unfold jacSep at hMem0; fperm)
  let delta := montSqr (fe12Val z)
  let vals1 := fe12Upd vals0 0 (fe12OfNat delta)
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1), hCal0]
  -- Call 2: `fe_sqr(slot 1, s2 = &p.y)` -> `gamma`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090ed8#32, 2, .ADDI .a0 .sp (.int64 60)),
        (0x60090eda#32, 2, .ADD .a1 .x0 .s2) ])
      (by decide +kernel) hPc1 (pcCall := 0x60090edc#32) (target := PC_FE_SQR)
      (hi := 0) (lo := -1616)
      (vA0 := st1.data.regs.X2 + 60#32) (vA1 := 0#32 + st1.data.regs.X18) rfl
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  have hS2_1 : st1.data.regs.X18 = pP + 48#32 := congrArg P384Callee.s2 hCal1
  obtain ⟨n2, st2, ws2, h2, hPc2, hAbi2, hMem2⟩ :=
    arr_fe_sqr_ext (base := base) (nCal := 56) (n := 17) (dst := 1) (vals := vals1)
      (wsSp := ws1) (a := y) (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ restF))
      (by omega) (by omega) (by omega) hArrWrap hPc1c hRa1c (by decide)
      ((hAbi1c .sp rfl).trans hSp1) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp1] using hA0_2) (by simpa [hS2_1] using hA1_2)
      hPYAl hPYWrap hYLt (by rw [hDm1c]; fperm)
  let gamma := montSqr (fe12Val y)
  let vals2 := fe12Upd vals1 1 (fe12OfNat gamma)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2), hCal1]
  -- Call 3: `fe_mul(slot 2, s0 = &p.x, slot 1)` -> `beta`
  obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hA2_3, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090ee4#32, 2, .ADDI .a0 .sp (.int64 108)),
        (0x60090ee6#32, 2, .ADDI .a2 .sp (.int64 60)),
        (0x60090ee8#32, 2, .ADD .a1 .x0 .s0) ])
      (by decide +kernel) hPc2 (pcCall := 0x60090eea#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -1648)
      (vA0 := st2.data.regs.X2 + 108#32) (vA1 := 0#32 + st2.data.regs.X8)
      (vA2 := st2.data.regs.X2 + 60#32) rfl
  have hv2_1 : vals2 1 = fe12OfNat gamma := by simp [vals2]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  have hS0_2 : st2.data.regs.X8 = pP := congrArg P384Callee.s0 hCal2
  obtain ⟨n3, st3, ws3, h3, hPc3, hAbi3, hMem3⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 56) (n := 17) (dst := 2) (src := 1) (vals := vals2)
      (wsSp := ws2) (a := x) (frame := fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp2] using hA0_3) (by simpa [hS0_2] using hA1_3)
      (by rw [dblSlot_addr]; simpa [hSp2] using hA2_3) hPAl hPXWrap hXLt
      (by rw [hv2_1, fe12Val_fe12OfNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by rw [hDm2c]; fperm)
  rw [hv2_1, fe12Val_fe12OfNat_p384 (montSqr_lt _)] at hMem3
  let beta := montMul (fe12Val x) gamma
  let vals3 := fe12Upd vals2 2 (fe12OfNat beta)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 4: `fe_sub(slot 3, s0 = &p.x, slot 0)` -> `t1`
  obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hA2_4, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090ef2#32, 2, .ADDI .a0 .sp (.int64 156)),
        (0x60090ef4#32, 2, .ADDI .a2 .sp (.int64 12)),
        (0x60090ef6#32, 2, .ADD .a1 .x0 .s0) ])
      (by decide +kernel) hPc3 (pcCall := 0x60090ef8#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -1634)
      (vA0 := st3.data.regs.X2 + 156#32) (vA1 := 0#32 + st3.data.regs.X8)
      (vA2 := st3.data.regs.X2 + 12#32) rfl
  have hv3_0 : vals3 0 = fe12OfNat delta := by simp [vals3, vals2, vals1, fe12Upd]
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  have hS0_3 : st3.data.regs.X8 = pP := congrArg P384Callee.s0 hCal3
  obtain ⟨n4, st4, ws4, h4, hPc4, hAbi4, hMem4⟩ :=
    arr_fe_sub_ext1 (base := base) (nCal := 56) (n := 17) (dst := 3) (src := 0) (vals := vals3)
      (wsSp := ws3) (a := x) (frame := fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp3] using hA0_4) (by simpa [hS0_3] using hA1_4)
      (by rw [dblSlot_addr]; simpa [hSp3] using hA2_4) hPAl hPXWrap hXLt
      (by rw [hv3_0, fe12Val_fe12OfNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by rw [hDm3c]; exact hMem3)
  rw [hv3_0, fe12Val_fe12OfNat_p384 (montSqr_lt _)] at hMem4
  let t1 := fpSub (fe12Val x) delta
  let vals4 := fe12Upd vals3 3 (fe12OfNat t1)
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Call 5: `fe_add(slot 4, s0 = &p.x, slot 0)` -> `t2`
  obtain ⟨st4c, hC5, hPc4c, hRa4c, hA0_5, hA1_5, hA2_5, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090f00#32, 2, .ADDI .a0 .sp (.int64 204)),
        (0x60090f02#32, 2, .ADDI .a2 .sp (.int64 12)),
        (0x60090f04#32, 2, .ADD .a1 .x0 .s0) ])
      (by decide +kernel) hPc4 (pcCall := 0x60090f06#32) (target := PC_FE_ADD)
      (hi := 0) (lo := -1810)
      (vA0 := st4.data.regs.X2 + 204#32) (vA1 := 0#32 + st4.data.regs.X8)
      (vA2 := st4.data.regs.X2 + 12#32) rfl
  have hv4_0 : vals4 0 = fe12OfNat delta := by simp [vals4, hv3_0, fe12Upd]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  have hS0_4 : st4.data.regs.X8 = pP := congrArg P384Callee.s0 hCal4
  obtain ⟨n5, st5, ws5, h5, hPc5, hAbi5, hMem5⟩ :=
    arr_fe_add_ext1 (base := base) (nCal := 56) (n := 17) (dst := 4) (src := 0) (vals := vals4)
      (wsSp := ws4) (a := x) (frame := fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp4] using hA0_5) (by simpa [hS0_4] using hA1_5)
      (by rw [dblSlot_addr]; simpa [hSp4] using hA2_5) hPAl hPXWrap hXLt
      (by rw [hv4_0, fe12Val_fe12OfNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by rw [hDm4c]; exact hMem4)
  rw [hv4_0, fe12Val_fe12OfNat_p384 (montSqr_lt _)] at hMem5
  let t2 := fpAdd (fe12Val x) delta
  let vals5 := fe12Upd vals4 4 (fe12OfNat t2)
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  -- Call 6: `fe_mul(slot 5, slot 3, slot 4)` -> `t3`
  obtain ⟨st5c, hC6, hPc5c, hRa5c, hA0_6, hA1_6, hA2_6, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090f0e#32, 2, .ADDI .a0 .sp (.int64 252)),
        (0x60090f10#32, 2, .ADDI .a1 .sp (.int64 156)),
        (0x60090f12#32, 2, .ADDI .a2 .sp (.int64 204)) ])
      (by decide +kernel) hPc5 (pcCall := 0x60090f14#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -1690)
      (vA0 := st5.data.regs.X2 + 252#32) (vA1 := st5.data.regs.X2 + 156#32)
      (vA2 := st5.data.regs.X2 + 204#32) rfl
  have hv5_3 : vals5 3 = fe12OfNat t1 := by simp [vals5, vals4, fe12Upd]
  have hv5_4 : vals5 4 = fe12OfNat t2 := by simp [vals5]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  obtain ⟨n6, st6, ws6, h6, hPc6, hAbi6, hMem6⟩ :=
    arr_fe_mul_slot (base := base) (nCal := 56) (n := 17) (dst := 5) (s1 := 3) (s2 := 4)
      (vals := vals5) (wsSp := ws5) (frame := jacSep pP x y z ⋆ restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc5c hRa5c (by decide) ((hAbi5c .sp rfl).trans hSp5) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp5] using hA0_6)
      (by rw [dblSlot_addr]; simpa [hSp5] using hA1_6)
      (by rw [dblSlot_addr]; simpa [hSp5] using hA2_6)
      (by rw [hv5_3, fe12Val_fe12OfNat_p384 (fpSub_lt _ _)]; exact fpSub_lt _ _)
      (by rw [hv5_4, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)]; exact fpAdd_lt _ _)
      (by rw [hDm5c]; unfold jacSep; fperm)
  rw [hv5_3, hv5_4, fe12Val_fe12OfNat_p384 (fpSub_lt _ _),
      fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)] at hMem6
  let t3 := montMul t1 t2
  let vals6 := fe12Upd vals5 5 (fe12OfNat t3)
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6), hCal5]
  -- Call 7: `fe_dbl(slot 16, slot 5)` -> `2*t3`
  obtain ⟨st6c, hC7, hPc6c, hRa6c, hA0_7, hA1_7, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f1c#32, 2, .ADDI .a0 .sp (.int64 780)),
        (0x60090f1e#32, 2, .ADDI .a1 .sp (.int64 252)) ])
      (by decide +kernel) hPc6 (pcCall := 0x60090f20#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -1746)
      (vA0 := st6.data.regs.X2 + 780#32) (vA1 := st6.data.regs.X2 + 252#32) rfl
  have hv6_5 : vals6 5 = fe12OfNat t3 := by simp [vals6]
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  obtain ⟨n7, st7, ws7, h7, hPc7, hAbi7, hMem7⟩ :=
    arr_fe_dbl_slot (base := base) (nCal := 56) (n := 17) (dst := 16) (src := 5)
      (vals := vals6) (wsSp := ws6) (frame := jacSep pP x y z ⋆ restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc6c hRa6c (by decide) ((hAbi6c .sp rfl).trans hSp6) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp6] using hA0_7)
      (by rw [dblSlot_addr]; simpa [hSp6] using hA1_7)
      (by rw [hv6_5, fe12Val_fe12OfNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by rw [hDm6c]; exact hMem6)
  rw [hv6_5, fe12Val_fe12OfNat_p384 (montMul_lt _ _)] at hMem7
  let vals7 := fe12Upd vals6 16 (fe12OfNat (fpAdd t3 t3))
  have hCal7 : p384CalleeOfRf st7.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  -- Call 8: `fe_add(slot 6, slot 16, slot 5)` -> `alpha`
  obtain ⟨st7c, hC8, hPc7c, hRa7c, hA0_8, hA1_8, hA2_8, hAbi7c, hDm7c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090f28#32, 2, .ADDI .a0 .sp (.int64 300)),
        (0x60090f2a#32, 2, .ADDI .a1 .sp (.int64 780)),
        (0x60090f2c#32, 2, .ADDI .a2 .sp (.int64 252)) ])
      (by decide +kernel) hPc7 (pcCall := 0x60090f2e#32) (target := PC_FE_ADD)
      (hi := 0) (lo := -1850)
      (vA0 := st7.data.regs.X2 + 300#32) (vA1 := st7.data.regs.X2 + 780#32)
      (vA2 := st7.data.regs.X2 + 252#32) rfl
  have hv7_16 : vals7 16 = fe12OfNat (fpAdd t3 t3) := by simp [vals7]
  have hv7_5 : vals7 5 = fe12OfNat t3 := by simp [vals7, hv6_5, fe12Upd]
  have hSp7 : st7.data.regs.X2 = spB := congrArg P384Callee.sp hCal7
  obtain ⟨n8, st8, ws8, h8, hPc8, hAbi8, hMem8⟩ :=
    arr_fe_add_slot (base := base) (nCal := 56) (n := 17) (dst := 6) (s1 := 16) (s2 := 5)
      (vals := vals7) (wsSp := ws7) (frame := jacSep pP x y z ⋆ restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc7c hRa7c (by decide) ((hAbi7c .sp rfl).trans hSp7) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp7] using hA0_8)
      (by rw [dblSlot_addr]; simpa [hSp7] using hA1_8)
      (by rw [dblSlot_addr]; simpa [hSp7] using hA2_8)
      (by rw [hv7_16, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)]; exact fpAdd_lt _ _)
      (by rw [hv7_5, fe12Val_fe12OfNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by rw [hDm7c]; exact hMem7)
  rw [hv7_16, hv7_5, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _),
      fe12Val_fe12OfNat_p384 (montMul_lt _ _)] at hMem8
  let alpha := fpAdd (fpAdd t3 t3) t3
  let vals8 := fe12Upd vals7 6 (fe12OfNat alpha)
  have hCal8 : p384CalleeOfRf st8.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi7c.trans hAbi8), hCal7]
  exact ⟨_, st8, ws8, vals8,
    (((((((hC1.trans h1).trans (hC2.trans h2)).trans (hC3.trans h3)).trans
      (hC4.trans h4)).trans (hC5.trans h5)).trans (hC6.trans h6)).trans
      (hC7.trans h7)).trans (hC8.trans h8),
    hPc8, hCal8,
    by
      simp [vals8, vals7, vals6, vals5, vals4, vals3, vals2, fe12Upd]
      rfl,
    by
      simp [vals8, vals7, vals6, vals5, vals4, vals3, fe12Upd]
      rfl,
    by
      simp [vals8]
      rfl,
    by
      dsimp only [base] at hMem8
      fperm⟩

/-! ## 3. Non-INF Body Part 2 (`0x6009_0f36..0x6009_0fa4`: `beta4, x3, g2_8`) -/

private theorem pt_double_part2 {st0 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP : BitVec 32} {gamma beta alpha : Nat}
    {ws0 : Nat → BitVec 32} {vals0 : Nat → Fe12} {restF : Mem 32 → Prop}
    (hPc0 : st0.pc = p384Pc64 0x60090f36#32)
    (hCal0 : p384CalleeOfRf st0.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 224 ≤ spB.toNat)
    (hArrAl : (spB + 12#32).toNat % 4 = 0) (hArrWrap : (spB + 12#32).toNat + 48 * 17 ≤ 2 ^ 32)
    (hGLt : gamma < p384) (hBLt : beta < p384) (hALt : alpha < p384)
    (hV1 : vals0 1 = fe12OfNat gamma) (hV2 : vals0 2 = fe12OfNat beta)
    (hV6 : vals0 6 = fe12OfNat alpha)
    (hMem0 : st0.data.dmem =⋆ stackSep spB 56 ws0 ⋆
      (fe12Arr (spB + 12#32) 17 vals0 ⋆ (P384RodataSep ⋆ restF))) :
    let beta2 := fpAdd beta beta
    let beta4 := fpAdd beta2 beta2
    let beta8 := fpAdd beta4 beta4
    let x3 := fpSub (montSqr alpha) beta8
    let g2 := montSqr gamma
    let g2_2 := fpAdd g2 g2
    let g2_4 := fpAdd g2_2 g2_2
    let g2_8 := fpAdd g2_4 g2_4
    ∃ n st9 ws9 vals9, P384SafeSteps n st0 st9 ∧
      st9.pc = p384Pc64 0x60090fa4#32 ∧
      p384CalleeOfRf st9.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } ∧
      vals9 6 = fe12OfNat alpha ∧
      vals9 8 = fe12OfNat beta4 ∧
      vals9 10 = fe12OfNat x3 ∧
      vals9 14 = fe12OfNat g2_8 ∧
      st9.data.dmem =⋆ stackSep spB 56 ws9 ⋆
        (fe12Arr (spB + 12#32) 17 vals9 ⋆ (P384RodataSep ⋆ restF)) := by
  let base := spB + 12#32
  -- Call 9: `fe_dbl(slot 7, slot 2)` -> `beta2`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f36#32, 2, .ADDI .a0 .sp (.int64 348)),
        (0x60090f38#32, 2, .ADDI .a1 .sp (.int64 108)) ])
      (by decide +kernel) hPc0 (pcCall := 0x60090f3a#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -1772)
      (vA0 := st0.data.regs.X2 + 348#32) (vA1 := st0.data.regs.X2 + 108#32) rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal0
  obtain ⟨n1, st1, ws1, h1, hPc1, hAbi1, hMem1⟩ :=
    arr_fe_dbl_slot (base := base) (nCal := 56) (n := 17) (dst := 7) (src := 2)
      (vals := vals0) (wsSp := ws0) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc0c hRa0c (by decide) ((hAbi0c .sp rfl).trans hSp0) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp0] using hA0_1)
      (by rw [dblSlot_addr]; simpa [hSp0] using hA1_1)
      (by rw [hV2, fe12Val_fe12OfNat_p384 hBLt]; exact hBLt) (by rw [hDm0c]; exact hMem0)
  rw [hV2, fe12Val_fe12OfNat_p384 hBLt] at hMem1
  let beta2 := fpAdd beta beta
  let vals1 := fe12Upd vals0 7 (fe12OfNat beta2)
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1), hCal0]
  -- Call 10: `fe_dbl(slot 8, slot 7)` -> `beta4`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f42#32, 2, .ADDI .a0 .sp (.int64 396)),
        (0x60090f44#32, 2, .ADDI .a1 .sp (.int64 348)) ])
      (by decide +kernel) hPc1 (pcCall := 0x60090f46#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -1784)
      (vA0 := st1.data.regs.X2 + 396#32) (vA1 := st1.data.regs.X2 + 348#32) rfl
  have hv1_7 : vals1 7 = fe12OfNat beta2 := by simp [vals1]
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  obtain ⟨n2, st2, ws2, h2, hPc2, hAbi2, hMem2⟩ :=
    arr_fe_dbl_slot (base := base) (nCal := 56) (n := 17) (dst := 8) (src := 7)
      (vals := vals1) (wsSp := ws1) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc1c hRa1c (by decide) ((hAbi1c .sp rfl).trans hSp1) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp1] using hA0_2)
      (by rw [dblSlot_addr]; simpa [hSp1] using hA1_2)
      (by rw [hv1_7, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)]; exact fpAdd_lt _ _)
      (by rw [hDm1c]; exact hMem1)
  rw [hv1_7, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)] at hMem2
  let beta4 := fpAdd beta2 beta2
  let vals2 := fe12Upd vals1 8 (fe12OfNat beta4)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2), hCal1]
  -- Call 11: `fe_dbl(slot 9, slot 8)` -> `beta8`
  obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f4e#32, 2, .ADDI .a0 .sp (.int64 444)),
        (0x60090f50#32, 2, .ADDI .a1 .sp (.int64 396)) ])
      (by decide +kernel) hPc2 (pcCall := 0x60090f52#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -1796)
      (vA0 := st2.data.regs.X2 + 444#32) (vA1 := st2.data.regs.X2 + 396#32) rfl
  have hv2_8 : vals2 8 = fe12OfNat beta4 := by simp [vals2]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  obtain ⟨n3, st3, ws3, h3, hPc3, hAbi3, hMem3⟩ :=
    arr_fe_dbl_slot (base := base) (nCal := 56) (n := 17) (dst := 9) (src := 8)
      (vals := vals2) (wsSp := ws2) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp2] using hA0_3)
      (by rw [dblSlot_addr]; simpa [hSp2] using hA1_3)
      (by rw [hv2_8, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)]; exact fpAdd_lt _ _)
      (by rw [hDm2c]; exact hMem2)
  rw [hv2_8, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)] at hMem3
  let beta8 := fpAdd beta4 beta4
  let vals3 := fe12Upd vals2 9 (fe12OfNat beta8)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 12: `fe_sqr(slot 16, slot 6)` -> `alpha^2`
  obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f5a#32, 2, .ADDI .a0 .sp (.int64 780)),
        (0x60090f5c#32, 2, .ADDI .a1 .sp (.int64 300)) ])
      (by decide +kernel) hPc3 (pcCall := 0x60090f5e#32) (target := PC_FE_SQR)
      (hi := 0) (lo := -1746)
      (vA0 := st3.data.regs.X2 + 780#32) (vA1 := st3.data.regs.X2 + 300#32) rfl
  have hv3_6 : vals3 6 = fe12OfNat alpha := by simp [vals3, vals2, vals1, hV6, fe12Upd]
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  obtain ⟨n4, st4, ws4, h4, hPc4, hAbi4, hMem4⟩ :=
    arr_fe_sqr_slot (base := base) (nCal := 56) (n := 17) (dst := 16) (src := 6)
      (vals := vals3) (wsSp := ws3) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp3] using hA0_4)
      (by rw [dblSlot_addr]; simpa [hSp3] using hA1_4)
      (by rw [hv3_6, fe12Val_fe12OfNat_p384 hALt]; exact hALt) (by rw [hDm3c]; exact hMem3)
  rw [hv3_6, fe12Val_fe12OfNat_p384 hALt] at hMem4
  let vals4 := fe12Upd vals3 16 (fe12OfNat (montSqr alpha))
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Call 13: `fe_sub(slot 10, slot 16, slot 9)` -> `x3`
  obtain ⟨st4c, hC5, hPc4c, hRa4c, hA0_5, hA1_5, hA2_5, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090f66#32, 2, .ADDI .a0 .sp (.int64 492)),
        (0x60090f68#32, 2, .ADDI .a1 .sp (.int64 780)),
        (0x60090f6a#32, 2, .ADDI .a2 .sp (.int64 444)) ])
      (by decide +kernel) hPc4 (pcCall := 0x60090f6c#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -1750)
      (vA0 := st4.data.regs.X2 + 492#32) (vA1 := st4.data.regs.X2 + 780#32)
      (vA2 := st4.data.regs.X2 + 444#32) rfl
  have hv4_16 : vals4 16 = fe12OfNat (montSqr alpha) := by simp [vals4]
  have hv4_9 : vals4 9 = fe12OfNat beta8 := by simp [vals4, vals3, fe12Upd]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  obtain ⟨n5, st5, ws5, h5, hPc5, hAbi5, hMem5⟩ :=
    arr_fe_sub_slot (base := base) (nCal := 56) (n := 17) (dst := 10) (s1 := 16) (s2 := 9)
      (vals := vals4) (wsSp := ws4) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp4] using hA0_5)
      (by rw [dblSlot_addr]; simpa [hSp4] using hA1_5)
      (by rw [dblSlot_addr]; simpa [hSp4] using hA2_5)
      (by rw [hv4_16, fe12Val_fe12OfNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by rw [hv4_9, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)]; exact fpAdd_lt _ _)
      (by rw [hDm4c]; exact hMem4)
  rw [hv4_16, hv4_9, fe12Val_fe12OfNat_p384 (montSqr_lt _),
      fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)] at hMem5
  let x3 := fpSub (montSqr alpha) beta8
  let vals5 := fe12Upd vals4 10 (fe12OfNat x3)
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  -- Call 14: `fe_sqr(slot 11, slot 1)` -> `g2`
  obtain ⟨st5c, hC6, hPc5c, hRa5c, hA0_6, hA1_6, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f74#32, 2, .ADDI .a0 .sp (.int64 540)),
        (0x60090f76#32, 2, .ADDI .a1 .sp (.int64 60)) ])
      (by decide +kernel) hPc5 (pcCall := 0x60090f78#32) (target := PC_FE_SQR)
      (hi := 0) (lo := -1772)
      (vA0 := st5.data.regs.X2 + 540#32) (vA1 := st5.data.regs.X2 + 60#32) rfl
  have hv5_1 : vals5 1 = fe12OfNat gamma :=
    by simp [vals5, vals4, vals3, vals2, vals1, hV1, fe12Upd]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  obtain ⟨n6, st6, ws6, h6, hPc6, hAbi6, hMem6⟩ :=
    arr_fe_sqr_slot (base := base) (nCal := 56) (n := 17) (dst := 11) (src := 1)
      (vals := vals5) (wsSp := ws5) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc5c hRa5c (by decide) ((hAbi5c .sp rfl).trans hSp5) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp5] using hA0_6)
      (by rw [dblSlot_addr]; simpa [hSp5] using hA1_6)
      (by rw [hv5_1, fe12Val_fe12OfNat_p384 hGLt]; exact hGLt) (by rw [hDm5c]; exact hMem5)
  rw [hv5_1, fe12Val_fe12OfNat_p384 hGLt] at hMem6
  let g2 := montSqr gamma
  let vals6 := fe12Upd vals5 11 (fe12OfNat g2)
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6), hCal5]
  -- Call 15: `fe_dbl(slot 12, slot 11)` -> `g2_2`
  obtain ⟨st6c, hC7, hPc6c, hRa6c, hA0_7, hA1_7, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f80#32, 2, .ADDI .a0 .sp (.int64 588)),
        (0x60090f82#32, 2, .ADDI .a1 .sp (.int64 540)) ])
      (by decide +kernel) hPc6 (pcCall := 0x60090f84#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -1846)
      (vA0 := st6.data.regs.X2 + 588#32) (vA1 := st6.data.regs.X2 + 540#32) rfl
  have hv6_11 : vals6 11 = fe12OfNat g2 := by simp [vals6]
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  obtain ⟨n7, st7, ws7, h7, hPc7, hAbi7, hMem7⟩ :=
    arr_fe_dbl_slot (base := base) (nCal := 56) (n := 17) (dst := 12) (src := 11)
      (vals := vals6) (wsSp := ws6) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc6c hRa6c (by decide) ((hAbi6c .sp rfl).trans hSp6) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp6] using hA0_7)
      (by rw [dblSlot_addr]; simpa [hSp6] using hA1_7)
      (by rw [hv6_11, fe12Val_fe12OfNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by rw [hDm6c]; exact hMem6)
  rw [hv6_11, fe12Val_fe12OfNat_p384 (montSqr_lt _)] at hMem7
  let g2_2 := fpAdd g2 g2
  let vals7 := fe12Upd vals6 12 (fe12OfNat g2_2)
  have hCal7 : p384CalleeOfRf st7.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  -- Call 16: `fe_dbl(slot 13, slot 12)` -> `g2_4`
  obtain ⟨st7c, hC8, hPc7c, hRa7c, hA0_8, hA1_8, hAbi7c, hDm7c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f8c#32, 2, .ADDI .a0 .sp (.int64 636)),
        (0x60090f8e#32, 2, .ADDI .a1 .sp (.int64 588)) ])
      (by decide +kernel) hPc7 (pcCall := 0x60090f90#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -1858)
      (vA0 := st7.data.regs.X2 + 636#32) (vA1 := st7.data.regs.X2 + 588#32) rfl
  have hv7_12 : vals7 12 = fe12OfNat g2_2 := by simp [vals7]
  have hSp7 : st7.data.regs.X2 = spB := congrArg P384Callee.sp hCal7
  obtain ⟨n8, st8, ws8, h8, hPc8, hAbi8, hMem8⟩ :=
    arr_fe_dbl_slot (base := base) (nCal := 56) (n := 17) (dst := 13) (src := 12)
      (vals := vals7) (wsSp := ws7) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc7c hRa7c (by decide) ((hAbi7c .sp rfl).trans hSp7) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp7] using hA0_8)
      (by rw [dblSlot_addr]; simpa [hSp7] using hA1_8)
      (by rw [hv7_12, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)]; exact fpAdd_lt _ _)
      (by rw [hDm7c]; exact hMem7)
  rw [hv7_12, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)] at hMem8
  let g2_4 := fpAdd g2_2 g2_2
  let vals8 := fe12Upd vals7 13 (fe12OfNat g2_4)
  have hCal8 : p384CalleeOfRf st8.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi7c.trans hAbi8), hCal7]
  -- Call 17: `fe_dbl(slot 14, slot 13)` -> `g2_8`
  obtain ⟨st8c, hC9, hPc8c, hRa8c, hA0_9, hA1_9, hAbi8c, hDm8c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090f98#32, 2, .ADDI .a0 .sp (.int64 684)),
        (0x60090f9a#32, 2, .ADDI .a1 .sp (.int64 636)) ])
      (by decide +kernel) hPc8 (pcCall := 0x60090f9c#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -1870)
      (vA0 := st8.data.regs.X2 + 684#32) (vA1 := st8.data.regs.X2 + 636#32) rfl
  have hv8_13 : vals8 13 = fe12OfNat g2_4 := by simp [vals8]
  have hSp8 : st8.data.regs.X2 = spB := congrArg P384Callee.sp hCal8
  obtain ⟨n9, st9, ws9, h9, hPc9, hAbi9, hMem9⟩ :=
    arr_fe_dbl_slot (base := base) (nCal := 56) (n := 17) (dst := 14) (src := 13)
      (vals := vals8) (wsSp := ws8) (frame := restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc8c hRa8c (by decide) ((hAbi8c .sp rfl).trans hSp8) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp8] using hA0_9)
      (by rw [dblSlot_addr]; simpa [hSp8] using hA1_9)
      (by rw [hv8_13, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)]; exact fpAdd_lt _ _)
      (by rw [hDm8c]; exact hMem8)
  rw [hv8_13, fe12Val_fe12OfNat_p384 (fpAdd_lt _ _)] at hMem9
  let g2_8 := fpAdd g2_4 g2_4
  let vals9 := fe12Upd vals8 14 (fe12OfNat g2_8)
  have hCal9 : p384CalleeOfRf st9.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi8c.trans hAbi9), hCal8]
  exact ⟨_, st9, ws9, vals9,
    ((((((((hC1.trans h1).trans (hC2.trans h2)).trans (hC3.trans h3)).trans
      (hC4.trans h4)).trans (hC5.trans h5)).trans (hC6.trans h6)).trans
      (hC7.trans h7)).trans (hC8.trans h8)).trans (hC9.trans h9),
    hPc9, hCal9,
    by simp [vals9, vals8, vals7, vals6, vals5, vals4, hv3_6, fe12Upd],
    by
      simp [vals9, vals8, vals7, vals6, vals5, vals4, vals3, hv2_8, fe12Upd]
      rfl,
    by
      simp [vals9, vals8, vals7, vals6, vals5, fe12Upd]
      rfl,
    by
      simp [vals9]
      rfl,
    by
      dsimp only [base] at hMem9
      exact hMem9⟩

/-! ## 4. Non-INF Body Part 3 (`0x6009_0fa4..0x6009_0ffc`: `y3, z3, x3` -> `pOut`) -/

private theorem pt_double_part3 {st0 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP : BitVec 32}
    {oldX oldY oldZ x y z : Fe12} {alpha beta4 x3 g2_8 : Nat}
    {ws0 : Nat → BitVec 32} {vals0 : Nat → Fe12} {restF : Mem 32 → Prop}
    (hPc0 : st0.pc = p384Pc64 0x60090fa4#32)
    (hCal0 : p384CalleeOfRf st0.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 224 ≤ spB.toNat)
    (hArrAl : (spB + 12#32).toNat % 4 = 0) (hArrWrap : (spB + 12#32).toNat + 48 * 17 ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hPYAl : (pP + 48#32).toNat % 4 = 0) (hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hPZAl : (pP + 96#32).toNat % 4 = 0) (hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32)
    (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hALt : alpha < p384) (hB4Lt : beta4 < p384) (hX3Lt : x3 < p384) (hG8Lt : g2_8 < p384)
    (hV6 : vals0 6 = fe12OfNat alpha) (hV8 : vals0 8 = fe12OfNat beta4)
    (hV10 : vals0 10 = fe12OfNat x3) (hV14 : vals0 14 = fe12OfNat g2_8)
    (hMem0 : st0.data.dmem =⋆ stackSep spB 56 ws0 ⋆
      (fe12Arr (spB + 12#32) 17 vals0 ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF))))) :
    let y3 := fpSub (montMul alpha (fpSub beta4 x3)) g2_8
    let z3 := fpAdd (montMul (fe12Val y) (fe12Val z)) (montMul (fe12Val y) (fe12Val z))
    ∃ n st6 ws6 vals6, P384SafeSteps n st0 st6 ∧
      st6.pc = p384Pc64 0x60090ffc#32 ∧
      p384CalleeOfRf st6.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } ∧
      st6.data.dmem =⋆ stackSep spB 56 ws6 ⋆
        (fe12Arr (spB + 12#32) 17 vals6 ⋆
        (jacSep pOut (fe12OfNat x3) (fe12OfNat y3) (fe12OfNat z3) ⋆
        (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))) := by
  let base := spB + 12#32
  have hOutYWrap : (pOut + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hOutZWrap : (pOut + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  -- Call 18: `fe_sub(slot 16, slot 8, slot 10)` -> `beta4 - x3`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hA2_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090fa4#32, 2, .ADDI .a0 .sp (.int64 780)),
        (0x60090fa6#32, 2, .ADDI .a1 .sp (.int64 396)),
        (0x60090fa8#32, 2, .ADDI .a2 .sp (.int64 492)) ])
      (by decide +kernel) hPc0 (pcCall := 0x60090faa#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -1812)
      (vA0 := st0.data.regs.X2 + 780#32) (vA1 := st0.data.regs.X2 + 396#32)
      (vA2 := st0.data.regs.X2 + 492#32) rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal0
  obtain ⟨n1, st1, ws1, h1, hPc1, hAbi1, hMem1⟩ :=
    arr_fe_sub_slot (base := base) (nCal := 56) (n := 17) (dst := 16) (s1 := 8) (s2 := 10)
      (vals := vals0) (wsSp := ws0)
      (frame := jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc0c hRa0c (by decide) ((hAbi0c .sp rfl).trans hSp0) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp0] using hA0_1)
      (by rw [dblSlot_addr]; simpa [hSp0] using hA1_1)
      (by rw [dblSlot_addr]; simpa [hSp0] using hA2_1)
      (by rw [hV8, fe12Val_fe12OfNat_p384 hB4Lt]; exact hB4Lt)
      (by rw [hV10, fe12Val_fe12OfNat_p384 hX3Lt]; exact hX3Lt)
      (by rw [hDm0c]; fperm)
  rw [hV8, hV10, fe12Val_fe12OfNat_p384 hB4Lt, fe12Val_fe12OfNat_p384 hX3Lt] at hMem1
  let dBx := fpSub beta4 x3
  let vals1 := fe12Upd vals0 16 (fe12OfNat dBx)
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1), hCal0]
  -- Call 19: `fe_mul(slot 15, slot 6, slot 16)` -> `alpha * (beta4 - x3)`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hA2_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090fb2#32, 2, .ADDI .a0 .sp (.int64 732)),
        (0x60090fb4#32, 2, .ADDI .a1 .sp (.int64 300)),
        (0x60090fb6#32, 2, .ADDI .a2 .sp (.int64 780)) ])
      (by decide +kernel) hPc1 (pcCall := 0x60090fb8#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -1854)
      (vA0 := st1.data.regs.X2 + 732#32) (vA1 := st1.data.regs.X2 + 300#32)
      (vA2 := st1.data.regs.X2 + 780#32) rfl
  have hv1_6 : vals1 6 = fe12OfNat alpha := by simp [vals1, hV6, fe12Upd]
  have hv1_16 : vals1 16 = fe12OfNat dBx := by simp [vals1]
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  obtain ⟨n2, st2, ws2, h2, hPc2, hAbi2, hMem2⟩ :=
    arr_fe_mul_slot (base := base) (nCal := 56) (n := 17) (dst := 15) (s1 := 6) (s2 := 16)
      (vals := vals1) (wsSp := ws1)
      (frame := jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc1c hRa1c (by decide) ((hAbi1c .sp rfl).trans hSp1) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp1] using hA0_2)
      (by rw [dblSlot_addr]; simpa [hSp1] using hA1_2)
      (by rw [dblSlot_addr]; simpa [hSp1] using hA2_2)
      (by rw [hv1_6, fe12Val_fe12OfNat_p384 hALt]; exact hALt)
      (by rw [hv1_16, fe12Val_fe12OfNat_p384 (fpSub_lt _ _)]; exact fpSub_lt _ _)
      (by rw [hDm1c]; exact hMem1)
  rw [hv1_6, hv1_16, fe12Val_fe12OfNat_p384 hALt,
      fe12Val_fe12OfNat_p384 (fpSub_lt _ _)] at hMem2
  let prod := montMul alpha dBx
  let vals2 := fe12Upd vals1 15 (fe12OfNat prod)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2), hCal1]
  -- Call 20: `fe_sub(pOut + 48, slot 15, slot 14)` -> `y3`
  obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hA2_3, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090fc0#32, 4, .ADDI .a0 .s3 (.int64 48)),
        (0x60090fc4#32, 2, .ADDI .a1 .sp (.int64 732)),
        (0x60090fc6#32, 2, .ADDI .a2 .sp (.int64 684)) ])
      (by decide +kernel) hPc2 (pcCall := 0x60090fc8#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -1842)
      (vA0 := st2.data.regs.X19 + 48#32) (vA1 := st2.data.regs.X2 + 732#32)
      (vA2 := st2.data.regs.X2 + 684#32) rfl
  have hv2_15 : vals2 15 = fe12OfNat prod := by simp [vals2]
  have hv2_14 : vals2 14 = fe12OfNat g2_8 := by simp [vals2, vals1, hV14, fe12Upd]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  have hS3_2 : st2.data.regs.X19 = pOut := congrArg P384Callee.s3 hCal2
  obtain ⟨n3, st3, ws3, h3, hPc3, hAbi3, hMem3⟩ :=
    arr_fe_sub_to_out (base := base) (nCal := 56) (n := 17) (s1 := 15) (s2 := 14)
      (vals := vals2) (wsSp := ws2) (old := oldY)
      (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆ (jacSep pP x y z ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap hOutYWrap
      hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl
      (by simpa [hS3_2] using hA0_3)
      (by rw [dblSlot_addr]; simpa [hSp2] using hA1_3)
      (by rw [dblSlot_addr]; simpa [hSp2] using hA2_3)
      (by rw [hv2_15, fe12Val_fe12OfNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by rw [hv2_14, fe12Val_fe12OfNat_p384 hG8Lt]; exact hG8Lt)
      (by
        rw [hDm2c]
        unfold jacSep at hMem2 ⊢
        fperm)
  rw [hv2_15, hv2_14, fe12Val_fe12OfNat_p384 (montMul_lt _ _),
      fe12Val_fe12OfNat_p384 hG8Lt] at hMem3
  let y3 := fpSub prod g2_8
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 21: `fe_mul(slot 16, s2 = &p.y, s1 = &p.z)` -> `y * z`
  obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hA2_4, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090fd0#32, 2, .ADDI .a0 .sp (.int64 780)),
        (0x60090fd2#32, 2, .ADD .a1 .x0 .s2),
        (0x60090fd4#32, 2, .ADD .a2 .x0 .s1) ])
      (by decide +kernel) hPc3 (pcCall := 0x60090fd6#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -1884)
      (vA0 := st3.data.regs.X2 + 780#32) (vA1 := 0#32 + st3.data.regs.X18)
      (vA2 := 0#32 + st3.data.regs.X9) rfl
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  have hS1_3 : st3.data.regs.X9 = pP + 96#32 := congrArg P384Callee.s1 hCal3
  have hS2_3 : st3.data.regs.X18 = pP + 48#32 := congrArg P384Callee.s2 hCal3
  obtain ⟨n4, st4, ws4, h4, hPc4, hAbi4, hMem4⟩ :=
    arr_fe_mul_ext12 (base := base) (nCal := 56) (n := 17) (dst := 16) (vals := vals2)
      (wsSp := ws3) (a := y) (b := z)
      (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆
        (fe12Sep (pOut + 96#32) oldZ ⋆ (fe12Sep pP x ⋆ restF))))
      (by omega) (by omega) (by omega) hArrWrap hPc3c hRa3c (by decide)
      ((hAbi3c .sp rfl).trans hSp3) hSpBAl
      (by rw [dblSlot_addr]; simpa [hSp3] using hA0_4)
      (by simpa [hS2_3] using hA1_4) (by simpa [hS1_3] using hA2_4)
      hPYAl hPYWrap hPZAl hPZWrap hYLt hZLt
      (by rw [hDm3c]; unfold jacSep at hMem3; fperm)
  let yz := montMul (fe12Val y) (fe12Val z)
  let vals4 := fe12Upd vals2 16 (fe12OfNat yz)
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Call 22: `fe_dbl(pOut + 96, slot 16)` -> `z3`
  obtain ⟨st4c, hC5, hPc4c, hRa4c, hA0_5, hA1_5, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090fde#32, 4, .ADDI .a0 .s3 (.int64 96)),
        (0x60090fe2#32, 2, .ADDI .a1 .sp (.int64 780)) ])
      (by decide +kernel) hPc4 (pcCall := 0x60090fe4#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -1942)
      (vA0 := st4.data.regs.X19 + 96#32) (vA1 := st4.data.regs.X2 + 780#32) rfl
  have hv4_16 : vals4 16 = fe12OfNat yz := by simp [vals4]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  have hS3_4 : st4.data.regs.X19 = pOut := congrArg P384Callee.s3 hCal4
  obtain ⟨n5, st5, ws5, h5, hPc5, hAbi5, hMem5⟩ :=
    arr_fe_dbl_to_out (base := base) (nCal := 56) (n := 17) (src := 16) (vals := vals4)
      (wsSp := ws4) (old := oldZ)
      (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆
        (jacSep pP x y z ⋆ restF)))
      (by omega) (by omega) (by omega) hArrAl hArrWrap hOutZWrap
      hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl
      (by simpa [hS3_4] using hA0_5)
      (by rw [dblSlot_addr]; simpa [hSp4] using hA1_5)
      (by rw [hv4_16, fe12Val_fe12OfNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by rw [hDm4c]; unfold jacSep; fperm)
  rw [hv4_16, fe12Val_fe12OfNat_p384 (montMul_lt _ _)] at hMem5
  let z3 := fpAdd yz yz
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  -- Call 23: `memcpy(pOut, slot 10, 48)` -> `x3`
  obtain ⟨st5c, hC6, hPc5c, hRa5c, hA0_6, hA1_6, hA2_6, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090fec#32, 2, .ADDI .a1 .sp (.int64 492)),
        (0x60090fee#32, 4, .ADDI .a2 .x0 (.int64 48)),
        (0x60090ff2#32, 2, .ADD .a0 .x0 .s3) ])
      (by decide +kernel) hPc5 (pcCall := 0x60090ff4#32) (target := PC_MEMCPY)
      (hi := 0) (lo := 110)
      (vA0 := 0#32 + st5.data.regs.X19) (vA1 := st5.data.regs.X2 + 492#32)
      (vA2 := 0#32 + 48#32) rfl
  have hv4_10 : vals4 10 = fe12OfNat x3 := by simp [vals4, vals2, vals1, hV10, fe12Upd]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  have hS3_5 : st5.data.regs.X19 = pOut := congrArg P384Callee.s3 hCal5
  obtain ⟨n6, st6, h6, hPc6, hAbi6, hMem6⟩ :=
    arr_memcpy_to_out (base := base) (pOut := pOut) (n := 17) (src := 10) (vals := vals4)
      (old := oldX)
      (frame := stackSep spB 56 ws5 ⋆ (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆
        (fe12Sep (pOut + 96#32) (fe12OfNat z3) ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))))
      (by omega) hArrWrap (by omega) hPc5c hRa5c (by decide)
      (by simpa [hS3_5] using hA0_6)
      (by
        rw [dblSlot_addr]
        simpa [hSp5] using hA1_6)
      (by simpa using hA2_6)
      (by
        rw [hDm5c]
        fperm)
  rw [hv4_10] at hMem6
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6), hCal5]
  exact ⟨_, st6, ws5, vals4,
    (((((hC1.trans h1).trans (hC2.trans h2)).trans (hC3.trans h3)).trans
      (hC4.trans h4)).trans (hC5.trans h5)).trans (hC6.trans h6),
    hPc6, hCal6, by
      unfold jacSep
      dsimp only [base] at hMem6
      unfold jacSep at hMem6
      fperm⟩

/-! ## 5. Shared INF Tail-Call Helper & Normal Epilogue -/

private theorem pt_double_inf_tail {st0 stI : MachineState 32}
    {ra sp pOut pP : BitVec 32} {oldX oldY oldZ x y z : Fe12}
    {wsCal wPad0 wSv : Nat → BitVec 32} {vals0 : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 1072 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv4 : wSv 4 = ra)
    (hPcI : stI.pc = p384Pc64 0x60090ea6#32)
    (hSpI : stI.data.regs.get .sp = sp - 848#32)
    (hS3I : stI.data.regs.get .s3 = pOut)
    (hCalRest : p384CalleeOfRf stI.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 848#32, s0 := stI.data.regs.get .s0, s1 := stI.data.regs.get .s1,
        s2 := stI.data.regs.get .s2, s3 := pOut })
    (hMemI : stI.data.dmem =⋆ stackSep (sp - 848#32) 56 wsCal ⋆
      ((P384Region.word (sp - 848#32) 3 wPad0).asSep ⋆
      (fe12Arr ((sp - 848#32) + 12#32) 17 vals0 ⋆
      ((P384Region.word ((sp - 848#32) + 828#32) 5 wSv).asSep ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))))))) :
    ∃ n stF wsSp', P384SafeSteps n stI stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 268 wsSp' ⋆
        (jacSep pOut ZERO_FE ZERO_FE ZERO_FE ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))) := by
  let spB : BitVec 32 := sp - 848#32
  have hSpB : spB + 848#32 = sp := BitVec.sub_add_cancel sp 848#32
  have hSpBToNat : spB.toNat = sp.toNat - 848 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 848 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd20 : (spB + 828#32) + 20#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub828 : (spB + 828#32) + (-828#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let frInf : Mem 32 → Prop :=
    stackSep spB 56 wsCal ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
    (fe12Arr (spB + 12#32) 17 vals0 ⋆
    (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))))
  let mI : P384Mem := { P384Mem.empty with r0 := .word (spB + 828#32) 5 wSv }
  let crI := ((CryptoRegsV2.ofRegFile stI.data.regs).set .sp
    (.ptr 0 (spB + 828#32) (-828#32))).set .s3 (.val pOut)
  have hMI : (⟨0x60090ea6#32, crI, mI⟩ : P384SymState).Matches frInf stI :=
    ⟨hPcI, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mI stI.data.regs)
      .sp (.ptr 0 (spB + 828#32) (-828#32)) rfl (by rw [hSpI]; exact hSvSub828.symm))
      .s3 (.val pOut) trivial hS3I,
      p384Mem1_matches (bv32_word_valid_of_off (off := 207) (n := 5) (m := 212) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frInf, spB]; fperm)⟩
  let spP20 : BitVec 32 := (spB + 828#32) + ((-828#32 : BitVec 32) + 848#32)
  let cExp : P384Callee :=
    { p384CalleeOfRf stI.data.regs with
      sp := spP20, s0 := wSv 3, s1 := wSv 2, s2 := wSv 1, s3 := wSv 0 }
  obtain ⟨regs1, wSv1, st1a, hP1, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_dblInf hMI
      (fun r _ => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        p384CalleeOfSym r))
      (wSv 4, 0#32 + pOut, 0#32 + 0#32, 0#32 + 144#32, cExp) rfl
  obtain ⟨st1, hTail, hPc1, hR1b, hDm1b⟩ :=
    p384Step_tailcall_at 0x60090ec4#32 PC_MEMSET 0 436 hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCal1 : p384CalleeOfSym regs1 = cExp := congrArg (fun x => x.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_t1 hR1b),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1]
    dsimp only [cExp, spP20]
    rw [hCalRest, hSv0, hSv1, hSv2, hSv3,
      show ((-828#32 : BitVec 32) + 848#32) = 20#32 from rfl, hSvAdd20]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 56) (nPad := 3) (nSlots := 17) (nSave := 5)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSv1) (vals := vals0)
      (frame := jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))
      (dmem := st1.data.dmem) (by omega)
      (by
        rw [hDm1b]
        dsimp only [frInf, spB] at hMem1a ⊢
        rw [show BitVec.ofNat 32 (4 * (3 + 12 * 17 + 5)) = 848#32 from rfl,
          show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl,
          show BitVec.ofNat 32 (4 * (3 + 12 * 17)) = 828#32 from rfl]
        fperm)
  obtain ⟨nMs, stF, hMs, hPcF, hRaF, _, hAbiMs, hMemF⟩ :=
    memset_jac_zero_spec (oldX := oldX) (oldY := oldY) (oldZ := oldZ)
      (frame := stackSep sp 268 wsSp' ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))
      hPc1
      ((hR1b .ra (by decide)).trans
        ((hAg1 .ra).1.trans ((congrArg Prod.fst hOut1).trans hSv4)))
      hRaAl
      (by
        simpa using ((hR1b .a0 (by decide)).trans
          ((hAg1 .a0).1.trans (congrArg (fun x => x.2.1) hOut1))))
      (by
        simpa using ((hR1b .a1 (by decide)).trans
          ((hAg1 .a1).1.trans (congrArg (fun x => x.2.2.1) hOut1))))
      (by
        simpa using ((hR1b .a2 (by decide)).trans
          ((hAg1 .a2).1.trans (congrArg (fun x => x.2.2.2.1) hOut1))))
      hOutWrap (by fperm)
  exact ⟨_, stF, wsSp', (hP1.trans hTail).trans hMs, hPcF, hRaF, hAbi1.trans hAbiMs, by fperm⟩

private theorem pt_double_epilogue {st0 stE : MachineState 32}
    {ra sp pOut pP : BitVec 32} {x3 y3 z3 x y z : Fe12}
    {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 1072 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv4 : wSv 4 = ra)
    (hPcE : stE.pc = p384Pc64 0x60090ffc#32)
    (hCalE : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 848#32, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 848#32) 56 wsCal ⋆
      ((P384Region.word (sp - 848#32) 3 wPad0).asSep ⋆
      (fe12Arr ((sp - 848#32) + 12#32) 17 valsE ⋆
      ((P384Region.word ((sp - 848#32) + 828#32) 5 wSv).asSep ⋆
      (jacSep pOut x3 y3 z3 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))))))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 268 wsSp' ⋆
        (jacSep pOut x3 y3 z3 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))) := by
  let spB : BitVec 32 := sp - 848#32
  have hSpB : spB + 848#32 = sp := BitVec.sub_add_cancel sp 848#32
  have hSpBToNat : spB.toNat = sp.toNat - 848 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 848 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd20 : (spB + 828#32) + 20#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub828 : (spB + 828#32) + (-828#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let frEpi : Mem 32 → Prop :=
    stackSep spB 56 wsCal ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
    (fe12Arr (spB + 12#32) 17 valsE ⋆
    (jacSep pOut x3 y3 z3 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))))
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 828#32) 5 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 828#32) (-828#32))
  have hSpE : stE.data.regs.get .sp = spB := congrArg P384Callee.sp hCalE
  have hME : (⟨0x60090ffc#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 828#32) (-828#32)) rfl (by rw [hSpE]; exact hSvSub828.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 207) (n := 5) (m := 212) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frEpi, spB]; fperm)⟩
  let spP20 : BitVec 32 := (spB + 828#32) + ((-828#32 : BitVec 32) + 848#32)
  let cFExp : P384Callee :=
    { p384CalleeOfRf stE.data.regs with
      sp := spP20, s0 := wSv 3, s1 := wSv 2, s2 := wSv 1, s3 := wSv 0 }
  obtain ⟨regsF, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint chk_dblEpi hME
      (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r)) (wSv 4, cFExp) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
    (hAgF .ra).1.trans ((congrArg Prod.fst hOutF).trans hSv4)
  have hRet := p384Step_ret_at 0x60091012#32 2 hPcF hRaF hRaAl
  have hAbiF : P384AbiPreserved st0.data.regs stF.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCalF : p384CalleeOfSym regsF = cFExp := congrArg Prod.snd hOutF
    rw [p384CalleeOfRf_eq_of_agree hAgF, hCalF]
    dsimp only [cFExp, spP20]
    rw [hCalE, hSv0, hSv1, hSv2, hSv3,
      show ((-828#32 : BitVec 32) + 848#32) = 20#32 from rfl, hSvAdd20]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 56) (nPad := 3) (nSlots := 17) (nSave := 5)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSvF) (vals := valsE)
      (frame := jacSep pOut x3 y3 z3 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))
      (dmem := stF.data.dmem) (by omega)
      (by
        dsimp only [frEpi, spB] at hMemF ⊢
        rw [show BitVec.ofNat 32 (4 * (3 + 12 * 17 + 5)) = 848#32 from rfl,
          show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl,
          show BitVec.ofNat 32 (4 * (3 + 12 * 17)) = 828#32 from rfl]
        fperm)
  exact ⟨_, ⟨stF.data, p384Pc64 ra⟩, wsSp', hPF.trans hRet, rfl, hRaF, hAbiF, hMerged⟩

/-! ## 6. Main Lifting Theorem: `pt_double_spec` (`0x6009_0e6c`, 1072 B = 268 words) -/

/-- Exact RV32IMAC lifting of `pt_double(out, P)` (`0x6009_0e6c`, 1072 B stack) matching
`ptDoubleMont` across both the `Z = 0 ∨ Y = 0` (`JacPt.inf`) and generic doubling branches! -/
theorem pt_double_spec {st0 : MachineState 32} {ra sp pOut pP : BitVec 32}
    {oldX oldY oldZ x y z : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_PT_DOUBLE)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 1072 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pP)
    (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 268 wsSp ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))) :
    let res := ptDoubleMont ⟨fe12Val x, fe12Val y, fe12Val z⟩
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 268 wsSp' ⋆
        (jacSep pOut (fe12OfNat res.X) (fe12OfNat res.Y) (fe12OfNat res.Z) ⋆
        (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))) := by
  let spB : BitVec 32 := sp - 848#32
  have hSpB : spB + 848#32 = sp := BitVec.sub_add_cancel sp 848#32
  have hSpBToNat : spB.toNat = sp.toNat - 848 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 848 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrAl : (spB + 12#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hArrWrap : (spB + 12#32).toNat + 48 * 17 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hPYAl : (pP + 48#32).toNat % 4 = 0 := bv32_add_align4 hPAl (by decide) (by omega)
  have hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hPZAl : (pP + 96#32).toNat % 4 = 0 := bv32_add_align4 hPAl (by decide) (by omega)
  have hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd20 : (spB + 828#32) + 20#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub828 : (spB + 828#32) + (-828#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit := frameFe12Arr_split sp 56 3 17 5 wsSp (by omega)
  dsimp only at hSpSplit
  rw [show (56 + (3 + 12 * 17 + 5)) = 268 from rfl,
    show BitVec.ofNat 32 (4 * (3 + 12 * 17 + 5)) = 848#32 from rfl,
    show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl,
    show BitVec.ofNat 32 (4 * (3 + 12 * 17)) = 828#32 from rfl] at hSpSplit
  rw [hSpSplit] at hMem
  let vals0 : Nat → Fe12 := fun j => wordsToFe12 (fun i => wsSp (56 + 3 + 12 * j + i))
  let wPad0 : Nat → BitVec 32 := fun i => wsSp (56 + i)
  -- Prologue + `is_zero(&p.z)`
  let frPro : Mem 32 → Prop :=
    stackSep spB 56 wsSp ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
    (fe12Arr (spB + 12#32) 17 vals0 ⋆
    (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))))
  let m0 : P384Mem :=
    { P384Mem.empty with r0 := .word (spB + 828#32) 5 (fun i => wsSp (56 + 3 + 12 * 17 + i)) }
  let cr0 := (((CryptoRegsV2.ofRegFile st0.data.regs).set .sp
    (.ptr 0 (spB + 828#32) 20#32)).set .ra (.val ra)).set .a0 (.val pOut) |>.set .a1 (.val pP)
  have hM0 : (⟨PC_PT_DOUBLE, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
      (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 828#32) 20#32) rfl (by rw [hSp]; exact hSvAdd20.symm))
      .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pP) trivial hA1,
      p384Mem1_matches (bv32_word_valid_of_off (off := 207) (n := 5) (m := 212) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frPro, vals0, wPad0, spB]; fperm)⟩
  let spM828 : BitVec 32 := (spB + 828#32) + (-828#32 : BitVec 32)
  let c1Raw : P384Callee :=
    { c0 with sp := spM828, s0 := 0#32 + pP, s1 := pP + 96#32, s3 := 0#32 + pOut }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_dblPro hM0
      (fun r w => (w 0, w 1, w 2, w 3, w 4, (r.get .a0).eval, p384CalleeOfSym r))
      (c0.s3, c0.s2, c0.s1, c0.s0, ra, 0#32 + (pP + 96#32), c1Raw) rfl
  have hSv0 : wSv 0 = c0.s3 := congrArg Prod.fst hOut1
  have hSv1 : wSv 1 = c0.s2 := congrArg (fun q => q.2.1) hOut1
  have hSv2 : wSv 2 = c0.s1 := congrArg (fun q => q.2.2.1) hOut1
  have hSv3 : wSv 3 = c0.s0 := congrArg (fun q => q.2.2.2.1) hOut1
  have hSv4 : wSv 4 = ra := congrArg (fun q => q.2.2.2.2.1) hOut1
  obtain ⟨st1, hCallIz1, hPc1, hRa1, hR1b, hDm1b⟩ :=
    p384Step_call_at 0x60090e8c#32 PC_IS_ZERO 0 (-782) hPc1a
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s3 := pOut } := by
    have hEq : p384CalleeOfSym regs1 = c1Raw := congrArg (fun q => q.2.2.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1b),
      p384CalleeOfRf_eq_of_agree hAg1, hEq]
    dsimp only [c1Raw, spM828]; rw [hSvSub828]; simp
  obtain ⟨nIz1, st2, hIz1, hPc2, _, hA0_2, hAbi2, hMem2⟩ :=
    is_zero_spec (a := z)
      (frame := stackSep spB 56 wsSp ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
        (fe12Arr (spB + 12#32) 17 vals0 ⋆ ((P384Region.word (spB + 828#32) 5 wSv).asSep ⋆
        (jacSep pOut oldX oldY oldZ ⋆
        (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (P384RodataSep ⋆ frame))))))))
      hPc1 hRa1 (by decide)
      (by
        simpa using ((hR1b .a0 (by decide)).trans
          ((hAg1 .a0).1.trans (congrArg (fun q => q.2.2.2.2.2.1) hOut1))))
      hPZAl hPZWrap
      (by
        rw [hDm1b]
        dsimp only [frPro] at hMem1a
        unfold jacSep at hMem1a ⊢
        fperm)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2, hCal1]
  have hZeroFe : fe12OfNat 0 = ZERO_FE := by
    apply fe12Val_injective; rw [fe12Val_ZERO, fe12Val_fe12OfNat_p384 p384_pos]
  have hBrZ := p384Step_bne_at 0x60090e94#32 2 .a0 .x0 18 hPc2
  have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_2, hX0_2] at hBrZ
  by_cases hZ0 : fe12Val z = 0
  · have hInf : ptDoubleMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ = JacPt.inf := by
      unfold ptDoubleMont; simp [hZ0]
    dsimp only; rw [hInf]
    simp only [JacPt.inf, hZeroFe]
    simp only [hZ0, ↓reduceIte, show (1#32 != 0#32) = true by decide] at hBrZ
    rw [show 0x60090e94#32 + (18 : Int64).toBitVec.setWidth 32 = 0x60090ea6#32 by decide] at hBrZ
    obtain ⟨nI, stF, wsSp', hI, hPcF, hRaF, hAbiF, hMemF⟩ :=
      pt_double_inf_tail (stI := ⟨st2.data, p384Pc64 0x60090ea6#32⟩)
        hSp hSpAl hSpGe hRaAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 rfl
        (congrArg P384Callee.sp hCal2) (congrArg P384Callee.s3 hCal2)
        (by
          have hS0 : st2.data.regs.get .s0 = pP := congrArg P384Callee.s0 hCal2
          have hS1 : st2.data.regs.get .s1 = pP + 96#32 := congrArg P384Callee.s1 hCal2
          have hS2 : st2.data.regs.get .s2 = c0.s2 := congrArg P384Callee.s2 hCal2
          change p384CalleeOfRf st2.data.regs = _
          rw [hCal2, hS0, hS1, hS2])
        (by
          dsimp only [spB] at hMem2
          unfold jacSep at hMem2 ⊢
          fperm)
    exact ⟨_, stF, wsSp', (((hP1a.trans hCallIz1).trans hIz1).trans hBrZ).trans hI,
      hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [hZ0, ↓reduceIte, show (0#32 != 0#32) = false by decide, Bool.false_eq_true] at hBrZ
    rw [show 0x60090e94#32 + BitVec.ofNat 32 2 = 0x60090e96#32 by decide] at hBrZ
    -- Check `is_zero(&p.y)`
    let st2y : MachineState 32 := ⟨st2.data, p384Pc64 0x60090e96#32⟩
    let c2yRaw : P384Callee := { p384CalleeOfRf st2.data.regs with s2 := st2.data.regs.X8 + 48#32 }
    obtain ⟨regs2y, st2ya, hP2y, hPc2ya, hR2y, hOut2y, hDm2y⟩ :=
      p384Trace_pure_checkpoint chk_dblChkY (show st2y.pc = p384Pc64 0x60090e96#32 from rfl)
        (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
        (0#32 + (st2.data.regs.X8 + 48#32), c2yRaw) rfl
    obtain ⟨st2yc, hCallIz2, hPc2yc, hRa2yc, hR2yb, hDm2yb⟩ :=
      p384Step_call_at 0x60090e9c#32 PC_IS_ZERO 0 (-798) hPc2ya
    have hS0_2 : st2.data.regs.X8 = pP := congrArg P384Callee.s0 hCal2
    have hCal2y : p384CalleeOfRf st2yc.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
      have hEq : p384CalleeOfSym regs2y = c2yRaw := congrArg Prod.snd hOut2y
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR2yb)]
      unfold p384CalleeOfRf
      rw [hR2y .sp, hR2y .gp, hR2y .tp, hR2y .s0, hR2y .s1, hR2y .s2, hR2y .s3, hR2y .s4,
          hR2y .s5, hR2y .s6, hR2y .s7, hR2y .s8, hR2y .s9, hR2y .s10, hR2y .s11]
      change p384CalleeOfSym regs2y = _
      rw [hEq]
      dsimp only [c2yRaw]
      rw [hCal2, hS0_2]
    obtain ⟨nIz2, st3, hIz2, hPc3, _, hA0_3, hAbi3, hMem3⟩ :=
      is_zero_spec (a := y)
        (frame := stackSep spB 56 wsSp ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
          (fe12Arr (spB + 12#32) 17 vals0 ⋆ ((P384Region.word (spB + 828#32) 5 wSv).asSep ⋆
          (jacSep pOut oldX oldY oldZ ⋆
          (fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ (P384RodataSep ⋆ frame))))))))
        hPc2yc hRa2yc (by decide)
        (by
          simpa [hS0_2] using ((hR2yb .a0 (by decide)).trans
            ((hR2y .a0).trans (congrArg Prod.fst hOut2y))))
        hPYAl hPYWrap (by rw [hDm2yb, hDm2y]; fperm)
    have hCal3 : p384CalleeOfRf st3.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
      rw [p384CalleeOfRf_eq_of_abi hAbi3, hCal2y]
    have hBrY := p384Step_beq_at 0x60090ea4#32 2 .a0 .x0 40 hPc3
    have hX0_3 : st3.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_3, hX0_3] at hBrY
    by_cases hY0 : fe12Val y = 0
    · have hInf : ptDoubleMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ = JacPt.inf := by
        unfold ptDoubleMont; simp [hY0]
      dsimp only; rw [hInf]
      simp only [JacPt.inf, hZeroFe]
      simp only [hY0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrY
      rw [show 0x60090ea4#32 + BitVec.ofNat 32 2 = 0x60090ea6#32 by decide] at hBrY
      obtain ⟨nI, stF, wsSp', hI, hPcF, hRaF, hAbiF, hMemF⟩ :=
        pt_double_inf_tail (stI := ⟨st3.data, p384Pc64 0x60090ea6#32⟩)
          hSp hSpAl hSpGe hRaAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 rfl
          (congrArg P384Callee.sp hCal3) (congrArg P384Callee.s3 hCal3)
          (by
            have hS0 : st3.data.regs.get .s0 = pP := congrArg P384Callee.s0 hCal3
            have hS1 : st3.data.regs.get .s1 = pP + 96#32 := congrArg P384Callee.s1 hCal3
            have hS2 : st3.data.regs.get .s2 = pP + 48#32 := congrArg P384Callee.s2 hCal3
            change p384CalleeOfRf st3.data.regs = _
            rw [hCal3, hS0, hS1, hS2])
          (by
            dsimp only [spB] at hMem3
            unfold jacSep at hMem3 ⊢
            fperm)
      exact ⟨_, stF, wsSp',
        ((((((hP1a.trans hCallIz1).trans hIz1).trans hBrZ).trans hP2y).trans hCallIz2).trans
          hIz2).trans (hBrY.trans hI),
        hPcF, hRaF, hAbiF, hMemF⟩
    · simp only [hY0, ↓reduceIte, beq_self_eq_true] at hBrY
      rw [show 0x60090ea4#32 + (40 : Int64).toBitVec.setWidth 32 = 0x60090ecc#32 by decide] at hBrY
      let restA : Mem 32 → Prop :=
        (P384Region.word spB 3 wPad0).asSep ⋆ ((P384Region.word (spB + 828#32) 5 wSv).asSep ⋆
        (jacSep pOut oldX oldY oldZ ⋆ frame))
      obtain ⟨nA, stA, wsA, valsA, hA, hPcA, hCalA, hVA1, hVA2, hVA6, hMemA⟩ :=
        pt_double_part1 (st0 := ⟨st3.data, p384Pc64 0x60090ecc#32⟩) (c0 := c0)
          (spB := spB) (pOut := pOut) (pP := pP) (x := x) (y := y) (z := z)
          (ws0 := wsSp) (vals0 := vals0) (restF := restA)
          rfl hCal3 hSpBAl (by omega) hArrAl hArrWrap hPAl hPWrap hPYAl hPYWrap hPZAl hPZWrap
          hXLt hYLt hZLt (by unfold jacSep; dsimp only [restA]; fperm)
      obtain ⟨nB, stB, wsB, valsB, hB, hPcB, hCalB, hVB6, hVB8, hVB10, hVB14, hMemB⟩ :=
        pt_double_part2 (st0 := stA) (c0 := c0) (spB := spB) (pOut := pOut) (pP := pP)
          (ws0 := wsA) (vals0 := valsA) (restF := jacSep pP x y z ⋆ restA)
          hPcA hCalA hSpBAl (by omega) hArrAl hArrWrap
          (montSqr_lt _) (montMul_lt _ _) (fpAdd_lt _ _) hVA1 hVA2 hVA6 (by fperm)
      let restC : Mem 32 → Prop :=
        (P384Region.word spB 3 wPad0).asSep ⋆ ((P384Region.word (spB + 828#32) 5 wSv).asSep ⋆ frame)
      obtain ⟨nC, stC, wsC, valsC, hC, hPcC, hCalC, hMemC⟩ :=
        pt_double_part3 (st0 := stB) (c0 := c0) (spB := spB) (pOut := pOut) (pP := pP)
          (oldX := oldX) (oldY := oldY) (oldZ := oldZ) (x := x) (y := y) (z := z)
          (ws0 := wsB) (vals0 := valsB) (restF := restC)
          hPcB hCalB hSpBAl (by omega) hArrAl hArrWrap hOutWrap hPYAl hPYWrap hPZAl hPZWrap
          hYLt hZLt (fpAdd_lt _ _) (fpAdd_lt _ _) (fpSub_lt _ _) (fpAdd_lt _ _)
          hVB6 hVB8 hVB10 hVB14 (by dsimp only [restA, restC] at hMemB ⊢; fperm)
      obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        pt_double_epilogue hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4
          hPcC hCalC (by dsimp only [restC] at hMemC; fperm)
      have hRes : ptDoubleMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ =
          let delta := montSqr (fe12Val z)
          let gamma := montSqr (fe12Val y)
          let beta := montMul (fe12Val x) gamma
          let t3 := montMul (fpSub (fe12Val x) delta) (fpAdd (fe12Val x) delta)
          let alpha := fpAdd (fpAdd t3 t3) t3
          let beta2 := fpAdd beta beta
          let beta4 := fpAdd beta2 beta2
          let beta8 := fpAdd beta4 beta4
          let x3 := fpSub (montSqr alpha) beta8
          let g2 := montSqr gamma
          let g2_2 := fpAdd g2 g2
          let g2_4 := fpAdd g2_2 g2_2
          let g2_8 := fpAdd g2_4 g2_4
          let y3 := fpSub (montMul alpha (fpSub beta4 x3)) g2_8
          let z3 := fpAdd (montMul (fe12Val y) (fe12Val z)) (montMul (fe12Val y) (fe12Val z))
          ⟨x3, y3, z3⟩ := by
        unfold ptDoubleMont; simp [hZ0, hY0]
      dsimp only; rw [hRes]
      exact ⟨_, stF, wsSp',
        (((((((hP1a.trans hCallIz1).trans hIz1).trans hBrZ).trans hP2y).trans hCallIz2).trans
          hIz2).trans hBrY).trans (((hA.trans hB).trans hC).trans hE),
        hPcF, hRaF, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
