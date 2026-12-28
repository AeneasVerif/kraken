/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384InvRhsProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384ArrCallKit
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `jac_to_affine` (`P384JacAffineProof`)

Exact machine-code lifting directly over `P384SafeSteps` (624 B = 156 words stack):
- `memcpy_aff_spec` — 96-byte affine point copy (`affSep`).
- `memset_jac_zero_spec` — 144-byte zeroing of a Jacobian point (`JacPt.inf`).
- `jac_to_affine_spec` (`0x6009_007a`) — exact `jacToAffineMont` matching `Option<AffPt>`
  memory layout (`tag = 0` for `none`, `tag = 1` + `(x, y)` at `pOut + 4` for `some`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. `memcpy_aff_spec` (96 B) & `memset_jac_zero_spec` (144 B) -/

/-- Exact RV32IMAC lifting of `memcpy(dst, src, 96)` for two 48-byte `Fe12` coordinates
(`affSep`). -/
theorem memcpy_aff_spec {st0 : MachineState 32} {ra dst src : BitVec 32}
    {oldX oldY x y : Fe12} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMCPY)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = dst) (hA1 : st0.data.regs.get .a1 = src)
    (hA2 : st0.data.regs.get .a2 = 96#32)
    (hWrapD : dst.toNat + 96 ≤ 2 ^ 32) (hWrapS : src.toNat + 96 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ affSep dst oldX oldY ⋆ (affSep src x y ⋆ frame)) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = dst ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ affSep dst x y ⋆ (affSep src x y ⋆ frame) := by
  rw [affSep_eq_wordRegion24 dst oldX oldY hWrapD, affSep_eq_wordRegion24 src x y hWrapS] at hMem
  obtain ⟨steps, st1, hSt, hPc1, hRa1, hA0_1, hAbi1, hMem1⟩ :=
    memcpy_words_spec (nWords := 24) hPc hRa hRaAl hA0 hA1 hA2 (by decide) hWrapD hWrapS hMem
  rw [← affSep_eq_wordRegion24 dst x y hWrapD, ← affSep_eq_wordRegion24 src x y hWrapS] at hMem1
  exact ⟨steps, st1, hSt, hPc1, hRa1, hA0_1, hAbi1, hMem1⟩

/-- Exact RV32IMAC lifting of `memset(dst, 0, 144)` producing `jacSep dst ZERO_FE ZERO_FE
ZERO_FE`. -/
theorem memset_jac_zero_spec {st0 : MachineState 32} {ra dst : BitVec 32}
    {oldX oldY oldZ : Fe12} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMSET)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = dst)
    (hA1 : st0.data.regs.get .a1 = 0#32)
    (hA2 : st0.data.regs.get .a2 = 144#32)
    (hWrap : dst.toNat + 144 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ jacSep dst oldX oldY oldZ ⋆ frame) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = dst ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ jacSep dst ZERO_FE ZERO_FE ZERO_FE ⋆ frame := by
  let wOld : Nat → BitVec 32 := fun i =>
    if i < 12 then fe12Words oldX i
    else if i < 24 then fe12Words oldY (i - 12)
    else fe12Words oldZ (i - 24)
  have hOld : (P384Region.word dst 36 wOld).asSep = jacSep dst oldX oldY oldZ := by
    rw [wordRegion36_eq_jacSep dst wOld hWrap]
    have hX : wordsToFe12 wOld = oldX := by
      funext j; have hj := j.isLt; simp [wordsToFe12, wOld, fe12Words, hj]
    have hY : wordsToFe12 (fun i => wOld (12 + i)) = oldY := by
      funext j; have hj := j.isLt
      simp [wordsToFe12, wOld, fe12Words, show ¬(12 + j.val < 12) by omega,
        show 12 + j.val < 24 by omega, show 12 + j.val - 12 = j.val by omega, hj]
    have hZ : wordsToFe12 (fun i => wOld (24 + i)) = oldZ := by
      funext j; have hj := j.isLt
      simp [wordsToFe12, wOld, fe12Words, show ¬(24 + j.val < 12) by omega,
        show ¬(24 + j.val < 24) by omega, show 24 + j.val - 24 = j.val by omega, hj]
    rw [hX, hY, hZ]
  rw [← hOld, wordRegion_eq_byteRegion] at hMem
  obtain ⟨steps, st1, hSt, hPc1, hRa1, hA0_1, hAbi1, hMem1⟩ :=
    memset_spec (n := 144) hPc hRa hRaAl hA0 hA1 hA2 (by decide) hWrap hMem
  have hZ : (P384Region.byte dst 144
      (fun _ => UInt8.ofBitVec ((0#32 : BitVec 32).setWidth 8))).asSep =
      jacSep dst ZERO_FE ZERO_FE ZERO_FE := by
    have hZ0 : (P384Region.word dst 36 (fun _ => 0#32)).asSep =
        (P384Region.byte dst 144
          (fun _ => UInt8.ofBitVec ((0#32 : BitVec 32).setWidth 8))).asSep := by
      rw [wordRegion_eq_byteRegion]
      exact byteRegion_congr (fun _ _ => by simp [wordsToBytes])
    rw [← hZ0, wordRegion36_eq_jacSep dst (fun _ => 0#32) hWrap]
    have hZf : wordsToFe12 (fun _ => 0#32) = ZERO_FE := by
      apply fe12Val_injective
      rw [fe12Val_ZERO]
      decide
    rw [hZf]
  rw [hZ] at hMem1
  exact ⟨steps, st1, hSt, hPc1, hRa1, hA0_1, hAbi1, hMem1⟩

/-! ## 2. Straight-Line Traces for `jac_to_affine` (`0x6009_007a`) -/

private noncomputable abbrev trJacPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x6009007a#32, 2, .ADDI .sp .sp (.int64 (-0x100))),
    (0x6009007c#32, 2, .SW .ra ⟨.sp, .int64 0xfc⟩),
    (0x6009007e#32, 2, .SW .s0 ⟨.sp, .int64 0xf8⟩),
    (0x60090080#32, 2, .SW .s1 ⟨.sp, .int64 0xf4⟩),
    (0x60090082#32, 2, .SW .s2 ⟨.sp, .int64 0xf0⟩),
    (0x60090084#32, 2, .ADD .s1 .x0 .a1),
    (0x60090086#32, 2, .ADD .s2 .x0 .a0),
    (0x60090088#32, 4, .ADDI .s0 .a1 (.int64 0x60)),
    (0x6009008c#32, 2, .ADD .a0 .x0 .s0) ]

private noncomputable abbrev trJacInv : List (BitVec 32 × Nat × Operation) :=
  [ (0x6009009c#32, 2, .ADD .a0 .x0 .sp),
    (0x6009009e#32, 2, .ADD .a1 .x0 .s0) ]

private noncomputable abbrev trJacSqr : List (BitVec 32 × Nat × Operation) :=
  [ (0x600900a8#32, 2, .ADDI .a0 .sp (.int64 0x30)),
    (0x600900aa#32, 2, .ADD .a1 .x0 .sp) ]

private noncomputable abbrev trJacMul3 : List (BitVec 32 × Nat × Operation) :=
  [ (0x600900b4#32, 2, .ADDI .a0 .sp (.int64 0x60)),
    (0x600900b6#32, 2, .ADDI .a1 .sp (.int64 0x30)),
    (0x600900b8#32, 2, .ADD .a2 .x0 .sp) ]

private noncomputable abbrev trJacMulX : List (BitVec 32 × Nat × Operation) :=
  [ (0x600900c2#32, 2, .ADDI .a0 .sp (.int64 0x90)),
    (0x600900c4#32, 2, .ADDI .a2 .sp (.int64 0x30)),
    (0x600900c6#32, 2, .ADD .a1 .x0 .s1) ]

private noncomputable abbrev trJacMulY : List (BitVec 32 × Nat × Operation) :=
  [ (0x600900d0#32, 4, .ADDI .a1 .s1 (.int64 0x30)),
    (0x600900d4#32, 2, .ADDI .a0 .sp (.int64 0xc0)),
    (0x600900d6#32, 2, .ADDI .a2 .sp (.int64 0x60)) ]

private noncomputable abbrev trJacCp : List (BitVec 32 × Nat × Operation) :=
  [ (0x600900e0#32, 4, .ADDI .a0 .s2 (.int64 4)),
    (0x600900e4#32, 2, .ADDI .a1 .sp (.int64 0x90)),
    (0x600900e6#32, 4, .ADDI .a2 .x0 (.int64 0x60)) ]

private noncomputable abbrev trJacEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x600900f4#32, 4, .SW .a0 ⟨.s2, .int64 0⟩),
    (0x600900f8#32, 2, .LW .ra ⟨.sp, .int64 0xfc⟩),
    (0x600900fa#32, 2, .LW .s0 ⟨.sp, .int64 0xf8⟩),
    (0x600900fc#32, 2, .LW .s1 ⟨.sp, .int64 0xf4⟩),
    (0x600900fe#32, 2, .LW .s2 ⟨.sp, .int64 0xf0⟩),
    (0x60090100#32, 2, .ADDI .sp .sp (.int64 0x100)) ]

private theorem chk_jacPro : p384CheckTrace trJacPro := by decide +kernel
private theorem chk_jacInv : p384CheckTrace trJacInv := by decide +kernel
private theorem chk_jacSqr : p384CheckTrace trJacSqr := by decide +kernel
private theorem chk_jacMul3 : p384CheckTrace trJacMul3 := by decide +kernel
private theorem chk_jacMulX : p384CheckTrace trJacMulX := by decide +kernel
private theorem chk_jacMulY : p384CheckTrace trJacMulY := by decide +kernel
private theorem chk_jacCp : p384CheckTrace trJacCp := by decide +kernel
private theorem chk_jacEpi : p384CheckTrace trJacEpi := by decide +kernel

/-! ## 3. Nonzero-`Z` Body Helper (`0x6009_009c..0x6009_00f4`) -/

private theorem jacToAffineMont_zero {x y z : Nat} (hz : z = 0) :
    jacToAffineMont ⟨x, y, z⟩ = none := by
  unfold jacToAffineMont; simp only [hz, ↓reduceIte]

private theorem jacToAffineMont_nonzero_inv {x y z : Nat} (hz : z ≠ 0) (hzLt : z < p384) :
    jacToAffineMont ⟨x, y, z⟩ =
      some (montMul x (montSqr (toMont (fpInv (fromMont z)))),
            montMul y (montMul (montSqr (toMont (fpInv (fromMont z))))
              (toMont (fpInv (fromMont z))))) := by
  unfold jacToAffineMont
  simp only [hz, ↓reduceIte, montPowSpec_feInv hzLt]

private theorem jac_to_affine_nonzero {st2 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP : BitVec 32}
    {oldX oldY x y z : Fe12} {wsSp : Nat → BitVec 32} {vals0 : Nat → Fe12}
    {restF : Mem 32 → Prop}
    (hPc2 : st2.pc = p384Pc64 0x6009009c#32)
    (hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 368 ≤ spB.toNat)
    (hArrWrap : spB.toNat + 48 * 5 ≤ 2 ^ 32)
    (hOut4Wrap : (pOut + 4#32).toNat + 96 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hPYAl : (pP + 48#32).toNat % 4 = 0) (hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hPZAl : (pP + 96#32).toNat % 4 = 0) (hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hMem2 : st2.data.dmem =⋆ stackSep spB 92 wsSp ⋆
      (fe12Arr spB 5 vals0 ⋆ (jacSep pP x y z ⋆
      (P384RodataSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆ restF))))) :
    let zInv := toMont (fpInv (fromMont (fe12Val z)))
    let axFe := fe12OfNat (montMul (fe12Val x) (montSqr zInv))
    let ayFe := fe12OfNat (montMul (fe12Val y) (montMul (montSqr zInv) zInv))
    ∃ n st9 ws5 vals5, P384SafeSteps n st2 st9 ∧
      st9.pc = p384Pc64 0x600900f4#32 ∧
      p384CalleeOfRf st9.data.regs =
        { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } ∧
      st9.data.regs.get .a0 = 1#32 ∧
      st9.data.dmem =⋆ stackSep spB 92 ws5 ⋆
        (fe12Arr spB 5 vals5 ⋆ (jacSep pP x y z ⋆
        (P384RodataSep ⋆ (affSep (pOut + 4#32) axFe ayFe ⋆ restF)))) := by
  have hA0Addr : spB + BitVec.ofNat 32 (48 * 0) = spB := by simp
  have hA1Addr : spB + BitVec.ofNat 32 (48 * 1) = spB + 48#32 := rfl
  have hA2Addr : spB + BitVec.ofNat 32 (48 * 2) = spB + 96#32 := rfl
  have hA3Addr : spB + BitVec.ofNat 32 (48 * 3) = spB + 144#32 := rfl
  have hA4Addr : spB + BitVec.ofNat 32 (48 * 4) = spB + 192#32 := rfl
  let restA : Mem 32 → Prop := affSep (pOut + 4#32) oldX oldY ⋆ restF
  -- Call 1: `fe_inv(slot 0, pP + 0x60)`
  obtain ⟨st2c, hC1a, hPc2c, hRa2c, hA0_1, hA1_1, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call2 chk_jacInv hPc2
      (pcCall := 0x600900a0#32) (target := PC_FE_INV) (hi := 0) (lo := 0x7b8)
      (vA0 := 0#32 + st2.data.regs.X2) (vA1 := 0#32 + st2.data.regs.X8) rfl
  obtain ⟨r1, hOp1, hCl1⟩ :=
    fe12Arr_open1 (base := spB) (n := 5) (j := 0) (vals := vals0) (by omega)
  rw [hA0Addr] at hOp1 hCl1
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  have hS0_2 : st2.data.regs.X8 = pP + 96#32 := congrArg P384Callee.s0 hCal2
  obtain ⟨n1, st3, ws1, h1, hPc3, _, hAbi3, hMem3⟩ :=
    fe_inv_spec (wsSp := wsSp) (old := vals0 0) (a := z)
      (frame := r1 ⋆ (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ restA)))
      hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl (by omega)
      (by simpa [hSp2] using hA0_1) (by simpa [hS0_2] using hA1_1)
      (by rw [← hA0Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega)) hPZAl hPZWrap hZLt
      (by rw [hDm2c]; rw [hOp1] at hMem2; unfold jacSep at hMem2; dsimp only [restA]; fperm)
  let zInvNat := toMont (fpInv (fromMont (fe12Val z)))
  have hZInvLt : zInvNat < p384 := Nat.mod_lt _ p384_pos
  let zInvFe : Fe12 := fe12OfNat zInvNat
  have hZInvVal : fe12Val zInvFe = zInvNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hZInvLt p384_lt_R384)
  let vals1 := fe12Upd vals0 0 zInvFe
  have hMem3' : st3.data.dmem =⋆ stackSep spB 92 ws1 ⋆
      (fe12Arr spB 5 vals1 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restA))) := by
    rw [← hCl1 zInvFe]; unfold jacSep; dsimp only [restA]; fperm
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 2: `fe_sqr(slot 1, slot 0)` via `arr_fe_sqr_slot`
  obtain ⟨st3c, hC2a, hPc3c, hRa3c, hA0_2, hA1_2, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call2 chk_jacSqr hPc3 (pcCall := 0x600900ac#32) (target := PC_FE_SQR)
      (hi := 0) (lo := 0x7e0)
      (vA0 := st3.data.regs.X2 + 48#32) (vA1 := 0#32 + st3.data.regs.X2) rfl
  have hv1_0 : vals1 0 = zInvFe := by simp [vals1]
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  obtain ⟨n2, st4, ws2, h2, hPc4, hAbi4, hMem4⟩ :=
    arr_fe_sqr_slot (base := spB) (nCal := 92) (n := 5) (dst := 1) (src := 0) (vals := vals1)
      (wsSp := ws1) (frame := jacSep pP x y z ⋆ restA)
      (by omega) (by omega) (by omega) (by omega) (by omega) hSpBAl hArrWrap
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl
      (by simpa [hSp3, hA1Addr] using hA0_2) (by simpa [hSp3, hA0Addr] using hA1_2)
      (by rw [hv1_0, hZInvVal]; exact hZInvLt)
      (by rw [hDm3c]; fperm)
  rw [hv1_0, hZInvVal] at hMem4
  let zInv2Fe : Fe12 := fe12OfNat (montSqr zInvNat)
  have hZInv2Val : fe12Val zInv2Fe = montSqr zInvNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montSqr_lt _) p384_lt_R384)
  let vals2 := fe12Upd vals1 1 zInv2Fe
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Call 3: `fe_mul(slot 2, slot 1, slot 0)` via `arr_fe_mul_slot`
  obtain ⟨st4c, hC3a, hPc4c, hRa4c, hA0_3, hA1_3, hA2_3, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call3 chk_jacMul3 hPc4 (pcCall := 0x600900ba#32) (target := PC_FE_MUL)
      (hi := 0) (lo := 0x7c0)
      (vA0 := st4.data.regs.X2 + 96#32) (vA1 := st4.data.regs.X2 + 48#32)
      (vA2 := 0#32 + st4.data.regs.X2) rfl
  have hv2_1 : vals2 1 = zInv2Fe := by simp [vals2]
  have hv2_0 : vals2 0 = zInvFe := by simp [vals2, vals1, fe12Upd]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  obtain ⟨n3, st5, ws3, h3, hPc5, hAbi5, hMem5⟩ :=
    arr_fe_mul_slot (base := spB) (nCal := 92) (n := 5) (dst := 2) (s1 := 1) (s2 := 0)
      (vals := vals2) (wsSp := ws2) (frame := jacSep pP x y z ⋆ restA)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hSpBAl hArrWrap hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl
      (by simpa [hSp4, hA2Addr] using hA0_3) (by simpa [hSp4, hA1Addr] using hA1_3)
      (by simpa [hSp4, hA0Addr] using hA2_3)
      (by rw [hv2_1, hZInv2Val]; exact montSqr_lt _)
      (by rw [hv2_0, hZInvVal]; exact hZInvLt)
      (by rw [hDm4c]; exact hMem4)
  rw [hv2_1, hv2_0, hZInv2Val, hZInvVal] at hMem5
  let zInv3Fe : Fe12 := fe12OfNat (montMul (montSqr zInvNat) zInvNat)
  have hZInv3Val : fe12Val zInv3Fe = montMul (montSqr zInvNat) zInvNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montMul_lt _ _) p384_lt_R384)
  let vals3 := fe12Upd vals2 2 zInv3Fe
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  -- Call 4: `fe_mul(slot 3, pP, slot 1)` -> `ax` via `arr_fe_mul_ext1`
  obtain ⟨st5c, hC4a, hPc5c, hRa5c, hA0_4, hA1_4, hA2_4, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call3 chk_jacMulX hPc5 (pcCall := 0x600900c8#32) (target := PC_FE_MUL)
      (hi := 0) (lo := 0x7b2)
      (vA0 := st5.data.regs.X2 + 144#32) (vA1 := 0#32 + st5.data.regs.X9)
      (vA2 := st5.data.regs.X2 + 48#32) rfl
  have hv3_1 : vals3 1 = zInv2Fe := by simp [vals3, vals2, fe12Upd]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  have hS1_5 : st5.data.regs.X9 = pP := congrArg P384Callee.s1 hCal5
  obtain ⟨n4, st6, ws4, h4, hPc6, hAbi6, hMem6⟩ :=
    arr_fe_mul_ext1 (base := spB) (nCal := 92) (n := 5) (dst := 3) (src := 1) (vals := vals3)
      (wsSp := ws3) (a := x) (frame := fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ restA))
      (by omega) (by omega) (by omega) (by omega) (by omega) hSpBAl hArrWrap
      hPc5c hRa5c (by decide) ((hAbi5c .sp rfl).trans hSp5) hSpBAl
      (by simpa [hSp5, hA3Addr] using hA0_4) (by simpa [hS1_5] using hA1_4)
      (by simpa [hSp5, hA1Addr] using hA2_4) hPAl (by omega) hXLt
      (by rw [hv3_1, hZInv2Val]; exact montSqr_lt _)
      (by rw [hDm5c]; unfold jacSep at hMem5; fperm)
  rw [hv3_1, hZInv2Val] at hMem6
  let axFe : Fe12 := fe12OfNat (montMul (fe12Val x) (montSqr zInvNat))
  let vals4 := fe12Upd vals3 3 axFe
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6), hCal5]
  -- Call 5: `fe_mul(slot 4, pP + 0x30, slot 2)` -> `ay` via `arr_fe_mul_ext1`
  obtain ⟨st6c, hC5a, hPc6c, hRa6c, hA0_5, hA1_5, hA2_5, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call3 chk_jacMulY hPc6 (pcCall := 0x600900d8#32) (target := PC_FE_MUL)
      (hi := 0) (lo := 0x7a2)
      (vA0 := st6.data.regs.X2 + 192#32) (vA1 := st6.data.regs.X9 + 48#32)
      (vA2 := st6.data.regs.X2 + 96#32) rfl
  have hv4_2 : vals4 2 = zInv3Fe := by simp [vals4, vals3, fe12Upd]
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  have hS1_6 : st6.data.regs.X9 = pP := congrArg P384Callee.s1 hCal6
  obtain ⟨n5, st7, ws5, h5, hPc7, hAbi7, hMem7⟩ :=
    arr_fe_mul_ext1 (base := spB) (nCal := 92) (n := 5) (dst := 4) (src := 2) (vals := vals4)
      (wsSp := ws4) (a := y) (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ restA))
      (by omega) (by omega) (by omega) (by omega) (by omega) hSpBAl hArrWrap
      hPc6c hRa6c (by decide) ((hAbi6c .sp rfl).trans hSp6) hSpBAl
      (by simpa [hSp6, hA4Addr] using hA0_5) (by simpa [hS1_6] using hA1_5)
      (by simpa [hSp6, hA2Addr] using hA2_5) hPYAl hPYWrap hYLt
      (by rw [hv4_2, hZInv3Val]; exact montMul_lt _ _)
      (by rw [hDm6c]; fperm)
  rw [hv4_2, hZInv3Val] at hMem7
  let ayFe : Fe12 := fe12OfNat (montMul (fe12Val y) (montMul (montSqr zInvNat) zInvNat))
  let vals5 := fe12Upd vals4 4 ayFe
  have hMem7' : st7.data.dmem =⋆ stackSep spB 92 ws5 ⋆
      (fe12Arr spB 5 vals5 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restA))) := by
    unfold jacSep; fperm
  have hCal7 : p384CalleeOfRf st7.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  -- Call 6: `memcpy(pOut + 4, sp + 0x90, 96)` -> copies `(axFe, ayFe)`
  obtain ⟨st7c, hC6a, hPc7c, hRa7c, hA0_6, hA1_6, hA2_6, hAbi7c, hDm7c⟩ :=
    p384Pure_then_call3 chk_jacCp hPc7 (pcCall := 0x600900ea#32) (target := PC_MEMCPY)
      (hi := 1) (lo := -0x88)
      (vA0 := st7.data.regs.X18 + 4#32) (vA1 := st7.data.regs.X2 + 144#32)
      (vA2 := 0#32 + 96#32) rfl
  obtain ⟨r6, hOp6, _⟩ :=
    fe12Arr_open2 (base := spB) (n := 5) (dst := 3) (src := 4) (vals := vals5)
      (by omega) (by omega) (by omega)
  rw [hA3Addr, hA4Addr] at hOp6
  have hv5_3 : vals5 3 = axFe := by simp [vals5, vals4, fe12Upd]
  have hv5_4 : vals5 4 = ayFe := by simp [vals5]
  have hAffSrc : fe12Sep (spB + 144#32) axFe ⋆ fe12Sep (spB + 192#32) ayFe =
      affSep (spB + 144#32) axFe ayFe := by
    unfold affSep
    rw [show (spB + 144#32) + 48#32 = spB + 192#32 by rw [BitVec.add_assoc]; rfl]
  have hBack : fe12Arr spB 5 vals5 = affSep (spB + 144#32) axFe ayFe ⋆ r6 := by
    rw [hOp6, hv5_3, hv5_4, ← Std.ExtHashMap.sep_assoc, hAffSrc]
  have hSrc96Wrap : (spB + 144#32).toNat + 96 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSp7 : st7.data.regs.X2 = spB := congrArg P384Callee.sp hCal7
  have hS2_7 : st7.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal7
  obtain ⟨n6, st8, h6, hPc8, _, _, hAbi8, hMem8⟩ :=
    memcpy_aff_spec (oldX := oldX) (oldY := oldY) (x := axFe) (y := ayFe)
      (frame := stackSep spB 92 ws5 ⋆ (r6 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF))))
      hPc7c hRa7c (by decide)
      (by simpa [hS2_7] using hA0_6) (by simpa [hSp7] using hA1_6)
      (by simpa using hA2_6) hOut4Wrap hSrc96Wrap
      (by
        rw [hDm7c]
        dsimp only [restA] at hMem7'
        rw [hBack] at hMem7'
        fperm)
  have hCal8 : p384CalleeOfRf st8.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi7c.trans hAbi8), hCal7]
  obtain ⟨r1L, st9, hP9, hPc9, hR9, hOut9, hDm9⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x600900f2#32, 2, .ADDI .a0 .x0 (.int64 1))])
      (by decide +kernel) hPc8 (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (0#32 + 1#32, p384CalleeOfRf st8.data.regs) rfl
  have hCal9 : p384CalleeOfRf st9.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    rw [← hCal8]
    have h := congrArg Prod.snd hOut9
    unfold p384CalleeOfSym at h
    unfold p384CalleeOfRf
    rw [hR9 .sp, hR9 .gp, hR9 .tp, hR9 .s0, hR9 .s1, hR9 .s2, hR9 .s3, hR9 .s4, hR9 .s5,
        hR9 .s6, hR9 .s7, hR9 .s8, hR9 .s9, hR9 .s10, hR9 .s11]
    exact h
  exact ⟨_, st9, ws5, vals5,
    ((((((((((hC1a.trans h1).trans hC2a).trans h2).trans hC3a).trans h3).trans hC4a).trans
      h4).trans hC5a).trans h5).trans (hC6a.trans h6)).trans hP9,
    hPc9, hCal9, by simpa using (hR9 .a0).trans (congrArg Prod.fst hOut9), by
      rw [hDm9, hBack]; fperm⟩

private theorem jac_to_affine_epilogue {st0 stE : MachineState 32}
    {ra sp pOut pP : BitVec 32} {oldTag tagV : BitVec 32} {axF ayF x y z : Fe12}
    {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 624 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hPcE : stE.pc = p384Pc64 0x600900f4#32)
    (hCalE : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 256#32, s0 := pP + 96#32, s1 := pP, s2 := pOut })
    (hTagE : stE.data.regs.get .a0 = tagV)
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 256#32) 92 wsCal ⋆
      ((P384Region.word (sp - 256#32) 0 wPad0).asSep ⋆ (fe12Arr (sp - 256#32) 5 valsE ⋆
      ((P384Region.word ((sp - 256#32) + 240#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) axF ayF ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ nF stF wsSp', P384SafeSteps nF stE stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 156 wsSp' ⋆
        ((P384Region.word pOut 1 (fun _ => tagV)).asSep ⋆
        (affSep (pOut + 4#32) axF ayF ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 256#32
  have hSpB : spB + 256#32 = sp := BitVec.sub_add_cancel sp 256#32
  have hSpBToNat : spB.toNat = sp.toNat - 256 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 256 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd16 : (spB + 240#32) + 16#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub240 : (spB + 240#32) + (-240#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let frEpi : Mem 32 → Prop :=
    stackSep spB 92 wsCal ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 5 valsE ⋆
    (affSep (pOut + 4#32) axF ayF ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))))
  let mE : P384Mem :=
    { P384Mem.empty with
      r0 := .word pOut 1 (fun _ => oldTag),
      r1 := .word (spB + 240#32) 4 wSv }
  let crE := (((CryptoRegsV2.ofRegFile stE.data.regs).set .s2 (.ptr 0 pOut 0#32)).set
    .sp (.ptr 1 (spB + 240#32) (-240#32))).set .a0 (.val tagV)
  have hSpE : stE.data.regs.get .sp = spB := congrArg P384Callee.sp hCalE
  have hS2E : stE.data.regs.get .s2 = pOut := congrArg P384Callee.s2 hCalE
  have hME : (⟨0x600900f4#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
      (p384RegsAgree_ofRegFile mE stE.data.regs)
      .s2 (.ptr 0 pOut 0#32) rfl (by rw [hS2E]; simp [RVal.eval]))
      .sp (.ptr 1 (spB + 240#32) (-240#32)) rfl (by rw [hSpE]; exact hSvSub240.symm))
      .a0 (.val tagV) trivial hTagE,
      p384Mem2_matches ⟨hOutAl, by omega⟩
        (bv32_word_valid_of_off (off := 60) (n := 4) (m := 64) hSpBAl hSpBWrap (by decide))
        (by dsimp only [frEpi, spB]; fperm)⟩
  let spP16 : BitVec 32 := (spB + 240#32) + ((-240#32 : BitVec 32) + 256#32)
  let cFExp : P384Callee :=
    { p384CalleeOfRf stE.data.regs with sp := spP16, s0 := wSv 2, s1 := wSv 1, s2 := wSv 0 }
  obtain ⟨regsF, wTagF, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem2_checkpoint chk_jacEpi hME
      (fun r w0 _ => (w0 0, (r.get .ra).eval, p384CalleeOfSym r)) (tagV, wSv 3, cFExp) rfl
  have hTag0 : wTagF 0 = tagV := congrArg Prod.fst hOutF
  have hTagEq : (P384Region.word pOut 1 wTagF).asSep =
      (P384Region.word pOut 1 (fun _ => tagV)).asSep :=
    wordRegion_congr (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0]
      exact hTag0)
  have hRaF : stF.data.regs.get .ra = ra :=
    (hAgF .ra).1.trans ((congrArg (fun x => x.2.1) hOutF).trans hSv3)
  have hRet := p384Step_ret_at 0x60090102#32 2 hPcF hRaF hRaAl
  have hAbiF : P384AbiPreserved st0.data.regs stF.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCalF : p384CalleeOfSym regsF = cFExp := congrArg (fun x => x.2.2) hOutF
    rw [p384CalleeOfRf_eq_of_agree hAgF, hCalF]
    dsimp only [cFExp, spP16]
    rw [hCalE, hSv0, hSv1, hSv2, show ((-240#32 : BitVec 32) + 256#32) = 16#32 from rfl, hSvAdd16]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 92) (nPad := 0) (nSlots := 5) (nSave := 4)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSvF) (vals := valsE)
      (frame := (P384Region.word pOut 1 (fun _ => tagV)).asSep ⋆
        (affSep (pOut + 4#32) axF ayF ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))))
      (dmem := stF.data.dmem) (by omega)
      (by
        dsimp only [frEpi, spB] at hMemF ⊢
        rw [hTagEq] at hMemF
        rw [show BitVec.ofNat 32 (4 * (0 + 12 * 5 + 4)) = 256#32 from rfl,
          show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero,
          show BitVec.ofNat 32 (4 * (0 + 12 * 5)) = 240#32 from rfl]
        fperm)
  exact ⟨_, ⟨stF.data, p384Pc64 ra⟩, wsSp', hPF.trans hRet, rfl, hRaF, hAbiF, hMerged⟩

/-! ## 4. Main Lifting Theorem: `jac_to_affine_spec` (`0x6009_007a`, 624 B = 156 words) -/

/-- Exact RV32IMAC lifting of `jac_to_affine(out, P)` (`0x6009_007a`, 624 B stack) matching
`jacToAffineMont`:
- When `fe12Val z = 0` (`jacToAffineMont = none`): writes tag `0#32` at `pOut + 0`, leaves
  `pOut + 4..pOut + 100` untouched.
- When `fe12Val z ≠ 0` (`jacToAffineMont = some (ax, ay)`): writes tag `1#32` at `pOut + 0` and
  `affSep (pOut + 4#32) (fe12OfNat ax) (fe12OfNat ay)`! -/
theorem jac_to_affine_spec {st0 : MachineState 32} {ra sp pOut pP : BitVec 32}
    {oldTag : BitVec 32} {oldX oldY x y z : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_JAC_TO_AFFINE)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 624 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pP)
    (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 156 wsSp ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆
      (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      match jacToAffineMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ with
      | none =>
        st1.data.dmem =⋆ stackSep sp 156 wsSp' ⋆
          ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆
          (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))))
      | some (ax, ay) =>
        st1.data.dmem =⋆ stackSep sp 156 wsSp' ⋆
          ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
          (affSep (pOut + 4#32) (fe12OfNat ax) (fe12OfNat ay) ⋆
          (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 256#32
  have hSpB : spB + 256#32 = sp := BitVec.sub_add_cancel sp 256#32
  have hSpBToNat : spB.toNat = sp.toNat - 256 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 256 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrWrap : spB.toNat + 48 * 5 ≤ 2 ^ 32 := by omega
  have hOut4Wrap : (pOut + 4#32).toNat + 96 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hPYAl : (pP + 48#32).toNat % 4 = 0 := bv32_add_align4 hPAl (by decide) (by omega)
  have hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hPZAl : (pP + 96#32).toNat % 4 = 0 := bv32_add_align4 hPAl (by decide) (by omega)
  have hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd16 : (spB + 240#32) + 16#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub240 : (spB + 240#32) + (-240#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit := frameFe12Arr_split sp 92 0 5 4 wsSp (by omega)
  dsimp only at hSpSplit
  rw [show (92 + (0 + 12 * 5 + 4)) = 156 from rfl,
    show BitVec.ofNat 32 (4 * (0 + 12 * 5 + 4)) = 256#32 from rfl,
    show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero,
    show BitVec.ofNat 32 (4 * (0 + 12 * 5)) = 240#32 from rfl] at hSpSplit
  rw [hSpSplit] at hMem
  let vals0 : Nat → Fe12 := fun j => wordsToFe12 (fun i => wsSp (92 + 0 + 12 * j + i))
  let wPad0 : Nat → BitVec 32 := fun i => wsSp (92 + i)
  -- Prologue + `is_zero(pP + 0x60)`
  let frPro : Mem 32 → Prop :=
    stackSep spB 92 wsSp ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 5 vals0 ⋆
    ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
    (affSep (pOut + 4#32) oldX oldY ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))))))
  let m0 : P384Mem :=
    { P384Mem.empty with r0 := .word (spB + 240#32) 4 (fun i => wsSp (92 + 0 + 12 * 5 + i)) }
  let cr0 := (((CryptoRegsV2.ofRegFile st0.data.regs).set .sp
    (.ptr 0 (spB + 240#32) 16#32)).set .ra (.val ra)).set .a0 (.val pOut) |>.set .a1 (.val pP)
  have hM0 : (⟨PC_JAC_TO_AFFINE, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
      (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 240#32) 16#32) rfl (by rw [hSp]; exact hSvAdd16.symm))
      .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pP) trivial hA1,
      p384Mem1_matches (bv32_word_valid_of_off (off := 60) (n := 4) (m := 64) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frPro, vals0, wPad0, spB]; fperm)⟩
  let spM240 : BitVec 32 := (spB + 240#32) + (-240#32 : BitVec 32)
  let c1Raw : P384Callee :=
    { c0 with sp := spM240, s0 := pP + 96#32, s1 := 0#32 + pP, s2 := 0#32 + pOut }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_jacPro hM0
      (fun regs w => (w 0, w 1, w 2, w 3, (regs.get .a0).eval, p384CalleeOfSym regs))
      (c0.s2, c0.s1, c0.s0, ra, 0#32 + (pP + 96#32), c1Raw) rfl
  have hSv0 : wSv 0 = c0.s2 := congrArg Prod.fst hOut1
  have hSv1 : wSv 1 = c0.s1 := congrArg (fun x => x.2.1) hOut1
  have hSv2 : wSv 2 = c0.s0 := congrArg (fun x => x.2.2.1) hOut1
  have hSv3 : wSv 3 = ra := congrArg (fun x => x.2.2.2.1) hOut1
  obtain ⟨st1, hCallIz, hPc1, hRa1, hR1b, hDm1b⟩ :=
    p384Step_call_at 0x6009008e#32 PC_IS_ZERO 1 (-0x510) hPc1a
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    have hCal1Eq : p384CalleeOfSym regs1 = c1Raw := congrArg (fun x => x.2.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1b),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1Eq]
    dsimp only [c1Raw, spM240]
    rw [hSvSub240]
    simp
  obtain ⟨nIz, st2, hIz, hPc2, _, hA0_2, hAbi2, hMem2⟩ :=
    is_zero_spec (a := z)
      (frame := stackSep spB 92 wsSp ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        (fe12Arr spB 5 vals0 ⋆ ((P384Region.word (spB + 240#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (P384RodataSep ⋆ frame)))))))))
      hPc1 hRa1 (by decide)
      (by
        simpa using (hR1b .a0 (by decide)).trans
          ((hAg1 .a0).1.trans (congrArg (fun x => x.2.2.2.2.1) hOut1)))
      hPZAl hPZWrap
      (by
        rw [hDm1b]
        dsimp only [frPro] at hMem1a
        unfold jacSep at hMem1a
        fperm)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2, hCal1]
  -- Branch on `is_zero(Z)` at `0x6009_0096`
  have hBrZ := p384Step_beq_at 0x60090096#32 2 .a0 .x0 6 hPc2
  have hX0 : st2.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_2, hX0] at hBrZ
  by_cases hZ0 : fe12Val z = 0
  · rw [jacToAffineMont_zero hZ0]
    simp only [hZ0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrZ
    rw [show 0x60090096#32 + BitVec.ofNat 32 2 = 0x60090098#32 by decide] at hBrZ
    obtain ⟨rN, stNa, hPNa, hPcNa, hRNa, hOutNa, hDmNa⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x60090098#32, 2, .ADDI .a0 .x0 (.int64 0))])
        (by decide +kernel)
        (show (⟨st2.data, p384Pc64 0x60090098#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090098#32 from rfl)
        (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
        (0#32 + 0#32, p384CalleeOfRf st2.data.regs) rfl
    obtain ⟨stN, hJmp, hPcN, hRNb, hDmNb⟩ :=
      p384Step_j_at 0x6009009a#32 0x600900f4#32 2 0x5a hPcNa
    have hCalN : p384CalleeOfRf stN.data.regs =
        { c0 with sp := spB, s0 := pP + 96#32, s1 := pP, s2 := pOut } := by
      rw [hRNb, ← hCal2]
      have h := congrArg Prod.snd hOutNa
      unfold p384CalleeOfSym at h
      unfold p384CalleeOfRf
      rw [hRNa .sp, hRNa .gp, hRNa .tp, hRNa .s0, hRNa .s1, hRNa .s2, hRNa .s3, hRNa .s4,
          hRNa .s5, hRNa .s6, hRNa .s7, hRNa .s8, hRNa .s9, hRNa .s10, hRNa .s11]
      exact h
    obtain ⟨nF, stF, wsSp', hF, hPcF, hRaF, hAbiF, hMemF⟩ :=
      jac_to_affine_epilogue (tagV := 0#32)
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3
        hPcN hCalN
        (by rw [hRNb]; simpa using (hRNa .a0).trans (congrArg Prod.fst hOutNa))
        (by rw [hDmNb, hDmNa]; unfold jacSep; fperm)
    exact ⟨_, stF, wsSp', (((((hP1a.trans hCallIz).trans hIz).trans hBrZ).trans hPNa).trans
      hJmp).trans hF, hPcF, hRaF, hAbiF, hMemF⟩
  · rw [jacToAffineMont_nonzero_inv hZ0 hZLt]
    simp only [hZ0, ↓reduceIte, beq_self_eq_true] at hBrZ
    rw [show 0x60090096#32 + (6 : Int64).toBitVec.setWidth 32 = 0x6009009c#32 by decide] at hBrZ
    let restF : Mem 32 → Prop :=
      (P384Region.word spB 0 wPad0).asSep ⋆ ((P384Region.word (spB + 240#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ frame))
    obtain ⟨nNz, st9, ws5, vals5, hNz, hPc9, hCal9, hA0_9, hMem9⟩ :=
      jac_to_affine_nonzero (st2 := ⟨st2.data, p384Pc64 0x6009009c#32⟩) (c0 := c0)
        (spB := spB) (pOut := pOut) (pP := pP) (oldX := oldX) (oldY := oldY)
        (x := x) (y := y) (z := z) (wsSp := wsSp) (vals0 := vals0) (restF := restF)
        rfl hCal2 hSpBAl (by omega) hArrWrap hOut4Wrap hPAl hPWrap hPYAl hPYWrap hPZAl hPZWrap
        hXLt hYLt hZLt (by unfold jacSep; dsimp only [restF]; fperm)
    obtain ⟨nF, stF, wsSp', hF, hPcF, hRaF, hAbiF, hMemF⟩ :=
      jac_to_affine_epilogue (tagV := 1#32)
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3
        hPc9 hCal9 hA0_9 (by dsimp only [restF] at hMem9; fperm)
    exact ⟨_, stF, wsSp', ((((hP1a.trans hCallIz).trans hIz).trans hBrZ).trans hNz).trans hF,
      hPcF, hRaF, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
