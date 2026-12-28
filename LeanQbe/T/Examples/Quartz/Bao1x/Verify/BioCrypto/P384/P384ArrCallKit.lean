/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384StepKit
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Stack-Borrowing & `fe12Arr`-Slot Call Combinators (`P384ArrCallKit`)

Eliminates repetitive `stackSep_borrow`/`stackSep_return` and `fe12Arr_open`/`close` boilerplate
across `pt_double`, `pt_add`, `parse_sec1_pubkey`, and `verify_p384_prehash_der`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Arbitrary-Callee-Depth (`nCal`) Stack-Borrowing Wrappers -/

theorem fe_sqr_cal_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32} {nCal : Nat}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 56 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hPc : st0.pc = p384Pc64 PC_FE_SQR)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (montSqr (fe12Val a))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  have hDrop : nCal = (nCal - 56) + 56 := by omega
  have hBorrow := stackSep_borrow sp (nCal - 56) 56 wsSp (by omega)
  rw [hDrop, hBorrow] at hMem
  obtain ⟨steps, st1, ws56, hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_sqr_spec (wsSp := fun i => wsSp (nCal - 56 + i)) (old := old) (a := a)
      (frame := stackSep (sp - BitVec.ofNat 32 (4 * 56)) (nCal - 56) wsSp ⋆ frame)
      hPc hRa hRaAl hSp hSpAl (by omega) hA0 hA1 hOutWrap hAAl hAWrap hALt (by fperm)
  obtain ⟨wsSp', hRet⟩ := stackSep_return (spB := sp) (nDrop := nCal - 56) (nUse := 56) (by omega)
    (dmem := st1.data.dmem)
    (frame := fe12Sep pOut (fe12OfNat (montSqr (fe12Val a))) ⋆
      (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))
    (by fperm)
  rw [← hDrop] at hRet
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hRet⟩

theorem fe_mul_cal_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32} {nCal : Nat}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 56 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hPc : st0.pc = p384Pc64 PC_FE_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (montMul (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) := by
  have hDrop : nCal = (nCal - 56) + 56 := by omega
  have hBorrow := stackSep_borrow sp (nCal - 56) 56 wsSp (by omega)
  rw [hDrop, hBorrow] at hMem
  obtain ⟨steps, st1, ws56, hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_mul_spec (wsSp := fun i => wsSp (nCal - 56 + i)) (old := old) (a := a) (b := b)
      (frame := stackSep (sp - BitVec.ofNat 32 (4 * 56)) (nCal - 56) wsSp ⋆ frame)
      hPc hRa hRaAl hSp hSpAl (by omega) hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap hALt hBLt
      (by fperm)
  obtain ⟨wsSp', hRet⟩ := stackSep_return (spB := sp) (nDrop := nCal - 56) (nUse := 56) (by omega)
    (dmem := st1.data.dmem)
    (frame := fe12Sep pOut (fe12OfNat (montMul (fe12Val a) (fe12Val b))) ⋆
      (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))
    (by fperm)
  rw [← hDrop] at hRet
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hRet⟩

theorem fe_dbl_cal_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32} {nCal : Nat}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hPc : st0.pc = p384Pc64 PC_FE_DBL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val a))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  have hDrop : nCal = (nCal - 48) + 48 := by omega
  have hBorrow := stackSep_borrow sp (nCal - 48) 48 wsSp (by omega)
  rw [hDrop, hBorrow] at hMem
  obtain ⟨steps, st1, ws48, hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_dbl_spec (wsSp := fun i => wsSp (nCal - 48 + i)) (old := old) (a := a)
      (frame := stackSep (sp - BitVec.ofNat 32 (4 * 48)) (nCal - 48) wsSp ⋆ frame)
      hPc hRa hRaAl hSp hSpAl (by omega) hA0 hA1 hOutWrap hAAl hAWrap hALt (by fperm)
  obtain ⟨wsSp', hRet⟩ := stackSep_return (spB := sp) (nDrop := nCal - 48) (nUse := 48) (by omega)
    (dmem := st1.data.dmem)
    (frame := fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val a))) ⋆
      (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))
    (by fperm)
  rw [← hDrop] at hRet
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hRet⟩

theorem fe_add_cal_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32} {nCal : Nat}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hPc : st0.pc = p384Pc64 PC_FE_ADD)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) := by
  have hDrop : nCal = (nCal - 48) + 48 := by omega
  have hBorrow := stackSep_borrow sp (nCal - 48) 48 wsSp (by omega)
  rw [hDrop, hBorrow] at hMem
  obtain ⟨steps, st1, ws48, hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_add_spec (wsSp := fun i => wsSp (nCal - 48 + i)) (old := old) (a := a) (b := b)
      (frame := stackSep (sp - BitVec.ofNat 32 (4 * 48)) (nCal - 48) wsSp ⋆ frame)
      hPc hRa hRaAl hSp hSpAl (by omega) hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap hALt hBLt
      (by fperm)
  obtain ⟨wsSp', hRet⟩ := stackSep_return (spB := sp) (nDrop := nCal - 48) (nUse := 48) (by omega)
    (dmem := st1.data.dmem)
    (frame := fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) ⋆
      (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))
    (by fperm)
  rw [← hDrop] at hRet
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hRet⟩

theorem fe_sub_cal_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32} {nCal : Nat}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hPc : st0.pc = p384Pc64 PC_FE_SUB)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpSub (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) := by
  have hDrop : nCal = (nCal - 48) + 48 := by omega
  have hBorrow := stackSep_borrow sp (nCal - 48) 48 wsSp (by omega)
  rw [hDrop, hBorrow] at hMem
  obtain ⟨steps, st1, ws48, hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_sub_spec (wsSp := fun i => wsSp (nCal - 48 + i)) (old := old) (a := a) (b := b)
      (frame := stackSep (sp - BitVec.ofNat 32 (4 * 48)) (nCal - 48) wsSp ⋆ frame)
      hPc hRa hRaAl hSp hSpAl (by omega) hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap hALt hBLt
      (by fperm)
  obtain ⟨wsSp', hRet⟩ := stackSep_return (spB := sp) (nDrop := nCal - 48) (nUse := 48) (by omega)
    (dmem := st1.data.dmem)
    (frame := fe12Sep pOut (fe12OfNat (fpSub (fe12Val a) (fe12Val b))) ⋆
      (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))
    (by fperm)
  rw [← hDrop] at hRet
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hRet⟩

/-! ## 2. Direct `fe12Arr`-Slot Call Combinators (Zero Open/Close/Borrow Boilerplate) -/

theorem arr_fe_sqr_ext {st0 : MachineState 32} {ra sp base pA : BitVec 32}
    {nCal n dst : Nat} {vals : Nat → Fe12} {a : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 56 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat) (hDst : dst < n)
    (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_SQR)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = pA)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32) (hALt : fe12Val a < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst (fe12OfNat (montSqr (fe12Val a)))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨r, hOp, hCl⟩ := fe12Arr_open1 (base := base) (n := n) (j := dst) (vals := vals) hDst
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_sqr_cal_spec (wsSp := wsSp) (old := vals dst) (a := a) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 (fe12Arr_slot_wrap hArrWrap hDst)
      hAAl hAWrap hALt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_sqr_slot {st0 : MachineState 32} {ra sp base : BitVec 32}
    {nCal n dst src : Nat} {vals : Nat → Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 56 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (hSrc : src < n) (hne : dst ≠ src)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_SQR)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * src))
    (hSrcLt : fe12Val (vals src) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (P384RodataSep ⋆ frame))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst (fe12OfNat (montSqr (fe12Val (vals src))))) ⋆
        (P384RodataSep ⋆ frame)) := by
  obtain ⟨r, hOp, hCl⟩ :=
    fe12Arr_open2 (base := base) (n := n) (dst := dst) (src := src) (vals := vals) hDst hSrc hne
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_sqr_cal_spec (wsSp := wsSp) (old := vals dst) (a := vals src) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 (fe12Arr_slot_wrap hArrWrap hDst)
      (fe12Arr_slot_align hArrAl hArrWrap hSrc) (fe12Arr_slot_wrap hArrWrap hSrc) hSrcLt
      (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_dbl_slot {st0 : MachineState 32} {ra sp base : BitVec 32}
    {nCal n dst src : Nat} {vals : Nat → Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (hSrc : src < n) (hne : dst ≠ src)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_DBL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * src))
    (hSrcLt : fe12Val (vals src) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (P384RodataSep ⋆ frame))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst
          (fe12OfNat (fpAdd (fe12Val (vals src)) (fe12Val (vals src))))) ⋆
        (P384RodataSep ⋆ frame)) := by
  obtain ⟨r, hOp, hCl⟩ :=
    fe12Arr_open2 (base := base) (n := n) (dst := dst) (src := src) (vals := vals) hDst hSrc hne
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_dbl_cal_spec (wsSp := wsSp) (old := vals dst) (a := vals src) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 (fe12Arr_slot_wrap hArrWrap hDst)
      (fe12Arr_slot_align hArrAl hArrWrap hSrc) (fe12Arr_slot_wrap hArrWrap hSrc) hSrcLt
      (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_mul_ext1 {st0 : MachineState 32} {ra sp base pA : BitVec 32}
    {nCal n dst src : Nat} {vals : Nat → Fe12} {a : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 56 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (hSrc : src < n) (hne : dst ≠ src)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = base + BitVec.ofNat 32 (48 * src))
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hSrcLt : fe12Val (vals src) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst (fe12OfNat (montMul (fe12Val a) (fe12Val (vals src))))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨r, hOp, hCl⟩ :=
    fe12Arr_open2 (base := base) (n := n) (dst := dst) (src := src) (vals := vals) hDst hSrc hne
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_mul_cal_spec (wsSp := wsSp) (old := vals dst) (a := a) (b := vals src) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 (fe12Arr_slot_wrap hArrWrap hDst)
      hAAl hAWrap (fe12Arr_slot_align hArrAl hArrWrap hSrc) (fe12Arr_slot_wrap hArrWrap hSrc)
      hALt hSrcLt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_mul_ext12 {st0 : MachineState 32} {ra sp base pA pB : BitVec 32}
    {nCal n dst : Nat} {vals : Nat → Fe12} {a b : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 56 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat) (hDst : dst < n)
    (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst (fe12OfNat (montMul (fe12Val a) (fe12Val b)))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨r, hOp, hCl⟩ := fe12Arr_open1 (base := base) (n := n) (j := dst) (vals := vals) hDst
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_mul_cal_spec (wsSp := wsSp) (old := vals dst) (a := a) (b := b) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 (fe12Arr_slot_wrap hArrWrap hDst)
      hAAl hAWrap hBAl hBWrap hALt hBLt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_mul_slot {st0 : MachineState 32} {ra sp base : BitVec 32}
    {nCal n dst s1 s2 : Nat} {vals : Nat → Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 56 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (h1 : s1 < n) (h2 : s2 < n)
    (h01 : dst ≠ s1) (h02 : dst ≠ s2) (h12 : s1 ≠ s2)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * s1))
    (hA2 : st0.data.regs.get .a2 = base + BitVec.ofNat 32 (48 * s2))
    (h1Lt : fe12Val (vals s1) < p384) (h2Lt : fe12Val (vals s2) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (P384RodataSep ⋆ frame))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst
          (fe12OfNat (montMul (fe12Val (vals s1)) (fe12Val (vals s2))))) ⋆
        (P384RodataSep ⋆ frame)) := by
  obtain ⟨r, hOp, hCl⟩ := fe12Arr_open3 (base := base) (n := n) (dst := dst) (s1 := s1) (s2 := s2)
    (vals := vals) hDst h1 h2 h01 h02 h12
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_mul_cal_spec (wsSp := wsSp) (old := vals dst) (a := vals s1) (b := vals s2)
      (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 (fe12Arr_slot_wrap hArrWrap hDst)
      (fe12Arr_slot_align hArrAl hArrWrap h1) (fe12Arr_slot_wrap hArrWrap h1)
      (fe12Arr_slot_align hArrAl hArrWrap h2) (fe12Arr_slot_wrap hArrWrap h2)
      h1Lt h2Lt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_add_ext1 {st0 : MachineState 32} {ra sp base pA : BitVec 32}
    {nCal n dst src : Nat} {vals : Nat → Fe12} {a : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (hSrc : src < n) (hne : dst ≠ src)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_ADD)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = base + BitVec.ofNat 32 (48 * src))
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hSrcLt : fe12Val (vals src) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst (fe12OfNat (fpAdd (fe12Val a) (fe12Val (vals src))))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨r, hOp, hCl⟩ :=
    fe12Arr_open2 (base := base) (n := n) (dst := dst) (src := src) (vals := vals) hDst hSrc hne
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_add_cal_spec (wsSp := wsSp) (old := vals dst) (a := a) (b := vals src) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 (fe12Arr_slot_wrap hArrWrap hDst)
      hAAl hAWrap (fe12Arr_slot_align hArrAl hArrWrap hSrc) (fe12Arr_slot_wrap hArrWrap hSrc)
      hALt hSrcLt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_add_slot {st0 : MachineState 32} {ra sp base : BitVec 32}
    {nCal n dst s1 s2 : Nat} {vals : Nat → Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (h1 : s1 < n) (h2 : s2 < n)
    (h01 : dst ≠ s1) (h02 : dst ≠ s2) (h12 : s1 ≠ s2)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_ADD)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * s1))
    (hA2 : st0.data.regs.get .a2 = base + BitVec.ofNat 32 (48 * s2))
    (h1Lt : fe12Val (vals s1) < p384) (h2Lt : fe12Val (vals s2) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (P384RodataSep ⋆ frame))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst
          (fe12OfNat (fpAdd (fe12Val (vals s1)) (fe12Val (vals s2))))) ⋆
        (P384RodataSep ⋆ frame)) := by
  obtain ⟨r, hOp, hCl⟩ := fe12Arr_open3 (base := base) (n := n) (dst := dst) (s1 := s1) (s2 := s2)
    (vals := vals) hDst h1 h2 h01 h02 h12
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_add_cal_spec (wsSp := wsSp) (old := vals dst) (a := vals s1) (b := vals s2)
      (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 (fe12Arr_slot_wrap hArrWrap hDst)
      (fe12Arr_slot_align hArrAl hArrWrap h1) (fe12Arr_slot_wrap hArrWrap h1)
      (fe12Arr_slot_align hArrAl hArrWrap h2) (fe12Arr_slot_wrap hArrWrap h2)
      h1Lt h2Lt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_sub_ext1 {st0 : MachineState 32} {ra sp base pA : BitVec 32}
    {nCal n dst src : Nat} {vals : Nat → Fe12} {a : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (hSrc : src < n) (hne : dst ≠ src)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_SUB)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = base + BitVec.ofNat 32 (48 * src))
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hSrcLt : fe12Val (vals src) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst (fe12OfNat (fpSub (fe12Val a) (fe12Val (vals src))))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨r, hOp, hCl⟩ :=
    fe12Arr_open2 (base := base) (n := n) (dst := dst) (src := src) (vals := vals) hDst hSrc hne
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_sub_cal_spec (wsSp := wsSp) (old := vals dst) (a := a) (b := vals src) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 (fe12Arr_slot_wrap hArrWrap hDst)
      hAAl hAWrap (fe12Arr_slot_align hArrAl hArrWrap hSrc) (fe12Arr_slot_wrap hArrWrap hSrc)
      hALt hSrcLt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_sub_ext2 {st0 : MachineState 32} {ra sp base pB : BitVec 32}
    {nCal n dst src : Nat} {vals : Nat → Fe12} {b : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (hSrc : src < n) (hne : dst ≠ src)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_SUB)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * src))
    (hA2 : st0.data.regs.get .a2 = pB)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hSrcLt : fe12Val (vals src) < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst (fe12OfNat (fpSub (fe12Val (vals src)) (fe12Val b)))) ⋆
        (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨r, hOp, hCl⟩ :=
    fe12Arr_open2 (base := base) (n := n) (dst := dst) (src := src) (vals := vals) hDst hSrc hne
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_sub_cal_spec (wsSp := wsSp) (old := vals dst) (a := vals src) (b := b) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 (fe12Arr_slot_wrap hArrWrap hDst)
      (fe12Arr_slot_align hArrAl hArrWrap hSrc) (fe12Arr_slot_wrap hArrWrap hSrc)
      hBAl hBWrap hSrcLt hBLt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_sub_slot {st0 : MachineState 32} {ra sp base : BitVec 32}
    {nCal n dst s1 s2 : Nat} {vals : Nat → Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (hDst : dst < n) (h1 : s1 < n) (h2 : s2 < n)
    (h01 : dst ≠ s1) (h02 : dst ≠ s2) (h12 : s1 ≠ s2)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_SUB)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = base + BitVec.ofNat 32 (48 * dst))
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * s1))
    (hA2 : st0.data.regs.get .a2 = base + BitVec.ofNat 32 (48 * s2))
    (h1Lt : fe12Val (vals s1) < p384) (h2Lt : fe12Val (vals s2) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (P384RodataSep ⋆ frame))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n (fe12Upd vals dst
          (fe12OfNat (fpSub (fe12Val (vals s1)) (fe12Val (vals s2))))) ⋆
        (P384RodataSep ⋆ frame)) := by
  obtain ⟨r, hOp, hCl⟩ := fe12Arr_open3 (base := base) (n := n) (dst := dst) (s1 := s1) (s2 := s2)
    (vals := vals) hDst h1 h2 h01 h02 h12
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_sub_cal_spec (wsSp := wsSp) (old := vals dst) (a := vals s1) (b := vals s2)
      (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 (fe12Arr_slot_wrap hArrWrap hDst)
      (fe12Arr_slot_align hArrAl hArrWrap h1) (fe12Arr_slot_wrap hArrWrap h1)
      (fe12Arr_slot_align hArrAl hArrWrap h2) (fe12Arr_slot_wrap hArrWrap h2)
      h1Lt h2Lt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [← hCl _]; fperm⟩

theorem arr_fe_sub_to_out {st0 : MachineState 32} {ra sp base pOut : BitVec 32}
    {nCal n s1 s2 : Nat} {vals : Nat → Fe12} {old : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat)
    (h1 : s1 < n) (h2 : s2 < n) (h12 : s1 ≠ s2)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_SUB)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * s1))
    (hA2 : st0.data.regs.get .a2 = base + BitVec.ofNat 32 (48 * s2))
    (h1Lt : fe12Val (vals s1) < p384) (h2Lt : fe12Val (vals s2) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pOut old ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n vals ⋆
        (fe12Sep pOut (fe12OfNat (fpSub (fe12Val (vals s1)) (fe12Val (vals s2)))) ⋆
        (P384RodataSep ⋆ frame))) := by
  obtain ⟨r, hOp, _⟩ :=
    fe12Arr_open2 (base := base) (n := n) (dst := s1) (src := s2) (vals := vals) h1 h2 h12
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_sub_cal_spec (wsSp := wsSp) (old := old) (a := vals s1) (b := vals s2) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 hOutWrap
      (fe12Arr_slot_align hArrAl hArrWrap h1) (fe12Arr_slot_wrap hArrWrap h1)
      (fe12Arr_slot_align hArrAl hArrWrap h2) (fe12Arr_slot_wrap hArrWrap h2)
      h1Lt h2Lt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [hOp]; fperm⟩

theorem arr_fe_dbl_to_out {st0 : MachineState 32} {ra sp base pOut : BitVec 32}
    {nCal n src : Nat} {vals : Nat → Fe12} {old : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 48 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat) (hSrc : src < n)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_DBL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * src))
    (hSrcLt : fe12Val (vals src) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pOut old ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n vals ⋆
        (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val (vals src)) (fe12Val (vals src)))) ⋆
        (P384RodataSep ⋆ frame))) := by
  obtain ⟨r, hOp, _⟩ := fe12Arr_open1 (base := base) (n := n) (j := src) (vals := vals) hSrc
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_dbl_cal_spec (wsSp := wsSp) (old := old) (a := vals src) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hOutWrap
      (fe12Arr_slot_align hArrAl hArrWrap hSrc) (fe12Arr_slot_wrap hArrWrap hSrc) hSrcLt
      (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [hOp]; fperm⟩

theorem arr_fe_mul_ext_to_out {st0 : MachineState 32} {ra sp base pOut pA : BitVec 32}
    {nCal n src : Nat} {vals : Nat → Fe12} {old a : Fe12}
    {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hCal : 56 ≤ nCal) (hSpGe : 4 * nCal ≤ sp.toNat) (hSrc : src < n)
    (hArrAl : base.toNat % 4 = 0) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_FE_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = base + BitVec.ofNat 32 (48 * src))
    (hALt : fe12Val a < p384) (hSrcLt : fe12Val (vals src) < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp nCal wsSp ⋆
      (fe12Arr base n vals ⋆ (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp nCal wsSp' ⋆
        (fe12Arr base n vals ⋆
        (fe12Sep pOut (fe12OfNat (montMul (fe12Val a) (fe12Val (vals src)))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨r, hOp, _⟩ := fe12Arr_open1 (base := base) (n := n) (j := src) (vals := vals) hSrc
  obtain ⟨steps, st1, wsSp', hSt, hPc1, _, hAbi1, hMem1⟩ :=
    fe_mul_cal_spec (wsSp := wsSp) (old := old) (a := a) (b := vals src) (frame := r ⋆ frame)
      hCal hSpGe hPc hRa hRaAl hSp hSpAl hA0 hA1 hA2 hOutWrap hAAl hAWrap
      (fe12Arr_slot_align hArrAl hArrWrap hSrc) (fe12Arr_slot_wrap hArrWrap hSrc)
      hALt hSrcLt (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hAbi1, by rw [hOp]; fperm⟩

theorem arr_memcpy_to_out {st0 : MachineState 32} {ra base pOut : BitVec 32}
    {n src : Nat} {vals : Nat → Fe12} {old : Fe12} {frame : Mem 32 → Prop}
    (hSrc : src < n) (hArrWrap : base.toNat + 48 * n ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hPc : st0.pc = p384Pc64 PC_MEMCPY)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = base + BitVec.ofNat 32 (48 * src))
    (hA2 : st0.data.regs.get .a2 = 48#32)
    (hMem : st0.data.dmem =⋆ fe12Arr base n vals ⋆ (fe12Sep pOut old ⋆ frame)) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧ P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ fe12Arr base n vals ⋆ (fe12Sep pOut (vals src) ⋆ frame) := by
  obtain ⟨r, hOp, _⟩ := fe12Arr_open1 (base := base) (n := n) (j := src) (vals := vals) hSrc
  obtain ⟨steps, st1, hSt, hPc1, _, _, hAbi1, hMem1⟩ :=
    memcpy_fe12_spec (xDst := old) (xSrc := vals src) (frame := r ⋆ frame)
      hPc hRa hRaAl hA0 hA1 hA2 hOutWrap (fe12Arr_slot_wrap hArrWrap hSrc)
      (by rw [hOp] at hMem; fperm)
  exact ⟨steps, st1, hSt, hPc1, hAbi1, by rw [hOp]; fperm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
