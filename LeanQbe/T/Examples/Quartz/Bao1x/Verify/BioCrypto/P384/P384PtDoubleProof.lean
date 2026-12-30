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

/-! ## 1. Straight-Line Traces & Local Stepping Macros -/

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

private theorem dblSlot_addr (spB : BitVec 32) (j : Nat) :
    (spB + 12#32) + BitVec.ofNat 32 (48 * j) = spB + BitVec.ofNat 32 (12 + 48 * j) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

private theorem fe12Val_of_p384 {v : Nat} (hv : v < p384) : fe12Val (fe12OfNat v) = v :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans hv p384_lt_R384)

private theorem callee_eq_of_sym {r1 r2 : RegFile 32} {sr : CryptoRegsV2} {c : P384Callee}
    (hAbi : P384AbiPreserved r1 r2) (hR : ∀ reg, r1.get reg = (sr.get reg).eval)
    (hOut : p384CalleeOfSym sr = c) : p384CalleeOfRf r2 = c := by
  rw [p384CalleeOfRf_eq_of_abi hAbi]
  unfold p384CalleeOfRf
  rw [hR .sp, hR .gp, hR .tp, hR .s0, hR .s1, hR .s2, hR .s3, hR .s4, hR .s5,
      hR .s6, hR .s7, hR .s8, hR .s9, hR .s10, hR .s11]
  exact hOut

private abbrev DblMem (spB : BitVec 32) (ws : Nat → BitVec 32) (vals : Nat → Fe12)
    (rest : Mem 32 → Prop) : Mem 32 → Prop :=
  stackSep spB 56 ws ⋆ (fe12Arr (spB + 12#32) 17 vals ⋆ rest)

private theorem int64_nat_w32 (k : Nat) :
    (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  change (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private abbrev fpDbl (a : Nat) : Nat := fpAdd a a

private theorem dbl_un_step {st : MachineState 32} {spB : BitVec 32} {cal : P384Callee}
    {ws : Nat → BitVec 32} {vals : Nat → Fe12} {frP : Mem 32 → Prop} {v : Nat}
    (pc0 tgt : BitVec 32) (lo : Int64) (dst src : Nat) (op : Nat → Nat)
    (hPc : st.pc = p384Pc64 pc0) (hCal : p384CalleeOfRf st.data.regs = cal)
    (hSpCal : cal.sp = spB) (hSpBAl : spB.toNat % 4 = 0)
    (hM : DblMem spB ws vals (P384RodataSep ⋆ frP) st.data.dmem)
    (hVSrc : vals src = fe12OfNat v) (hLt : v < p384)
    (hFn : ∀ {stC : MachineState 32} {raC : BitVec 32},
      stC.pc = p384Pc64 tgt → stC.data.regs.get .ra = raC → raC.toNat % 2 = 0 →
      stC.data.regs.get .sp = spB → spB.toNat % 4 = 0 →
      stC.data.regs.get .a0 = (spB + 12#32) + BitVec.ofNat 32 (48 * dst) →
      stC.data.regs.get .a1 = (spB + 12#32) + BitVec.ofNat 32 (48 * src) →
      fe12Val (vals src) < p384 → DblMem spB ws vals (P384RodataSep ⋆ frP) stC.data.dmem →
      ∃ n st1 ws', P384SafeSteps n stC st1 ∧ st1.pc = p384Pc64 raC ∧
        P384AbiPreserved stC.data.regs st1.data.regs ∧
        DblMem spB ws' (fe12Upd vals dst (fe12OfNat (op (fe12Val (vals src)))))
          (P384RodataSep ⋆ frP) st1.data.dmem)
    (hChk : p384CheckTrace [(pc0, 2, .ADDI .a0 .sp (.int64 (Int64.ofNat (12 + 48 * dst)))),
      (pc0 + 2#32, 2, .ADDI .a1 .sp (.int64 (Int64.ofNat (12 + 48 * src))))] := by decide +kernel)
    (hCallChk : p384CheckTrace [(pc0 + 4#32, 4, .AUIPC .ra (.int64 0)),
      (pc0 + 4#32 + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pc0 + 4#32 + ((0 : Int64).toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32)
        &&& ~~~1#32 = tgt := by decide)
    (hTgtAl : tgt.toNat % 2 = 0 := by decide)
    (hRaAl : (pc0 + 4#32 + 8#32).toNat % 2 = 0 := by decide) :
    ∃ n st1 ws', P384SafeSteps n st st1 ∧ st1.pc = p384Pc64 (pc0 + 12#32) ∧
      p384CalleeOfRf st1.data.regs = cal ∧
      DblMem spB ws' (fe12Upd vals dst (fe12OfNat (op v)))
        (P384RodataSep ⋆ frP) st1.data.dmem := by
  have h4 : pc0 + 2#32 + 2#32 = pc0 + 4#32 := (BitVec.add_assoc ..).trans rfl
  have h12 : pc0 + 4#32 + 8#32 = pc0 + 12#32 := (BitVec.add_assoc ..).trans rfl
  obtain ⟨stC, hC, hPcC, hRaC, hA0, hA1, hAbiC, hDmC⟩ :=
    p384Pure_then_call2 (pcCall := pc0 + 4#32) (target := tgt) (hi := 0) (lo := lo)
      (vA0 := st.data.regs.X2 + BitVec.ofNat 32 (12 + 48 * dst))
      (vA1 := st.data.regs.X2 + BitVec.ofNat 32 (12 + 48 * src)) hChk hPc (by
        dsimp only [p384SymTrace, p384SymOp, p384SymAlu, p384CalleeOfSym, p384CalleeOfRf,
          Option.map]
        simp only [beq_self_eq_true, ↓reduceIte, CryptoRegsV2.get_set, p384Get_ofRegFile, ne_eq,
          reduceCtorEq, not_false_eq_true, false_and, and_self, RVal.eval, h4, int64_nat_w32,
          RegFile.get])
      hCallChk hTgt hTgtAl
  have hSpCur : st.data.regs.X2 = spB := (congrArg P384Callee.sp hCal).trans hSpCal
  obtain ⟨_, st1, ws', hStep, hPc1, hAbi1, hM1⟩ :=
    hFn hPcC hRaC hRaAl ((hAbiC .sp rfl).trans hSpCur) hSpBAl
      (by
        rw [dblSlot_addr]
        simpa [hSpCur] using hA0)
      (by
        rw [dblSlot_addr]
        simpa [hSpCur] using hA1)
      (by
        rw [hVSrc, fe12Val_of_p384 hLt]
        exact hLt)
      (hDmC ▸ hM)
  rw [hVSrc, fe12Val_of_p384 hLt] at hM1
  exact ⟨_, st1, ws', hC.trans hStep, h12 ▸ hPc1,
    (p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi1)).trans hCal, hM1⟩

private theorem dbl_bin_step {st : MachineState 32} {spB : BitVec 32} {cal : P384Callee}
    {ws : Nat → BitVec 32} {vals : Nat → Fe12} {frP : Mem 32 → Prop} {v1 v2 : Nat}
    (pc0 tgt : BitVec 32) (lo : Int64) (dst s1 s2 : Nat) (op : Nat → Nat → Nat)
    (hPc : st.pc = p384Pc64 pc0) (hCal : p384CalleeOfRf st.data.regs = cal)
    (hSpCal : cal.sp = spB) (hSpBAl : spB.toNat % 4 = 0)
    (hM : DblMem spB ws vals (P384RodataSep ⋆ frP) st.data.dmem)
    (hV1 : vals s1 = fe12OfNat v1) (hV2 : vals s2 = fe12OfNat v2)
    (hLt1 : v1 < p384) (hLt2 : v2 < p384)
    (hFn : ∀ {stC : MachineState 32} {raC : BitVec 32},
      stC.pc = p384Pc64 tgt → stC.data.regs.get .ra = raC → raC.toNat % 2 = 0 →
      stC.data.regs.get .sp = spB → spB.toNat % 4 = 0 →
      stC.data.regs.get .a0 = (spB + 12#32) + BitVec.ofNat 32 (48 * dst) →
      stC.data.regs.get .a1 = (spB + 12#32) + BitVec.ofNat 32 (48 * s1) →
      stC.data.regs.get .a2 = (spB + 12#32) + BitVec.ofNat 32 (48 * s2) →
      fe12Val (vals s1) < p384 → fe12Val (vals s2) < p384 →
      DblMem spB ws vals (P384RodataSep ⋆ frP) stC.data.dmem →
      ∃ n st1 ws', P384SafeSteps n stC st1 ∧ st1.pc = p384Pc64 raC ∧
        P384AbiPreserved stC.data.regs st1.data.regs ∧
        DblMem spB ws'
          (fe12Upd vals dst (fe12OfNat (op (fe12Val (vals s1)) (fe12Val (vals s2)))))
          (P384RodataSep ⋆ frP) st1.data.dmem)
    (hChk : p384CheckTrace [(pc0, 2, .ADDI .a0 .sp (.int64 (Int64.ofNat (12 + 48 * dst)))),
      (pc0 + 2#32, 2, .ADDI .a1 .sp (.int64 (Int64.ofNat (12 + 48 * s1)))),
      (pc0 + 4#32, 2, .ADDI .a2 .sp (.int64 (Int64.ofNat (12 + 48 * s2))))] := by decide +kernel)
    (hCallChk : p384CheckTrace [(pc0 + 6#32, 4, .AUIPC .ra (.int64 0)),
      (pc0 + 6#32 + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pc0 + 6#32 + ((0 : Int64).toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32)
        &&& ~~~1#32 = tgt := by decide)
    (hTgtAl : tgt.toNat % 2 = 0 := by decide)
    (hRaAl : (pc0 + 6#32 + 8#32).toNat % 2 = 0 := by decide) :
    ∃ n st1 ws', P384SafeSteps n st st1 ∧ st1.pc = p384Pc64 (pc0 + 14#32) ∧
      p384CalleeOfRf st1.data.regs = cal ∧
      DblMem spB ws' (fe12Upd vals dst (fe12OfNat (op v1 v2)))
        (P384RodataSep ⋆ frP) st1.data.dmem := by
  have h4 : pc0 + 2#32 + 2#32 = pc0 + 4#32 := (BitVec.add_assoc ..).trans rfl
  have h6 : pc0 + 4#32 + 2#32 = pc0 + 6#32 := (BitVec.add_assoc ..).trans rfl
  have h14 : pc0 + 6#32 + 8#32 = pc0 + 14#32 := (BitVec.add_assoc ..).trans rfl
  obtain ⟨stC, hC, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (pcCall := pc0 + 6#32) (target := tgt) (hi := 0) (lo := lo)
      (vA0 := st.data.regs.X2 + BitVec.ofNat 32 (12 + 48 * dst))
      (vA1 := st.data.regs.X2 + BitVec.ofNat 32 (12 + 48 * s1))
      (vA2 := st.data.regs.X2 + BitVec.ofNat 32 (12 + 48 * s2)) hChk hPc (by
        dsimp only [p384SymTrace, p384SymOp, p384SymAlu, p384CalleeOfSym, p384CalleeOfRf,
          Option.map]
        simp only [beq_self_eq_true, ↓reduceIte, CryptoRegsV2.get_set, p384Get_ofRegFile, ne_eq,
          reduceCtorEq, not_false_eq_true, false_and, and_self, RVal.eval, h4, h6, int64_nat_w32,
          RegFile.get])
      hCallChk hTgt hTgtAl
  have hSpCur : st.data.regs.X2 = spB := (congrArg P384Callee.sp hCal).trans hSpCal
  obtain ⟨_, st1, ws', hStep, hPc1, hAbi1, hM1⟩ :=
    hFn hPcC hRaC hRaAl ((hAbiC .sp rfl).trans hSpCur) hSpBAl
      (by
        rw [dblSlot_addr]
        simpa [hSpCur] using hA0)
      (by
        rw [dblSlot_addr]
        simpa [hSpCur] using hA1)
      (by
        rw [dblSlot_addr]
        simpa [hSpCur] using hA2)
      (by
        rw [hV1, fe12Val_of_p384 hLt1]
        exact hLt1)
      (by
        rw [hV2, fe12Val_of_p384 hLt2]
        exact hLt2)
      (hDmC ▸ hM)
  rw [hV1, hV2, fe12Val_of_p384 hLt1, fe12Val_of_p384 hLt2] at hM1
  exact ⟨_, st1, ws', hC.trans hStep, h14 ▸ hPc1,
    (p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi1)).trans hCal, hM1⟩

private theorem dbl_ext1_step {st : MachineState 32} {spB pP : BitVec 32} {cal : P384Callee}
    {x : Fe12} {ws : Nat → BitVec 32} {vals : Nat → Fe12} {frYZ : Mem 32 → Prop} {v : Nat}
    (pc0 tgt : BitVec 32) (lo : Int64) (dst src : Nat) (op : Nat → Nat → Nat)
    (hPc : st.pc = p384Pc64 pc0) (hCal : p384CalleeOfRf st.data.regs = cal)
    (hSpCal : cal.sp = spB) (hS0Cal : cal.s0 = pP) (hSpBAl : spB.toNat % 4 = 0)
    (hPAl : pP.toNat % 4 = 0) (hPXWrap : pP.toNat + 48 ≤ 2 ^ 32) (hXLt : fe12Val x < p384)
    (hM : DblMem spB ws vals (fe12Sep pP x ⋆ (P384RodataSep ⋆ frYZ)) st.data.dmem)
    (hVSrc : vals src = fe12OfNat v) (hLt : v < p384)
    (hFn : ∀ {stC : MachineState 32} {raC : BitVec 32},
      stC.pc = p384Pc64 tgt → stC.data.regs.get .ra = raC → raC.toNat % 2 = 0 →
      stC.data.regs.get .sp = spB → spB.toNat % 4 = 0 →
      stC.data.regs.get .a0 = (spB + 12#32) + BitVec.ofNat 32 (48 * dst) →
      stC.data.regs.get .a1 = pP →
      stC.data.regs.get .a2 = (spB + 12#32) + BitVec.ofNat 32 (48 * src) →
      pP.toNat % 4 = 0 → pP.toNat + 48 ≤ 2 ^ 32 → fe12Val x < p384 →
      fe12Val (vals src) < p384 →
      DblMem spB ws vals (fe12Sep pP x ⋆ (P384RodataSep ⋆ frYZ)) stC.data.dmem →
      ∃ n st1 ws', P384SafeSteps n stC st1 ∧ st1.pc = p384Pc64 raC ∧
        P384AbiPreserved stC.data.regs st1.data.regs ∧
        DblMem spB ws'
          (fe12Upd vals dst (fe12OfNat (op (fe12Val x) (fe12Val (vals src)))))
          (fe12Sep pP x ⋆ (P384RodataSep ⋆ frYZ)) st1.data.dmem)
    (hChk : p384CheckTrace [(pc0, 2, .ADDI .a0 .sp (.int64 (Int64.ofNat (12 + 48 * dst)))),
      (pc0 + 2#32, 2, .ADDI .a2 .sp (.int64 (Int64.ofNat (12 + 48 * src)))),
      (pc0 + 4#32, 2, .ADD .a1 .x0 .s0)] := by decide +kernel)
    (hCallChk : p384CheckTrace [(pc0 + 6#32, 4, .AUIPC .ra (.int64 0)),
      (pc0 + 6#32 + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pc0 + 6#32 + ((0 : Int64).toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32)
        &&& ~~~1#32 = tgt := by decide)
    (hTgtAl : tgt.toNat % 2 = 0 := by decide)
    (hRaAl : (pc0 + 6#32 + 8#32).toNat % 2 = 0 := by decide) :
    ∃ n st1 ws', P384SafeSteps n st st1 ∧ st1.pc = p384Pc64 (pc0 + 14#32) ∧
      p384CalleeOfRf st1.data.regs = cal ∧
      DblMem spB ws' (fe12Upd vals dst (fe12OfNat (op (fe12Val x) v)))
        (fe12Sep pP x ⋆ (P384RodataSep ⋆ frYZ)) st1.data.dmem := by
  have h4 : pc0 + 2#32 + 2#32 = pc0 + 4#32 := (BitVec.add_assoc ..).trans rfl
  have h6 : pc0 + 4#32 + 2#32 = pc0 + 6#32 := (BitVec.add_assoc ..).trans rfl
  have h14 : pc0 + 6#32 + 8#32 = pc0 + 14#32 := (BitVec.add_assoc ..).trans rfl
  obtain ⟨stC, hC, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (pcCall := pc0 + 6#32) (target := tgt) (hi := 0) (lo := lo)
      (vA0 := st.data.regs.X2 + BitVec.ofNat 32 (12 + 48 * dst))
      (vA1 := 0#32 + st.data.regs.X8)
      (vA2 := st.data.regs.X2 + BitVec.ofNat 32 (12 + 48 * src)) hChk hPc (by
        dsimp only [p384SymTrace, p384SymOp, p384SymAlu, p384CalleeOfSym, p384CalleeOfRf,
          Option.map]
        simp only [beq_self_eq_true, ↓reduceIte, CryptoRegsV2.get_set, p384Get_ofRegFile, ne_eq,
          reduceCtorEq, not_false_eq_true, false_and, and_self, RVal.eval, h4, h6, int64_nat_w32,
          RegFile.get])
      hCallChk hTgt hTgtAl
  have hSpCur : st.data.regs.X2 = spB := (congrArg P384Callee.sp hCal).trans hSpCal
  have hS0Cur : st.data.regs.X8 = pP := (congrArg P384Callee.s0 hCal).trans hS0Cal
  obtain ⟨_, st1, ws', hStep, hPc1, hAbi1, hM1⟩ :=
    hFn hPcC hRaC hRaAl ((hAbiC .sp rfl).trans hSpCur) hSpBAl
      (by
        rw [dblSlot_addr]
        simpa [hSpCur] using hA0)
      (by simpa [hS0Cur] using hA1)
      (by
        rw [dblSlot_addr]
        simpa [hSpCur] using hA2) hPAl hPXWrap hXLt
      (by
        rw [hVSrc, fe12Val_of_p384 hLt]
        exact hLt)
      (hDmC ▸ hM)
  rw [hVSrc, fe12Val_of_p384 hLt] at hM1
  exact ⟨_, st1, ws', hC.trans hStep, h14 ▸ hPc1,
    (p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi1)).trans hCal, hM1⟩

set_option hygiene false in
local macro "dbl_un " pc0:term "," tgt:term "," lo:term "," d:term "," s:term ","
    op:ident "," fn:ident "," lt:term : tactic =>
  `(tactic| (
    obtain ⟨_, st, ws, hS, hPc, hCal, hM⟩ := dbl_un_step $pc0 $tgt $lo $d $s $op
      hPc hCal rfl hSpBAl hM
      (by
        simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff]
        rfl) $lt (by refine $fn ?_ ?_ ?_ ?_ ?_ hArrAl hArrWrap <;> omega)
    have hSt := hSt.trans hS))

set_option hygiene false in
local macro "dbl_bin " pc0:term "," tgt:term "," lo:term "," d:term "," s1:term "," s2:term ","
    op:ident "," fn:ident "," l1:term "," l2:term : tactic =>
  `(tactic| (
    obtain ⟨_, st, ws, hS, hPc, hCal, hM⟩ := dbl_bin_step $pc0 $tgt $lo $d $s1 $s2 $op
      hPc hCal rfl hSpBAl hM
      (by
        simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff]
        rfl)
      (by
        simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff]
        rfl) $l1 $l2 (by refine $fn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hArrAl hArrWrap <;> omega)
    have hSt := hSt.trans hS))

set_option hygiene false in
local macro "dbl_ext1 " pc0:term "," tgt:term "," lo:term "," d:term "," s:term ","
    op:ident "," fn:ident "," lt:term : tactic =>
  `(tactic| (
    obtain ⟨_, st, ws, hS, hPc, hCal, hM⟩ := dbl_ext1_step $pc0 $tgt $lo $d $s $op
      hPc hCal rfl rfl hSpBAl hPAl hPXWrap hXLt hM
      (by
        simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff]
        rfl) $lt (by refine $fn ?_ ?_ ?_ ?_ ?_ hArrAl hArrWrap <;> omega)
    have hSt := hSt.trans hS))

/-! ## 2. Non-INF Body (`0x6009_0ecc..0x6009_0ffc`, 23 calls) -/

private theorem pt_double_body {st0 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP : BitVec 32}
    {oldX oldY oldZ x y z : Fe12} {ws0 : Nat → BitVec 32} {vals0 : Nat → Fe12}
    {restF : Mem 32 → Prop}
    (hPc0 : st0.pc = p384Pc64 0x60090ecc#32)
    (hCal0 : p384CalleeOfRf st0.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 224 ≤ spB.toNat)
    (hArrAl : (spB + 12#32).toNat % 4 = 0) (hArrWrap : (spB + 12#32).toNat + 48 * 17 ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hPYAl : (pP + 48#32).toNat % 4 = 0) (hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hPZAl : (pP + 96#32).toNat % 4 = 0) (hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hMem0 : st0.data.dmem =⋆ stackSep spB 56 ws0 ⋆
      (fe12Arr (spB + 12#32) 17 vals0 ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF))))) :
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
    ∃ n stF wsF valsF, P384SafeSteps n st0 stF ∧
      stF.pc = p384Pc64 0x60090ffc#32 ∧
      p384CalleeOfRf stF.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } ∧
      stF.data.dmem =⋆ stackSep spB 56 wsF ⋆
        (fe12Arr (spB + 12#32) 17 valsF ⋆
        (jacSep pOut (fe12OfNat x3) (fe12OfNat y3) (fe12OfNat z3) ⋆
        (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))) := by
  intro delta gamma beta t3 alpha beta2 beta4 beta8 x3 g2 g2_2 g2_4 g2_8 y3 z3
  let t1 := fpSub (fe12Val x) delta
  let t2 := fpAdd (fe12Val x) delta
  let t3_2 := fpAdd t3 t3
  let a2 := montSqr alpha
  let dBx := fpSub beta4 x3
  let prod := montMul alpha dBx
  let base := spB + 12#32
  let cal := { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut }
  let frOut := jacSep pOut oldX oldY oldZ ⋆ restF
  let frYZ := fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ frOut)
  let frP := jacSep pP x y z ⋆ frOut
  have hPXWrap : pP.toNat + 48 ≤ 2 ^ 32 := by omega
  have hOutYWrap : (pOut + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hOutZWrap : (pOut + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  -- Call 1: `delta = z^2`
  obtain ⟨stC, hC1, hPcC, hRaC, hA0, hA1, hAbiC, hDmC⟩ :=
    p384Pure_then_call2 (tr := [(0x60090ecc#32, 2, .ADDI .a0 .sp (.int64 12)),
      (0x60090ece#32, 2, .ADD .a1 .x0 .s1)]) (by decide +kernel) hPc0 (pcCall := 0x60090ed0#32)
      (target := PC_FE_SQR) (hi := 0) (lo := -1604)
      (vA0 := st0.data.regs.X2 + 12#32) (vA1 := 0#32 + st0.data.regs.X9) rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal0
  have hS1_0 : st0.data.regs.X9 = pP + 96#32 := congrArg P384Callee.s1 hCal0
  obtain ⟨_, st, ws, h1, hPc, hAbi1, hM⟩ :=
    arr_fe_sqr_ext (base := base) (nCal := 56) (n := 17) (dst := 0) (vals := vals0) (wsSp := ws0)
      (a := z) (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ frOut))
      (by omega) (by omega) (by omega) hArrWrap hPcC hRaC (by decide)
      ((hAbiC .sp rfl).trans hSp0) hSpBAl
      (by
        rw [dblSlot_addr]
        simpa [hSp0] using hA0) (by simpa [hS1_0] using hA1)
      hPZAl hPZWrap hZLt (by
          rw [hDmC]
          dsimp only [base, frOut]
          unfold jacSep at hMem0 ⊢
          fperm)
  rw [show fe12OfNat (montSqr (fe12Val z)) = fe12OfNat delta from rfl] at hM
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi1), hCal0]
  have hSt := hC1.trans h1
  -- Call 2: `gamma = y^2`
  obtain ⟨stC, hC2, hPcC, hRaC, hA0, hA1, hAbiC, hDmC⟩ :=
    p384Pure_then_call2 (tr := [(0x60090ed8#32, 2, .ADDI .a0 .sp (.int64 60)),
      (0x60090eda#32, 2, .ADD .a1 .x0 .s2)]) (by decide +kernel) hPc (pcCall := 0x60090edc#32)
      (target := PC_FE_SQR) (hi := 0) (lo := -1616)
      (vA0 := st.data.regs.X2 + 60#32) (vA1 := 0#32 + st.data.regs.X18) rfl
  have hSp1 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS2_1 : st.data.regs.X18 = pP + 48#32 := congrArg P384Callee.s2 hCal
  obtain ⟨_, st, ws, h2, hPc, hAbi2, hM⟩ :=
    arr_fe_sqr_ext (base := base) (nCal := 56) (n := 17) (dst := 1) (wsSp := ws)
      (a := y) (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ frOut))
      (by omega) (by omega) (by omega) hArrWrap hPcC hRaC (by decide)
      ((hAbiC .sp rfl).trans hSp1) hSpBAl
      (by
        rw [dblSlot_addr]
        simpa [hSp1] using hA0) (by simpa [hS2_1] using hA1)
      hPYAl hPYWrap hYLt (by
          rw [hDmC]
          fperm)
  rw [show fe12OfNat (montSqr (fe12Val y)) = fe12OfNat gamma from rfl] at hM
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi2), hCal]
  have hSt := hSt.trans (hC2.trans h2)
  rw [show (fe12Sep (pP + 48#32) y ⋆ (P384RodataSep ⋆ (fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆
    frOut)))) =
      (fe12Sep pP x ⋆ (P384RodataSep ⋆ frYZ)) by
        dsimp only [frYZ]
        sep_perm] at hM
  -- Calls 3..5: `beta, t1, t2`
  dbl_ext1 0x60090ee4#32, PC_FE_MUL, -1648, 2, 1, montMul, arr_fe_mul_ext1, (montSqr_lt _)
  dbl_ext1 0x60090ef2#32, PC_FE_SUB, -1634, 3, 0, fpSub, arr_fe_sub_ext1, (montSqr_lt _)
  dbl_ext1 0x60090f00#32, PC_FE_ADD, -1810, 4, 0, fpAdd, arr_fe_add_ext1, (montSqr_lt _)
  rw [show (fe12Sep pP x ⋆ (P384RodataSep ⋆ frYZ)) = (P384RodataSep ⋆ frP) by
    dsimp only [frP, frYZ]
    unfold jacSep
    sep_perm] at hM
  -- Calls 6..19: `t3, 2t3, alpha, beta2/4/8, alpha^2, x3, g2/2/4/8, beta4-x3, alpha*(beta4-x3)`
  dbl_bin 0x60090f0e#32, PC_FE_MUL, -1690, 5, 3, 4, montMul, arr_fe_mul_slot, (fpSub_lt _ _),
    (fpAdd_lt _ _)
  dbl_un 0x60090f1c#32, PC_FE_DBL, -1746, 16, 5, fpDbl, arr_fe_dbl_slot, (montMul_lt _ _)
  dbl_bin 0x60090f28#32, PC_FE_ADD, -1850, 6, 16, 5, fpAdd, arr_fe_add_slot, (fpAdd_lt _ _),
    (montMul_lt _ _)
  dbl_un 0x60090f36#32, PC_FE_DBL, -1772, 7, 2, fpDbl, arr_fe_dbl_slot, (montMul_lt _ _)
  dbl_un 0x60090f42#32, PC_FE_DBL, -1784, 8, 7, fpDbl, arr_fe_dbl_slot, (fpAdd_lt _ _)
  dbl_un 0x60090f4e#32, PC_FE_DBL, -1796, 9, 8, fpDbl, arr_fe_dbl_slot, (fpAdd_lt _ _)
  dbl_un 0x60090f5a#32, PC_FE_SQR, -1746, 16, 6, montSqr, arr_fe_sqr_slot, (fpAdd_lt _ _)
  dbl_bin 0x60090f66#32, PC_FE_SUB, -1750, 10, 16, 9, fpSub, arr_fe_sub_slot, (montSqr_lt _),
    (fpAdd_lt _ _)
  dbl_un 0x60090f74#32, PC_FE_SQR, -1772, 11, 1, montSqr, arr_fe_sqr_slot, (montSqr_lt _)
  dbl_un 0x60090f80#32, PC_FE_DBL, -1846, 12, 11, fpDbl, arr_fe_dbl_slot, (montSqr_lt _)
  dbl_un 0x60090f8c#32, PC_FE_DBL, -1858, 13, 12, fpDbl, arr_fe_dbl_slot, (fpAdd_lt _ _)
  dbl_un 0x60090f98#32, PC_FE_DBL, -1870, 14, 13, fpDbl, arr_fe_dbl_slot, (fpAdd_lt _ _)
  dbl_bin 0x60090fa4#32, PC_FE_SUB, -1812, 16, 8, 10, fpSub, arr_fe_sub_slot, (fpAdd_lt _ _),
    (fpSub_lt _ _)
  dbl_bin 0x60090fb2#32, PC_FE_MUL, -1854, 15, 6, 16, montMul, arr_fe_mul_slot, (fpAdd_lt _ _),
    (fpSub_lt _ _)
  -- Call 20: `y3 = slot 15 - slot 14` -> `pOut + 48`
  obtain ⟨stC, hC20, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x60090fc0#32, 4, .ADDI .a0 .s3 (.int64 48)),
      (0x60090fc4#32, 2, .ADDI .a1 .sp (.int64 732)),
      (0x60090fc6#32, 2, .ADDI .a2 .sp (.int64 684))]) (by decide +kernel) hPc
      (pcCall := 0x60090fc8#32) (target := PC_FE_SUB) (hi := 0) (lo := -1842)
      (vA0 := st.data.regs.X19 + 48#32) (vA1 := st.data.regs.X2 + 732#32)
      (vA2 := st.data.regs.X2 + 684#32) rfl
  have hSp19 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS3_19 : st.data.regs.X19 = pOut := congrArg P384Callee.s3 hCal
  obtain ⟨_, st, ws, h20, hPc, hAbi20, hM⟩ := by
    refine arr_fe_sub_to_out (base := base) (nCal := 56) (n := 17) (s1 := 15) (s2 := 14)
      (wsSp := ws) (old := oldY)
      (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆ (jacSep pP x y z ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap hOutYWrap
      hPcC hRaC (by decide) ((hAbiC .sp rfl).trans hSp19) hSpBAl
      (by simpa [hS3_19] using hA0) (by
        rw [dblSlot_addr]
        simpa [hSp19] using hA1)
      (by
        rw [dblSlot_addr]
        simpa [hSp19] using hA2) ?_ ?_
      (by
        rw [hDmC]
        dsimp only [frP, frOut] at hM
        unfold jacSep at hM ⊢
        fperm)
    · simp only [fe12Upd, eq_self, ↓reduceIte]
      rw [fe12Val_of_p384 (montMul_lt _ _)]
      exact montMul_lt _ _
    · simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff]
      rw [fe12Val_of_p384 (fpAdd_lt _ _)]
      exact fpAdd_lt _ _
  simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff] at hM
  rw [fe12Val_of_p384 (montMul_lt _ _), fe12Val_of_p384 (fpAdd_lt _ _)] at hM
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi20), hCal]
  have hSt := hSt.trans (hC20.trans h20)
  -- Call 21: `yz = y * z` -> `slot 16`
  obtain ⟨stC, hC21, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x60090fd0#32, 2, .ADDI .a0 .sp (.int64 780)),
      (0x60090fd2#32, 2, .ADD .a1 .x0 .s2), (0x60090fd4#32, 2, .ADD .a2 .x0 .s1)])
      (by decide +kernel) hPc (pcCall := 0x60090fd6#32) (target := PC_FE_MUL) (hi := 0) (lo :=
        -1884)
      (vA0 := st.data.regs.X2 + 780#32) (vA1 := 0#32 + st.data.regs.X18)
      (vA2 := 0#32 + st.data.regs.X9) rfl
  have hSp20 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS1_20 : st.data.regs.X9 = pP + 96#32 := congrArg P384Callee.s1 hCal
  have hS2_20 : st.data.regs.X18 = pP + 48#32 := congrArg P384Callee.s2 hCal
  obtain ⟨_, st, ws, h21, hPc, hAbi21, hM⟩ :=
    arr_fe_mul_ext12 (base := base) (nCal := 56) (n := 17) (dst := 16) (wsSp := ws)
      (a := y) (b := z) (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 48#32) _ ⋆
        (fe12Sep (pOut + 96#32) oldZ ⋆ (fe12Sep pP x ⋆ restF))))
      (by omega) (by omega) (by omega) hArrWrap hPcC hRaC (by decide)
      ((hAbiC .sp rfl).trans hSp20) hSpBAl
      (by
        rw [dblSlot_addr]
        simpa [hSp20] using hA0) (by simpa [hS2_20] using hA1)
      (by simpa [hS1_20] using hA2) hPYAl hPYWrap hPZAl hPZWrap hYLt hZLt
      (by
        rw [hDmC]
        unfold jacSep at hM
        fperm)
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi21), hCal]
  have hSt := hSt.trans (hC21.trans h21)
  -- Call 22: `z3 = 2 * yz` -> `pOut + 96`
  obtain ⟨stC, hC22, hPcC, hRaC, hA0, hA1, hAbiC, hDmC⟩ :=
    p384Pure_then_call2 (tr := [(0x60090fde#32, 4, .ADDI .a0 .s3 (.int64 96)),
      (0x60090fe2#32, 2, .ADDI .a1 .sp (.int64 780))]) (by decide +kernel) hPc
      (pcCall := 0x60090fe4#32) (target := PC_FE_DBL) (hi := 0) (lo := -1942)
      (vA0 := st.data.regs.X19 + 96#32) (vA1 := st.data.regs.X2 + 780#32) rfl
  have hSp21 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS3_21 : st.data.regs.X19 = pOut := congrArg P384Callee.s3 hCal
  obtain ⟨_, st, ws, h22, hPc, hAbi22, hM⟩ := by
    refine arr_fe_dbl_to_out (base := base) (nCal := 56) (n := 17) (src := 16) (wsSp := ws)
      (old := oldZ) (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 48#32) _ ⋆
        (jacSep pP x y z ⋆ restF)))
      (by omega) (by omega) (by omega) hArrAl hArrWrap hOutZWrap hPcC hRaC (by decide)
      ((hAbiC .sp rfl).trans hSp21) hSpBAl
      (by simpa [hS3_21] using hA0) (by
        rw [dblSlot_addr]
        simpa [hSp21] using hA1) ?_
      (by
        rw [hDmC]
        unfold jacSep
        fperm)
    simp only [fe12Upd, eq_self, ↓reduceIte]
    rw [fe12Val_of_p384 (montMul_lt _ _)]
    exact montMul_lt _ _
  simp only [fe12Upd, eq_self, ↓reduceIte, fe12Val_of_p384 (montMul_lt _ _)] at hM
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi22), hCal]
  have hSt := hSt.trans (hC22.trans h22)
  -- Call 23: `memcpy(pOut, slot 10, 48)` -> `x3`
  obtain ⟨stC, hC23, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x60090fec#32, 2, .ADDI .a1 .sp (.int64 492)),
      (0x60090fee#32, 4, .ADDI .a2 .x0 (.int64 48)), (0x60090ff2#32, 2, .ADD .a0 .x0 .s3)])
      (by decide +kernel) hPc (pcCall := 0x60090ff4#32) (target := PC_MEMCPY) (hi := 0) (lo := 110)
      (vA0 := 0#32 + st.data.regs.X19) (vA1 := st.data.regs.X2 + 492#32)
      (vA2 := 0#32 + 48#32) rfl
  have hSp22 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS3_22 : st.data.regs.X19 = pOut := congrArg P384Callee.s3 hCal
  obtain ⟨_, st, h23, hPc, hAbi23, hM⟩ :=
    arr_memcpy_to_out (base := base) (pOut := pOut) (n := 17) (src := 10) (old := oldX)
      (frame := stackSep spB 56 ws ⋆ (fe12Sep (pOut + 48#32) _ ⋆
        (fe12Sep (pOut + 96#32) _ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))))
      (by omega) hArrWrap (by omega) hPcC hRaC (by decide)
      (by simpa [hS3_22] using hA0) (by
        rw [dblSlot_addr]
        simpa [hSp22] using hA1)
      (by simpa using hA2) (by
        rw [hDmC]
        fperm)
  simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff] at hM
  exact ⟨_, st, ws, _, hSt.trans (hC23.trans h23), hPc,
    by rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi23), hCal],
    by
      unfold jacSep
      dsimp only [base] at hM
      unfold jacSep at hM
      fperm⟩

/-! ## 3. Shared INF Tail-Call & Epilogue Helpers -/

private theorem pt_double_inf_tail {st0 stI : MachineState 32}
    {ra sp pOut pP : BitVec 32} {oldX oldY oldZ x y z : Fe12}
    {wsCal wPad0 wSv : Nat → BitVec 32} {vals0 : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 1072 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s0) (hSv4 : wSv 4 = ra)
    (hPcI : stI.pc = p384Pc64 0x60090ea6#32) (hSpI : stI.data.regs.get .sp = sp - 848#32)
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
    ∃ n stF wsSp', P384SafeSteps n stI stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 268 wsSp' ⋆
        (jacSep pOut ZERO_FE ZERO_FE ZERO_FE ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))) := by
  let spB : BitVec 32 := sp - 848#32
  have hSpBToNat : spB.toNat = sp.toNat - 848 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 848 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd20 : (spB + 828#32) + 20#32 = sp := by
    rw [BitVec.add_assoc]
    exact BitVec.sub_add_cancel sp 848#32
  have hSvSub828 : (spB + 828#32) + (-828#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let frInf : Mem 32 → Prop :=
    stackSep spB 56 wsCal ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
    (fe12Arr (spB + 12#32) 17 vals0 ⋆
    (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))))
  let mI : P384Mem := { P384Mem.empty with r0 := .word (spB + 828#32) 5 wSv }
  let crI := ((CryptoRegsV2.ofRegFile stI.data.regs).set .sp
    (.ptr 0 (spB + 828#32) (-828#32))).set .s3 (.val pOut)
  have hMI : (⟨0x60090ea6#32, crI, mI⟩ : P384SymState).Matches frInf stI :=
    ⟨hPcI, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mI stI.data.regs)
      .sp (.ptr 0 (spB + 828#32) (-828#32)) rfl (by
          rw [hSpI]
          exact hSvSub828.symm))
      .s3 (.val pOut) trivial hS3I,
      p384Mem1_matches (bv32_word_valid_of_off (off := 207) (n := 5) (m := 212) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frInf, spB]
          fperm)⟩
  let cExp : P384Callee :=
    { p384CalleeOfRf stI.data.regs with
      sp := (spB + 828#32) + ((-828#32 : BitVec 32) + 848#32),
      s0 := wSv 3, s1 := wSv 2, s2 := wSv 1, s3 := wSv 0 }
  obtain ⟨_, wSv1, st1a, hP1, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint (tr := trDblInf) (by decide +kernel) hMI
      (fun r _ => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        p384CalleeOfSym r)) (wSv 4, 0#32 + pOut, 0#32 + 0#32, 0#32 + 144#32, cExp) rfl
  obtain ⟨st1, hTail, hPc1, hR1b, hDm1b⟩ := p384Step_tailcall_at 0x60090ec4#32 PC_MEMSET 0 436 hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCal1 : p384CalleeOfSym _ = cExp := congrArg (fun x => x.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_t1 hR1b),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1]
    dsimp only [cExp]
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
  obtain ⟨_, stF, hMs, hPcF, hRaF, _, hAbiMs, hMemF⟩ :=
    memset_jac_zero_spec (oldX := oldX) (oldY := oldY) (oldZ := oldZ)
      (frame := stackSep sp 268 wsSp' ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))) hPc1
      ((hR1b .ra (by decide)).trans ((hAg1 .ra).1.trans ((congrArg Prod.fst hOut1).trans hSv4)))
        hRaAl
      (by simpa using (hR1b .a0 (by decide)).trans ((hAg1 .a0).1.trans (congrArg (fun x =>
        x.2.1) hOut1)))
      (by simpa using (hR1b .a1 (by decide)).trans ((hAg1 .a1).1.trans (congrArg (fun x =>
        x.2.2.1) hOut1)))
      (by simpa using (hR1b .a2 (by decide)).trans ((hAg1 .a2).1.trans (congrArg (fun x =>
        x.2.2.2.1) hOut1)))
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
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s0) (hSv4 : wSv 4 = ra)
    (hPcE : stE.pc = p384Pc64 0x60090ffc#32)
    (hCalE : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 848#32, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 848#32) 56 wsCal ⋆
      ((P384Region.word (sp - 848#32) 3 wPad0).asSep ⋆
      (fe12Arr ((sp - 848#32) + 12#32) 17 valsE ⋆
      ((P384Region.word ((sp - 848#32) + 828#32) 5 wSv).asSep ⋆
      (jacSep pOut x3 y3 z3 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))))))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 268 wsSp' ⋆
        (jacSep pOut x3 y3 z3 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame))) := by
  let spB : BitVec 32 := sp - 848#32
  have hSpBToNat : spB.toNat = sp.toNat - 848 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 848 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd20 : (spB + 828#32) + 20#32 = sp := by
    rw [BitVec.add_assoc]
    exact BitVec.sub_add_cancel sp 848#32
  have hSvSub828 : (spB + 828#32) + (-828#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let frEpi : Mem 32 → Prop :=
    stackSep spB 56 wsCal ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
    (fe12Arr (spB + 12#32) 17 valsE ⋆
    (jacSep pOut x3 y3 z3 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))))
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 828#32) 5 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 828#32) (-828#32))
  have hSpE : stE.data.regs.get .sp = spB := congrArg P384Callee.sp hCalE
  have hME : (⟨0x60090ffc#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 828#32) (-828#32)) rfl (by
          rw [hSpE]
          exact hSvSub828.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 207) (n := 5) (m := 212) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frEpi, spB]
          fperm)⟩
  let cFExp : P384Callee :=
    { p384CalleeOfRf stE.data.regs with
      sp := (spB + 828#32) + ((-828#32 : BitVec 32) + 848#32),
      s0 := wSv 3, s1 := wSv 2, s2 := wSv 1, s3 := wSv 0 }
  obtain ⟨_, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint (tr := trDblEpi) (by decide +kernel) hME
      (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r)) (wSv 4, cFExp) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
    (hAgF .ra).1.trans ((congrArg Prod.fst hOutF).trans hSv4)
  have hAbiF : P384AbiPreserved st0.data.regs stF.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCalF : p384CalleeOfSym _ = cFExp := congrArg Prod.snd hOutF
    rw [p384CalleeOfRf_eq_of_agree hAgF, hCalF]
    dsimp only [cFExp]
    rw [hCalE, hSv0, hSv1, hSv2, hSv3,
      show ((-828#32 : BitVec 32) + 848#32) = 20#32 from rfl, hSvAdd20]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 56) (nPad := 3) (nSlots := 17) (nSave := 5)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSvF) (vals := valsE)
      (frame := jacSep pOut x3 y3 z3 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ frame)))
      (dmem := stF.data.dmem) (by omega)
      (by dsimp only [frEpi, spB] at hMemF ⊢
          rw [show BitVec.ofNat 32 (4 * (3 + 12 * 17 + 5)) = 848#32 from rfl,
            show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl,
            show BitVec.ofNat 32 (4 * (3 + 12 * 17)) = 828#32 from rfl]
          fperm)
  exact ⟨_, ⟨stF.data, p384Pc64 ra⟩, wsSp',
    hPF.trans (p384Step_ret_at 0x60091012#32 2 hPcF hRaF hRaAl), rfl, hRaF, hAbiF, hMerged⟩

/-! ## 4. Main Lifting Theorem: `pt_double_spec` (`0x6009_0e6c`, 1072 B = 268 words) -/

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
  have hSpBToNat : spB.toNat = sp.toNat - 848 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 848 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hArrAl : (spB + 12#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hArrWrap : (spB + 12#32).toNat + 48 * 17 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hPYAl : (pP + 48#32).toNat % 4 = 0 := bv32_add_align4 hPAl (by decide) (by omega)
  have hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hPZAl : (pP + 96#32).toNat % 4 = 0 := bv32_add_align4 hPAl (by decide) (by omega)
  have hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hSvAdd20 : (spB + 828#32) + 20#32 = sp := by
    rw [BitVec.add_assoc]
    exact BitVec.sub_add_cancel sp 848#32
  have hSvSub828 : (spB + 828#32) + (-828#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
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
        .sp (.ptr 0 (spB + 828#32) 20#32) rfl (by
            rw [hSp]
            exact hSvAdd20.symm))
      .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pP) trivial hA1,
      p384Mem1_matches (bv32_word_valid_of_off (off := 207) (n := 5) (m := 212) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frPro, vals0, wPad0, spB]
          fperm)⟩
  let c1Raw : P384Callee :=
    { c0 with
      sp := (spB + 828#32) + (-828#32 : BitVec 32),
      s0 := 0#32 + pP, s1 := pP + 96#32, s3 := 0#32 + pOut }
  obtain ⟨_, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint (tr := trDblPro) (by decide +kernel) hM0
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
    have hEq : p384CalleeOfSym _ = c1Raw := congrArg (fun q => q.2.2.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1b),
      p384CalleeOfRf_eq_of_agree hAg1, hEq]
    dsimp only [c1Raw]
    rw [hSvSub828]
    simp
  obtain ⟨_, st2, hIz1, hPc2, _, hA0_2, hAbi2, hMem2⟩ :=
    is_zero_spec (a := z)
      (frame := stackSep spB 56 wsSp ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
        (fe12Arr (spB + 12#32) 17 vals0 ⋆ ((P384Region.word (spB + 828#32) 5 wSv).asSep ⋆
        (jacSep pOut oldX oldY oldZ ⋆
        (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (P384RodataSep ⋆ frame))))))))
      hPc1 hRa1 (by decide)
      (by simpa using ((hR1b .a0 (by decide)).trans
        ((hAg1 .a0).1.trans (congrArg (fun q => q.2.2.2.2.2.1) hOut1))))
      hPZAl hPZWrap (by
          rw [hDm1b]
          dsimp only [frPro] at hMem1a
          unfold jacSep at hMem1a ⊢
          fperm)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s3 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2, hCal1]
  have hZeroFe : fe12OfNat 0 = ZERO_FE :=
    fe12Val_injective (by rw [fe12Val_ZERO, fe12Val_of_p384 p384_pos])
  have hBrZ := p384Step_bne_at 0x60090e94#32 2 .a0 .x0 18 hPc2
  have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_2, hX0_2] at hBrZ
  by_cases hZ0 : fe12Val z = 0
  · dsimp only
    rw [show ptDoubleMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ = JacPt.inf by
      unfold ptDoubleMont
      simp [hZ0]]
    simp only [JacPt.inf, hZeroFe]
    simp only [hZ0, ↓reduceIte, show (1#32 != 0#32) = true by decide] at hBrZ
    rw [show 0x60090e94#32 + (18 : Int64).toBitVec.setWidth 32 = 0x60090ea6#32 by decide] at hBrZ
    obtain ⟨_, stF, wsSp', hI, hPcF, hRaF, hAbiF, hMemF⟩ :=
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
    let c2yRaw : P384Callee := { p384CalleeOfRf st2.data.regs with s2 := st2.data.regs.X8 + 48#32 }
    obtain ⟨regs2y, st2ya, hP2y, hPc2ya, hR2y, hOut2y, hDm2y⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x60090e96#32, 4, .ADDI .s2 .s0 (.int64 48)),
        (0x60090e9a#32, 2, .ADD .a0 .x0 .s2)]) (by decide +kernel)
        (st0 := ⟨st2.data, p384Pc64 0x60090e96#32⟩) rfl
        (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
        (0#32 + (st2.data.regs.X8 + 48#32), c2yRaw) rfl
    obtain ⟨st2yc, hCallIz2, hPc2yc, hRa2yc, hR2yb, hDm2yb⟩ :=
      p384Step_call_at 0x60090e9c#32 PC_IS_ZERO 0 (-798) hPc2ya
    have hS0_2 : st2.data.regs.X8 = pP := congrArg P384Callee.s0 hCal2
    have hCal2y : p384CalleeOfRf st2yc.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
      rw [callee_eq_of_sym (p384AbiPreserved_of_ne_ra hR2yb) hR2y (congrArg Prod.snd hOut2y)]
      dsimp only [c2yRaw]
      rw [hCal2, hS0_2]
    obtain ⟨_, st3, hIz2, hPc3, _, hA0_3, hAbi3, hMem3⟩ :=
      is_zero_spec (a := y)
        (frame := stackSep spB 56 wsSp ⋆ ((P384Region.word spB 3 wPad0).asSep ⋆
          (fe12Arr (spB + 12#32) 17 vals0 ⋆ ((P384Region.word (spB + 828#32) 5 wSv).asSep ⋆
          (jacSep pOut oldX oldY oldZ ⋆
          (fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ (P384RodataSep ⋆ frame))))))))
        hPc2yc hRa2yc (by decide)
        (by simpa [hS0_2] using
          ((hR2yb .a0 (by decide)).trans ((hR2y .a0).trans (congrArg Prod.fst hOut2y))))
        hPYAl hPYWrap (by
            rw [hDm2yb, hDm2y]
            fperm)
    have hCal3 : p384CalleeOfRf st3.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pP + 96#32, s2 := pP + 48#32, s3 := pOut } := by
      rw [p384CalleeOfRf_eq_of_abi hAbi3, hCal2y]
    have hBrY := p384Step_beq_at 0x60090ea4#32 2 .a0 .x0 40 hPc3
    have hX0_3 : st3.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_3, hX0_3] at hBrY
    by_cases hY0 : fe12Val y = 0
    · dsimp only
      rw [show ptDoubleMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ = JacPt.inf by
        unfold ptDoubleMont
        simp [hY0]]
      simp only [JacPt.inf, hZeroFe]
      simp only [hY0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrY
      rw [show 0x60090ea4#32 + BitVec.ofNat 32 2 = 0x60090ea6#32 by decide] at hBrY
      obtain ⟨_, stF, wsSp', hI, hPcF, hRaF, hAbiF, hMemF⟩ :=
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
          hIz2).trans (hBrY.trans hI), hPcF, hRaF, hAbiF, hMemF⟩
    · simp only [hY0, ↓reduceIte, beq_self_eq_true] at hBrY
      rw [show 0x60090ea4#32 + (40 : Int64).toBitVec.setWidth 32 = 0x60090ecc#32 by decide] at hBrY
      let restB : Mem 32 → Prop :=
        (P384Region.word spB 3 wPad0).asSep ⋆ ((P384Region.word (spB + 828#32) 5 wSv).asSep ⋆ frame)
      obtain ⟨_, stC, wsC, valsC, hB, hPcC, hCalC, hMemC⟩ :=
        pt_double_body (st0 := ⟨st3.data, p384Pc64 0x60090ecc#32⟩) (c0 := c0)
          (spB := spB) (pOut := pOut) (pP := pP) (oldX := oldX) (oldY := oldY) (oldZ := oldZ)
          (x := x) (y := y) (z := z) (ws0 := wsSp) (vals0 := vals0) (restF := restB)
          rfl hCal3 hSpBAl
            (by omega) hArrAl hArrWrap hOutWrap hPAl hPWrap hPYAl hPYWrap hPZAl hPZWrap
          hXLt hYLt hZLt (by
              dsimp only [restB]
              unfold jacSep at hMem3 ⊢
              fperm)
      obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        pt_double_epilogue hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4
          hPcC hCalC (by
              dsimp only [restB] at hMemC
              fperm)
      dsimp only
      rw [show ptDoubleMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ = _ from by
        unfold ptDoubleMont
        simp [hZ0, hY0]
        rfl]
      exact ⟨_, stF, wsSp',
        (((((((hP1a.trans hCallIz1).trans hIz1).trans hBrZ).trans hP2y).trans hCallIz2).trans
          hIz2).trans hBrY).trans (hB.trans hE), hPcF, hRaF, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
