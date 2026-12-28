/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384MontPowProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384StepKit
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proofs for `fe_inv`, `sc_inv`, & `curve_rhs` (`P384InvRhsProof`)

Exact machine-code lifting directly over `P384SafeSteps`:
1. `fe_inv_spec` (`0x6009_0858`, 368 B = 92 words stack) — `toMont (fpInv (fromMont a))`!
2. `sc_inv_spec` (`0x6009_0ac6`, 368 B = 92 words stack) — `scToMont (scInv (scFromMont s))`!
3. `curve_rhs_spec` (`0x6009_0e02`, 384 B = 96 words stack) — exact `curveRhsMont x`!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Inversion Wrappers: `fe_inv` (`0x6009_0858`) & `sc_inv` (`0x6009_0ac6`) -/

private noncomputable abbrev trFeInv : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090858#32, 4, .LUI .a2 (.int64 0x60091)),
    (0x6009085c#32, 4, .ADDI .a2 .a2 (.int64 0x2d4)),
    (0x60090860#32, 4, .LUI .a3 (.int64 0x60091)),
    (0x60090864#32, 4, .ADDI .a3 .a3 (.int64 0x154)),
    (0x60090868#32, 4, .LUI .a5 (.int64 0x60091)),
    (0x6009086c#32, 4, .ADDI .a5 .a5 (.int64 0x1e4)),
    (0x60090870#32, 2, .ADDI .a4 .x0 (.int64 1)) ]

private noncomputable abbrev trScInv : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090ac6#32, 4, .LUI .a2 (.int64 0x60091)),
    (0x60090aca#32, 4, .ADDI .a2 .a2 (.int64 0x304)),
    (0x60090ace#32, 4, .LUI .a3 (.int64 0x60091)),
    (0x60090ad2#32, 4, .ADDI .a3 .a3 (.int64 0xa8)),
    (0x60090ad6#32, 4, .LUI .a4 (.int64 0xe88fe)),
    (0x60090ada#32, 4, .LUI .a5 (.int64 0x60091)),
    (0x60090ade#32, 4, .ADDI .a5 .a5 (.int64 0x334)),
    (0x60090ae2#32, 4, .ADDI .a4 .a4 (.int64 (-0x3bb))) ]

private theorem chk_feInv : p384CheckTrace trFeInv := by decide +kernel
private theorem chk_scInv : p384CheckTrace trScInv := by decide +kernel

private theorem abi_of_sym_tail {rf0 rf1a rf1 : RegFile 32} {regs1 : CryptoRegsV2}
    (hRegs1a : ∀ r, rf1a.get r = (regs1.get r).eval)
    (hRegs1b : ∀ r, r ≠ .t1 → rf1.get r = rf1a.get r)
    (hCal : p384CalleeOfSym regs1 = p384CalleeOfRf rf0) :
    P384AbiPreserved rf0 rf1 := by
  apply p384AbiPreserved_of_calleeEq
  rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_t1 hRegs1b)]
  unfold p384CalleeOfSym at hCal
  unfold p384CalleeOfRf
  rw [hRegs1a .sp, hRegs1a .gp, hRegs1a .tp, hRegs1a .s0, hRegs1a .s1, hRegs1a .s2,
      hRegs1a .s3, hRegs1a .s4, hRegs1a .s5, hRegs1a .s6, hRegs1a .s7, hRegs1a .s8,
      hRegs1a .s9, hRegs1a .s10, hRegs1a .s11]
  exact hCal

/-- Exact RV32IMAC lifting of `fe_inv(out, a)` (`0x6009_0858`, 368 B stack) computing
`toMont (fpInv (fromMont a))` via Fermat's Little Theorem `a^(p-2) mod p`. -/
theorem fe_inv_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_INV)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 368 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 92 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 92 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (toMont (fpInv (fromMont (fe12Val a))))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨regs1, st1a, hP1a, hPc1a, hRegs1a, hOut1a, hDmem1a⟩ :=
    p384Trace_pure_checkpoint chk_feInv hPc
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        (r.get .a3).eval, (r.get .a4).eval, (r.get .a5).eval, p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, RO_P_MINUS_2, RO_P,
        0#32 + 1#32, RO_R_MOD_P, p384CalleeOfRf st0.data.regs) rfl
  obtain ⟨st1, hTail, hPc1, hRegs1b, hDmem1b⟩ :=
    p384Step_tailcall_at 0x60090872#32 PC_MONT_POW 0 0x4ca hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs :=
    abi_of_sym_tail hRegs1a hRegs1b (congrArg (fun x => x.2.2.2.2.2.2.2) hOut1a)
  obtain ⟨roRest, hRo⟩ := rodata_pull_feInv
  have hMem1 : st1.data.dmem =⋆ stackSep sp 92 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep RO_P_MINUS_2 P_MINUS_2_FE ⋆
      (fe12Sep RO_P P_FE ⋆ (fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆ (roRest ⋆ frame)))))) := by
    rw [hDmem1b, hDmem1a]
    rw [hRo] at hMem
    fperm
  obtain ⟨nM, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    mont_pow_spec (mul := montMul) hPc1
      ((hRegs1b .ra (by decide)).trans
        ((hRegs1a .ra).trans ((congrArg Prod.fst hOut1a).trans hRa)))
      hRaAl ((hAbi1 .sp rfl).trans hSp) hSpAl hSpGe
      ((hRegs1b .a0 (by decide)).trans
        ((hRegs1a .a0).trans ((congrArg (fun x => x.2.1) hOut1a).trans hA0)))
      ((hRegs1b .a1 (by decide)).trans
        ((hRegs1a .a1).trans ((congrArg (fun x => x.2.2.1) hOut1a).trans hA1)))
      ((hRegs1b .a2 (by decide)).trans
        ((hRegs1a .a2).trans (congrArg (fun x => x.2.2.2.1) hOut1a)))
      ((hRegs1b .a3 (by decide)).trans
        ((hRegs1a .a3).trans (congrArg (fun x => x.2.2.2.2.1) hOut1a)))
      (by
        simpa using (hRegs1b .a4 (by decide)).trans
          ((hRegs1a .a4).trans (congrArg (fun x => x.2.2.2.2.2.1) hOut1a)))
      ((hRegs1b .a5 (by decide)).trans
        ((hRegs1a .a5).trans (congrArg (fun x => x.2.2.2.2.2.2.1) hOut1a)))
      hOutWrap hAAl hAWrap (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [fe12Val_P]; exact p384_p0inv)
      (by rw [fe12Val_P]; exact hALt)
      (by rw [fe12Val_P, fe12Val_R_MOD_P]; decide)
      (fun x y hx hy => by
        rw [fe12Val_P] at hx hy ⊢
        exact ⟨ciosMontMul_p384 hx hy, montMul_lt x y⟩)
      hMem1
  rw [fe12Val_P_MINUS_2, fe12Val_R_MOD_P, montPowSpec_feInv hALt] at hMem2
  exact ⟨_, st2, wsSp', (hP1a.trans hTail).trans hM, hPc2, hRa2, hAbi1.trans hAbi2,
    by rw [hRo]; fperm⟩

/-- Exact RV32IMAC lifting of `sc_inv(out, a)` (`0x6009_0ac6`, 368 B stack) computing
`scToMont (scInv (scFromMont a))` via Fermat's Little Theorem `a^(n-2) mod n`. -/
theorem sc_inv_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_SC_INV)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 368 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < n384)
    (hMem : st0.data.dmem =⋆ stackSep sp 92 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 92 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (scToMont (scInv (scFromMont (fe12Val a))))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨regs1, st1a, hP1a, hPc1a, hRegs1a, hOut1a, hDmem1a⟩ :=
    p384Trace_pure_checkpoint chk_scInv hPc
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        (r.get .a3).eval, (r.get .a4).eval, (r.get .a5).eval, p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, RO_N_MINUS_2, RO_N,
        0xe88fdc45#32, RO_R_MOD_N, p384CalleeOfRf st0.data.regs) rfl
  obtain ⟨st1, hTail, hPc1, hRegs1b, hDmem1b⟩ :=
    p384Step_tailcall_at 0x60090ae6#32 PC_MONT_POW 0 0x256 hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs :=
    abi_of_sym_tail hRegs1a hRegs1b (congrArg (fun x => x.2.2.2.2.2.2.2) hOut1a)
  obtain ⟨roRest, hRo⟩ := rodata_pull_scInv
  have hMem1 : st1.data.dmem =⋆ stackSep sp 92 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep RO_N_MINUS_2 N_MINUS_2_FE ⋆
      (fe12Sep RO_N N_FE ⋆ (fe12Sep RO_R_MOD_N R_MOD_N_FE ⋆ (roRest ⋆ frame)))))) := by
    rw [hDmem1b, hDmem1a]
    rw [hRo] at hMem
    fperm
  obtain ⟨nM, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    mont_pow_spec (mul := scMontMul) hPc1
      ((hRegs1b .ra (by decide)).trans
        ((hRegs1a .ra).trans ((congrArg Prod.fst hOut1a).trans hRa)))
      hRaAl ((hAbi1 .sp rfl).trans hSp) hSpAl hSpGe
      ((hRegs1b .a0 (by decide)).trans
        ((hRegs1a .a0).trans ((congrArg (fun x => x.2.1) hOut1a).trans hA0)))
      ((hRegs1b .a1 (by decide)).trans
        ((hRegs1a .a1).trans ((congrArg (fun x => x.2.2.1) hOut1a).trans hA1)))
      ((hRegs1b .a2 (by decide)).trans
        ((hRegs1a .a2).trans (congrArg (fun x => x.2.2.2.1) hOut1a)))
      ((hRegs1b .a3 (by decide)).trans
        ((hRegs1a .a3).trans (congrArg (fun x => x.2.2.2.2.1) hOut1a)))
      ((hRegs1b .a4 (by decide)).trans
        ((hRegs1a .a4).trans (congrArg (fun x => x.2.2.2.2.2.1) hOut1a)))
      ((hRegs1b .a5 (by decide)).trans
        ((hRegs1a .a5).trans (congrArg (fun x => x.2.2.2.2.2.2.1) hOut1a)))
      hOutWrap hAAl hAWrap (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [fe12Val_N]; exact n384_n0inv)
      (by rw [fe12Val_N]; exact hALt)
      (by rw [fe12Val_N, fe12Val_R_MOD_N]; decide)
      (fun x y hx hy => by
        rw [fe12Val_N] at hx hy ⊢
        exact ⟨ciosMontMul_n384 hx hy, Nat.mod_lt _ n384_pos⟩)
      hMem1
  rw [fe12Val_N_MINUS_2, fe12Val_R_MOD_N, montPowSpec_scInv hALt] at hMem2
  exact ⟨_, st2, wsSp', (hP1a.trans hTail).trans hM, hPc2, hRa2, hAbi1.trans hAbi2,
    by rw [hRo]; fperm⟩

/-! ## 2. `curve_rhs` (`0x6009_0e02`, 384 B = 96 words stack) -/

private noncomputable abbrev trRhsPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e02#32, 2, .ADDI .sp .sp (.int64 (-0xa0))),
    (0x60090e04#32, 2, .SW .ra ⟨.sp, .int64 0x9c⟩),
    (0x60090e06#32, 2, .SW .s0 ⟨.sp, .int64 0x98⟩),
    (0x60090e08#32, 2, .SW .s1 ⟨.sp, .int64 0x94⟩),
    (0x60090e0a#32, 2, .ADD .s0 .x0 .a1),
    (0x60090e0c#32, 2, .ADD .s1 .x0 .a0),
    (0x60090e0e#32, 2, .ADDI .a0 .sp (.int64 0x64)) ]

private noncomputable abbrev trRhs2 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e18#32, 2, .ADDI .a0 .sp (.int64 4)),
    (0x60090e1a#32, 2, .ADDI .a1 .sp (.int64 0x64)),
    (0x60090e1c#32, 2, .ADD .a2 .x0 .s0) ]

private noncomputable abbrev trRhs3 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e26#32, 2, .ADDI .a0 .sp (.int64 0x64)),
    (0x60090e28#32, 2, .ADD .a1 .x0 .s0) ]

private noncomputable abbrev trRhs4 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e32#32, 2, .ADDI .a0 .sp (.int64 0x34)),
    (0x60090e34#32, 2, .ADDI .a1 .sp (.int64 0x64)),
    (0x60090e36#32, 2, .ADD .a2 .x0 .s0) ]

private noncomputable abbrev trRhs5 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e40#32, 2, .ADDI .a0 .sp (.int64 0x64)),
    (0x60090e42#32, 2, .ADDI .a1 .sp (.int64 4)),
    (0x60090e44#32, 2, .ADDI .a2 .sp (.int64 0x34)) ]

private noncomputable abbrev trRhs6 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e4e#32, 4, .LUI .a2 (.int64 0x60091)),
    (0x60090e52#32, 4, .ADDI .a2 .a2 (.int64 0x364)),
    (0x60090e56#32, 2, .ADDI .a1 .sp (.int64 0x64)),
    (0x60090e58#32, 2, .ADD .a0 .x0 .s1) ]

private noncomputable abbrev trRhsEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090e62#32, 2, .LW .ra ⟨.sp, .int64 0x9c⟩),
    (0x60090e64#32, 2, .LW .s0 ⟨.sp, .int64 0x98⟩),
    (0x60090e66#32, 2, .LW .s1 ⟨.sp, .int64 0x94⟩),
    (0x60090e68#32, 2, .ADDI .sp .sp (.int64 0xa0)) ]

private theorem chk_rhsPro : p384CheckTrace trRhsPro := by decide +kernel
private theorem chk_rhs2 : p384CheckTrace trRhs2 := by decide +kernel
private theorem chk_rhs3 : p384CheckTrace trRhs3 := by decide +kernel
private theorem chk_rhs4 : p384CheckTrace trRhs4 := by decide +kernel
private theorem chk_rhs5 : p384CheckTrace trRhs5 := by decide +kernel
private theorem chk_rhs6 : p384CheckTrace trRhs6 := by decide +kernel
private theorem chk_rhsEpi : p384CheckTrace trRhsEpi := by decide +kernel

/-- Exact RV32IMAC lifting of `curve_rhs(out, x)` (`0x6009_0e02`, 384 B = 96 words stack)
computing `x^3 - 3x + b (mod p384)` in Montgomery domain (`curveRhsMont`). -/
theorem curve_rhs_spec {st0 : MachineState 32} {ra sp pOut pX : BitVec 32}
    {old x : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_CURVE_RHS)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 384 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pX)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hXAl : pX.toNat % 4 = 0) (hXWrap : pX.toNat + 48 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 96 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 96 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (curveRhsMont (fe12Val x))) ⋆
        (fe12Sep pX x ⋆ (P384RodataSep ⋆ frame))) := by
  let spB : BitVec 32 := sp - 160#32
  have hSpB : spB + 160#32 = sp := BitVec.sub_add_cancel sp 160#32
  have hSpBToNat : spB.toNat = sp.toNat - 160 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 160 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrAl : (spB + 4#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hArrWrap : (spB + 4#32).toNat + 48 * 3 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd12 : (spB + 148#32) + 12#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub148 : (spB + 148#32) + (-148#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  have hSvSub48 : (spB + 148#32) + (-48#32 : BitVec 32) = spB + 100#32 := by
    rw [BitVec.add_assoc]; rfl
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit := frameFe12Arr_split sp 56 1 3 3 wsSp (by omega)
  dsimp only at hSpSplit
  rw [show (56 + (1 + 12 * 3 + 3)) = 96 from rfl,
    show BitVec.ofNat 32 (4 * (1 + 12 * 3 + 3)) = 160#32 from rfl,
    show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
    show BitVec.ofNat 32 (4 * (1 + 12 * 3)) = 148#32 from rfl] at hSpSplit
  rw [hSpSplit] at hMem
  let vals0 : Nat → Fe12 := fun j => wordsToFe12 (fun i => wsSp (56 + 1 + 12 * j + i))
  -- Prologue + Call 1: `fe_sqr(sp+0x64, pX)`
  let frPro : Mem 32 → Prop :=
    stackSep spB 56 wsSp ⋆ ((P384Region.word spB 1 (fun i => wsSp (56 + i))).asSep ⋆
    (fe12Arr (spB + 4#32) 3 vals0 ⋆
    (fe12Sep pOut old ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ frame)))))
  let m0 : P384Mem :=
    { P384Mem.empty with r0 := .word (spB + 148#32) 3 (fun i => wsSp (56 + 1 + 12 * 3 + i)) }
  let cr0 := (((CryptoRegsV2.ofRegFile st0.data.regs).set .sp
    (.ptr 0 (spB + 148#32) 12#32)).set .ra (.val ra)).set .a0 (.val pOut)
  let cr0' := cr0.set .a1 (.val pX)
  have hM0 : (⟨PC_CURVE_RHS, cr0', m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
      (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 148#32) 12#32) rfl (by rw [hSp]; exact hSvAdd12.symm))
      .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pX) trivial hA1,
      p384Mem1_matches (bv32_word_valid_of_off (off := 37) (n := 3) (m := 40) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frPro, vals0, spB]; fperm)⟩
  let spM148 : BitVec 32 := (spB + 148#32) + (-148#32 : BitVec 32)
  let spM48 : BitVec 32 := (spB + 148#32) + (-48#32 : BitVec 32)
  let c1Raw : P384Callee := { c0 with sp := spM148, s0 := 0#32 + pX, s1 := 0#32 + pOut }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_rhsPro hM0
      (fun regs w =>
        (w 0, w 1, w 2, (regs.get .a0).eval, (regs.get .a1).eval, p384CalleeOfSym regs))
      (c0.s1, c0.s0, ra, spM48, pX, c1Raw) rfl
  have hSv0 : wSv 0 = c0.s1 := congrArg Prod.fst hOut1
  have hSv1 : wSv 1 = c0.s0 := congrArg (fun x => x.2.1) hOut1
  have hSv2 : wSv 2 = ra := congrArg (fun x => x.2.2.1) hOut1
  obtain ⟨st1, hCall1, hPc1, hRa1, hR1b, hDm1b⟩ :=
    p384Step_call_at 0x60090e10#32 PC_FE_SQR 0 (-0x584) hPc1a
  have hCal1 : p384CalleeOfRf st1.data.regs = { c0 with sp := spB, s0 := pX, s1 := pOut } := by
    have hCal1Eq : p384CalleeOfSym regs1 = c1Raw := congrArg (fun x => x.2.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1b),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1Eq]
    dsimp only [c1Raw, spM148]
    rw [hSvSub148]
    simp
  -- Call 1: `fe_sqr(slot 2, pX)`
  have hS0Addr : spB + 4#32 + BitVec.ofNat 32 (48 * 0) = spB + 4#32 := by simp
  have hS1Addr : spB + 4#32 + BitVec.ofNat 32 (48 * 1) = spB + 52#32 := by
    rw [BitVec.add_assoc]; rfl
  have hS2Addr : spB + 4#32 + BitVec.ofNat 32 (48 * 2) = spB + 100#32 := by
    rw [BitVec.add_assoc]; rfl
  let restF : Mem 32 → Prop :=
    (P384Region.word spB 1 (fun i => wsSp (56 + i))).asSep ⋆
    ((P384Region.word (spB + 148#32) 3 wSv).asSep ⋆ (fe12Sep pOut old ⋆ frame))
  obtain ⟨r1, hOp1, hCl1⟩ :=
    fe12Arr_open1 (base := spB + 4#32) (n := 3) (j := 2) (vals := vals0) (by omega)
  rw [hS2Addr] at hOp1 hCl1
  have hSp1 : st1.data.regs.get .sp = spB := congrArg P384Callee.sp hCal1
  obtain ⟨n1, st2, ws1, h1, hPc2, _, hAbi2, hMem2⟩ :=
    fe_sqr_spec (wsSp := wsSp) (old := vals0 2) (a := x) (frame := r1 ⋆ restF)
      hPc1 hRa1 (by decide) hSp1 hSpBAl (by omega)
      ((hR1b .a0 (by decide)).trans ((hAg1 .a0).1.trans
        ((congrArg (fun x => x.2.2.2.1) hOut1).trans hSvSub48)))
      ((hR1b .a1 (by decide)).trans ((hAg1 .a1).1.trans (congrArg (fun x => x.2.2.2.2.1) hOut1)))
      (by rw [← hS2Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega)) hXAl hXWrap hXLt
      (by rw [hDm1b]; dsimp only [frPro, restF] at hMem1a ⊢; rw [hOp1] at hMem1a; fperm)
  let x2Fe : Fe12 := fe12OfNat (montSqr (fe12Val x))
  have hx2Val : fe12Val x2Fe = montSqr (fe12Val x) :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montSqr_lt _) p384_lt_R384)
  let vals1 := fe12Upd vals0 2 x2Fe
  have hMem2' : st2.data.dmem =⋆ stackSep spB 56 ws1 ⋆
      (fe12Arr (spB + 4#32) 3 vals1 ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ restF))) := by
    rw [← hCl1 x2Fe]; dsimp only [restF]; fperm
  have hCal2 : p384CalleeOfRf st2.data.regs = { c0 with sp := spB, s0 := pX, s1 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2, hCal1]
  -- Call 2: `fe_mul(slot 0, slot 2, pX)`
  obtain ⟨st2c, hC2a, hPc2c, hRa2c, hA0_2, hA1_2, hA2_2, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call3 chk_rhs2 hPc2 (pcCall := 0x60090e1e#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -0x5a4)
      (vA0 := st2.data.regs.X2 + 4#32) (vA1 := st2.data.regs.X2 + 100#32)
      (vA2 := 0#32 + st2.data.regs.X8) rfl
  obtain ⟨r2, hOp2, hCl2⟩ :=
    fe12Arr_open2 (base := spB + 4#32) (n := 3) (dst := 0) (src := 2) (vals := vals1)
      (by omega) (by omega) (by omega)
  rw [hS0Addr, hS2Addr] at hOp2 hCl2
  have hv1_2 : vals1 2 = x2Fe := by simp [vals1]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  have hS0_2 : st2.data.regs.X8 = pX := congrArg P384Callee.s0 hCal2
  obtain ⟨n2, st3, ws2, h2, hPc3, _, hAbi3, hMem3⟩ :=
    fe_mul_spec (wsSp := ws1) (old := vals1 0) (a := vals1 2) (b := x) (frame := r2 ⋆ restF)
      hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl (by omega)
      (by simpa [hSp2] using hA0_2) (by simpa [hSp2] using hA1_2) (by simpa [hS0_2] using hA2_2)
      (by rw [← hS0Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by rw [← hS2Addr]; exact fe12Arr_slot_align hArrAl hArrWrap (by omega))
      (by rw [← hS2Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega))
      hXAl hXWrap (by rw [hv1_2, hx2Val]; exact montSqr_lt _) hXLt
      (by rw [hDm2c]; rw [hOp2] at hMem2'; fperm)
  rw [hv1_2, hx2Val] at hMem3
  let x3Fe : Fe12 := fe12OfNat (montMul (montSqr (fe12Val x)) (fe12Val x))
  have hx3Val : fe12Val x3Fe = montMul (montSqr (fe12Val x)) (fe12Val x) :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montMul_lt _ _) p384_lt_R384)
  let vals2 := fe12Upd vals1 0 x3Fe
  have hMem3' : st3.data.dmem =⋆ stackSep spB 56 ws2 ⋆
      (fe12Arr (spB + 4#32) 3 vals2 ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ restF))) := by
    rw [← hCl2 x3Fe]; fperm
  have hCal3 : p384CalleeOfRf st3.data.regs = { c0 with sp := spB, s0 := pX, s1 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 3: `fe_dbl(slot 2, pX)` (uses 48 of the 56 callee words)
  obtain ⟨st3c, hC3a, hPc3c, hRa3c, hA0_3, hA1_3, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call2 chk_rhs3 hPc3 (pcCall := 0x60090e2a#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -0x5dc)
      (vA0 := st3.data.regs.X2 + 100#32) (vA1 := 0#32 + st3.data.regs.X8) rfl
  obtain ⟨r3, hOp3, hCl3⟩ :=
    fe12Arr_open1 (base := spB + 4#32) (n := 3) (j := 2) (vals := vals2) (by omega)
  rw [hS2Addr] at hOp3 hCl3
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  have hS0_3 : st3.data.regs.X8 = pX := congrArg P384Callee.s0 hCal3
  have hStkSp3 : stackSep spB 56 ws2 =
      stackSep (spB - 192#32) 8 ws2 ⋆ stackSep spB 48 (fun i => ws2 (8 + i)) := by
    have h := stackSep_split spB 8 48 ws2 (by omega)
    have h48 : stackSep spB 48 (fun i => ws2 (8 + i)) =
        (P384Region.word (spB - 192#32) 48 (fun i => ws2 (8 + i))).asSep := rfl
    simpa [show BitVec.ofNat 32 (4 * 48) = 192#32 from rfl, h48] using h
  obtain ⟨n3, st4, ws3a, h3, hPc4, _, hAbi4, hMem4⟩ :=
    fe_dbl_spec (wsSp := fun i => ws2 (8 + i)) (old := vals2 2) (a := x)
      (frame := stackSep (spB - 192#32) 8 ws2 ⋆ (r3 ⋆ restF))
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl (by omega)
      (by simpa [hSp3] using hA0_3) (by simpa [hS0_3] using hA1_3)
      (by rw [← hS2Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega)) hXAl hXWrap hXLt
      (by rw [hDm3c]; rw [hStkSp3, hOp3] at hMem3'; fperm)
  let twoXFe : Fe12 := fe12OfNat (fpAdd (fe12Val x) (fe12Val x))
  have hTwoXVal : fe12Val twoXFe = fpAdd (fe12Val x) (fe12Val x) :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (fpAdd_lt _ _) p384_lt_R384)
  let vals3 := fe12Upd vals2 2 twoXFe
  obtain ⟨ws3, hMem4'⟩ := stackSep_merge_exists (sp := spB) (nCal := 8) (nFrame := 48) (by omega)
    (dmem := st4.data.dmem)
    (frame := fe12Arr (spB + 4#32) 3 vals3 ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ restF)))
    (by
      have h48 : (P384Region.word (spB - BitVec.ofNat 32 (4 * 48)) 48 ws3a).asSep =
          stackSep spB 48 ws3a := rfl
      rw [h48, ← hCl3 twoXFe]
      fperm)
  have hCal4 : p384CalleeOfRf st4.data.regs = { c0 with sp := spB, s0 := pX, s1 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Call 4: `fe_add(slot 1, slot 2, pX)`
  obtain ⟨st4c, hC4a, hPc4c, hRa4c, hA0_4, hA1_4, hA2_4, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call3 chk_rhs4 hPc4 (pcCall := 0x60090e38#32) (target := PC_FE_ADD)
      (hi := 0) (lo := -0x644)
      (vA0 := st4.data.regs.X2 + 52#32) (vA1 := st4.data.regs.X2 + 100#32)
      (vA2 := 0#32 + st4.data.regs.X8) rfl
  obtain ⟨r4, hOp4, hCl4⟩ :=
    fe12Arr_open2 (base := spB + 4#32) (n := 3) (dst := 1) (src := 2) (vals := vals3)
      (by omega) (by omega) (by omega)
  rw [hS1Addr, hS2Addr] at hOp4 hCl4
  have hv3_2 : vals3 2 = twoXFe := by simp [vals3]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  have hS0_4 : st4.data.regs.X8 = pX := congrArg P384Callee.s0 hCal4
  have hStkSp4 : stackSep spB 56 ws3 =
      stackSep (spB - 192#32) 8 ws3 ⋆ stackSep spB 48 (fun i => ws3 (8 + i)) := by
    have h := stackSep_split spB 8 48 ws3 (by omega)
    have h48 : stackSep spB 48 (fun i => ws3 (8 + i)) =
        (P384Region.word (spB - 192#32) 48 (fun i => ws3 (8 + i))).asSep := rfl
    simpa [show BitVec.ofNat 32 (4 * 48) = 192#32 from rfl, h48] using h
  obtain ⟨n4, st5, ws4a, h4, hPc5, _, hAbi5, hMem5⟩ :=
    fe_add_spec (wsSp := fun i => ws3 (8 + i)) (old := vals3 1) (a := vals3 2) (b := x)
      (frame := stackSep (spB - 192#32) 8 ws3 ⋆ (r4 ⋆ restF))
      hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl (by omega)
      (by simpa [hSp4] using hA0_4) (by simpa [hSp4] using hA1_4) (by simpa [hS0_4] using hA2_4)
      (by rw [← hS1Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by rw [← hS2Addr]; exact fe12Arr_slot_align hArrAl hArrWrap (by omega))
      (by rw [← hS2Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega))
      hXAl hXWrap (by rw [hv3_2, hTwoXVal]; exact fpAdd_lt _ _) hXLt
      (by rw [hDm4c]; rw [hStkSp4, hOp4] at hMem4'; fperm)
  rw [hv3_2, hTwoXVal] at hMem5
  let threeXFe : Fe12 := fe12OfNat (fpAdd (fpAdd (fe12Val x) (fe12Val x)) (fe12Val x))
  have hThreeXVal : fe12Val threeXFe = fpAdd (fpAdd (fe12Val x) (fe12Val x)) (fe12Val x) :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (fpAdd_lt _ _) p384_lt_R384)
  let vals4 := fe12Upd vals3 1 threeXFe
  obtain ⟨ws4, hMem5'⟩ := stackSep_merge_exists (sp := spB) (nCal := 8) (nFrame := 48) (by omega)
    (dmem := st5.data.dmem)
    (frame := fe12Arr (spB + 4#32) 3 vals4 ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ restF)))
    (by
      have h48 : (P384Region.word (spB - BitVec.ofNat 32 (4 * 48)) 48 ws4a).asSep =
          stackSep spB 48 ws4a := rfl
      rw [h48, ← hCl4 threeXFe]
      fperm)
  have hCal5 : p384CalleeOfRf st5.data.regs = { c0 with sp := spB, s0 := pX, s1 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  -- Call 5: `fe_sub(slot 2, slot 0, slot 1)`
  obtain ⟨st5c, hC5a, hPc5c, hRa5c, hA0_5, hA1_5, hA2_5, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call3 chk_rhs5 hPc5 (pcCall := 0x60090e46#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -0x5b0)
      (vA0 := st5.data.regs.X2 + 100#32) (vA1 := st5.data.regs.X2 + 4#32)
      (vA2 := st5.data.regs.X2 + 52#32) rfl
  obtain ⟨r5, hOp5, hCl5⟩ :=
    fe12Arr_open3 (base := spB + 4#32) (n := 3) (dst := 2) (s1 := 0) (s2 := 1) (vals := vals4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hS2Addr, hS0Addr, hS1Addr] at hOp5 hCl5
  have hv4_0 : vals4 0 = x3Fe := by simp [vals4, vals3, vals2, fe12Upd]
  have hv4_1 : vals4 1 = threeXFe := by simp [vals4]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  have hStkSp5 : stackSep spB 56 ws4 =
      stackSep (spB - 192#32) 8 ws4 ⋆ stackSep spB 48 (fun i => ws4 (8 + i)) := by
    have h := stackSep_split spB 8 48 ws4 (by omega)
    have h48 : stackSep spB 48 (fun i => ws4 (8 + i)) =
        (P384Region.word (spB - 192#32) 48 (fun i => ws4 (8 + i))).asSep := rfl
    simpa [show BitVec.ofNat 32 (4 * 48) = 192#32 from rfl, h48] using h
  obtain ⟨n5, st6, ws5a, h5, hPc6, _, hAbi6, hMem6⟩ :=
    fe_sub_spec (wsSp := fun i => ws4 (8 + i)) (old := vals4 2) (a := vals4 0) (b := vals4 1)
      (frame := stackSep (spB - 192#32) 8 ws4 ⋆ (r5 ⋆ (fe12Sep pX x ⋆ restF)))
      hPc5c hRa5c (by decide) ((hAbi5c .sp rfl).trans hSp5) hSpBAl (by omega)
      (by simpa [hSp5] using hA0_5) (by simpa [hSp5] using hA1_5) (by simpa [hSp5] using hA2_5)
      (by rw [← hS2Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by rw [← hS0Addr]; exact fe12Arr_slot_align hArrAl hArrWrap (by omega))
      (by rw [← hS0Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by rw [← hS1Addr]; exact fe12Arr_slot_align hArrAl hArrWrap (by omega))
      (by rw [← hS1Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by rw [hv4_0, hx3Val]; exact montMul_lt _ _)
      (by rw [hv4_1, hThreeXVal]; exact fpAdd_lt _ _)
      (by rw [hDm5c]; rw [hStkSp5, hOp5] at hMem5'; fperm)
  rw [hv4_0, hv4_1, hx3Val, hThreeXVal] at hMem6
  let diffFe : Fe12 :=
    fe12OfNat (fpSub (montMul (montSqr (fe12Val x)) (fe12Val x))
      (fpAdd (fpAdd (fe12Val x) (fe12Val x)) (fe12Val x)))
  have hDiffVal : fe12Val diffFe =
      fpSub (montMul (montSqr (fe12Val x)) (fe12Val x))
        (fpAdd (fpAdd (fe12Val x) (fe12Val x)) (fe12Val x)) :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (fpSub_lt _ _) p384_lt_R384)
  let vals5 := fe12Upd vals4 2 diffFe
  obtain ⟨ws5, hMem6'⟩ := stackSep_merge_exists (sp := spB) (nCal := 8) (nFrame := 48) (by omega)
    (dmem := st6.data.dmem)
    (frame := fe12Arr (spB + 4#32) 3 vals5 ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ restF)))
    (by
      have h48 : (P384Region.word (spB - BitVec.ofNat 32 (4 * 48)) 48 ws5a).asSep =
          stackSep spB 48 ws5a := rfl
      rw [h48, ← hCl5 diffFe]
      fperm)
  have hCal6 : p384CalleeOfRf st6.data.regs = { c0 with sp := spB, s0 := pX, s1 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6), hCal5]
  -- Call 6: `fe_add(pOut, slot 2, RO_B_MONT)`
  obtain ⟨st6c, hC6a, hPc6c, hRa6c, hA0_6, hA1_6, hA2_6, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call3 chk_rhs6 hPc6 (pcCall := 0x60090e5a#32) (target := PC_FE_ADD)
      (hi := 0) (lo := -0x666)
      (vA0 := 0#32 + st6.data.regs.X9) (vA1 := st6.data.regs.X2 + 100#32)
      (vA2 := RO_B_MONT) rfl
  obtain ⟨r6, hOp6, hCl6⟩ :=
    fe12Arr_open1 (base := spB + 4#32) (n := 3) (j := 2) (vals := vals5) (by omega)
  rw [hS2Addr] at hOp6 hCl6
  have hv5_2 : vals5 2 = diffFe := by simp [vals5]
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  have hS1_6 : st6.data.regs.X9 = pOut := congrArg P384Callee.s1 hCal6
  obtain ⟨roRest, hRoPB⟩ := rodata_pull_P_B
  have hStkSp6 : stackSep spB 56 ws5 =
      stackSep (spB - 192#32) 8 ws5 ⋆ stackSep spB 48 (fun i => ws5 (8 + i)) := by
    have h := stackSep_split spB 8 48 ws5 (by omega)
    have h48 : stackSep spB 48 (fun i => ws5 (8 + i)) =
        (P384Region.word (spB - 192#32) 48 (fun i => ws5 (8 + i))).asSep := rfl
    simpa [show BitVec.ofNat 32 (4 * 48) = 192#32 from rfl, h48] using h
  obtain ⟨n6, st7, ws6a, h6, hPc7, _, hAbi7, hMem7⟩ :=
    fe_add_p_spec (wsSp := fun i => ws5 (8 + i)) (old := old) (a := vals5 2) (b := B_MONT_FE)
      (frame := stackSep (spB - 192#32) 8 ws5 ⋆
        ((P384Region.word spB 1 (fun i => wsSp (56 + i))).asSep ⋆
        ((P384Region.word (spB + 148#32) 3 wSv).asSep ⋆
        (r6 ⋆ (fe12Sep pX x ⋆ (roRest ⋆ frame))))))
      hPc6c hRa6c (by decide) ((hAbi6c .sp rfl).trans hSp6) hSpBAl (by omega)
      (by simpa [hS1_6] using hA0_6) (by simpa [hSp6] using hA1_6) hA2_6
      hOutWrap
      (by rw [← hS2Addr]; exact fe12Arr_slot_align hArrAl hArrWrap (by omega))
      (by rw [← hS2Addr]; exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by decide) (by decide)
      (by rw [hv5_2, hDiffVal]; exact fpSub_lt _ _)
      (by rw [fe12Val_B_MONT]; exact Nat.mod_lt _ p384_pos)
      (by
        rw [hDm6c]
        dsimp only [restF] at hMem6'
        rw [hStkSp6, hOp6, hRoPB] at hMem6'
        fperm)
  rw [hv5_2, hDiffVal, fe12Val_B_MONT] at hMem7
  let rhsFe : Fe12 := fe12OfNat (curveRhsMont (fe12Val x))
  have hRhsEq : fe12OfNat (fpAdd
      (fpSub (montMul (montSqr (fe12Val x)) (fe12Val x))
        (fpAdd (fpAdd (fe12Val x) (fe12Val x)) (fe12Val x)))
      (toMont b384)) = rhsFe := rfl
  rw [hRhsEq] at hMem7
  obtain ⟨ws6, hMem7'⟩ := stackSep_merge_exists (sp := spB) (nCal := 8) (nFrame := 48) (by omega)
    (dmem := st7.data.dmem)
    (frame := (P384Region.word spB 1 (fun i => wsSp (56 + i))).asSep ⋆
      (fe12Arr (spB + 4#32) 3 vals5 ⋆ ((P384Region.word (spB + 148#32) 3 wSv).asSep ⋆
      (fe12Sep pOut rhsFe ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ frame))))))
    (by
      have h48 : (P384Region.word (spB - BitVec.ofNat 32 (4 * 48)) 48 ws6a).asSep =
          stackSep spB 48 ws6a := rfl
      have hBack : fe12Arr (spB + 4#32) 3 vals5 = fe12Sep (spB + 100#32) diffFe ⋆ r6 := by
        rw [hOp6, hv5_2]
      rw [h48, hBack, hRoPB]
      fperm)
  have hCal7 : p384CalleeOfRf st7.data.regs = { c0 with sp := spB, s0 := pX, s1 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  -- Epilogue (`0x6009_0e62`: restore `ra, s0, s1` + `addi sp, sp, 0xa0` + `ret`)
  let frEpi : Mem 32 → Prop :=
    stackSep spB 56 ws6 ⋆ ((P384Region.word spB 1 (fun i => wsSp (56 + i))).asSep ⋆
    (fe12Arr (spB + 4#32) 3 vals5 ⋆ (fe12Sep pOut rhsFe ⋆ (fe12Sep pX x ⋆
    (P384RodataSep ⋆ frame)))))
  let m7 : P384Mem := { P384Mem.empty with r0 := .word (spB + 148#32) 3 wSv }
  let cr7 := (CryptoRegsV2.ofRegFile st7.data.regs).set .sp (.ptr 0 (spB + 148#32) (-148#32))
  have hSp7 : st7.data.regs.get .sp = spB := congrArg P384Callee.sp hCal7
  have hM7 : (⟨0x60090e62#32, cr7, m7⟩ : P384SymState).Matches frEpi st7 :=
    ⟨hPc7, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m7 st7.data.regs)
      .sp (.ptr 0 (spB + 148#32) (-148#32)) rfl (by rw [hSp7]; exact hSvSub148.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 37) (n := 3) (m := 40) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frEpi]; fperm)⟩
  let spP12 : BitVec 32 := (spB + 148#32) + ((-148#32 : BitVec 32) + 160#32)
  let cFExp : P384Callee :=
    { p384CalleeOfRf st7.data.regs with sp := spP12, s0 := wSv 1, s1 := wSv 0 }
  obtain ⟨regs8, wSv8, st8, hP8, hPc8, hAg8, hMem8, hOut8⟩ :=
    p384Trace_mem1_checkpoint chk_rhsEpi hM7
      (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r)) (wSv 2, cFExp) rfl
  have hRa8 : st8.data.regs.get .ra = ra :=
    (hAg8 .ra).1.trans ((congrArg Prod.fst hOut8).trans hSv2)
  have hRet := p384Step_ret_at 0x60090e6a#32 2 hPc8 hRa8 hRaAl
  have hAbiF : P384AbiPreserved st0.data.regs st8.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCal8 : p384CalleeOfSym regs8 = cFExp := congrArg Prod.snd hOut8
    rw [p384CalleeOfRf_eq_of_agree hAg8, hCal8]
    dsimp only [cFExp, spP12]
    rw [hCal7, hSv0, hSv1, show ((-148#32 : BitVec 32) + 160#32) = 12#32 from rfl, hSvAdd12]
    simp [c0, p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMemF⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 56) (nPad := 1) (nSlots := 3) (nSave := 3)
      (wsCal := ws6) (wPad := fun i => wsSp (56 + i)) (wSv := wSv8) (vals := vals5)
      (frame := fe12Sep pOut rhsFe ⋆ (fe12Sep pX x ⋆ (P384RodataSep ⋆ frame)))
      (dmem := st8.data.dmem) (by omega)
      (by
        dsimp only [frEpi, spB] at hMem8 ⊢
        rw [show BitVec.ofNat 32 (4 * (1 + 12 * 3 + 3)) = 160#32 from rfl,
          show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
          show BitVec.ofNat 32 (4 * (1 + 12 * 3)) = 148#32 from rfl]
        fperm)
  exact ⟨_, ⟨st8.data, p384Pc64 ra⟩, wsSp',
    ((((((((((((hP1a.trans hCall1).trans h1).trans hC2a).trans h2).trans hC3a).trans h3).trans
      hC4a).trans h4).trans hC5a).trans h5).trans hC6a).trans h6).trans (hP8.trans hRet),
    rfl, hRa8, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
