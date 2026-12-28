/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384MontMulProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proofs for `fe_mul`, `fe_sqr`, `sc_mul` & `.rodata` Pulls (`P384MontWrapProof`)

Exact machine-code lifting directly over `P384SafeSteps` (224 B = 56 words stack):
1. `fe_mul_spec` & `fe_mul_self_spec` (`0x6009_087a`) — exact `montMul` mod `p384`!
2. `fe_sqr_spec` (`0x6009_088c`) — exact `montSqr` mod `p384`!
3. `sc_mul_spec` (`0x6009_0aee`) — exact `scMontMul` mod `n384`!
4. Single- and multi-constant `.rodata` pull lemmas for all remaining P-384 constants.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. `.rodata` Constant Pull Lemmas -/

theorem rodata_pull_ZERO :
    ∃ rest : Mem 32 → Prop, P384RodataSep = fe12Sep RO_ZERO ZERO_FE ⋆ rest :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_ONE :
    ∃ rest : Mem 32 → Prop, P384RodataSep = fe12Sep RO_ONE ONE_FE ⋆ rest :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_R_MOD_P :
    ∃ rest : Mem 32 → Prop, P384RodataSep = fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆ rest :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_R2_MOD_P :
    ∃ rest : Mem 32 → Prop, P384RodataSep = fe12Sep RO_R2_MOD_P R2_MOD_P_FE ⋆ rest :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_R_MOD_N :
    ∃ rest : Mem 32 → Prop, P384RodataSep = fe12Sep RO_R_MOD_N R_MOD_N_FE ⋆ rest :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_R2_MOD_N :
    ∃ rest : Mem 32 → Prop, P384RodataSep = fe12Sep RO_R2_MOD_N R2_MOD_N_FE ⋆ rest :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_B_MONT :
    ∃ rest : Mem 32 → Prop, P384RodataSep = fe12Sep RO_B_MONT B_MONT_FE ⋆ rest :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_GX_GY :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_GX_MONT GX_MONT_FE ⋆ (fe12Sep RO_GY_MONT GY_MONT_FE ⋆ rest) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_feInv :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_P_MINUS_2 P_MINUS_2_FE ⋆
        (fe12Sep RO_P P_FE ⋆ (fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆ rest)) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_scInv :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_N_MINUS_2 N_MINUS_2_FE ⋆
        (fe12Sep RO_N N_FE ⋆ (fe12Sep RO_R_MOD_N R_MOD_N_FE ⋆ rest)) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_sqrt :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_P_PLUS_1_DIV_4 P_PLUS_1_DIV_4_FE ⋆
        (fe12Sep RO_P P_FE ⋆ (fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆ rest)) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_P_B :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_P P_FE ⋆ (fe12Sep RO_B_MONT B_MONT_FE ⋆ rest) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_P_ZERO :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_P P_FE ⋆ (fe12Sep RO_ZERO ZERO_FE ⋆ rest) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_P_ONE :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_P P_FE ⋆ (fe12Sep RO_ONE ONE_FE ⋆ rest) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_P_R2P :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_P P_FE ⋆ (fe12Sep RO_R2_MOD_P R2_MOD_P_FE ⋆ rest) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_N_ONE :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_N N_FE ⋆ (fe12Sep RO_ONE ONE_FE ⋆ rest) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

theorem rodata_pull_N_R2N :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_N N_FE ⋆ (fe12Sep RO_R2_MOD_N R2_MOD_N_FE ⋆ rest) :=
  ⟨_, by
    rw [p384RodataSep_split_all]
    sep_perm⟩

/-! ## 2. ABI Helper for Tailcall Wrappers -/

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

/-! ## 3. Wrappers: `fe_mul`, `fe_sqr`, & `sc_mul` (224 B stack = 56 words) -/

private noncomputable abbrev trFeMul : List (BitVec 32 × Nat × Operation) :=
  [ (0x6009087a#32, 4, .LUI .a3 (.int64 0x60091)),
    (0x6009087e#32, 4, .ADDI .a3 .a3 (.int64 0x154)),
    (0x60090882#32, 2, .ADDI .a4 .x0 (.int64 1)) ]

private noncomputable abbrev trScMul : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090aee#32, 4, .LUI .a3 (.int64 0x60091)),
    (0x60090af2#32, 4, .ADDI .a3 .a3 (.int64 0xa8)),
    (0x60090af6#32, 4, .LUI .a4 (.int64 0xe88fe)),
    (0x60090afa#32, 4, .ADDI .a4 .a4 (.int64 (-0x3bb))) ]

private theorem chk_feMul : p384CheckTrace trFeMul := by decide +kernel
private theorem chk_scMul : p384CheckTrace trScMul := by decide +kernel

/-- Exact RV32IMAC lifting of `fe_mul(out, a, b)` (`0x6009_087a`, 224 B stack) requiring
only `fe12Sep RO_P P_FE` (allowing other `.rodata` constants as inputs). -/
theorem fe_mul_p_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_P P_FE ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (montMul (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_P P_FE ⋆ frame)))) := by
  obtain ⟨regs1, st1a, hP1a, hPc1a, hRegs1a, hOut1a, hDmem1a⟩ :=
    p384Trace_pure_checkpoint chk_feMul hPc
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        (r.get .a3).eval, (r.get .a4).eval, p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12,
        RO_P, 0#32 + 1#32, p384CalleeOfRf st0.data.regs) rfl
  obtain ⟨st1, hTail, hPc1, hRegs1b, hDmem1b⟩ :=
    p384Step_tailcall_at 0x60090884#32 PC_MONT_MUL 0 0x38e hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs :=
    abi_of_sym_tail hRegs1a hRegs1b (congrArg (fun x => x.2.2.2.2.2.2) hOut1a)
  have hMem1 : st1.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep RO_P P_FE ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))) := by
    rw [hDmem1b, hDmem1a]
    fperm
  obtain ⟨nM, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    mont_mul_spec hPc1
      ((hRegs1b .ra (by decide)).trans
        ((hRegs1a .ra).trans ((congrArg Prod.fst hOut1a).trans hRa)))
      hRaAl ((hAbi1 .sp rfl).trans hSp) hSpAl hSpGe
      ((hRegs1b .a0 (by decide)).trans
        ((hRegs1a .a0).trans ((congrArg (fun x => x.2.1) hOut1a).trans hA0)))
      ((hRegs1b .a1 (by decide)).trans
        ((hRegs1a .a1).trans ((congrArg (fun x => x.2.2.1) hOut1a).trans hA1)))
      ((hRegs1b .a2 (by decide)).trans
        ((hRegs1a .a2).trans ((congrArg (fun x => x.2.2.2.1) hOut1a).trans hA2)))
      ((hRegs1b .a3 (by decide)).trans
        ((hRegs1a .a3).trans (congrArg (fun x => x.2.2.2.2.1) hOut1a)))
      (by
        simpa using (hRegs1b .a4 (by decide)).trans
          ((hRegs1a .a4).trans (congrArg (fun x => x.2.2.2.2.2.1) hOut1a)))
      hOutWrap hAAl hAWrap hBAl hBWrap (by decide) (by decide)
      (by rw [fe12Val_P]; exact p384_p0inv) (by rw [fe12Val_P]; exact hBLt) hMem1
  rw [fe12Val_P, show (1#32 : BitVec 32).toNat = P0INV from rfl,
    ciosMontMul_p384 hALt hBLt] at hMem2
  exact ⟨_, st2, wsSp', (hP1a.trans hTail).trans hM, hPc2, hRa2, hAbi1.trans hAbi2, by fperm⟩

/-- Exact RV32IMAC lifting of `fe_mul(out, a, b)` (`0x6009_087a`, 224 B stack). -/
theorem fe_mul_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (montMul (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨roRest, hRoP⟩ := rodata_pull_P
  obtain ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_mul_p_spec (wsSp := wsSp) (old := old) (frame := roRest ⋆ frame)
      hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap
      hALt hBLt (by rw [hRoP] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, by rw [hRoP]; fperm⟩

/-- Exact RV32IMAC lifting of `fe_mul(out, a, a)` (`0x6009_087a`, 224 B stack)
for aliased inputs. -/
theorem fe_mul_self_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (montSqr (fe12Val a))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨regs1, st1a, hP1a, hPc1a, hRegs1a, hOut1a, hDmem1a⟩ :=
    p384Trace_pure_checkpoint chk_feMul hPc
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        (r.get .a3).eval, (r.get .a4).eval, p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12,
        RO_P, 0#32 + 1#32, p384CalleeOfRf st0.data.regs) rfl
  obtain ⟨st1, hTail, hPc1, hRegs1b, hDmem1b⟩ :=
    p384Step_tailcall_at 0x60090884#32 PC_MONT_MUL 0 0x38e hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs :=
    abi_of_sym_tail hRegs1a hRegs1b (congrArg (fun x => x.2.2.2.2.2.2) hOut1a)
  obtain ⟨roRest, hRoP⟩ := rodata_pull_P
  have hMem1 : st1.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep RO_P P_FE ⋆ (fe12Sep pA a ⋆ (roRest ⋆ frame)))) := by
    rw [hDmem1b, hDmem1a]
    rw [hRoP] at hMem
    fperm
  obtain ⟨nM, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    mont_mul_self_spec hPc1
      ((hRegs1b .ra (by decide)).trans
        ((hRegs1a .ra).trans ((congrArg Prod.fst hOut1a).trans hRa)))
      hRaAl ((hAbi1 .sp rfl).trans hSp) hSpAl hSpGe
      ((hRegs1b .a0 (by decide)).trans
        ((hRegs1a .a0).trans ((congrArg (fun x => x.2.1) hOut1a).trans hA0)))
      ((hRegs1b .a1 (by decide)).trans
        ((hRegs1a .a1).trans ((congrArg (fun x => x.2.2.1) hOut1a).trans hA1)))
      ((hRegs1b .a2 (by decide)).trans
        ((hRegs1a .a2).trans ((congrArg (fun x => x.2.2.2.1) hOut1a).trans hA2)))
      ((hRegs1b .a3 (by decide)).trans
        ((hRegs1a .a3).trans (congrArg (fun x => x.2.2.2.2.1) hOut1a)))
      (by
        simpa using (hRegs1b .a4 (by decide)).trans
          ((hRegs1a .a4).trans (congrArg (fun x => x.2.2.2.2.2.1) hOut1a)))
      hOutWrap hAAl hAWrap (by decide) (by decide)
      (by rw [fe12Val_P]; exact p384_p0inv) (by rw [fe12Val_P]; exact hALt) hMem1
  rw [fe12Val_P, show (1#32 : BitVec 32).toNat = P0INV from rfl,
    ciosMontMul_p384 hALt hALt] at hMem2
  exact ⟨_, st2, wsSp', (hP1a.trans hTail).trans hM, hPc2, hRa2, hAbi1.trans hAbi2,
    by rw [hRoP]; fperm⟩

/-- Exact RV32IMAC lifting of `fe_sqr(out, a)` (`0x6009_088c`, 224 B stack). -/
theorem fe_sqr_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_SQR)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (montSqr (fe12Val a))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨regs1, st1a, hP1a, hPc1a, hRegs1a, hOut1a, hDmem1a⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x6009088c#32, 2, .ADD .a2 .x0 .a1)])
      (by decide +kernel) hPc
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, 0#32 + st0.data.regs.X11,
        p384CalleeOfRf st0.data.regs) rfl
  obtain ⟨st1, hTail, hPc1, hRegs1b, hDmem1b⟩ :=
    p384Step_tailcall_at 0x6009088e#32 PC_FE_MUL 0 (-0x14) hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs :=
    abi_of_sym_tail hRegs1a hRegs1b (congrArg (fun x => x.2.2.2.2) hOut1a)
  obtain ⟨nM, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    fe_mul_self_spec hPc1
      ((hRegs1b .ra (by decide)).trans
        ((hRegs1a .ra).trans ((congrArg Prod.fst hOut1a).trans hRa)))
      hRaAl ((hAbi1 .sp rfl).trans hSp) hSpAl hSpGe
      ((hRegs1b .a0 (by decide)).trans
        ((hRegs1a .a0).trans ((congrArg (fun x => x.2.1) hOut1a).trans hA0)))
      ((hRegs1b .a1 (by decide)).trans
        ((hRegs1a .a1).trans ((congrArg (fun x => x.2.2.1) hOut1a).trans hA1)))
      (by
        have ha1 : st0.data.regs.X11 = pA := hA1
        simpa [ha1] using (hRegs1b .a2 (by decide)).trans
          ((hRegs1a .a2).trans (congrArg (fun x => x.2.2.2.1) hOut1a)))
      hOutWrap hAAl hAWrap hALt (by rw [hDmem1b, hDmem1a]; exact hMem)
  exact ⟨_, st2, wsSp', (hP1a.trans hTail).trans hM, hPc2, hRa2, hAbi1.trans hAbi2, hMem2⟩

/-- Exact RV32IMAC lifting of `sc_mul(out, a, b)` (`0x6009_0aee`, 224 B stack) requiring
only `fe12Sep RO_N N_FE` (allowing other `.rodata` constants as inputs). -/
theorem sc_mul_n_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_SC_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < n384) (hBLt : fe12Val b < n384)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_N N_FE ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (scMontMul (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_N N_FE ⋆ frame)))) := by
  obtain ⟨regs1, st1a, hP1a, hPc1a, hRegs1a, hOut1a, hDmem1a⟩ :=
    p384Trace_pure_checkpoint chk_scMul hPc
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        (r.get .a3).eval, (r.get .a4).eval, p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12,
        RO_N, 0xe88fdc45#32, p384CalleeOfRf st0.data.regs) rfl
  obtain ⟨st1, hTail, hPc1, hRegs1b, hDmem1b⟩ :=
    p384Step_tailcall_at 0x60090afe#32 PC_MONT_MUL 0 0x114 hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs :=
    abi_of_sym_tail hRegs1a hRegs1b (congrArg (fun x => x.2.2.2.2.2.2) hOut1a)
  have hMem1 : st1.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep RO_N N_FE ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))) := by
    rw [hDmem1b, hDmem1a]
    fperm
  obtain ⟨nM, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    mont_mul_spec hPc1
      ((hRegs1b .ra (by decide)).trans
        ((hRegs1a .ra).trans ((congrArg Prod.fst hOut1a).trans hRa)))
      hRaAl ((hAbi1 .sp rfl).trans hSp) hSpAl hSpGe
      ((hRegs1b .a0 (by decide)).trans
        ((hRegs1a .a0).trans ((congrArg (fun x => x.2.1) hOut1a).trans hA0)))
      ((hRegs1b .a1 (by decide)).trans
        ((hRegs1a .a1).trans ((congrArg (fun x => x.2.2.1) hOut1a).trans hA1)))
      ((hRegs1b .a2 (by decide)).trans
        ((hRegs1a .a2).trans ((congrArg (fun x => x.2.2.2.1) hOut1a).trans hA2)))
      ((hRegs1b .a3 (by decide)).trans
        ((hRegs1a .a3).trans (congrArg (fun x => x.2.2.2.2.1) hOut1a)))
      ((hRegs1b .a4 (by decide)).trans
        ((hRegs1a .a4).trans (congrArg (fun x => x.2.2.2.2.2.1) hOut1a)))
      hOutWrap hAAl hAWrap hBAl hBWrap (by decide) (by decide)
      (by rw [fe12Val_N]; exact n384_n0inv) (by rw [fe12Val_N]; exact hBLt) hMem1
  rw [fe12Val_N, show (0xe88fdc45#32 : BitVec 32).toNat = N0INV from rfl,
    ciosMontMul_n384 hALt hBLt] at hMem2
  exact ⟨_, st2, wsSp', (hP1a.trans hTail).trans hM, hPc2, hRa2, hAbi1.trans hAbi2, by fperm⟩

/-- Exact RV32IMAC lifting of `sc_mul(out, a, b)` (`0x6009_0aee`, 224 B stack). -/
theorem sc_mul_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_SC_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < n384) (hBLt : fe12Val b < n384)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (scMontMul (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨roRest, hRoN⟩ := rodata_pull_N
  obtain ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    sc_mul_n_spec (wsSp := wsSp) (old := old) (frame := roRest ⋆ frame)
      hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap
      hALt hBLt (by rw [hRoN] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, by rw [hRoN]; fperm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
