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

set_option hygiene false in
local macro "ro_pull " n:ident ":" ty:term : command =>
  `(theorem $n : ∃ rest : Mem 32 → Prop, P384RodataSep = $ty :=
      ⟨_, by
        rw [p384RodataSep_split_all]
        sep_perm⟩)

ro_pull rodata_pull_ZERO : fe12Sep RO_ZERO ZERO_FE ⋆ rest
ro_pull rodata_pull_ONE : fe12Sep RO_ONE ONE_FE ⋆ rest
ro_pull rodata_pull_R_MOD_P : fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆ rest
ro_pull rodata_pull_R2_MOD_P : fe12Sep RO_R2_MOD_P R2_MOD_P_FE ⋆ rest
ro_pull rodata_pull_R_MOD_N : fe12Sep RO_R_MOD_N R_MOD_N_FE ⋆ rest
ro_pull rodata_pull_R2_MOD_N : fe12Sep RO_R2_MOD_N R2_MOD_N_FE ⋆ rest
ro_pull rodata_pull_B_MONT : fe12Sep RO_B_MONT B_MONT_FE ⋆ rest
ro_pull rodata_pull_GX_GY : fe12Sep RO_GX_MONT GX_MONT_FE ⋆ (fe12Sep RO_GY_MONT GY_MONT_FE ⋆ rest)
ro_pull rodata_pull_feInv :
  fe12Sep RO_P_MINUS_2 P_MINUS_2_FE ⋆ (fe12Sep RO_P P_FE ⋆ (fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆ rest))
ro_pull rodata_pull_scInv :
  fe12Sep RO_N_MINUS_2 N_MINUS_2_FE ⋆ (fe12Sep RO_N N_FE ⋆ (fe12Sep RO_R_MOD_N R_MOD_N_FE ⋆ rest))
ro_pull rodata_pull_sqrt :
  fe12Sep RO_P_PLUS_1_DIV_4 P_PLUS_1_DIV_4_FE ⋆
    (fe12Sep RO_P P_FE ⋆ (fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆ rest))
ro_pull rodata_pull_P_B : fe12Sep RO_P P_FE ⋆ (fe12Sep RO_B_MONT B_MONT_FE ⋆ rest)
ro_pull rodata_pull_P_ZERO : fe12Sep RO_P P_FE ⋆ (fe12Sep RO_ZERO ZERO_FE ⋆ rest)
ro_pull rodata_pull_P_ONE : fe12Sep RO_P P_FE ⋆ (fe12Sep RO_ONE ONE_FE ⋆ rest)
ro_pull rodata_pull_P_R2P : fe12Sep RO_P P_FE ⋆ (fe12Sep RO_R2_MOD_P R2_MOD_P_FE ⋆ rest)
ro_pull rodata_pull_N_ONE : fe12Sep RO_N N_FE ⋆ (fe12Sep RO_ONE ONE_FE ⋆ rest)
ro_pull rodata_pull_N_R2N : fe12Sep RO_N N_FE ⋆ (fe12Sep RO_R2_MOD_N R2_MOD_N_FE ⋆ rest)

/-! ## 2. ABI & Tailcall Helper -/

private theorem abi_of_sym_tail {rf0 rf1a rf1 : RegFile 32} {regs1 : CryptoRegsV2}
    (hR1a : ∀ r, rf1a.get r = (regs1.get r).eval) (hR1b : ∀ r, r ≠ .t1 → rf1.get r = rf1a.get r)
    (hCal : p384CalleeOfSym regs1 = p384CalleeOfRf rf0) : P384AbiPreserved rf0 rf1 := by
  apply p384AbiPreserved_of_calleeEq
  rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_t1 hR1b)]
  unfold p384CalleeOfRf
  rw [hR1a .sp, hR1a .gp, hR1a .tp, hR1a .s0, hR1a .s1, hR1a .s2, hR1a .s3, hR1a .s4, hR1a .s5,
      hR1a .s6, hR1a .s7, hR1a .s8, hR1a .s9, hR1a .s10, hR1a .s11]
  exact hCal

private theorem mont_wrap_tail {st0 : MachineState 32} {ra sp pOut pA pB pM inv : BitVec 32}
    {tr : List (BitVec 32 × Nat × Operation)} {pc0 pcT : BitVec 32} {lo : Int64}
    (hChk : p384CheckTrace tr) (hPc : st0.pc = p384Pc64 pc0)
    (hRa : st0.data.regs.get .ra = ra) (hSp : st0.data.regs.get .sp = sp)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = pB)
    (hRun : Option.map (fun cs => (cs.mem, cs.pc,
        ((cs.regs.get .ra).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
         (cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a4).eval,
         p384CalleeOfSym cs.regs)))
        (p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩) =
      some (P384Mem.empty, pcT,
        (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12,
         pM, inv, p384CalleeOfRf st0.data.regs)))
    (hTC : p384CheckTrace [(pcT, 4, .AUIPC .t1 (.int64 0)),
      (pcT + 4#32, 4, .JALR .x0 .t1 (.int64 lo))] := by decide +kernel)
    (hTgt : ((pcT + ((0 : Int64).toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32) &&&
      ~~~1#32 = PC_MONT_MUL := by decide) :
    ∃ st1, P384SafeSteps (tr.length + 2) st0 st1 ∧ st1.pc = p384Pc64 PC_MONT_MUL ∧
      st1.data.regs.get .ra = ra ∧ st1.data.regs.get .sp = sp ∧
      st1.data.regs.get .a0 = pOut ∧ st1.data.regs.get .a1 = pA ∧ st1.data.regs.get .a2 = pB ∧
      st1.data.regs.get .a3 = pM ∧ st1.data.regs.get .a4 = inv ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧ st1.data.dmem = st0.data.dmem := by
  obtain ⟨_, st1a, hP1a, hPc1a, hR1a, hOut, hDm1a⟩ :=
    p384Trace_pure_checkpoint hChk hPc
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval,
        (r.get .a2).eval, (r.get .a3).eval, (r.get .a4).eval, p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12,
        pM, inv, p384CalleeOfRf st0.data.regs) hRun
  obtain ⟨st1, hTail, hPc1, hR1b, hDm1b⟩ :=
    p384Step_tailcall_at pcT PC_MONT_MUL 0 lo hPc1a hTC hTgt (by decide)
  have hAbi := abi_of_sym_tail hR1a hR1b (congrArg (fun x => x.2.2.2.2.2.2) hOut)
  exact ⟨st1, hP1a.trans hTail, hPc1,
    (hR1b .ra (by decide)).trans ((hR1a .ra).trans ((congrArg Prod.fst hOut).trans hRa)),
    (hAbi .sp rfl).trans hSp,
    (hR1b .a0 (by decide)).trans ((hR1a .a0).trans ((congrArg (fun x => x.2.1) hOut).trans hA0)),
    (hR1b .a1 (by decide)).trans ((hR1a .a1).trans ((congrArg (fun x => x.2.2.1) hOut).trans hA1)),
    (hR1b .a2 (by decide)).trans ((hR1a .a2).trans ((congrArg (fun x =>
      x.2.2.2.1) hOut).trans hA2)),
    (hR1b .a3 (by decide)).trans ((hR1a .a3).trans (congrArg (fun x => x.2.2.2.2.1) hOut)),
    (hR1b .a4 (by decide)).trans ((hR1a .a4).trans (congrArg (fun x => x.2.2.2.2.2.1) hOut)),
    hAbi, hDm1b.trans hDm1a⟩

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
  obtain ⟨st1, hT, hPc1, hRa1, hSp1, hA0_1, hA1_1, hA2_1, hA3_1, hA4_1, hAbi1, hDm1⟩ :=
    mont_wrap_tail (tr := trFeMul) (pcT := 0x60090884#32) (lo := 0x38e) (pM := RO_P)
      (inv := 0#32 + 1#32) (by decide +kernel) hPc hRa hSp hA0 hA1 hA2 rfl
  obtain ⟨_, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    mont_mul_spec (m := P_FE) (b := b) (a := a) (old := old) (wsSp := wsSp) (frame := frame)
      hPc1 hRa1 hRaAl hSp1 hSpAl hSpGe hA0_1 hA1_1 hA2_1 hA3_1 (by simpa using hA4_1)
      hOutWrap hAAl hAWrap hBAl hBWrap (by decide) (by decide)
      (by
        rw [fe12Val_P]
        exact p384_p0inv) (by
            rw [fe12Val_P]
            exact hBLt) (by
                rw [hDm1]
                fperm)
  rw [fe12Val_P, show (1#32 : BitVec 32).toNat = P0INV from rfl,
    ciosMontMul_p384 hALt hBLt] at hMem2
  exact ⟨_, st2, wsSp', hT.trans hM, hPc2, hRa2, hAbi1.trans hAbi2, by fperm⟩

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
  obtain ⟨s, st1, w, h1, h2, h3, h4, h5⟩ := fe_mul_p_spec (frame := roRest ⋆ frame)
    hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap hALt hBLt
    (by
      rw [hRoP] at hMem
      fperm)
  refine ⟨s, st1, w, h1, h2, h3, h4, ?_⟩
  rw [hRoP]
  fperm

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
  obtain ⟨st1, hT, hPc1, hRa1, hSp1, hA0_1, hA1_1, hA2_1, hA3_1, hA4_1, hAbi1, hDm1⟩ :=
    mont_wrap_tail (tr := trFeMul) (pcT := 0x60090884#32) (lo := 0x38e) (pM := RO_P)
      (inv := 0#32 + 1#32) (by decide +kernel) hPc hRa hSp hA0 hA1 hA2 rfl
  obtain ⟨roRest, hRoP⟩ := rodata_pull_P
  obtain ⟨_, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    mont_mul_self_spec (m := P_FE) (a := a) (old := old) (wsSp := wsSp) (frame := roRest ⋆ frame)
      hPc1 hRa1 hRaAl hSp1 hSpAl hSpGe hA0_1 hA1_1 hA2_1 hA3_1 (by simpa using hA4_1)
      hOutWrap hAAl hAWrap (by decide) (by decide)
      (by
        rw [fe12Val_P]
        exact p384_p0inv) (by
            rw [fe12Val_P]
            exact hALt)
      (by
        rw [hDm1]
        rw [hRoP] at hMem
        fperm)
  rw [fe12Val_P, show (1#32 : BitVec 32).toNat = P0INV from rfl,
    ciosMontMul_p384 hALt hALt] at hMem2
  refine ⟨_, st2, wsSp', hT.trans hM, hPc2, hRa2, hAbi1.trans hAbi2, ?_⟩
  rw [hRoP]
  fperm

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
  obtain ⟨_, st1a, hP1a, hPc1a, hR1a, hOut, hDm1a⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x6009088c#32, 2, .ADD .a2 .x0 .a1)])
      (by decide +kernel) hPc
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, 0#32 + st0.data.regs.X11,
        p384CalleeOfRf st0.data.regs) rfl
  obtain ⟨st1, hTail, hPc1, hR1b, hDm1b⟩ :=
    p384Step_tailcall_at 0x6009088e#32 PC_FE_MUL 0 (-0x14) hPc1a
  have hAbi1 := abi_of_sym_tail hR1a hR1b (congrArg (fun x => x.2.2.2.2) hOut)
  obtain ⟨_, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    fe_mul_self_spec hPc1
      ((hR1b .ra (by decide)).trans ((hR1a .ra).trans ((congrArg Prod.fst hOut).trans hRa))) hRaAl
      ((hAbi1 .sp rfl).trans hSp) hSpAl hSpGe
      ((hR1b .a0 (by decide)).trans ((hR1a .a0).trans ((congrArg (fun x => x.2.1) hOut).trans hA0)))
      ((hR1b .a1 (by decide)).trans ((hR1a .a1).trans ((congrArg (fun x =>
        x.2.2.1) hOut).trans hA1)))
      (by have ha1 : st0.data.regs.X11 = pA := hA1
          simpa [ha1] using (hR1b .a2 (by decide)).trans ((hR1a .a2).trans (congrArg (fun x =>
            x.2.2.2.1) hOut)))
      hOutWrap hAAl hAWrap hALt (by
          rw [hDm1b, hDm1a]
          exact hMem)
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
  obtain ⟨st1, hT, hPc1, hRa1, hSp1, hA0_1, hA1_1, hA2_1, hA3_1, hA4_1, hAbi1, hDm1⟩ :=
    mont_wrap_tail (tr := trScMul) (pcT := 0x60090afe#32) (lo := 0x114) (pM := RO_N)
      (inv := 0xe88fdc45#32) (by decide +kernel) hPc hRa hSp hA0 hA1 hA2 rfl
  obtain ⟨_, st2, wsSp', hM, hPc2, hRa2, hAbi2, hMem2⟩ :=
    mont_mul_spec (m := N_FE) (b := b) (a := a) (old := old) (wsSp := wsSp) (frame := frame)
      hPc1 hRa1 hRaAl hSp1 hSpAl hSpGe hA0_1 hA1_1 hA2_1 hA3_1 hA4_1
      hOutWrap hAAl hAWrap hBAl hBWrap (by decide) (by decide)
      (by
        rw [fe12Val_N]
        exact n384_n0inv) (by
            rw [fe12Val_N]
            exact hBLt) (by
                rw [hDm1]
                fperm)
  rw [fe12Val_N, show (0xe88fdc45#32 : BitVec 32).toNat = N0INV from rfl,
    ciosMontMul_n384 hALt hBLt] at hMem2
  exact ⟨_, st2, wsSp', hT.trans hM, hPc2, hRa2, hAbi1.trans hAbi2, by fperm⟩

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
  obtain ⟨s, st1, w, h1, h2, h3, h4, h5⟩ := sc_mul_n_spec (frame := roRest ⋆ frame)
    hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap hALt hBLt
    (by
      rw [hRoN] at hMem
      fperm)
  refine ⟨s, st1, w, h1, h2, h3, h4, ?_⟩
  rw [hRoN]
  fperm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
