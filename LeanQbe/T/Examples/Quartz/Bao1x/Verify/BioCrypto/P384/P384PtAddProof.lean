/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384PtDoubleProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `pt_add` (`P384PtAddProof`)

Exact machine-code lifting directly over `P384SafeSteps` (`0x6009_08dc`, 1680 B = 420 words stack):
- `pt_add_spec`: exact complete Montgomery-domain mixed Jacobian + Affine point addition
  `ptAddMixedMont` covering all 4 branches:
  1. `P.Z = 0` → `(Q.x, Q.y, R_MOD_P)`,
  2. `h = 0 ∧ r = 0` → `pt_double(P)`,
  3. `h = 0 ∧ r ≠ 0` → `JacPt.inf` (`memset(pOut, 0, 144)`),
  4. `h ≠ 0` → generic mixed Jacobian addition formula.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Straight-Line Traces, Helpers & Local Stepping Macros -/

private noncomputable abbrev trAddPro1 : List (BitVec 32 × Nat × Operation) :=
  [ (0x600908dc#32, 4, .ADDI .sp .sp (.int64 (-608))),
    (0x600908e0#32, 2, .ADDI .a3 .sp (.int64 512)),
    (0x600908e2#32, 4, .SW .ra ⟨.a3, .int64 92⟩),
    (0x600908e6#32, 2, .SW .s0 ⟨.a3, .int64 88⟩),
    (0x600908e8#32, 2, .SW .s1 ⟨.a3, .int64 84⟩),
    (0x600908ea#32, 4, .SW .s2 ⟨.a3, .int64 80⟩),
    (0x600908ee#32, 4, .SW .s3 ⟨.a3, .int64 76⟩),
    (0x600908f2#32, 4, .SW .s4 ⟨.a3, .int64 72⟩) ]

private noncomputable abbrev trAddPro2 : List (BitVec 32 × Nat × Operation) :=
  [ (0x600908f6#32, 2, .ADD .s1 .x0 .a2),
    (0x600908f8#32, 2, .ADD .s0 .x0 .a1),
    (0x600908fa#32, 2, .ADD .s2 .x0 .a0),
    (0x600908fc#32, 4, .ADDI .s4 .a1 (.int64 96)),
    (0x60090900#32, 2, .ADD .a0 .x0 .s4) ]

private noncomputable abbrev trAddZ0Args : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090930#32, 4, .ADDI .a0 .s2 (.int64 96)),
    (0x60090934#32, 4, .LUI .a1 (.int64 393361)),
    (0x60090938#32, 4, .ADDI .a1 .a1 (.int64 484)),
    (0x6009093c#32, 4, .ADDI .a2 .x0 (.int64 48)) ]

private noncomputable abbrev trAddZ0Rest : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090940#32, 2, .ADDI .a3 .sp (.int64 512)),
    (0x60090942#32, 4, .LW .ra ⟨.a3, .int64 92⟩),
    (0x60090946#32, 2, .LW .s0 ⟨.a3, .int64 88⟩),
    (0x60090948#32, 2, .LW .s1 ⟨.a3, .int64 84⟩),
    (0x6009094a#32, 4, .LW .s2 ⟨.a3, .int64 80⟩),
    (0x6009094e#32, 4, .LW .s3 ⟨.a3, .int64 76⟩),
    (0x60090952#32, 4, .LW .s4 ⟨.a3, .int64 72⟩),
    (0x60090956#32, 4, .ADDI .sp .sp (.int64 608)) ]

private noncomputable abbrev trAddEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090aaa#32, 2, .ADDI .a0 .sp (.int64 512)),
    (0x60090aac#32, 4, .LW .ra ⟨.a0, .int64 92⟩),
    (0x60090ab0#32, 2, .LW .s0 ⟨.a0, .int64 88⟩),
    (0x60090ab2#32, 2, .LW .s1 ⟨.a0, .int64 84⟩),
    (0x60090ab4#32, 4, .LW .s2 ⟨.a0, .int64 80⟩),
    (0x60090ab8#32, 4, .LW .s3 ⟨.a0, .int64 76⟩),
    (0x60090abc#32, 4, .LW .s4 ⟨.a0, .int64 72⟩),
    (0x60090ac0#32, 4, .ADDI .sp .sp (.int64 608)) ]

private theorem addSlot_addr (spB : BitVec 32) (j : Nat) :
    (spB + 8#32) + BitVec.ofNat 32 (48 * j) = spB + BitVec.ofNat 32 (8 + 48 * j) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

private theorem fe12Val_ofNat_p384 {v : Nat} (hv : v < p384) : fe12Val (fe12OfNat v) = v :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans hv p384_lt_R384)

private theorem fe12OfNat_p384RMod : fe12OfNat p384RMod = R_MOD_P_FE :=
  fe12Val_injective (by rw [fe12Val_R_MOD_P, fe12Val_ofNat_p384 p384RMod_lt])

private theorem fe12OfNat_fe12Val_self (x : Fe12) : fe12OfNat (fe12Val x) = x :=
  fe12Val_injective (fe12Val_fe12OfNat_of_lt (fe12Val_lt x))

private theorem callee_eq_sym {r1 r2 : RegFile 32} {sr : CryptoRegsV2} {c : P384Callee}
    (hAbi : P384AbiPreserved r1 r2) (hR : ∀ reg, r1.get reg = (sr.get reg).eval)
    (hOut : p384CalleeOfSym sr = c) : p384CalleeOfRf r2 = c := by
  rw [p384CalleeOfRf_eq_of_abi hAbi]
  unfold p384CalleeOfRf
  rw [hR .sp, hR .gp, hR .tp, hR .s0, hR .s1, hR .s2, hR .s3, hR .s4, hR .s5,
      hR .s6, hR .s7, hR .s8, hR .s9, hR .s10, hR .s11]
  exact hOut

private abbrev AddMem (spB : BitVec 32) (ws : Nat → BitVec 32) (vals : Nat → Fe12)
    (frP : Mem 32 → Prop) : Mem 32 → Prop :=
  stackSep spB 268 ws ⋆ (fe12Arr (spB + 8#32) 12 vals ⋆ (P384RodataSep ⋆ frP))

private theorem int64_nat_w32 (k : Nat) :
    (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  change (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private abbrev fpDbl (a : Nat) : Nat := fpAdd a a

private theorem add_un_step {st : MachineState 32} {spB : BitVec 32} {cal : P384Callee}
    {ws : Nat → BitVec 32} {vals : Nat → Fe12} {frP : Mem 32 → Prop} {v : Nat}
    (pc0 tgt : BitVec 32) (lo : Int64) (dst src : Nat) (op : Nat → Nat)
    (hPc : st.pc = p384Pc64 pc0) (hCal : p384CalleeOfRf st.data.regs = cal)
    (hSpCal : cal.sp = spB) (hSpBAl : spB.toNat % 4 = 0)
    (hM : AddMem spB ws vals frP st.data.dmem)
    (hVSrc : vals src = fe12OfNat v) (hLt : v < p384)
    (hFn : ∀ {stC : MachineState 32} {raC : BitVec 32},
      stC.pc = p384Pc64 tgt → stC.data.regs.get .ra = raC → raC.toNat % 2 = 0 →
      stC.data.regs.get .sp = spB → spB.toNat % 4 = 0 →
      stC.data.regs.get .a0 = (spB + 8#32) + BitVec.ofNat 32 (48 * dst) →
      stC.data.regs.get .a1 = (spB + 8#32) + BitVec.ofNat 32 (48 * src) →
      fe12Val (vals src) < p384 → AddMem spB ws vals frP stC.data.dmem →
      ∃ n st1 ws', P384SafeSteps n stC st1 ∧ st1.pc = p384Pc64 raC ∧
        P384AbiPreserved stC.data.regs st1.data.regs ∧
        AddMem spB ws' (fe12Upd vals dst (fe12OfNat (op (fe12Val (vals src))))) frP st1.data.dmem)
    (hChk : p384CheckTrace [(pc0, 2, .ADDI .a0 .sp (.int64 (Int64.ofNat (8 + 48 * dst)))),
      (pc0 + 2#32, 2, .ADDI .a1 .sp (.int64 (Int64.ofNat (8 + 48 * src))))] := by decide +kernel)
    (hCallChk : p384CheckTrace [(pc0 + 4#32, 4, .AUIPC .ra (.int64 0)),
      (pc0 + 4#32 + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pc0 + 4#32 + ((0 : Int64).toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32)
        &&& ~~~1#32 = tgt := by decide)
    (hTgtAl : tgt.toNat % 2 = 0 := by decide)
    (hRaAl : (pc0 + 4#32 + 8#32).toNat % 2 = 0 := by decide) :
    ∃ n st1 ws', P384SafeSteps n st st1 ∧ st1.pc = p384Pc64 (pc0 + 12#32) ∧
      p384CalleeOfRf st1.data.regs = cal ∧
      AddMem spB ws' (fe12Upd vals dst (fe12OfNat (op v))) frP st1.data.dmem := by
  have h4 : pc0 + 2#32 + 2#32 = pc0 + 4#32 := (BitVec.add_assoc ..).trans rfl
  have h12 : pc0 + 4#32 + 8#32 = pc0 + 12#32 := (BitVec.add_assoc ..).trans rfl
  obtain ⟨stC, hC, hPcC, hRaC, hA0, hA1, hAbiC, hDmC⟩ :=
    p384Pure_then_call2 (pcCall := pc0 + 4#32) (target := tgt) (hi := 0) (lo := lo)
      (vA0 := st.data.regs.X2 + BitVec.ofNat 32 (8 + 48 * dst))
      (vA1 := st.data.regs.X2 + BitVec.ofNat 32 (8 + 48 * src)) hChk hPc (by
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
        rw [addSlot_addr]
        simpa [hSpCur] using hA0)
      (by
        rw [addSlot_addr]
        simpa [hSpCur] using hA1)
      (by
        rw [hVSrc, fe12Val_ofNat_p384 hLt]
        exact hLt)
      (hDmC ▸ hM)
  rw [hVSrc, fe12Val_ofNat_p384 hLt] at hM1
  exact ⟨_, st1, ws', hC.trans hStep, h12 ▸ hPc1,
    (p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi1)).trans hCal, hM1⟩

private theorem add_bin_step {st : MachineState 32} {spB : BitVec 32} {cal : P384Callee}
    {ws : Nat → BitVec 32} {vals : Nat → Fe12} {frP : Mem 32 → Prop} {v1 v2 : Nat}
    (pc0 tgt : BitVec 32) (lo : Int64) (dst s1 s2 : Nat) (op : Nat → Nat → Nat)
    (hPc : st.pc = p384Pc64 pc0) (hCal : p384CalleeOfRf st.data.regs = cal)
    (hSpCal : cal.sp = spB) (hSpBAl : spB.toNat % 4 = 0)
    (hM : AddMem spB ws vals frP st.data.dmem)
    (hV1 : vals s1 = fe12OfNat v1) (hV2 : vals s2 = fe12OfNat v2)
    (hLt1 : v1 < p384) (hLt2 : v2 < p384)
    (hFn : ∀ {stC : MachineState 32} {raC : BitVec 32},
      stC.pc = p384Pc64 tgt → stC.data.regs.get .ra = raC → raC.toNat % 2 = 0 →
      stC.data.regs.get .sp = spB → spB.toNat % 4 = 0 →
      stC.data.regs.get .a0 = (spB + 8#32) + BitVec.ofNat 32 (48 * dst) →
      stC.data.regs.get .a1 = (spB + 8#32) + BitVec.ofNat 32 (48 * s1) →
      stC.data.regs.get .a2 = (spB + 8#32) + BitVec.ofNat 32 (48 * s2) →
      fe12Val (vals s1) < p384 → fe12Val (vals s2) < p384 → AddMem spB ws vals frP stC.data.dmem →
      ∃ n st1 ws', P384SafeSteps n stC st1 ∧ st1.pc = p384Pc64 raC ∧
        P384AbiPreserved stC.data.regs st1.data.regs ∧
        AddMem spB ws'
          (fe12Upd vals dst (fe12OfNat (op (fe12Val (vals s1)) (fe12Val (vals s2))))) frP
          st1.data.dmem)
    (hChk : p384CheckTrace [(pc0, 2, .ADDI .a0 .sp (.int64 (Int64.ofNat (8 + 48 * dst)))),
      (pc0 + 2#32, 2, .ADDI .a1 .sp (.int64 (Int64.ofNat (8 + 48 * s1)))),
      (pc0 + 4#32, 2, .ADDI .a2 .sp (.int64 (Int64.ofNat (8 + 48 * s2))))] := by decide +kernel)
    (hCallChk : p384CheckTrace [(pc0 + 6#32, 4, .AUIPC .ra (.int64 0)),
      (pc0 + 6#32 + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pc0 + 6#32 + ((0 : Int64).toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32)
        &&& ~~~1#32 = tgt := by decide)
    (hTgtAl : tgt.toNat % 2 = 0 := by decide)
    (hRaAl : (pc0 + 6#32 + 8#32).toNat % 2 = 0 := by decide) :
    ∃ n st1 ws', P384SafeSteps n st st1 ∧ st1.pc = p384Pc64 (pc0 + 14#32) ∧
      p384CalleeOfRf st1.data.regs = cal ∧
      AddMem spB ws' (fe12Upd vals dst (fe12OfNat (op v1 v2))) frP st1.data.dmem := by
  have h4 : pc0 + 2#32 + 2#32 = pc0 + 4#32 := (BitVec.add_assoc ..).trans rfl
  have h6 : pc0 + 4#32 + 2#32 = pc0 + 6#32 := (BitVec.add_assoc ..).trans rfl
  have h14 : pc0 + 6#32 + 8#32 = pc0 + 14#32 := (BitVec.add_assoc ..).trans rfl
  obtain ⟨stC, hC, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (pcCall := pc0 + 6#32) (target := tgt) (hi := 0) (lo := lo)
      (vA0 := st.data.regs.X2 + BitVec.ofNat 32 (8 + 48 * dst))
      (vA1 := st.data.regs.X2 + BitVec.ofNat 32 (8 + 48 * s1))
      (vA2 := st.data.regs.X2 + BitVec.ofNat 32 (8 + 48 * s2)) hChk hPc (by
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
        rw [addSlot_addr]
        simpa [hSpCur] using hA0)
      (by
        rw [addSlot_addr]
        simpa [hSpCur] using hA1)
      (by
        rw [addSlot_addr]
        simpa [hSpCur] using hA2)
      (by
        rw [hV1, fe12Val_ofNat_p384 hLt1]
        exact hLt1)
      (by
        rw [hV2, fe12Val_ofNat_p384 hLt2]
        exact hLt2)
      (hDmC ▸ hM)
  rw [hV1, hV2, fe12Val_ofNat_p384 hLt1, fe12Val_ofNat_p384 hLt2] at hM1
  exact ⟨_, st1, ws', hC.trans hStep, h14 ▸ hPc1,
    (p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi1)).trans hCal, hM1⟩

set_option hygiene false in
local macro "add_un " pc0:term "," tgt:term "," lo:term "," d:term "," s:term ","
    op:ident "," fn:ident "," lt:term : tactic =>
  `(tactic| (
    obtain ⟨_, st, ws, hS, hPc, hCal, hM⟩ := add_un_step $pc0 $tgt $lo $d $s $op
      hPc hCal rfl hSpBAl hM
      (by simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff, hV3, hV4] <;> rfl) $lt
      (by refine $fn ?_ ?_ ?_ ?_ ?_ hArrAl hArrWrap <;> omega)
    have hSt := hSt.trans hS))

set_option hygiene false in
local macro "add_bin " pc0:term "," tgt:term "," lo:term "," d:term "," s1:term "," s2:term ","
    op:ident "," fn:ident "," l1:term "," l2:term : tactic =>
  `(tactic| (
    obtain ⟨_, st, ws, hS, hPc, hCal, hM⟩ := add_bin_step $pc0 $tgt $lo $d $s1 $s2 $op
      hPc hCal rfl hSpBAl hM
      (by simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff, hV3, hV4] <;> rfl)
      (by simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff, hV3, hV4] <;> rfl) $l1 $l2
      (by refine $fn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hArrAl hArrWrap <;> omega)
    have hSt := hSt.trans hS))

/-! ## 2. `P.Z = 0` Branch Helper (`0x6009_090c..0x6009_095e`) -/

private theorem pt_add_z0_branch {st0 st2 : MachineState 32}
    {ra sp pOut pP pQ : BitVec 32} {oldX oldY oldZ x y z qx qy : Fe12}
    {wsSp wPad0 wSv : Nat → BitVec 32} {vals0 : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 1680 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hQWrap : pQ.toNat + 96 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s0) (hSv5 : wSv 5 = ra)
    (hPc2 : st2.pc = p384Pc64 0x6009090c#32)
    (hCal2 : p384CalleeOfRf st2.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 608#32, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 })
    (hMem2 : st2.data.dmem =⋆ stackSep (sp - 608#32) 268 wsSp ⋆
      ((P384Region.word (sp - 608#32) 2 wPad0).asSep ⋆
      (fe12Arr ((sp - 608#32) + 8#32) 12 vals0 ⋆
      ((P384Region.word ((sp - 608#32) + 584#32) 6 wSv).asSep ⋆
      (jacSep pOut oldX oldY oldZ ⋆
      (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n stF wsSp', P384SafeSteps n st2 stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 420 wsSp' ⋆
        (jacSep pOut qx qy R_MOD_P_FE ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 608#32
  have hSpBToNat : spB.toNat = sp.toNat - 608 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 608 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd24 : (spB + 584#32) + 24#32 = sp := by
    rw [BitVec.add_assoc]
    exact BitVec.sub_add_cancel sp 608#32
  have hSvSub584 : (spB + 584#32) + (-584#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  have hOutYWrap : (pOut + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hOutZWrap : (pOut + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hQYWrap : (pQ + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  let cal := { p384CalleeOfRf st0.data.regs with
    sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 }
  -- Call 1: `memcpy(pOut + 48, pQ + 48, 48)`
  obtain ⟨st2c, hC1, hPc2c, hRa2c, hA0_1, hA1_1, hA2_1, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call3 (tr := [(0x6009090c#32, 4, .ADDI .a1 .s1 (.int64 48)),
      (0x60090910#32, 4, .ADDI .a0 .s2 (.int64 48)),
      (0x60090914#32, 4, .ADDI .a2 .x0 (.int64 48))]) (by decide +kernel) hPc2
      (pcCall := 0x60090918#32) (target := PC_MEMCPY) (hi := 0) (lo := 1866)
      (vA0 := st2.data.regs.X18 + 48#32) (vA1 := st2.data.regs.X9 + 48#32)
      (vA2 := 0#32 + 48#32) rfl
  have hS1_2 : st2.data.regs.X9 = pQ := congrArg P384Callee.s1 hCal2
  have hS2_2 : st2.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal2
  obtain ⟨_, st3, h1, hPc3, _, _, hAbi3, hMem3⟩ :=
    memcpy_fe12_spec (xDst := oldY) (xSrc := qy)
      (frame := stackSep spB 268 wsSp ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
        (fe12Arr (spB + 8#32) 12 vals0 ⋆ ((P384Region.word (spB + 584#32) 6 wSv).asSep ⋆
        (fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆
        (jacSep pP x y z ⋆ (fe12Sep pQ qx ⋆ (P384RodataSep ⋆ frame)))))))))
      hPc2c hRa2c (by decide)
      (by simpa [hS2_2] using hA0_1) (by simpa [hS1_2] using hA1_1) (by simpa using hA2_1)
      hOutYWrap hQYWrap (by
          rw [hDm2c]
          unfold jacSep at hMem2 ⊢
          unfold affSep at hMem2
          dsimp only [spB]
          fperm)
  have hCal3 : p384CalleeOfRf st3.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 2: `memcpy(pOut, pQ, 48)`
  obtain ⟨st3c, hC2, hPc3c, hRa3c, hA0_2, hA1_2, hA2_2, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call3 (tr := [(0x60090920#32, 4, .ADDI .a2 .x0 (.int64 48)),
      (0x60090924#32, 2, .ADD .a0 .x0 .s2), (0x60090926#32, 2, .ADD .a1 .x0 .s1)])
      (by decide +kernel) hPc3 (pcCall := 0x60090928#32) (target := PC_MEMCPY) (hi := 0) (lo :=
        1850)
      (vA0 := 0#32 + st3.data.regs.X18) (vA1 := 0#32 + st3.data.regs.X9)
      (vA2 := 0#32 + 48#32) rfl
  have hS1_3 : st3.data.regs.X9 = pQ := congrArg P384Callee.s1 hCal3
  have hS2_3 : st3.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal3
  obtain ⟨_, st4, h2, hPc4, _, _, hAbi4, hMem4⟩ :=
    memcpy_fe12_spec (xDst := oldX) (xSrc := qx)
      (frame := stackSep spB 268 wsSp ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
        (fe12Arr (spB + 8#32) 12 vals0 ⋆ ((P384Region.word (spB + 584#32) 6 wSv).asSep ⋆
        (fe12Sep (pOut + 48#32) qy ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆
        (jacSep pP x y z ⋆ (fe12Sep (pQ + 48#32) qy ⋆ (P384RodataSep ⋆ frame)))))))))
      hPc3c hRa3c (by decide)
      (by simpa [hS2_3] using hA0_2) (by simpa [hS1_3] using hA1_2) (by simpa using hA2_2)
      (by omega) (by omega) (by
        rw [hDm3c]
        unfold jacSep at hMem3 ⊢
        fperm)
  have hCal4 : p384CalleeOfRf st4.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Arg setup + restore + tail-call `memcpy(pOut + 96, RO_R_MOD_P, 48)`
  obtain ⟨_, st4b, hP4b, hPc4b, hR4b, hOut4b, hDm4b⟩ :=
    p384Trace_pure_checkpoint (tr := trAddZ0Args) (by decide +kernel) hPc4
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st4.data.regs.X18 + 96#32, RO_R_MOD_P, 0#32 + 48#32, p384CalleeOfRf st4.data.regs) rfl
  have hS2_4 : st4.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal4
  have hA0_4b : st4b.data.regs.X10 = pOut + 96#32 :=
    ((hR4b .a0).trans (congrArg Prod.fst hOut4b)).trans (by rw [hS2_4])
  have hA1_4b : st4b.data.regs.X11 = RO_R_MOD_P :=
    (hR4b .a1).trans (congrArg (fun q => q.2.1) hOut4b)
  have hA2_4b : st4b.data.regs.X12 = 48#32 := by
    have h1 : st4b.data.regs.get .a2 = 48#32 := by
      simpa using (hR4b .a2).trans (congrArg (fun q => q.2.2.1) hOut4b)
    exact h1
  have hCal4b : p384CalleeOfRf st4b.data.regs = cal := by
    rw [callee_eq_sym (fun _ _ => rfl) hR4b (congrArg (fun q => q.2.2.2) hOut4b), hCal4]
  let frT : Mem 32 → Prop :=
    stackSep spB 268 wsSp ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
    (fe12Arr (spB + 8#32) 12 vals0 ⋆ (fe12Sep pOut qx ⋆ (fe12Sep (pOut + 48#32) qy ⋆
    (fe12Sep (pOut + 96#32) oldZ ⋆ (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆
    (P384RodataSep ⋆ frame))))))))
  let mT : P384Mem := { P384Mem.empty with r0 := .word (spB + 584#32) 6 wSv }
  let crT := (CryptoRegsV2.ofRegFile st4b.data.regs).set .sp (.ptr 0 (spB + 584#32) (-584#32))
  have hSp4b : st4b.data.regs.get .sp = spB := congrArg P384Callee.sp hCal4b
  have hMT : (⟨0x60090940#32, crT, mT⟩ : P384SymState).Matches frT st4b :=
    ⟨hPc4b, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mT st4b.data.regs)
      .sp (.ptr 0 (spB + 584#32) (-584#32)) rfl (by
          rw [hSp4b]
          exact hSvSub584.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 146) (n := 6) (m := 152) hSpBAl hSpBWrap
        (by decide)) (by
          rw [hDm4b]
          dsimp only [frT]
          unfold affSep
          fperm)⟩
  let cExp : P384Callee :=
    { p384CalleeOfRf st4b.data.regs with
      sp := (spB + 584#32) + ((-584#32 : BitVec 32) + 608#32),
      s0 := wSv 4, s1 := wSv 3, s2 := wSv 2, s3 := wSv 1, s4 := wSv 0 }
  obtain ⟨_, wSv5, st5a, hP5b, hPc5a, hAg5, hMem5a, hOut5⟩ :=
    p384Trace_mem1_checkpoint (tr := trAddZ0Rest) (by decide +kernel) hMT
      (fun r _ => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        p384CalleeOfSym r))
      (wSv 5, st4b.data.regs.X10, st4b.data.regs.X11, st4b.data.regs.X12, cExp) rfl
  obtain ⟨st5, hTail, hPc5, hR5b, hDm5b⟩ :=
      p384Step_tailcall_at 0x6009095a#32 PC_MEMCPY 0 1800 hPc5a
  have hAbi5 : P384AbiPreserved st0.data.regs st5.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCal5 : p384CalleeOfSym _ = cExp := congrArg (fun q => q.2.2.2.2) hOut5
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_t1 hR5b),
      p384CalleeOfRf_eq_of_agree hAg5, hCal5]
    dsimp only [cExp]
    rw [hCal4b, hSv0, hSv1, hSv2, hSv3, hSv4,
      show ((-584#32 : BitVec 32) + 608#32) = 24#32 from rfl, hSvAdd24]
    dsimp only [cal]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 268) (nPad := 2) (nSlots := 12) (nSave := 6)
      (wsCal := wsSp) (wPad := wPad0) (wSv := wSv5) (vals := vals0)
      (frame := fe12Sep pOut qx ⋆ (fe12Sep (pOut + 48#32) qy ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame))))))
      (dmem := st5.data.dmem) (by omega)
      (by
          rw [hDm5b]
          dsimp only [frT, spB] at hMem5a ⊢
          rw [show BitVec.ofNat 32 (4 * (2 + 12 * 12 + 6)) = 608#32 from rfl,
            show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
            show BitVec.ofNat 32 (4 * (2 + 12 * 12)) = 584#32 from rfl]
          fperm)
  obtain ⟨roRest, hRo⟩ := rodata_pull_R_MOD_P
  obtain ⟨_, stF, hCp, hPcF, hRaF, _, hAbiCp, hMemF⟩ :=
    memcpy_fe12_spec (xDst := oldZ) (xSrc := R_MOD_P_FE)
      (frame := stackSep sp 420 wsSp' ⋆ (fe12Sep pOut qx ⋆ (fe12Sep (pOut + 48#32) qy ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (roRest ⋆ frame)))))) hPc5
      ((hR5b .ra (by decide)).trans ((hAg5 .ra).1.trans ((congrArg Prod.fst hOut5).trans hSv5)))
        hRaAl
      (by simpa [hA0_4b] using ((hR5b .a0 (by decide)).trans ((hAg5 .a0).1.trans (congrArg (fun q =>
        q.2.1) hOut5))))
      (by simpa [hA1_4b] using ((hR5b .a1 (by decide)).trans ((hAg5 .a1).1.trans (congrArg (fun q =>
        q.2.2.1) hOut5))))
      (by simpa [hA2_4b] using ((hR5b .a2 (by decide)).trans ((hAg5 .a2).1.trans (congrArg (fun q =>
        q.2.2.2.1) hOut5))))
      hOutZWrap (by decide) (by
          rw [hRo] at hMerged
          fperm)
  exact ⟨_, stF, wsSp',
    (((hC1.trans h1).trans (hC2.trans h2)).trans ((hP4b.trans hP5b).trans hTail)).trans hCp,
    hPcF, hRaF, hAbi5.trans hAbiCp, by
      rw [hRo]
      unfold jacSep at hMemF ⊢
      fperm⟩

/-! ## 3. Nonzero-`Z` Setup (`0x6009_0962..0x6009_09bc`: `z1z1, u2, s2, h, r`) -/

private theorem pt_add_setup {st0 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP pQ : BitVec 32} {x y z qx qy : Fe12}
    {ws0 : Nat → BitVec 32} {vals0 : Nat → Fe12} {restF : Mem 32 → Prop}
    (hPc0 : st0.pc = p384Pc64 0x60090962#32)
    (hCal0 : p384CalleeOfRf st0.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1072 ≤ spB.toNat)
    (hArrAl : (spB + 8#32).toNat % 4 = 0) (hArrWrap : (spB + 8#32).toNat + 48 * 12 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hPYAl : (pP + 48#32).toNat % 4 = 0) (hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hPZAl : (pP + 96#32).toNat % 4 = 0) (hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32)
    (hQAl : pQ.toNat % 4 = 0) (hQWrap : pQ.toNat + 96 ≤ 2 ^ 32)
    (hQYAl : (pQ + 48#32).toNat % 4 = 0) (hQYWrap : (pQ + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hQxLt : fe12Val qx < p384) (hQyLt : fe12Val qy < p384)
    (hMem0 : st0.data.dmem =⋆ stackSep spB 268 ws0 ⋆
      (fe12Arr (spB + 8#32) 12 vals0 ⋆
      (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))) :
    let z1z1 := montSqr (fe12Val z)
    let u2 := montMul (fe12Val qx) z1z1
    let s2 := montMul (fe12Val qy) (montMul (fe12Val z) z1z1)
    let h := fpSub u2 (fe12Val x)
    let r := fpSub s2 (fe12Val y)
    ∃ n st6 ws6 vals6, P384SafeSteps n st0 st6 ∧
      st6.pc = p384Pc64 0x600909bc#32 ∧
      p384CalleeOfRf st6.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                  s3 := pP + 48#32, s4 := pP + 96#32 } ∧
      vals6 3 = fe12OfNat h ∧ vals6 4 = fe12OfNat r ∧
      st6.data.dmem =⋆ stackSep spB 268 ws6 ⋆
        (fe12Arr (spB + 8#32) 12 vals6 ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF)))) := by
  intro z1z1 u2 s2 h r
  let z3 := montMul (fe12Val z) z1z1
  let base := spB + 8#32
  have hPXWrap : pP.toNat + 48 ≤ 2 ^ 32 := by omega
  have hQXWrap : pQ.toNat + 48 ≤ 2 ^ 32 := by omega
  -- Call 1: `z1z1 = z^2`
  obtain ⟨stC, hC1, hPcC, hRaC, hA0, hA1, hAbiC, hDmC⟩ :=
    p384Pure_then_call2 (tr := [(0x60090962#32, 2, .ADDI .a0 .sp (.int64 8)),
      (0x60090964#32, 2, .ADD .a1 .x0 .s4)]) (by decide +kernel) hPc0 (pcCall := 0x60090966#32)
      (target := PC_FE_SQR) (hi := 0) (lo := -218)
      (vA0 := st0.data.regs.X2 + 8#32) (vA1 := 0#32 + st0.data.regs.X20) rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal0
  have hS4_0 : st0.data.regs.X20 = pP + 96#32 := congrArg P384Callee.s4 hCal0
  obtain ⟨_, st1, ws1, h1, hPc1, hAbi1, hMem1⟩ :=
    arr_fe_sqr_ext (base := base) (nCal := 268) (n := 12) (dst := 0) (vals := vals0) (wsSp := ws0)
      (a := z) (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (affSep pQ qx qy ⋆ restF)))
      (by omega) (by omega) (by omega) hArrWrap hPcC hRaC (by decide)
      ((hAbiC .sp rfl).trans hSp0) hSpBAl
      (by
        rw [addSlot_addr]
        simpa [hSp0] using hA0) (by simpa [hS4_0] using hA1)
      hPZAl hPZWrap hZLt (by
          rw [hDmC]
          unfold jacSep at hMem0
          fperm)
  let vals1 := fe12Upd vals0 0 (fe12OfNat z1z1)
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi1), hCal0]
  -- Call 2: `u2 = qx * z1z1`
  obtain ⟨stC, hC2, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x6009096e#32, 2, .ADDI .a0 .sp (.int64 56)),
      (0x60090970#32, 2, .ADDI .a2 .sp (.int64 8)), (0x60090972#32, 2, .ADD .a1 .x0 .s1)])
      (by decide +kernel) hPc1 (pcCall := 0x60090974#32) (target := PC_FE_MUL) (hi := 0) (lo :=
        -250)
      (vA0 := st1.data.regs.X2 + 56#32) (vA1 := 0#32 + st1.data.regs.X9)
      (vA2 := st1.data.regs.X2 + 8#32) rfl
  have hv1_0 : vals1 0 = fe12OfNat z1z1 := by simp [vals1]
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  have hS1_1 : st1.data.regs.X9 = pQ := congrArg P384Callee.s1 hCal1
  obtain ⟨_, st2, ws2, h2, hPc2, hAbi2, hMem2⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 1) (src := 0) (vals := vals1)
      (wsSp := ws1) (a := qx) (frame := jacSep pP x y z ⋆ (fe12Sep (pQ + 48#32) qy ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPcC hRaC (by decide) ((hAbiC .sp rfl).trans hSp1) hSpBAl
      (by
        rw [addSlot_addr]
        simpa [hSp1] using hA0) (by simpa [hS1_1] using hA1)
      (by
        rw [addSlot_addr]
        simpa [hSp1] using hA2) hQAl hQXWrap hQxLt
      (by
        rw [hv1_0, fe12Val_ofNat_p384 (montSqr_lt _)]
        exact montSqr_lt _)
      (by
        rw [hDmC]
        unfold affSep at hMem1
        unfold jacSep
        fperm)
  rw [hv1_0, fe12Val_ofNat_p384 (montSqr_lt _)] at hMem2
  let vals2 := fe12Upd vals1 1 (fe12OfNat u2)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi2), hCal1]
  -- Call 3: `s1 += 48; z3 = z * z1z1`
  let c2bRaw : P384Callee := { p384CalleeOfRf st2.data.regs with s1 := st2.data.regs.X9 + 48#32 }
  obtain ⟨_, st2b, hP2b, hPc2b, hR2b, hOut2b, hDm2b⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x6009097c#32, 4, .ADDI .s1 .s1 (.int64 48)),
      (0x60090980#32, 2, .ADDI .a0 .sp (.int64 536)),
      (0x60090982#32, 2, .ADDI .a2 .sp (.int64 8)), (0x60090984#32, 2, .ADD .a1 .x0 .s4)])
      (by decide +kernel) hPc2
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st2.data.regs.X2 + 536#32, 0#32 + st2.data.regs.X20, st2.data.regs.X2 + 8#32, c2bRaw) rfl
  obtain ⟨st2c, hCall3, hPc2c, hRa2c, hR2c, hDm2c⟩ :=
    p384Step_call_at 0x60090986#32 PC_FE_MUL 0 (-268) hPc2b
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  have hS1_2 : st2.data.regs.X9 = pQ := congrArg P384Callee.s1 hCal2
  have hS4_2 : st2.data.regs.X20 = pP + 96#32 := congrArg P384Callee.s4 hCal2
  have hCal2c : p384CalleeOfRf st2c.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut, s4 := pP + 96#32 } := by
    rw [callee_eq_sym (p384AbiPreserved_of_ne_ra hR2c) hR2b (congrArg (fun q => q.2.2.2) hOut2b)]
    dsimp only [c2bRaw]
    rw [hCal2, hS1_2]
  have hv2_0 : vals2 0 = fe12OfNat z1z1 := by simp [vals2, hv1_0, fe12Upd]
  obtain ⟨_, st3, ws3, h3, hPc3, hAbi3, hMem3⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 11) (src := 0) (vals := vals2)
      (wsSp := ws2) (a := z)
      (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (affSep pQ qx qy ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc2c hRa2c (by decide) (congrArg P384Callee.sp hCal2c) hSpBAl
      (by
        rw [addSlot_addr]
        simpa [hSp2] using
          ((hR2c .a0 (by decide)).trans ((hR2b .a0).trans (congrArg Prod.fst hOut2b))))
      (by simpa [hS4_2] using ((hR2c .a1 (by decide)).trans ((hR2b .a1).trans (congrArg (fun q =>
        q.2.1) hOut2b))))
      (by
        rw [addSlot_addr]
        simpa [hSp2] using ((hR2c .a2 (by decide)).trans ((hR2b .a2).trans (congrArg (fun q =>
          q.2.2.1) hOut2b))))
      hPZAl hPZWrap hZLt (by
          rw [hv2_0, fe12Val_ofNat_p384 (montSqr_lt _)]
          exact montSqr_lt _)
      (by
        rw [hDm2c, hDm2b]
        unfold jacSep at hMem2
        unfold affSep
        fperm)
  rw [hv2_0, fe12Val_ofNat_p384 (montSqr_lt _)] at hMem3
  let vals3 := fe12Upd vals2 11 (fe12OfNat z3)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi3, hCal2c]
  -- Call 4: `s2 = qy * z3`
  obtain ⟨stC, hC4, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x6009098e#32, 2, .ADDI .a0 .sp (.int64 104)),
      (0x60090990#32, 2, .ADDI .a2 .sp (.int64 536)), (0x60090992#32, 2, .ADD .a1 .x0 .s1)])
      (by decide +kernel) hPc3 (pcCall := 0x60090994#32) (target := PC_FE_MUL) (hi := 0) (lo :=
        -282)
      (vA0 := st3.data.regs.X2 + 104#32) (vA1 := 0#32 + st3.data.regs.X9)
      (vA2 := st3.data.regs.X2 + 536#32) rfl
  have hv3_11 : vals3 11 = fe12OfNat z3 := by simp [vals3]
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  have hS1_3 : st3.data.regs.X9 = pQ + 48#32 := congrArg P384Callee.s1 hCal3
  obtain ⟨_, st4, ws4, h4, hPc4, hAbi4, hMem4⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 2) (src := 11) (vals := vals3)
      (wsSp := ws3) (a := qy) (frame := jacSep pP x y z ⋆ (fe12Sep pQ qx ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPcC hRaC (by decide) ((hAbiC .sp rfl).trans hSp3) hSpBAl
      (by
        rw [addSlot_addr]
        simpa [hSp3] using hA0) (by simpa [hS1_3] using hA1)
      (by
        rw [addSlot_addr]
        simpa [hSp3] using hA2) hQYAl hQYWrap hQyLt
      (by
        rw [hv3_11, fe12Val_ofNat_p384 (montMul_lt _ _)]
        exact montMul_lt _ _)
      (by
        rw [hDmC]
        unfold affSep at hMem3
        unfold jacSep
        fperm)
  rw [hv3_11, fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem4
  let vals4 := fe12Upd vals3 2 (fe12OfNat s2)
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi4), hCal3]
  -- Call 5: `h = u2 - x`
  obtain ⟨stC, hC5, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x6009099c#32, 2, .ADDI .a0 .sp (.int64 152)),
      (0x6009099e#32, 2, .ADDI .a1 .sp (.int64 56)), (0x600909a0#32, 2, .ADD .a2 .x0 .s0)])
      (by decide +kernel) hPc4 (pcCall := 0x600909a2#32) (target := PC_FE_SUB) (hi := 0) (lo :=
        -268)
      (vA0 := st4.data.regs.X2 + 152#32) (vA1 := st4.data.regs.X2 + 56#32)
      (vA2 := 0#32 + st4.data.regs.X8) rfl
  have hv4_1 : vals4 1 = fe12OfNat u2 := by simp [vals4, vals3, vals2, fe12Upd]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  have hS0_4 : st4.data.regs.X8 = pP := congrArg P384Callee.s0 hCal4
  obtain ⟨_, st5, ws5, h5, hPc5, hAbi5, hMem5⟩ :=
    arr_fe_sub_ext2 (base := base) (nCal := 268) (n := 12) (dst := 3) (src := 1) (vals := vals4)
      (wsSp := ws4) (b := x)
      (frame := fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ (affSep pQ qx qy ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPcC hRaC (by decide) ((hAbiC .sp rfl).trans hSp4) hSpBAl
      (by
        rw [addSlot_addr]
        simpa [hSp4] using hA0)
      (by
        rw [addSlot_addr]
        simpa [hSp4] using hA1) (by simpa [hS0_4] using hA2) hPAl hPXWrap
      (by
        rw [hv4_1, fe12Val_ofNat_p384 (montMul_lt _ _)]
        exact montMul_lt _ _) hXLt
      (by
        rw [hDmC]
        unfold jacSep at hMem4
        unfold affSep
        fperm)
  rw [hv4_1, fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem5
  let vals5 := fe12Upd vals4 3 (fe12OfNat h)
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi5), hCal4]
  -- Call 6: `s3 = s0 + 48; r = s2 - y`
  let c5bRaw : P384Callee := { p384CalleeOfRf st5.data.regs with s3 := st5.data.regs.X8 + 48#32 }
  obtain ⟨_, st5b, hP5b, hPc5b, hR5b, hOut5b, hDm5b⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x600909aa#32, 4, .ADDI .s3 .s0 (.int64 48)),
      (0x600909ae#32, 2, .ADDI .a0 .sp (.int64 200)),
      (0x600909b0#32, 2, .ADDI .a1 .sp (.int64 104)), (0x600909b2#32, 2, .ADD .a2 .x0 .s3)])
      (by decide +kernel) hPc5
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st5.data.regs.X2 + 200#32, st5.data.regs.X2 + 104#32,
        0#32 + (st5.data.regs.X8 + 48#32), c5bRaw) rfl
  obtain ⟨st5c, hCall6, hPc5c, hRa5c, hR5c, hDm5c⟩ :=
    p384Step_call_at 0x600909b4#32 PC_FE_SUB 0 (-286) hPc5b
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  have hS0_5 : st5.data.regs.X8 = pP := congrArg P384Callee.s0 hCal5
  have hCal5c : p384CalleeOfRf st5c.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [callee_eq_sym (p384AbiPreserved_of_ne_ra hR5c) hR5b (congrArg (fun q => q.2.2.2) hOut5b)]
    dsimp only [c5bRaw]
    rw [hCal5, hS0_5]
  have hv5_2 : vals5 2 = fe12OfNat s2 := by simp [vals5, vals4, fe12Upd]
  obtain ⟨_, st6, ws6, h6, hPc6, hAbi6, hMem6⟩ :=
    arr_fe_sub_ext2 (base := base) (nCal := 268) (n := 12) (dst := 4) (src := 2) (vals := vals5)
      (wsSp := ws5) (b := y)
      (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ (affSep pQ qx qy ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc5c hRa5c (by decide) (congrArg P384Callee.sp hCal5c) hSpBAl
      (by
        rw [addSlot_addr]
        simpa [hSp5] using
          ((hR5c .a0 (by decide)).trans ((hR5b .a0).trans (congrArg Prod.fst hOut5b))))
      (by
        rw [addSlot_addr]
        simpa [hSp5] using ((hR5c .a1 (by decide)).trans ((hR5b .a1).trans (congrArg (fun q =>
          q.2.1) hOut5b))))
      (by simpa [hS0_5] using ((hR5c .a2 (by decide)).trans ((hR5b .a2).trans (congrArg (fun q =>
        q.2.2.1) hOut5b))))
      hPYAl hPYWrap (by
          rw [hv5_2, fe12Val_ofNat_p384 (montMul_lt _ _)]
          exact montMul_lt _ _) hYLt
      (by
        rw [hDm5c, hDm5b]
        fperm)
  rw [hv5_2, fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem6
  let vals6 := fe12Upd vals5 4 (fe12OfNat r)
  exact ⟨_, st6, ws6, vals6,
    (((((hC1.trans h1).trans (hC2.trans h2)).trans ((hP2b.trans hCall3).trans h3)).trans
      (hC4.trans h4)).trans (hC5.trans h5)).trans ((hP5b.trans hCall6).trans h6),
    hPc6, by rw [p384CalleeOfRf_eq_of_abi hAbi6, hCal5c],
    by simp [vals6, vals5, fe12Upd], by simp [vals6],
    by
      dsimp only [base] at hMem6
      unfold jacSep
      fperm⟩

/-! ## 4. Generic Add Body (`0x6009_09e2..0x6009_0aaa`, 13 calls + `JAL`) -/

private theorem pt_add_main {st0 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP pQ : BitVec 32}
    {oldX oldY oldZ x y z : Fe12} {h r : Nat}
    {ws0 : Nat → BitVec 32} {vals0 : Nat → Fe12} {restF : Mem 32 → Prop}
    (hPc0 : st0.pc = p384Pc64 0x600909e2#32)
    (hCal0 : p384CalleeOfRf st0.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1072 ≤ spB.toNat)
    (hArrAl : (spB + 8#32).toNat % 4 = 0) (hArrWrap : (spB + 8#32).toNat + 48 * 12 ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hPYAl : (pP + 48#32).toNat % 4 = 0) (hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hPZAl : (pP + 96#32).toNat % 4 = 0) (hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hHLt : h < p384) (hRLt : r < p384)
    (hV3 : vals0 3 = fe12OfNat h) (hV4 : vals0 4 = fe12OfNat r)
    (hMem0 : st0.data.dmem =⋆ stackSep spB 268 ws0 ⋆
      (fe12Arr (spB + 8#32) 12 vals0 ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF))))) :
    let hh := montSqr h
    let hhh := montMul h hh
    let v := montMul (fe12Val x) hh
    let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd v v)
    let y3 := fpSub (montMul r (fpSub v x3)) (montMul (fe12Val y) hhh)
    let z3 := montMul (fe12Val z) h
    ∃ n stF wsF valsF, P384SafeSteps n st0 stF ∧
      stF.pc = p384Pc64 0x60090aaa#32 ∧
      p384CalleeOfRf stF.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                  s3 := pP + 48#32, s4 := pP + 96#32 } ∧
      stF.data.dmem =⋆ stackSep spB 268 wsF ⋆
        (fe12Arr (spB + 8#32) 12 valsF ⋆
        (jacSep pOut (fe12OfNat x3) (fe12OfNat y3) (fe12OfNat z3) ⋆
        (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))) := by
  intro hh hhh v x3 y3 z3
  let r2 := montSqr r
  let t9 := fpSub r2 hhh
  let v2 := fpAdd v v
  let vx3 := fpSub v x3
  let rvx := montMul r vx3
  let yh3 := montMul (fe12Val y) hhh
  let base := spB + 8#32
  let cal :=
    { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
              s3 := pP + 48#32, s4 := pP + 96#32 }
  let frP := jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ restF)
  have hPXWrap : pP.toNat + 48 ≤ 2 ^ 32 := by omega
  have hOutYWrap : (pOut + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hOutZWrap : (pOut + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hSt : P384SafeSteps 0 st0 st0 := P384SafeStepsGen.refl st0
  have hPc := hPc0
  have hCal : p384CalleeOfRf st0.data.regs = cal := hCal0
  have hM : st0.data.dmem =⋆ stackSep spB 268 ws0 ⋆ (fe12Arr base 12 vals0 ⋆ (P384RodataSep ⋆
      frP)) := by
    dsimp only [base, frP]
    fperm
  let st := st0
  let ws := ws0
  -- Calls 1..2: `hh, hhh`
  add_un 0x600909e2#32, PC_FE_SQR, -346, 5, 3, montSqr, arr_fe_sqr_slot, hHLt
  add_bin 0x600909ee#32, PC_FE_MUL, -378, 6, 3, 5, montMul, arr_fe_mul_slot, hHLt, (montSqr_lt _)
  -- Call 3: `v = x * hh`
  obtain ⟨stC, hC3, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x600909fc#32, 2, .ADDI .a0 .sp (.int64 344)),
      (0x600909fe#32, 2, .ADDI .a2 .sp (.int64 248)), (0x60090a00#32, 2, .ADD .a1 .x0 .s0)])
      (by decide +kernel) hPc (pcCall := 0x60090a02#32) (target := PC_FE_MUL) (hi := 0) (lo := -392)
      (vA0 := st.data.regs.X2 + 344#32) (vA1 := 0#32 + st.data.regs.X8)
      (vA2 := st.data.regs.X2 + 248#32) rfl
  have hSp2 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS0_2 : st.data.regs.X8 = pP := congrArg P384Callee.s0 hCal
  dsimp only [AddMem] at hM
  rw [show (P384RodataSep ⋆ frP) = (fe12Sep pP x ⋆ (P384RodataSep ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆
        restF))))) by
    dsimp only [frP]
    unfold jacSep
    sep_perm] at hM
  obtain ⟨_, st, ws, h3, hPc, hAbi3, hM⟩ := by
    refine arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 7) (src := 5) (wsSp := ws)
      (a := x) (frame := jacSep pOut oldX oldY oldZ ⋆ (fe12Sep (pP + 48#32) y ⋆
        (fe12Sep (pP + 96#32) z ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap hPcC hRaC (by decide)
      ((hAbiC .sp rfl).trans hSp2) hSpBAl (by
          rw [addSlot_addr]
          simpa [hSp2] using hA0)
      (by simpa [hS0_2] using hA1) (by
        rw [addSlot_addr]
        simpa [hSp2] using hA2) hPAl hPXWrap hXLt
      ?_ (by
          rw [hDmC]
          exact hM)
    simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff]
    rw [fe12Val_ofNat_p384 (montSqr_lt _)]
    exact montSqr_lt _
  simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff] at hM
  rw [fe12Val_ofNat_p384 (montSqr_lt _)] at hM
  change st.data.dmem =⋆ stackSep spB 268 ws ⋆ (fe12Arr base 12 (fe12Upd _ 7 (fe12OfNat v)) ⋆
    _) at hM
  rw [show (fe12Sep pP x ⋆ (P384RodataSep ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ restF))))) =
      (P384RodataSep ⋆ frP) by
        dsimp only [frP]
        unfold jacSep
        sep_perm] at hM
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi3), hCal]
  have hSt := hSt.trans (hC3.trans h3)
  -- Calls 4..9: `r2, t9, v2, x3, vx3, rvx`
  add_un 0x60090a0a#32, PC_FE_SQR, -386, 10, 4, montSqr, arr_fe_sqr_slot, hRLt
  add_bin 0x60090a16#32, PC_FE_SUB, -390, 9, 10, 6, fpSub, arr_fe_sub_slot, (montSqr_lt _),
    (montMul_lt _ _)
  add_un 0x60090a24#32, PC_FE_DBL, -474, 11, 7, fpDbl, arr_fe_dbl_slot, (montMul_lt _ _)
  add_bin 0x60090a30#32, PC_FE_SUB, -416, 8, 9, 11, fpSub, arr_fe_sub_slot, (fpSub_lt _ _),
    (fpAdd_lt _ _)
  add_bin 0x60090a3e#32, PC_FE_SUB, -430, 10, 7, 8, fpSub, arr_fe_sub_slot, (montMul_lt _ _),
    (fpSub_lt _ _)
  add_bin 0x60090a4c#32, PC_FE_MUL, -472, 9, 4, 10, montMul, arr_fe_mul_slot, hRLt, (fpSub_lt _ _)
  -- Call 10: `yh3 = y * hhh` -> `slot 11`
  obtain ⟨stC, hC10, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x60090a5a#32, 2, .ADDI .a0 .sp (.int64 536)),
      (0x60090a5c#32, 2, .ADDI .a2 .sp (.int64 296)), (0x60090a5e#32, 2, .ADD .a1 .x0 .s3)])
      (by decide +kernel) hPc (pcCall := 0x60090a60#32) (target := PC_FE_MUL) (hi := 0) (lo := -486)
      (vA0 := st.data.regs.X2 + 536#32) (vA1 := 0#32 + st.data.regs.X19)
      (vA2 := st.data.regs.X2 + 296#32) rfl
  have hSp9 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS3_9 : st.data.regs.X19 = pP + 48#32 := congrArg P384Callee.s3 hCal
  dsimp only [AddMem] at hM
  rw [show (P384RodataSep ⋆ frP) = (fe12Sep (pP + 48#32) y ⋆ (P384RodataSep ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ restF))))) by
    dsimp only [frP]
    unfold jacSep
    sep_perm] at hM
  obtain ⟨_, st, ws, h10, hPc, hAbi10, hM⟩ := by
    refine arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 11) (src :=
      6) (wsSp := ws)
      (a := y) (frame := jacSep pOut oldX oldY oldZ ⋆ (fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆
        restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap hPcC hRaC (by decide)
      ((hAbiC .sp rfl).trans hSp9) hSpBAl (by
          rw [addSlot_addr]
          simpa [hSp9] using hA0)
      (by simpa [hS3_9] using hA1) (by
        rw [addSlot_addr]
        simpa [hSp9] using hA2) hPYAl hPYWrap hYLt
      ?_ (by
          rw [hDmC]
          exact hM)
    simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff]
    rw [fe12Val_ofNat_p384 (montMul_lt _ _)]
    exact montMul_lt _ _
  simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff] at hM
  rw [fe12Val_ofNat_p384 (montMul_lt _ _)] at hM
  change st.data.dmem =⋆ stackSep spB 268 ws ⋆ (fe12Arr base 12 (fe12Upd _ 11 (fe12OfNat yh3)) ⋆
    _) at hM
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi10), hCal]
  have hSt := hSt.trans (hC10.trans h10)
  -- Call 11: `y3 = rvx - yh3` -> `pOut + 48`
  obtain ⟨stC, hC11, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x60090a68#32, 4, .ADDI .a0 .s2 (.int64 48)),
      (0x60090a6c#32, 2, .ADDI .a1 .sp (.int64 440)),
      (0x60090a6e#32, 2, .ADDI .a2 .sp (.int64 536))]) (by decide +kernel) hPc
      (pcCall := 0x60090a70#32) (target := PC_FE_SUB) (hi := 0) (lo := -474)
      (vA0 := st.data.regs.X18 + 48#32) (vA1 := st.data.regs.X2 + 440#32)
      (vA2 := st.data.regs.X2 + 536#32) rfl
  have hSp10 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS2_10 : st.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal
  rw [show (fe12Sep (pP + 48#32) y ⋆ (P384RodataSep ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ restF))))) =
      (fe12Sep (pOut + 48#32) oldY ⋆ (P384RodataSep ⋆
        (fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆ (jacSep pP x y z ⋆ restF))))) by
    unfold jacSep
    sep_perm] at hM
  obtain ⟨_, st, ws, h11, hPc, hAbi11, hM⟩ := by
    refine arr_fe_sub_to_out (base := base) (nCal := 268) (n := 12) (s1 := 9) (s2 :=
      11) (wsSp := ws)
      (old := oldY) (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆ (jacSep pP x y z ⋆
        restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap hOutYWrap
      hPcC hRaC (by decide) ((hAbiC .sp rfl).trans hSp10) hSpBAl (by simpa [hS2_10] using hA0)
      (by
        rw [addSlot_addr]
        simpa [hSp10] using hA1) (by
            rw [addSlot_addr]
            simpa [hSp10] using hA2)
      ?_ ?_ (by
          rw [hDmC]
          exact hM)
    · simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff]
      rw [fe12Val_ofNat_p384 (montMul_lt _ _)]
      exact montMul_lt _ _
    · simp only [fe12Upd, eq_self, ↓reduceIte]
      rw [fe12Val_ofNat_p384 (montMul_lt _ _)]
      exact montMul_lt _ _
  simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff] at hM
  rw [fe12Val_ofNat_p384 (montMul_lt _ _), fe12Val_ofNat_p384 (montMul_lt _ _)] at hM
  change st.data.dmem =⋆ stackSep spB 268 ws ⋆ (fe12Arr base 12 _ ⋆
    (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆ _)) at hM
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi11), hCal]
  have hSt := hSt.trans (hC11.trans h11)
  -- Call 12: `z3 = z * h` -> `pOut + 96`
  obtain ⟨stC, hC12, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x60090a78#32, 4, .ADDI .a0 .s2 (.int64 96)),
      (0x60090a7c#32, 2, .ADDI .a2 .sp (.int64 152)), (0x60090a7e#32, 2, .ADD .a1 .x0 .s4)])
      (by decide +kernel) hPc (pcCall := 0x60090a80#32) (target := PC_FE_MUL) (hi := 0) (lo := -518)
      (vA0 := st.data.regs.X18 + 96#32) (vA1 := 0#32 + st.data.regs.X20)
      (vA2 := st.data.regs.X2 + 152#32) rfl
  have hSp11 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS2_11 : st.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal
  have hS4_11 : st.data.regs.X20 = pP + 96#32 := congrArg P384Callee.s4 hCal
  rw [show (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆ (P384RodataSep ⋆
      (fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆ (jacSep pP x y z ⋆ restF))))) =
      (fe12Sep (pOut + 96#32) oldZ ⋆ (fe12Sep (pP + 96#32) z ⋆ (P384RodataSep ⋆
        (fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆
          (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ restF))))))) by
    unfold jacSep
    sep_perm] at hM
  obtain ⟨_, st, ws, h12, hPc, hAbi12, hM⟩ := by
    refine arr_fe_mul_ext_to_out (base := base) (pOut := pOut + 96#32) (nCal := 268) (n := 12)
      (src := 3) (wsSp := ws) (old := oldZ) (a := z)
      (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆
        (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ restF))))
      (by omega) (by omega) (by omega) hArrAl hArrWrap hOutZWrap hPZAl hPZWrap
      hPcC hRaC (by decide) ((hAbiC .sp rfl).trans hSp11) hSpBAl (by simpa [hS2_11] using hA0)
      (by simpa [hS4_11] using hA1) (by
        rw [addSlot_addr]
        simpa [hSp11] using hA2) hZLt ?_
      (by
        rw [hDmC]
        exact hM)
    simp only [fe12Upd, Nat.reduceEqDiff, ↓reduceIte, hV3]
    rw [fe12Val_ofNat_p384 hHLt]
    exact hHLt
  simp only [fe12Upd, Nat.reduceEqDiff, ↓reduceIte, hV3] at hM
  rw [fe12Val_ofNat_p384 hHLt] at hM
  have hCal : p384CalleeOfRf st.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi12), hCal]
  have hSt := hSt.trans (hC12.trans h12)
  -- Call 13: `memcpy(pOut, slot 8, 48)` -> `x3`, then `JAL +18` to `0x6009_0aaa`
  obtain ⟨stC, hC13, hPcC, hRaC, hA0, hA1, hA2, hAbiC, hDmC⟩ :=
    p384Pure_then_call3 (tr := [(0x60090a88#32, 2, .ADDI .a1 .sp (.int64 392)),
      (0x60090a8a#32, 4, .ADDI .a2 .x0 (.int64 48)), (0x60090a8e#32, 2, .ADD .a0 .x0 .s2)])
      (by decide +kernel) hPc (pcCall := 0x60090a90#32) (target := PC_MEMCPY) (hi := 0) (lo := 1490)
      (vA0 := 0#32 + st.data.regs.X18) (vA1 := st.data.regs.X2 + 392#32)
      (vA2 := 0#32 + 48#32) rfl
  have hSp12 : st.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  have hS2_12 : st.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal
  obtain ⟨_, st7a, h13, hPc7a, hAbi13, hM⟩ :=
    arr_memcpy_to_out (base := base) (pOut := pOut) (n := 12) (src := 8) (old := oldX)
      (frame := stackSep spB 268 ws ⋆ (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆
        (fe12Sep (pOut + 96#32) (fe12OfNat z3) ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))))
      (by omega) hArrWrap (by omega) hPcC hRaC (by decide)
      (by simpa [hS2_12] using hA0) (by
        rw [addSlot_addr]
        simpa [hSp12] using hA1)
      (by simpa using hA2) (by
        rw [hDmC]
        unfold jacSep
        fperm)
  simp only [fe12Upd, eq_self, ↓reduceIte, Nat.reduceEqDiff] at hM
  obtain ⟨stF, hJmp, hPcF, hRF, hDmF⟩ := p384Step_j_at 0x60090a98#32 0x60090aaa#32 2 18 hPc7a
  exact ⟨_, stF, ws, _, (hSt.trans (hC13.trans h13)).trans hJmp, hPcF,
    by rw [hRF, p384CalleeOfRf_eq_of_abi (hAbiC.trans hAbi13), hCal],
    by
      rw [hDmF]
      unfold jacSep at hM ⊢
      dsimp only [base] at hM
      fperm⟩

/-! ## 5. Shared Epilogue (`0x6009_0aaa..0x6009_0ac4`) -/

private theorem pt_add_epilogue {st0 stE : MachineState 32}
    {ra sp pOut pP pQ : BitVec 32} {rx ry rz x y z qx qy : Fe12}
    {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 1680 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s0) (hSv5 : wSv 5 = ra)
    (hPcE : stE.pc = p384Pc64 0x60090aaa#32)
    (hCalE : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 608#32, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
        s3 := pP + 48#32, s4 := pP + 96#32 })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 608#32) 268 wsCal ⋆
      ((P384Region.word (sp - 608#32) 2 wPad0).asSep ⋆
      (fe12Arr ((sp - 608#32) + 8#32) 12 valsE ⋆
      ((P384Region.word ((sp - 608#32) + 584#32) 6 wSv).asSep ⋆
      (jacSep pOut rx ry rz ⋆
      (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 420 wsSp' ⋆
        (jacSep pOut rx ry rz ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 608#32
  have hSpBToNat : spB.toNat = sp.toNat - 608 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 608 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd24 : (spB + 584#32) + 24#32 = sp := by
    rw [BitVec.add_assoc]
    exact BitVec.sub_add_cancel sp 608#32
  have hSvSub584 : (spB + 584#32) + (-584#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let frEpi : Mem 32 → Prop :=
    stackSep spB 268 wsCal ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
    (fe12Arr (spB + 8#32) 12 valsE ⋆
    (jacSep pOut rx ry rz ⋆ (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame))))))
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 584#32) 6 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 584#32) (-584#32))
  have hSpE : stE.data.regs.get .sp = spB := congrArg P384Callee.sp hCalE
  have hME : (⟨0x60090aaa#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 584#32) (-584#32)) rfl (by
          rw [hSpE]
          exact hSvSub584.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 146) (n := 6) (m := 152) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frEpi, spB]
          fperm)⟩
  let cFExp : P384Callee :=
    { p384CalleeOfRf stE.data.regs with
      sp := (spB + 584#32) + ((-584#32 : BitVec 32) + 608#32),
      s0 := wSv 4, s1 := wSv 3, s2 := wSv 2, s3 := wSv 1, s4 := wSv 0 }
  obtain ⟨_, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint (tr := trAddEpi) (by decide +kernel) hME
      (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r)) (wSv 5, cFExp) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
    (hAgF .ra).1.trans ((congrArg Prod.fst hOutF).trans hSv5)
  have hAbiF : P384AbiPreserved st0.data.regs stF.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCalF : p384CalleeOfSym _ = cFExp := congrArg Prod.snd hOutF
    rw [p384CalleeOfRf_eq_of_agree hAgF, hCalF]
    dsimp only [cFExp]
    rw [hCalE, hSv0, hSv1, hSv2, hSv3, hSv4,
      show ((-584#32 : BitVec 32) + 608#32) = 24#32 from rfl, hSvAdd24]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 268) (nPad := 2) (nSlots := 12) (nSave := 6)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSvF) (vals := valsE)
      (frame := jacSep pOut rx ry rz ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame))))
      (dmem := stF.data.dmem) (by omega)
      (by dsimp only [frEpi, spB] at hMemF ⊢
          rw [show BitVec.ofNat 32 (4 * (2 + 12 * 12 + 6)) = 608#32 from rfl,
            show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
            show BitVec.ofNat 32 (4 * (2 + 12 * 12)) = 584#32 from rfl]
          fperm)
  exact ⟨_, ⟨stF.data, p384Pc64 ra⟩, wsSp',
    hPF.trans (p384Step_ret_at 0x60090ac4#32 2 hPcF hRaF hRaAl), rfl, hRaF, hAbiF, hMerged⟩

/-! ## 6. Nonzero-`Z` Dispatch Helper (`0x6009_09bc..0x6009_0aaa`) -/

private theorem pt_add_nonzero_dispatch {st6 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP pQ : BitVec 32}
    {oldX oldY oldZ x y z qx qy : Fe12}
    {ws6 : Nat → BitVec 32} {vals6 : Nat → Fe12} {restF : Mem 32 → Prop}
    (hPc6 : st6.pc = p384Pc64 0x600909bc#32)
    (hCal6 : p384CalleeOfRf st6.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1072 ≤ spB.toNat)
    (hArrAl : (spB + 8#32).toNat % 4 = 0) (hArrWrap : (spB + 8#32).toNat + 48 * 12 ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hPYAl : (pP + 48#32).toNat % 4 = 0) (hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hPZAl : (pP + 96#32).toNat % 4 = 0) (hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hZ0 : fe12Val z ≠ 0)
    (hV3 : vals6 3 = fe12OfNat (fpSub (montMul (fe12Val qx) (montSqr (fe12Val z))) (fe12Val x)))
    (hV4 : vals6 4 = fe12OfNat (fpSub (montMul (fe12Val qy)
      (montMul (fe12Val z) (montSqr (fe12Val z)))) (fe12Val y)))
    (hMem6 : st6.data.dmem =⋆ stackSep spB 268 ws6 ⋆
      (fe12Arr (spB + 8#32) 12 vals6 ⋆
      (jacSep pOut oldX oldY oldZ ⋆
      (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF)))))) :
    let res := ptAddMixedMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ (fe12Val qx, fe12Val qy)
    ∃ n stE wsE valsE, P384SafeSteps n st6 stE ∧
      stE.pc = p384Pc64 0x60090aaa#32 ∧
      p384CalleeOfRf stE.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                  s3 := pP + 48#32, s4 := pP + 96#32 } ∧
      stE.data.dmem =⋆ stackSep spB 268 wsE ⋆
        (fe12Arr (spB + 8#32) 12 valsE ⋆
        (jacSep pOut (fe12OfNat res.X) (fe12OfNat res.Y) (fe12OfNat res.Z) ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))) := by
  let h := fpSub (montMul (fe12Val qx) (montSqr (fe12Val z))) (fe12Val x)
  let r := fpSub (montMul (fe12Val qy) (montMul (fe12Val z) (montSqr (fe12Val z)))) (fe12Val y)
  have hHLt : h < p384 := fpSub_lt _ _
  have hRLt : r < p384 := fpSub_lt _ _
  let base := spB + 8#32
  let cal :=
    { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
              s3 := pP + 48#32, s4 := pP + 96#32 }
  obtain ⟨st6c, hC1, hPc6c, hRa6c, hA0_1, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call1 (tr := [(0x600909bc#32, 2, .ADDI .a0 .sp (.int64 152))])
      (by decide +kernel) hPc6 (pcCall := 0x600909be#32) (target := PC_IS_ZERO)
      (hi := 0) (lo := 448) (vA0 := st6.data.regs.X2 + 152#32) rfl
  obtain ⟨rH, hOpH, _⟩ := fe12Arr_open1 (base := base) (n := 12) (j := 3) (vals := vals6) (by omega)
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  obtain ⟨_, st7, hIzH, hPc7, _, hA0_7, hAbi7, hMem7⟩ :=
    is_zero_spec (pA := base + BitVec.ofNat 32 (48 * 3)) (a := vals6 3)
      (frame := stackSep spB 268 ws6 ⋆ (rH ⋆ (jacSep pOut oldX oldY oldZ ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))))
      hPc6c hRa6c (by decide) (by
          rw [addSlot_addr]
          simpa [hSp6] using hA0_1)
      (fe12Arr_slot_align hArrAl hArrWrap (by omega)) (fe12Arr_slot_wrap hArrWrap (by omega))
      (by
        rw [hDm6c]
        rw [hOpH] at hMem6
        fperm)
  rw [hV3, fe12Val_ofNat_p384 hHLt] at hA0_7
  have hMem7' : st7.data.dmem =⋆ stackSep spB 268 ws6 ⋆
      (fe12Arr (spB + 8#32) 12 vals6 ⋆ (jacSep pOut oldX oldY oldZ ⋆
      (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))) := by
    dsimp only [base] at hOpH
    rw [hOpH]
    fperm
  have hCal7 : p384CalleeOfRf st7.data.regs = cal := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  have hBrH := p384Step_beq_at 0x600909c6#32 2 .a0 .x0 28 hPc7
  have hX0_7 : st7.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_7, hX0_7] at hBrH
  by_cases hH0 : h = 0
  · simp only [hH0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrH ⊢
    rw [show 0x600909c6#32 + BitVec.ofNat 32 2 = 0x600909c8#32 by decide] at hBrH
    obtain ⟨st7c, hC2, hPc7c, hRa7c, hA0_2, hAbi7c, hDm7c⟩ :=
      p384Pure_then_call1 (tr := [(0x600909c8#32, 2, .ADDI .a0 .sp (.int64 200))])
        (by decide +kernel) (st0 := ⟨st7.data, p384Pc64 0x600909c8#32⟩) rfl
        (pcCall := 0x600909ca#32) (target := PC_IS_ZERO)
        (hi := 0) (lo := 436) (vA0 := st7.data.regs.X2 + 200#32) rfl
    obtain ⟨rR, hOpR, _⟩ := fe12Arr_open1 (base := base) (n := 12) (j := 4) (vals :=
        vals6) (by omega)
    have hSp7 : st7.data.regs.X2 = spB := congrArg P384Callee.sp hCal7
    obtain ⟨_, st8, hIzR, hPc8, _, hA0_8, hAbi8, hMem8⟩ :=
      is_zero_spec (pA := base + BitVec.ofNat 32 (48 * 4)) (a := vals6 4)
        (frame := stackSep spB 268 ws6 ⋆ (rR ⋆ (jacSep pOut oldX oldY oldZ ⋆
          (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))))
        hPc7c hRa7c (by decide) (by
            rw [addSlot_addr]
            simpa [hSp7] using hA0_2)
        (fe12Arr_slot_align hArrAl hArrWrap (by omega)) (fe12Arr_slot_wrap hArrWrap (by omega))
        (by
          rw [hDm7c]
          rw [hOpR] at hMem7'
          fperm)
    rw [hV4, fe12Val_ofNat_p384 hRLt] at hA0_8
    have hMem8' : st8.data.dmem =⋆ stackSep spB 268 ws6 ⋆
        (fe12Arr (spB + 8#32) 12 vals6 ⋆ (jacSep pOut oldX oldY oldZ ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))) := by
      dsimp only [base] at hOpR
      rw [hOpR]
      fperm
    have hCal8 : p384CalleeOfRf st8.data.regs = cal := by
      rw [p384CalleeOfRf_eq_of_abi (hAbi7c.trans hAbi8), hCal7]
    have hBrR := p384Step_beq_at 0x600909d2#32 2 .a0 .x0 200 hPc8
    have hX0_8 : st8.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_8, hX0_8] at hBrR
    by_cases hR0 : r = 0
    · rw [show ptAddMixedMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ (fe12Val qx, fe12Val qy) =
        ptDoubleMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ by
          unfold ptAddMixedMont
          simp only [hZ0, show fpSub (montMul (fe12Val qx) (montSqr (fe12Val z))) (fe12Val x) =
            0 from hH0,
            show fpSub (montMul (fe12Val qy) (montMul (fe12Val z) (montSqr (fe12Val z))))
              (fe12Val y) = 0 from hR0, ↓reduceIte]]
      simp only [hR0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrR
      rw [show 0x600909d2#32 + BitVec.ofNat 32 2 = 0x600909d4#32 by decide] at hBrR
      obtain ⟨st8c, hCD, hPc8c, hRa8c, hA0_D, hA1_D, hAbi8c, hDm8c⟩ :=
        p384Pure_then_call2 (tr := [(0x600909d4#32, 2, .ADD .a0 .x0 .s2),
          (0x600909d6#32, 2, .ADD .a1 .x0 .s0)]) (by decide +kernel)
          (st0 := ⟨st8.data, p384Pc64 0x600909d4#32⟩) rfl (pcCall := 0x600909d8#32)
          (target := PC_PT_DOUBLE) (hi := 0) (lo := 1172)
          (vA0 := 0#32 + st8.data.regs.X18) (vA1 := 0#32 + st8.data.regs.X8) rfl
      have hSp8 : st8.data.regs.X2 = spB := congrArg P384Callee.sp hCal8
      have hS0_8 : st8.data.regs.X8 = pP := congrArg P384Callee.s0 hCal8
      have hS2_8 : st8.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal8
      obtain ⟨_, st9a, ws9, hD, hPc9a, _, hAbi9, hMem9a⟩ :=
        pt_double_spec (oldX := oldX) (oldY := oldY) (oldZ := oldZ) (x := x) (y := y) (z := z)
          (wsSp := ws6) (frame := fe12Arr (spB + 8#32) 12 vals6 ⋆ (affSep pQ qx qy ⋆ restF))
          hPc8c hRa8c (by decide) ((hAbi8c .sp rfl).trans hSp8) hSpBAl hSpBGe
          (by simpa [hS2_8] using hA0_D) (by simpa [hS0_8] using hA1_D)
          hOutWrap hPAl hPWrap hXLt hYLt hZLt (by
              rw [hDm8c]
              fperm)
      obtain ⟨st9, hJmp, hPc9, hR9, hDm9⟩ := p384Step_j_at 0x600909e0#32 0x60090aaa#32 2 202 hPc9a
      exact ⟨_, st9, ws9, vals6,
        (((((hC1.trans hIzH).trans hBrH).trans (hC2.trans hIzR)).trans hBrR).trans
          (hCD.trans hD)).trans hJmp, hPc9,
        by rw [hR9, p384CalleeOfRf_eq_of_abi (hAbi8c.trans hAbi9), hCal8], by
          rw [hDm9]
          fperm⟩
    · rw [show ptAddMixedMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ (fe12Val qx, fe12Val qy) =
        JacPt.inf by
          unfold ptAddMixedMont
          simp only [hZ0, show fpSub (montMul (fe12Val qx) (montSqr (fe12Val z))) (fe12Val x) =
            0 from hH0,
            show fpSub (montMul (fe12Val qy) (montMul (fe12Val z) (montSqr (fe12Val z))))
              (fe12Val y) ≠ 0 from hR0, ↓reduceIte]]
      simp only [hR0, ↓reduceIte, beq_self_eq_true] at hBrR
      rw [show 0x600909d2#32 + (200 : Int64).toBitVec.setWidth 32 = 0x60090a9a#32 by decide] at hBrR
      obtain ⟨st8c, hCM, hPc8c, hRa8c, hA0_M, hA1_M, hA2_M, hAbi8c, hDm8c⟩ :=
        p384Pure_then_call3 (tr := [(0x60090a9a#32, 4, .ADDI .a2 .x0 (.int64 144)),
          (0x60090a9e#32, 2, .ADD .a0 .x0 .s2), (0x60090aa0#32, 2, .ADDI .a1 .x0 (.int64 0))])
          (by decide +kernel) (st0 := ⟨st8.data, p384Pc64 0x60090a9a#32⟩) rfl
          (pcCall := 0x60090aa2#32) (target := PC_MEMSET) (hi := 0) (lo := 1494)
          (vA0 := 0#32 + st8.data.regs.X18) (vA1 := 0#32 + 0#32) (vA2 := 0#32 + 144#32) rfl
      have hS2_8 : st8.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal8
      obtain ⟨_, st9, hM, hPc9, _, _, hAbi9, hMem9⟩ :=
        memset_jac_zero_spec (oldX := oldX) (oldY := oldY) (oldZ := oldZ)
          (frame := stackSep spB 268 ws6 ⋆ (fe12Arr (spB + 8#32) 12 vals6 ⋆
            (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆
              restF))))) hPc8c hRa8c (by decide)
          (by simpa [hS2_8] using hA0_M) (by simpa using hA1_M) (by simpa using hA2_M)
          hOutWrap (by
              rw [hDm8c]
              fperm)
      have hZFe : fe12OfNat 0 = ZERO_FE :=
        fe12Val_injective (by rw [fe12Val_ZERO, fe12Val_ofNat_p384 p384_pos])
      exact ⟨_, st9, ws6, vals6,
        ((((hC1.trans hIzH).trans hBrH).trans (hC2.trans hIzR)).trans hBrR).trans (hCM.trans hM),
        hPc9, by rw [p384CalleeOfRf_eq_of_abi (hAbi8c.trans hAbi9), hCal8],
        by
          simp only [JacPt.inf, hZFe]
          fperm⟩
  · dsimp only
    rw [show ptAddMixedMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ (fe12Val qx, fe12Val qy) =
      let hh := montSqr h
      let hhh := montMul h hh
      let v := montMul (fe12Val x) hh
      let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd v v)
      ⟨x3, fpSub (montMul r (fpSub v x3)) (montMul (fe12Val y) hhh), montMul (fe12Val z) h⟩ from by
      unfold ptAddMixedMont
      simp only [hZ0, show fpSub (montMul (fe12Val qx) (montSqr (fe12Val z))) (fe12Val x) ≠ 0 from
        hH0, ↓reduceIte]
      rfl]
    simp only [hH0, ↓reduceIte, beq_self_eq_true] at hBrH
    rw [show 0x600909c6#32 + (28 : Int64).toBitVec.setWidth 32 = 0x600909e2#32 by decide] at hBrH
    obtain ⟨_, stB, wsB, valsB, hB, hPcB, hCalB, hMemB⟩ :=
      pt_add_main (st0 := ⟨st7.data, p384Pc64 0x600909e2#32⟩) (c0 := c0)
        (spB := spB) (pOut := pOut) (pP := pP) (pQ := pQ)
        (oldX := oldX) (oldY := oldY) (oldZ := oldZ) (x := x) (y := y) (z := z)
        (ws0 := ws6) (vals0 := vals6) (restF := affSep pQ qx qy ⋆ restF)
        rfl hCal7 hSpBAl hSpBGe hArrAl hArrWrap hOutWrap hPAl hPWrap hPYAl hPYWrap hPZAl hPZWrap
        hXLt hYLt hZLt hHLt hRLt hV3 hV4 (by fperm)
    exact ⟨_, stB, wsB, valsB, ((hC1.trans hIzH).trans hBrH).trans hB, hPcB, hCalB, by fperm⟩

/-! ## 7. Main Lifting Theorem: `pt_add_spec` (`0x6009_08dc`, 1680 B = 420 words) -/

/-- Exact RV32IMAC lifting of `pt_add(out, P, Q)` (`0x6009_08dc`, 1680 B stack) matching
`ptAddMixedMont` across all 4 branches (`P.Z = 0`, `P = Q`, `P = -Q`, and generic addition)! -/
theorem pt_add_spec {st0 : MachineState 32} {ra sp pOut pP pQ : BitVec 32}
    {oldX oldY oldZ x y z qx qy : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_PT_ADD)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 1680 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pP)
    (hA2 : st0.data.regs.get .a2 = pQ)
    (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hQAl : pQ.toNat % 4 = 0) (hQWrap : pQ.toNat + 96 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hQxLt : fe12Val qx < p384) (hQyLt : fe12Val qy < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 420 wsSp ⋆
      (jacSep pOut oldX oldY oldZ ⋆
      (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame))))) :
    let res := ptAddMixedMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ (fe12Val qx, fe12Val qy)
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 420 wsSp' ⋆
        (jacSep pOut (fe12OfNat res.X) (fe12OfNat res.Y) (fe12OfNat res.Z) ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 608#32
  have hSpBToNat : spB.toNat = sp.toNat - 608 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 608 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hArrAl : (spB + 8#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hArrWrap : (spB + 8#32).toNat + 48 * 12 ≤ 2 ^ 32 := by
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
  have hQYAl : (pQ + 48#32).toNat % 4 = 0 := bv32_add_align4 hQAl (by decide) (by omega)
  have hQYWrap : (pQ + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hSvAdd24 : (spB + 584#32) + 24#32 = sp := by
    rw [BitVec.add_assoc]
    exact BitVec.sub_add_cancel sp 608#32
  have hSvSub584 : (spB + 584#32) + (-584#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit := frameFe12Arr_split sp 268 2 12 6 wsSp (by omega)
  dsimp only at hSpSplit
  rw [show (268 + (2 + 12 * 12 + 6)) = 420 from rfl,
    show BitVec.ofNat 32 (4 * (2 + 12 * 12 + 6)) = 608#32 from rfl,
    show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
    show BitVec.ofNat 32 (4 * (2 + 12 * 12)) = 584#32 from rfl] at hSpSplit
  rw [hSpSplit] at hMem
  let vals0 : Nat → Fe12 := fun j => wordsToFe12 (fun i => wsSp (268 + 2 + 12 * j + i))
  let wPad0 : Nat → BitVec 32 := fun i => wsSp (268 + i)
  let frPro : Mem 32 → Prop :=
    stackSep spB 268 wsSp ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
    (fe12Arr (spB + 8#32) 12 vals0 ⋆
    (jacSep pOut oldX oldY oldZ ⋆
    (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame))))))
  let m0 : P384Mem :=
    { P384Mem.empty with r0 := .word (spB + 584#32) 6 (fun i => wsSp (268 + 2 + 12 * 12 + i)) }
  let cr0 := ((CryptoRegsV2.ofRegFile st0.data.regs).set .sp
    (.ptr 0 (spB + 584#32) 24#32)).set .ra (.val ra)
  have hM0 : (⟨PC_PT_ADD, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      .sp (.ptr 0 (spB + 584#32) 24#32) rfl (by
          rw [hSp]
          exact hSvAdd24.symm))
      .ra (.val ra) trivial hRa,
      p384Mem1_matches (bv32_word_valid_of_off (off := 146) (n := 6) (m := 152) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frPro, vals0, wPad0, spB]
          fperm)⟩
  let spM584 : BitVec 32 := (spB + 584#32) + (-584#32 : BitVec 32)
  obtain ⟨_, wSv, st0b, hP0b, hPc0b, hAg0b, hMem0b, hOut0b⟩ :=
    p384Trace_mem1_checkpoint (tr := trAddPro1) (by decide +kernel) hM0
      (fun r w => (w 0, w 1, w 2, w 3, w 4, w 5,
        (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (c0.s4, c0.s3, c0.s2, c0.s1, c0.s0, ra,
        st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12, { c0 with sp := spM584 }) rfl
  have hSv0 : wSv 0 = c0.s4 := congrArg Prod.fst hOut0b
  have hSv1 : wSv 1 = c0.s3 := congrArg (fun q => q.2.1) hOut0b
  have hSv2 : wSv 2 = c0.s2 := congrArg (fun q => q.2.2.1) hOut0b
  have hSv3 : wSv 3 = c0.s1 := congrArg (fun q => q.2.2.2.1) hOut0b
  have hSv4 : wSv 4 = c0.s0 := congrArg (fun q => q.2.2.2.2.1) hOut0b
  have hSv5 : wSv 5 = ra := congrArg (fun q => q.2.2.2.2.2.1) hOut0b
  have hA0_0b : st0b.data.regs.X10 = pOut :=
    (hAg0b .a0).1.trans ((congrArg (fun q => q.2.2.2.2.2.2.1) hOut0b).trans hA0)
  have hA1_0b : st0b.data.regs.X11 = pP :=
    (hAg0b .a1).1.trans ((congrArg (fun q => q.2.2.2.2.2.2.2.1) hOut0b).trans hA1)
  have hA2_0b : st0b.data.regs.X12 = pQ :=
    (hAg0b .a2).1.trans ((congrArg (fun q => q.2.2.2.2.2.2.2.2.1) hOut0b).trans hA2)
  have hCal0b : p384CalleeOfRf st0b.data.regs = { c0 with sp := spB } := by
    have hEq : p384CalleeOfSym _ = { c0 with sp := spM584 } :=
      congrArg (fun q => q.2.2.2.2.2.2.2.2.2) hOut0b
    rw [p384CalleeOfRf_eq_of_agree hAg0b, hEq]
    dsimp only [spM584]
    rw [hSvSub584]
  let c1Raw : P384Callee :=
    { p384CalleeOfRf st0b.data.regs with
      s0 := 0#32 + st0b.data.regs.X11, s1 := 0#32 + st0b.data.regs.X12,
      s2 := 0#32 + st0b.data.regs.X10, s4 := st0b.data.regs.X11 + 96#32 }
  obtain ⟨_, st1a, hP1b, hPc1a, hR1a, hOut1, hDm1a⟩ :=
    p384Trace_pure_checkpoint (tr := trAddPro2) (by decide +kernel) hPc0b
      (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (0#32 + (st0b.data.regs.X11 + 96#32), c1Raw) rfl
  obtain ⟨st1, hCallIz, hPc1, hRa1, hR1b, hDm1b⟩ :=
    p384Step_call_at 0x60090902#32 PC_IS_ZERO 0 636 hPc1a
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [callee_eq_sym (p384AbiPreserved_of_ne_ra hR1b) hR1a (congrArg Prod.snd hOut1)]
    dsimp only [c1Raw]
    rw [hCal0b, hA0_0b, hA1_0b, hA2_0b]
    simp
  obtain ⟨_, st2, hIz, hPc2, _, hA0_2, hAbi2, hMem2⟩ :=
    is_zero_spec (a := z)
      (frame := stackSep spB 268 wsSp ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
        (fe12Arr (spB + 8#32) 12 vals0 ⋆ ((P384Region.word (spB + 584#32) 6 wSv).asSep ⋆
        (jacSep pOut oldX oldY oldZ ⋆
        (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame)))))))))
      hPc1 hRa1 (by decide)
      (by simpa [hA1_0b] using
        ((hR1b .a0 (by decide)).trans ((hR1a .a0).trans (congrArg Prod.fst hOut1))))
      hPZAl hPZWrap (by
          rw [hDm1b, hDm1a]
          dsimp only [frPro] at hMem0b
          unfold jacSep at hMem0b ⊢
          fperm)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2, hCal1]
  have hBrZ := p384Step_beq_at 0x6009090a#32 2 .a0 .x0 88 hPc2
  have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_2, hX0_2] at hBrZ
  by_cases hZ0 : fe12Val z = 0
  · dsimp only
    rw [show ptAddMixedMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ (fe12Val qx, fe12Val qy) =
        ⟨fe12Val qx, fe12Val qy, p384RMod⟩ by
          unfold ptAddMixedMont
          simp [hZ0],
      fe12OfNat_fe12Val_self, fe12OfNat_fe12Val_self, fe12OfNat_p384RMod]
    simp only [hZ0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrZ
    rw [show 0x6009090a#32 + BitVec.ofNat 32 2 = 0x6009090c#32 by decide] at hBrZ
    obtain ⟨_, stF, wsSp', hZ, hPcF, hRaF, hAbiF, hMemF⟩ :=
      pt_add_z0_branch (st2 := ⟨st2.data, p384Pc64 0x6009090c#32⟩)
        hSp hSpAl hSpGe hRaAl hOutWrap hQWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 rfl hCal2
        (by
          dsimp only [spB] at hMem2
          unfold jacSep at hMem2 ⊢
          fperm)
    exact ⟨_, stF, wsSp', ((((hP0b.trans hP1b).trans hCallIz).trans hIz).trans hBrZ).trans hZ,
      hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [hZ0, ↓reduceIte, beq_self_eq_true] at hBrZ
    rw [show 0x6009090a#32 + (88 : Int64).toBitVec.setWidth 32 = 0x60090962#32 by decide] at hBrZ
    let restPad : Mem 32 → Prop :=
      (P384Region.word spB 2 wPad0).asSep ⋆ ((P384Region.word (spB + 584#32) 6 wSv).asSep ⋆ frame)
    obtain ⟨_, st6, ws6, vals6, hS, hPc6, hCal6, hV3, hV4, hMem6⟩ :=
      pt_add_setup (st0 := ⟨st2.data, p384Pc64 0x60090962#32⟩) (c0 := c0)
        (spB := spB) (pOut := pOut) (pP := pP) (pQ := pQ) (x := x) (y := y) (z := z)
        (qx := qx) (qy := qy) (ws0 := wsSp) (vals0 := vals0)
        (restF := jacSep pOut oldX oldY oldZ ⋆ restPad)
        rfl hCal2 hSpBAl (by omega) hArrAl hArrWrap hPAl hPWrap hPYAl hPYWrap hPZAl hPZWrap
        hQAl hQWrap hQYAl hQYWrap hXLt hYLt hZLt hQxLt hQyLt
        (by
          dsimp only [restPad]
          unfold jacSep at hMem2 ⊢
          fperm)
    obtain ⟨_, stE, wsE, valsE, hD, hPcE, hCalE, hMemE⟩ :=
      pt_add_nonzero_dispatch (st6 := st6) (c0 := c0)
        (spB := spB) (pOut := pOut) (pP := pP) (pQ := pQ) (oldX := oldX) (oldY := oldY)
        (oldZ := oldZ) (x := x) (y := y) (z := z) (qx := qx) (qy := qy)
        (ws6 := ws6) (vals6 := vals6) (restF := restPad)
        hPc6 hCal6 hSpBAl (by omega) hArrAl hArrWrap hOutWrap hPAl hPWrap hPYAl hPYWrap
        hPZAl hPZWrap hXLt hYLt hZLt hZ0 hV3 hV4 (by
            dsimp only [restPad] at hMem6 ⊢
            fperm)
    obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      pt_add_epilogue hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4 hSv5
        hPcE hCalE (by
            dsimp only [restPad] at hMemE
            fperm)
    exact ⟨_, stF, wsSp',
      ((((((hP0b.trans hP1b).trans hCallIz).trans hIz).trans hBrZ).trans hS).trans hD).trans hE,
      hPcF, hRaF, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
