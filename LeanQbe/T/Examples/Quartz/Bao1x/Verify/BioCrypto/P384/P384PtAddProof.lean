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

/-! ## 1. Straight-Line Traces & Helpers for `pt_add` (`0x6009_08dc`) -/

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

private theorem chk_addPro1 : p384CheckTrace trAddPro1 := by decide +kernel
private theorem chk_addPro2 : p384CheckTrace trAddPro2 := by decide +kernel
private theorem chk_addZ0Args : p384CheckTrace trAddZ0Args := by decide +kernel
private theorem chk_addZ0Rest : p384CheckTrace trAddZ0Rest := by decide +kernel
private theorem chk_addEpi : p384CheckTrace trAddEpi := by decide +kernel

private theorem addSlot_addr (spB : BitVec 32) (j : Nat) :
    (spB + 8#32) + BitVec.ofNat 32 (48 * j) = spB + BitVec.ofNat 32 (8 + 48 * j) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

private theorem fe12Val_ofNat_p384 {v : Nat} (hv : v < p384) :
    fe12Val (fe12OfNat v) = v :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans hv p384_lt_R384)

private theorem fe12OfNat_p384RMod : fe12OfNat p384RMod = R_MOD_P_FE := by
  apply fe12Val_injective
  rw [fe12Val_R_MOD_P, fe12Val_ofNat_p384 p384RMod_lt]

private theorem fe12OfNat_fe12Val_self (x : Fe12) : fe12OfNat (fe12Val x) = x :=
  fe12Val_injective (fe12Val_fe12OfNat_of_lt (fe12Val_lt x))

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
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv5 : wSv 5 = ra)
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
    ∃ n stF wsSp', P384SafeSteps n st2 stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 420 wsSp' ⋆
        (jacSep pOut qx qy R_MOD_P_FE ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 608#32
  have hSpB : spB + 608#32 = sp := BitVec.sub_add_cancel sp 608#32
  have hSpBToNat : spB.toNat = sp.toNat - 608 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 608 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd24 : (spB + 584#32) + 24#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub584 : (spB + 584#32) + (-584#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  have hOutYWrap : (pOut + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hOutZWrap : (pOut + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hQYWrap : (pQ + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  -- Call 1: `memcpy(pOut + 48, pQ + 48, 48)`
  obtain ⟨st2c, hC1, hPc2c, hRa2c, hA0_1, hA1_1, hA2_1, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009090c#32, 4, .ADDI .a1 .s1 (.int64 48)),
        (0x60090910#32, 4, .ADDI .a0 .s2 (.int64 48)),
        (0x60090914#32, 4, .ADDI .a2 .x0 (.int64 48)) ])
      (by decide +kernel) hPc2 (pcCall := 0x60090918#32) (target := PC_MEMCPY)
      (hi := 0) (lo := 1866)
      (vA0 := st2.data.regs.X18 + 48#32) (vA1 := st2.data.regs.X9 + 48#32)
      (vA2 := 0#32 + 48#32) rfl
  have hS1_2 : st2.data.regs.X9 = pQ := congrArg P384Callee.s1 hCal2
  have hS2_2 : st2.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal2
  obtain ⟨n1, st3, h1, hPc3, _, _, hAbi3, hMem3⟩ :=
    memcpy_fe12_spec (xDst := oldY) (xSrc := qy)
      (frame := stackSep spB 268 wsSp ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
        (fe12Arr (spB + 8#32) 12 vals0 ⋆ ((P384Region.word (spB + 584#32) 6 wSv).asSep ⋆
        (fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆
        (jacSep pP x y z ⋆ (fe12Sep pQ qx ⋆ (P384RodataSep ⋆ frame)))))))))
      hPc2c hRa2c (by decide)
      (by simpa [hS2_2] using hA0_1) (by simpa [hS1_2] using hA1_1) (by simpa using hA2_1)
      hOutYWrap hQYWrap
      (by
        rw [hDm2c]
        unfold jacSep at hMem2 ⊢
        unfold affSep at hMem2
        dsimp only [spB]
        fperm)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 2: `memcpy(pOut, pQ, 48)`
  obtain ⟨st3c, hC2, hPc3c, hRa3c, hA0_2, hA1_2, hA2_2, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090920#32, 4, .ADDI .a2 .x0 (.int64 48)),
        (0x60090924#32, 2, .ADD .a0 .x0 .s2),
        (0x60090926#32, 2, .ADD .a1 .x0 .s1) ])
      (by decide +kernel) hPc3 (pcCall := 0x60090928#32) (target := PC_MEMCPY)
      (hi := 0) (lo := 1850)
      (vA0 := 0#32 + st3.data.regs.X18) (vA1 := 0#32 + st3.data.regs.X9)
      (vA2 := 0#32 + 48#32) rfl
  have hS1_3 : st3.data.regs.X9 = pQ := congrArg P384Callee.s1 hCal3
  have hS2_3 : st3.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal3
  obtain ⟨n2, st4, h2, hPc4, _, _, hAbi4, hMem4⟩ :=
    memcpy_fe12_spec (xDst := oldX) (xSrc := qx)
      (frame := stackSep spB 268 wsSp ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
        (fe12Arr (spB + 8#32) 12 vals0 ⋆ ((P384Region.word (spB + 584#32) 6 wSv).asSep ⋆
        (fe12Sep (pOut + 48#32) qy ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆
        (jacSep pP x y z ⋆ (fe12Sep (pQ + 48#32) qy ⋆ (P384RodataSep ⋆ frame)))))))))
      hPc3c hRa3c (by decide)
      (by simpa [hS2_3] using hA0_2) (by simpa [hS1_3] using hA1_2) (by simpa using hA2_2)
      (by omega) (by omega)
      (by
        rw [hDm3c]
        unfold jacSep at hMem3 ⊢
        fperm)
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Arg setup + restore + tail-call `memcpy(pOut + 96, RO_R_MOD_P, 48)`
  obtain ⟨r4b, st4b, hP4b, hPc4b, hR4b, hOut4b, hDm4b⟩ :=
    p384Trace_pure_checkpoint chk_addZ0Args hPc4
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st4.data.regs.X18 + 96#32, RO_R_MOD_P, 0#32 + 48#32, p384CalleeOfRf st4.data.regs) rfl
  have hS2_4 : st4.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal4
  have hA0_4b : st4b.data.regs.X10 = pOut + 96#32 := by
    have h1 : st4b.data.regs.get .a0 = pOut + 96#32 :=
      ((hR4b .a0).trans (congrArg Prod.fst hOut4b)).trans (by rw [hS2_4])
    exact h1
  have hA1_4b : st4b.data.regs.X11 = RO_R_MOD_P :=
    (hR4b .a1).trans (congrArg (fun q => q.2.1) hOut4b)
  have hA2_4b : st4b.data.regs.X12 = 48#32 := by
    have h1 : st4b.data.regs.get .a2 = 48#32 := by
      simpa using (hR4b .a2).trans (congrArg (fun q => q.2.2.1) hOut4b)
    exact h1
  have hCal4b : p384CalleeOfRf st4b.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [← hCal4]
    have hEq := congrArg (fun q => q.2.2.2) hOut4b
    unfold p384CalleeOfRf
    rw [hR4b .sp, hR4b .gp, hR4b .tp, hR4b .s0, hR4b .s1, hR4b .s2, hR4b .s3, hR4b .s4,
        hR4b .s5, hR4b .s6, hR4b .s7, hR4b .s8, hR4b .s9, hR4b .s10, hR4b .s11]
    exact hEq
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
      .sp (.ptr 0 (spB + 584#32) (-584#32)) rfl (by rw [hSp4b]; exact hSvSub584.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 146) (n := 6) (m := 152) hSpBAl hSpBWrap
        (by decide)) (by rw [hDm4b]; dsimp only [frT]; unfold affSep; fperm)⟩
  let spP24 : BitVec 32 := (spB + 584#32) + ((-584#32 : BitVec 32) + 608#32)
  let cExp : P384Callee :=
    { p384CalleeOfRf st4b.data.regs with
      sp := spP24, s0 := wSv 4, s1 := wSv 3, s2 := wSv 2, s3 := wSv 1, s4 := wSv 0 }
  obtain ⟨regs5, wSv5, st5a, hP5b, hPc5a, hAg5, hMem5a, hOut5⟩ :=
    p384Trace_mem1_checkpoint chk_addZ0Rest hMT
      (fun r _ => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        p384CalleeOfSym r))
      (wSv 5, st4b.data.regs.X10, st4b.data.regs.X11, st4b.data.regs.X12, cExp) rfl
  have hP5 := hP4b.trans hP5b
  obtain ⟨st5, hTail, hPc5, hR5b, hDm5b⟩ :=
    p384Step_tailcall_at 0x6009095a#32 PC_MEMCPY 0 1800 hPc5a
  have hAbi5 : P384AbiPreserved st0.data.regs st5.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCal5 : p384CalleeOfSym regs5 = cExp := congrArg (fun q => q.2.2.2.2) hOut5
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_t1 hR5b),
      p384CalleeOfRf_eq_of_agree hAg5, hCal5]
    dsimp only [cExp, spP24]
    rw [hCal4b, hSv0, hSv1, hSv2, hSv3, hSv4,
      show ((-584#32 : BitVec 32) + 608#32) = 24#32 from rfl, hSvAdd24]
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
  obtain ⟨nCp, stF, hCp, hPcF, hRaF, _, hAbiCp, hMemF⟩ :=
    memcpy_fe12_spec (xDst := oldZ) (xSrc := R_MOD_P_FE)
      (frame := stackSep sp 420 wsSp' ⋆ (fe12Sep pOut qx ⋆ (fe12Sep (pOut + 48#32) qy ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (roRest ⋆ frame))))))
      hPc5
      ((hR5b .ra (by decide)).trans
        ((hAg5 .ra).1.trans ((congrArg Prod.fst hOut5).trans hSv5)))
      hRaAl
      (by
        simpa [hA0_4b] using ((hR5b .a0 (by decide)).trans
          ((hAg5 .a0).1.trans (congrArg (fun q => q.2.1) hOut5))))
      (by
        simpa [hA1_4b] using ((hR5b .a1 (by decide)).trans
          ((hAg5 .a1).1.trans (congrArg (fun q => q.2.2.1) hOut5))))
      (by
        simpa [hA2_4b] using ((hR5b .a2 (by decide)).trans
          ((hAg5 .a2).1.trans (congrArg (fun q => q.2.2.2.1) hOut5))))
      hOutZWrap (by decide)
      (by rw [hRo] at hMerged; fperm)
  exact ⟨_, stF, wsSp', (((hC1.trans h1).trans (hC2.trans h2)).trans (hP5.trans hTail)).trans hCp,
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
      vals6 3 = fe12OfNat h ∧
      vals6 4 = fe12OfNat r ∧
      st6.data.dmem =⋆ stackSep spB 268 ws6 ⋆
        (fe12Arr (spB + 8#32) 12 vals6 ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF)))) := by
  let base := spB + 8#32
  have hPXWrap : pP.toNat + 48 ≤ 2 ^ 32 := by omega
  have hQXWrap : pQ.toNat + 48 ≤ 2 ^ 32 := by omega
  -- Call 1: `fe_sqr(slot 0, s4 = &p.z)` -> `z1z1`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090962#32, 2, .ADDI .a0 .sp (.int64 8)),
        (0x60090964#32, 2, .ADD .a1 .x0 .s4) ])
      (by decide +kernel) hPc0 (pcCall := 0x60090966#32) (target := PC_FE_SQR)
      (hi := 0) (lo := -218)
      (vA0 := st0.data.regs.X2 + 8#32) (vA1 := 0#32 + st0.data.regs.X20) rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal0
  have hS4_0 : st0.data.regs.X20 = pP + 96#32 := congrArg P384Callee.s4 hCal0
  obtain ⟨n1, st1, ws1, h1, hPc1, hAbi1, hMem1⟩ :=
    arr_fe_sqr_ext (base := base) (nCal := 268) (n := 12) (dst := 0) (vals := vals0)
      (wsSp := ws0) (a := z)
      (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (affSep pQ qx qy ⋆ restF)))
      (by omega) (by omega) (by omega) hArrWrap hPc0c hRa0c (by decide)
      ((hAbi0c .sp rfl).trans hSp0) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp0] using hA0_1) (by simpa [hS4_0] using hA1_1)
      hPZAl hPZWrap hZLt (by rw [hDm0c]; unfold jacSep at hMem0; fperm)
  let z1z1 := montSqr (fe12Val z)
  let vals1 := fe12Upd vals0 0 (fe12OfNat z1z1)
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1), hCal0]
  -- Call 2: `fe_mul(slot 1, s1 = &q.x, slot 0)` -> `u2`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hA2_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009096e#32, 2, .ADDI .a0 .sp (.int64 56)),
        (0x60090970#32, 2, .ADDI .a2 .sp (.int64 8)),
        (0x60090972#32, 2, .ADD .a1 .x0 .s1) ])
      (by decide +kernel) hPc1 (pcCall := 0x60090974#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -250)
      (vA0 := st1.data.regs.X2 + 56#32) (vA1 := 0#32 + st1.data.regs.X9)
      (vA2 := st1.data.regs.X2 + 8#32) rfl
  have hv1_0 : vals1 0 = fe12OfNat z1z1 := by simp [vals1]
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  have hS1_1 : st1.data.regs.X9 = pQ := congrArg P384Callee.s1 hCal1
  obtain ⟨n2, st2, ws2, h2, hPc2, hAbi2, hMem2⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 1) (src := 0) (vals := vals1)
      (wsSp := ws1) (a := qx) (frame := jacSep pP x y z ⋆ (fe12Sep (pQ + 48#32) qy ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc1c hRa1c (by decide) ((hAbi1c .sp rfl).trans hSp1) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp1] using hA0_2) (by simpa [hS1_1] using hA1_2)
      (by rw [addSlot_addr]; simpa [hSp1] using hA2_2) hQAl hQXWrap hQxLt
      (by rw [hv1_0, fe12Val_ofNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by
        rw [hDm1c]
        unfold affSep at hMem1
        unfold jacSep
        fperm)
  rw [hv1_0, fe12Val_ofNat_p384 (montSqr_lt _)] at hMem2
  let u2 := montMul (fe12Val qx) z1z1
  let vals2 := fe12Upd vals1 1 (fe12OfNat u2)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2), hCal1]
  -- `0x6009_097c`: `s1 += 48` + Call 3: `fe_mul(slot 11, s4 = &p.z, slot 0)` -> `z * z1z1`
  let c2bRaw : P384Callee := { p384CalleeOfRf st2.data.regs with s1 := st2.data.regs.X9 + 48#32 }
  obtain ⟨r2b, st2b, hP2b, hPc2b, hR2b, hOut2b, hDm2b⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x6009097c#32, 4, .ADDI .s1 .s1 (.int64 48)),
        (0x60090980#32, 2, .ADDI .a0 .sp (.int64 536)),
        (0x60090982#32, 2, .ADDI .a2 .sp (.int64 8)),
        (0x60090984#32, 2, .ADD .a1 .x0 .s4) ])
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
    have hEq : p384CalleeOfSym r2b = c2bRaw := congrArg (fun q => q.2.2.2) hOut2b
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR2c)]
    unfold p384CalleeOfRf
    rw [hR2b .sp, hR2b .gp, hR2b .tp, hR2b .s0, hR2b .s1, hR2b .s2, hR2b .s3, hR2b .s4,
        hR2b .s5, hR2b .s6, hR2b .s7, hR2b .s8, hR2b .s9, hR2b .s10, hR2b .s11]
    change p384CalleeOfSym r2b = _
    rw [hEq]
    dsimp only [c2bRaw]
    rw [hCal2, hS1_2]
  have hv2_0 : vals2 0 = fe12OfNat z1z1 := by simp [vals2, hv1_0, fe12Upd]
  obtain ⟨n3, st3, ws3, h3, hPc3, hAbi3, hMem3⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 11) (src := 0) (vals := vals2)
      (wsSp := ws2) (a := z)
      (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (affSep pQ qx qy ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc2c hRa2c (by decide) (congrArg P384Callee.sp hCal2c) hSpBAl
      (by
        rw [addSlot_addr]
        simpa [hSp2] using ((hR2c .a0 (by decide)).trans
          ((hR2b .a0).trans (congrArg Prod.fst hOut2b))))
      (by
        simpa [hS4_2] using ((hR2c .a1 (by decide)).trans
          ((hR2b .a1).trans (congrArg (fun q => q.2.1) hOut2b))))
      (by
        rw [addSlot_addr]
        simpa [hSp2] using ((hR2c .a2 (by decide)).trans
          ((hR2b .a2).trans (congrArg (fun q => q.2.2.1) hOut2b))))
      hPZAl hPZWrap hZLt
      (by rw [hv2_0, fe12Val_ofNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by
        rw [hDm2c, hDm2b]
        unfold jacSep at hMem2
        unfold affSep
        fperm)
  rw [hv2_0, fe12Val_ofNat_p384 (montSqr_lt _)] at hMem3
  let z3 := montMul (fe12Val z) z1z1
  let vals3 := fe12Upd vals2 11 (fe12OfNat z3)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi3, hCal2c]
  -- Call 4: `fe_mul(slot 2, s1 = &q.y, slot 11)` -> `s2`
  obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hA2_4, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009098e#32, 2, .ADDI .a0 .sp (.int64 104)),
        (0x60090990#32, 2, .ADDI .a2 .sp (.int64 536)),
        (0x60090992#32, 2, .ADD .a1 .x0 .s1) ])
      (by decide +kernel) hPc3 (pcCall := 0x60090994#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -282)
      (vA0 := st3.data.regs.X2 + 104#32) (vA1 := 0#32 + st3.data.regs.X9)
      (vA2 := st3.data.regs.X2 + 536#32) rfl
  have hv3_11 : vals3 11 = fe12OfNat z3 := by simp [vals3]
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  have hS1_3 : st3.data.regs.X9 = pQ + 48#32 := congrArg P384Callee.s1 hCal3
  obtain ⟨n4, st4, ws4, h4, hPc4, hAbi4, hMem4⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 2) (src := 11) (vals := vals3)
      (wsSp := ws3) (a := qy) (frame := jacSep pP x y z ⋆ (fe12Sep pQ qx ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp3] using hA0_4) (by simpa [hS1_3] using hA1_4)
      (by rw [addSlot_addr]; simpa [hSp3] using hA2_4) hQYAl hQYWrap hQyLt
      (by rw [hv3_11, fe12Val_ofNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by
        rw [hDm3c]
        unfold affSep at hMem3
        unfold jacSep
        fperm)
  rw [hv3_11, fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem4
  let s2 := montMul (fe12Val qy) z3
  let vals4 := fe12Upd vals3 2 (fe12OfNat s2)
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Call 5: `fe_sub(slot 3, slot 1, s0 = &p.x)` -> `h`
  obtain ⟨st4c, hC5, hPc4c, hRa4c, hA0_5, hA1_5, hA2_5, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009099c#32, 2, .ADDI .a0 .sp (.int64 152)),
        (0x6009099e#32, 2, .ADDI .a1 .sp (.int64 56)),
        (0x600909a0#32, 2, .ADD .a2 .x0 .s0) ])
      (by decide +kernel) hPc4 (pcCall := 0x600909a2#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -268)
      (vA0 := st4.data.regs.X2 + 152#32) (vA1 := st4.data.regs.X2 + 56#32)
      (vA2 := 0#32 + st4.data.regs.X8) rfl
  have hv4_1 : vals4 1 = fe12OfNat u2 := by simp [vals4, vals3, vals2, fe12Upd]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  have hS0_4 : st4.data.regs.X8 = pP := congrArg P384Callee.s0 hCal4
  obtain ⟨n5, st5, ws5, h5, hPc5, hAbi5, hMem5⟩ :=
    arr_fe_sub_ext2 (base := base) (nCal := 268) (n := 12) (dst := 3) (src := 1) (vals := vals4)
      (wsSp := ws4) (b := x)
      (frame := fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ (affSep pQ qx qy ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp4] using hA0_5)
      (by rw [addSlot_addr]; simpa [hSp4] using hA1_5) (by simpa [hS0_4] using hA2_5)
      hPAl hPXWrap
      (by rw [hv4_1, fe12Val_ofNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _) hXLt
      (by
        rw [hDm4c]
        unfold jacSep at hMem4
        unfold affSep
        fperm)
  rw [hv4_1, fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem5
  let h := fpSub u2 (fe12Val x)
  let vals5 := fe12Upd vals4 3 (fe12OfNat h)
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  -- `0x6009_09aa`: `s3 = s0 + 48` + Call 6: `fe_sub(slot 4, slot 2, s3 = &p.y)` -> `r`
  let c5bRaw : P384Callee := { p384CalleeOfRf st5.data.regs with s3 := st5.data.regs.X8 + 48#32 }
  obtain ⟨r5b, st5b, hP5b, hPc5b, hR5b, hOut5b, hDm5b⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x600909aa#32, 4, .ADDI .s3 .s0 (.int64 48)),
        (0x600909ae#32, 2, .ADDI .a0 .sp (.int64 200)),
        (0x600909b0#32, 2, .ADDI .a1 .sp (.int64 104)),
        (0x600909b2#32, 2, .ADD .a2 .x0 .s3) ])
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
    have hEq : p384CalleeOfSym r5b = c5bRaw := congrArg (fun q => q.2.2.2) hOut5b
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR5c)]
    unfold p384CalleeOfRf
    rw [hR5b .sp, hR5b .gp, hR5b .tp, hR5b .s0, hR5b .s1, hR5b .s2, hR5b .s3, hR5b .s4,
        hR5b .s5, hR5b .s6, hR5b .s7, hR5b .s8, hR5b .s9, hR5b .s10, hR5b .s11]
    change p384CalleeOfSym r5b = _
    rw [hEq]
    dsimp only [c5bRaw]
    rw [hCal5, hS0_5]
  have hv5_2 : vals5 2 = fe12OfNat s2 := by simp [vals5, vals4, fe12Upd]
  obtain ⟨n6, st6, ws6, h6, hPc6, hAbi6, hMem6⟩ :=
    arr_fe_sub_ext2 (base := base) (nCal := 268) (n := 12) (dst := 4) (src := 2) (vals := vals5)
      (wsSp := ws5) (b := y)
      (frame := fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ (affSep pQ qx qy ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc5c hRa5c (by decide) (congrArg P384Callee.sp hCal5c) hSpBAl
      (by
        rw [addSlot_addr]
        simpa [hSp5] using ((hR5c .a0 (by decide)).trans
          ((hR5b .a0).trans (congrArg Prod.fst hOut5b))))
      (by
        rw [addSlot_addr]
        simpa [hSp5] using ((hR5c .a1 (by decide)).trans
          ((hR5b .a1).trans (congrArg (fun q => q.2.1) hOut5b))))
      (by
        simpa [hS0_5] using ((hR5c .a2 (by decide)).trans
          ((hR5b .a2).trans (congrArg (fun q => q.2.2.1) hOut5b))))
      hPYAl hPYWrap
      (by rw [hv5_2, fe12Val_ofNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _) hYLt
      (by rw [hDm5c, hDm5b]; fperm)
  rw [hv5_2, fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem6
  let r := fpSub s2 (fe12Val y)
  let vals6 := fe12Upd vals5 4 (fe12OfNat r)
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi6, hCal5c]
  exact ⟨_, st6, ws6, vals6,
    (((((hC1.trans h1).trans (hC2.trans h2)).trans ((hP2b.trans hCall3).trans h3)).trans
      (hC4.trans h4)).trans (hC5.trans h5)).trans ((hP5b.trans hCall6).trans h6),
    hPc6, hCal6,
    by simp [vals6, vals5, fe12Upd]; rfl,
    by simp [vals6]; rfl,
    by dsimp only [base] at hMem6; unfold jacSep; fperm⟩

/-! ## 4. Generic Add Body Part 1 (`0x6009_09e2..0x6009_0a30`: `hh, hhh, v, r^2-hhh, 2v`) -/

private theorem pt_add_main1 {st0 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP pQ : BitVec 32} {x y z : Fe12} {h r : Nat}
    {ws0 : Nat → BitVec 32} {vals0 : Nat → Fe12} {restF : Mem 32 → Prop}
    (hPc0 : st0.pc = p384Pc64 0x600909e2#32)
    (hCal0 : p384CalleeOfRf st0.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1072 ≤ spB.toNat)
    (hArrAl : (spB + 8#32).toNat % 4 = 0) (hArrWrap : (spB + 8#32).toNat + 48 * 12 ≤ 2 ^ 32)
    (hPAl : pP.toNat % 4 = 0) (hPWrap : pP.toNat + 144 ≤ 2 ^ 32)
    (hXLt : fe12Val x < p384) (hHLt : h < p384) (hRLt : r < p384)
    (hV3 : vals0 3 = fe12OfNat h) (hV4 : vals0 4 = fe12OfNat r)
    (hMem0 : st0.data.dmem =⋆ stackSep spB 268 ws0 ⋆
      (fe12Arr (spB + 8#32) 12 vals0 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))) :
    let hh := montSqr h
    let hhh := montMul h hh
    let v := montMul (fe12Val x) hh
    ∃ n st6 ws6 vals6, P384SafeSteps n st0 st6 ∧
      st6.pc = p384Pc64 0x60090a30#32 ∧
      p384CalleeOfRf st6.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                  s3 := pP + 48#32, s4 := pP + 96#32 } ∧
      vals6 3 = fe12OfNat h ∧
      vals6 4 = fe12OfNat r ∧
      vals6 6 = fe12OfNat hhh ∧
      vals6 7 = fe12OfNat v ∧
      vals6 9 = fe12OfNat (fpSub (montSqr r) hhh) ∧
      vals6 11 = fe12OfNat (fpAdd v v) ∧
      st6.data.dmem =⋆ stackSep spB 268 ws6 ⋆
        (fe12Arr (spB + 8#32) 12 vals6 ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF))) := by
  let base := spB + 8#32
  have hPXWrap : pP.toNat + 48 ≤ 2 ^ 32 := by omega
  -- Call 1: `fe_sqr(slot 5, slot 3)` -> `hh`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x600909e2#32, 2, .ADDI .a0 .sp (.int64 248)),
        (0x600909e4#32, 2, .ADDI .a1 .sp (.int64 152)) ])
      (by decide +kernel) hPc0 (pcCall := 0x600909e6#32) (target := PC_FE_SQR)
      (hi := 0) (lo := -346)
      (vA0 := st0.data.regs.X2 + 248#32) (vA1 := st0.data.regs.X2 + 152#32) rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal0
  obtain ⟨n1, st1, ws1, h1, hPc1, hAbi1, hMem1⟩ :=
    arr_fe_sqr_slot (base := base) (nCal := 268) (n := 12) (dst := 5) (src := 3)
      (vals := vals0) (wsSp := ws0) (frame := jacSep pP x y z ⋆ restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc0c hRa0c (by decide) ((hAbi0c .sp rfl).trans hSp0) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp0] using hA0_1)
      (by rw [addSlot_addr]; simpa [hSp0] using hA1_1)
      (by rw [hV3, fe12Val_ofNat_p384 hHLt]; exact hHLt) (by rw [hDm0c]; fperm)
  rw [hV3, fe12Val_ofNat_p384 hHLt] at hMem1
  let hh := montSqr h
  let vals1 := fe12Upd vals0 5 (fe12OfNat hh)
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1), hCal0]
  -- Call 2: `fe_mul(slot 6, slot 3, slot 5)` -> `hhh`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hA2_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x600909ee#32, 2, .ADDI .a0 .sp (.int64 296)),
        (0x600909f0#32, 2, .ADDI .a1 .sp (.int64 152)),
        (0x600909f2#32, 2, .ADDI .a2 .sp (.int64 248)) ])
      (by decide +kernel) hPc1 (pcCall := 0x600909f4#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -378)
      (vA0 := st1.data.regs.X2 + 296#32) (vA1 := st1.data.regs.X2 + 152#32)
      (vA2 := st1.data.regs.X2 + 248#32) rfl
  have hv1_3 : vals1 3 = fe12OfNat h := by simp [vals1, hV3, fe12Upd]
  have hv1_5 : vals1 5 = fe12OfNat hh := by simp [vals1]
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  obtain ⟨n2, st2, ws2, h2, hPc2, hAbi2, hMem2⟩ :=
    arr_fe_mul_slot (base := base) (nCal := 268) (n := 12) (dst := 6) (s1 := 3) (s2 := 5)
      (vals := vals1) (wsSp := ws1) (frame := jacSep pP x y z ⋆ restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc1c hRa1c (by decide) ((hAbi1c .sp rfl).trans hSp1) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp1] using hA0_2)
      (by rw [addSlot_addr]; simpa [hSp1] using hA1_2)
      (by rw [addSlot_addr]; simpa [hSp1] using hA2_2)
      (by rw [hv1_3, fe12Val_ofNat_p384 hHLt]; exact hHLt)
      (by rw [hv1_5, fe12Val_ofNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by rw [hDm1c]; exact hMem1)
  rw [hv1_3, hv1_5, fe12Val_ofNat_p384 hHLt, fe12Val_ofNat_p384 (montSqr_lt _)] at hMem2
  let hhh := montMul h hh
  let vals2 := fe12Upd vals1 6 (fe12OfNat hhh)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2), hCal1]
  -- Call 3: `fe_mul(slot 7, s0 = &p.x, slot 5)` -> `v`
  obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hA2_3, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x600909fc#32, 2, .ADDI .a0 .sp (.int64 344)),
        (0x600909fe#32, 2, .ADDI .a2 .sp (.int64 248)),
        (0x60090a00#32, 2, .ADD .a1 .x0 .s0) ])
      (by decide +kernel) hPc2 (pcCall := 0x60090a02#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -392)
      (vA0 := st2.data.regs.X2 + 344#32) (vA1 := 0#32 + st2.data.regs.X8)
      (vA2 := st2.data.regs.X2 + 248#32) rfl
  have hv2_5 : vals2 5 = fe12OfNat hh := by simp [vals2, hv1_5, fe12Upd]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  have hS0_2 : st2.data.regs.X8 = pP := congrArg P384Callee.s0 hCal2
  obtain ⟨n3, st3, ws3, h3, hPc3, hAbi3, hMem3⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 7) (src := 5) (vals := vals2)
      (wsSp := ws2) (a := x) (frame := fe12Sep (pP + 48#32) y ⋆ (fe12Sep (pP + 96#32) z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp2] using hA0_3) (by simpa [hS0_2] using hA1_3)
      (by rw [addSlot_addr]; simpa [hSp2] using hA2_3) hPAl hPXWrap hXLt
      (by rw [hv2_5, fe12Val_ofNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by rw [hDm2c]; unfold jacSep at hMem2; fperm)
  rw [hv2_5, fe12Val_ofNat_p384 (montSqr_lt _)] at hMem3
  let v := montMul (fe12Val x) hh
  let vals3 := fe12Upd vals2 7 (fe12OfNat v)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 4: `fe_sqr(slot 10, slot 4)` -> `r^2`
  obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090a0a#32, 2, .ADDI .a0 .sp (.int64 488)),
        (0x60090a0c#32, 2, .ADDI .a1 .sp (.int64 200)) ])
      (by decide +kernel) hPc3 (pcCall := 0x60090a0e#32) (target := PC_FE_SQR)
      (hi := 0) (lo := -386)
      (vA0 := st3.data.regs.X2 + 488#32) (vA1 := st3.data.regs.X2 + 200#32) rfl
  have hv3_4 : vals3 4 = fe12OfNat r := by simp [vals3, vals2, vals1, hV4, fe12Upd]
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  obtain ⟨n4, st4, ws4, h4, hPc4, hAbi4, hMem4⟩ :=
    arr_fe_sqr_slot (base := base) (nCal := 268) (n := 12) (dst := 10) (src := 4)
      (vals := vals3) (wsSp := ws3) (frame := jacSep pP x y z ⋆ restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp3] using hA0_4)
      (by rw [addSlot_addr]; simpa [hSp3] using hA1_4)
      (by rw [hv3_4, fe12Val_ofNat_p384 hRLt]; exact hRLt)
      (by rw [hDm3c]; unfold jacSep; fperm)
  rw [hv3_4, fe12Val_ofNat_p384 hRLt] at hMem4
  let r2 := montSqr r
  let vals4 := fe12Upd vals3 10 (fe12OfNat r2)
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Call 5: `fe_sub(slot 9, slot 10, slot 6)` -> `r^2 - hhh`
  obtain ⟨st4c, hC5, hPc4c, hRa4c, hA0_5, hA1_5, hA2_5, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090a16#32, 2, .ADDI .a0 .sp (.int64 440)),
        (0x60090a18#32, 2, .ADDI .a1 .sp (.int64 488)),
        (0x60090a1a#32, 2, .ADDI .a2 .sp (.int64 296)) ])
      (by decide +kernel) hPc4 (pcCall := 0x60090a1c#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -390)
      (vA0 := st4.data.regs.X2 + 440#32) (vA1 := st4.data.regs.X2 + 488#32)
      (vA2 := st4.data.regs.X2 + 296#32) rfl
  have hv4_10 : vals4 10 = fe12OfNat r2 := by simp [vals4]
  have hv4_6 : vals4 6 = fe12OfNat hhh := by simp [vals4, vals3, vals2, fe12Upd]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  obtain ⟨n5, st5, ws5, h5, hPc5, hAbi5, hMem5⟩ :=
    arr_fe_sub_slot (base := base) (nCal := 268) (n := 12) (dst := 9) (s1 := 10) (s2 := 6)
      (vals := vals4) (wsSp := ws4) (frame := jacSep pP x y z ⋆ restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp4] using hA0_5)
      (by rw [addSlot_addr]; simpa [hSp4] using hA1_5)
      (by rw [addSlot_addr]; simpa [hSp4] using hA2_5)
      (by rw [hv4_10, fe12Val_ofNat_p384 (montSqr_lt _)]; exact montSqr_lt _)
      (by rw [hv4_6, fe12Val_ofNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by rw [hDm4c]; exact hMem4)
  rw [hv4_10, hv4_6, fe12Val_ofNat_p384 (montSqr_lt _),
      fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem5
  let vals5 := fe12Upd vals4 9 (fe12OfNat (fpSub r2 hhh))
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  -- Call 6: `fe_dbl(slot 11, slot 7)` -> `2v`
  obtain ⟨st5c, hC6, hPc5c, hRa5c, hA0_6, hA1_6, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090a24#32, 2, .ADDI .a0 .sp (.int64 536)),
        (0x60090a26#32, 2, .ADDI .a1 .sp (.int64 344)) ])
      (by decide +kernel) hPc5 (pcCall := 0x60090a28#32) (target := PC_FE_DBL)
      (hi := 0) (lo := -474)
      (vA0 := st5.data.regs.X2 + 536#32) (vA1 := st5.data.regs.X2 + 344#32) rfl
  have hv5_7 : vals5 7 = fe12OfNat v := by simp [vals5, vals4, vals3, fe12Upd]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  obtain ⟨n6, st6, ws6, h6, hPc6, hAbi6, hMem6⟩ :=
    arr_fe_dbl_slot (base := base) (nCal := 268) (n := 12) (dst := 11) (src := 7)
      (vals := vals5) (wsSp := ws5) (frame := jacSep pP x y z ⋆ restF)
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc5c hRa5c (by decide) ((hAbi5c .sp rfl).trans hSp5) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp5] using hA0_6)
      (by rw [addSlot_addr]; simpa [hSp5] using hA1_6)
      (by rw [hv5_7, fe12Val_ofNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by rw [hDm5c]; exact hMem5)
  rw [hv5_7, fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem6
  let vals6 := fe12Upd vals5 11 (fe12OfNat (fpAdd v v))
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6), hCal5]
  exact ⟨_, st6, ws6, vals6,
    (((((hC1.trans h1).trans (hC2.trans h2)).trans (hC3.trans h3)).trans
      (hC4.trans h4)).trans (hC5.trans h5)).trans (hC6.trans h6),
    hPc6, hCal6,
    by simp [vals6, vals5, vals4, vals3, vals2, hv1_3, fe12Upd],
    by simp [vals6, vals5, vals4, hv3_4, fe12Upd],
    by simp [vals6, vals5, hv4_6, fe12Upd]; rfl,
    by simp [vals6, hv5_7, fe12Upd]; rfl,
    by simp [vals6, vals5, fe12Upd]; rfl,
    by simp [vals6]; rfl,
    by dsimp only [base] at hMem6; fperm⟩

/-! ## 5. Generic Add Body Part 2 (`0x6009_0a30..0x6009_0aaa`: `x3, y3, z3` -> `pOut`) -/

private theorem pt_add_main2 {st0 : MachineState 32}
    {c0 : P384Callee} {spB pOut pP pQ : BitVec 32}
    {oldX oldY oldZ x y z : Fe12} {h r hhh v t9 v2 : Nat}
    {ws0 : Nat → BitVec 32} {vals0 : Nat → Fe12} {restF : Mem 32 → Prop}
    (hPc0 : st0.pc = p384Pc64 0x60090a30#32)
    (hCal0 : p384CalleeOfRf st0.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 })
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1072 ≤ spB.toNat)
    (hArrAl : (spB + 8#32).toNat % 4 = 0) (hArrWrap : (spB + 8#32).toNat + 48 * 12 ≤ 2 ^ 32)
    (hOutWrap : pOut.toNat + 144 ≤ 2 ^ 32)
    (hPYAl : (pP + 48#32).toNat % 4 = 0) (hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32)
    (hPZAl : (pP + 96#32).toNat % 4 = 0) (hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32)
    (hYLt : fe12Val y < p384) (hZLt : fe12Val z < p384)
    (hHLt : h < p384) (hRLt : r < p384) (hH3Lt : hhh < p384)
    (hVLt : v < p384) (hT9Lt : t9 < p384) (hV2Lt : v2 < p384)
    (hV3 : vals0 3 = fe12OfNat h) (hV4 : vals0 4 = fe12OfNat r)
    (hV6 : vals0 6 = fe12OfNat hhh) (hV7 : vals0 7 = fe12OfNat v)
    (hV9 : vals0 9 = fe12OfNat t9) (hV11 : vals0 11 = fe12OfNat v2)
    (hMem0 : st0.data.dmem =⋆ stackSep spB 268 ws0 ⋆
      (fe12Arr (spB + 8#32) 12 vals0 ⋆
      (jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF))))) :
    let x3 := fpSub t9 v2
    let y3 := fpSub (montMul r (fpSub v x3)) (montMul (fe12Val y) hhh)
    let z3 := montMul (fe12Val z) h
    ∃ n st7 ws7 vals7, P384SafeSteps n st0 st7 ∧
      st7.pc = p384Pc64 0x60090aaa#32 ∧
      p384CalleeOfRf st7.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                  s3 := pP + 48#32, s4 := pP + 96#32 } ∧
      st7.data.dmem =⋆ stackSep spB 268 ws7 ⋆
        (fe12Arr (spB + 8#32) 12 vals7 ⋆
        (jacSep pOut (fe12OfNat x3) (fe12OfNat y3) (fe12OfNat z3) ⋆
        (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))) := by
  let base := spB + 8#32
  have hOutYWrap : (pOut + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hOutZWrap : (pOut + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  -- Call 1: `fe_sub(slot 8, slot 9, slot 11)` -> `x3`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hA2_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090a30#32, 2, .ADDI .a0 .sp (.int64 392)),
        (0x60090a32#32, 2, .ADDI .a1 .sp (.int64 440)),
        (0x60090a34#32, 2, .ADDI .a2 .sp (.int64 536)) ])
      (by decide +kernel) hPc0 (pcCall := 0x60090a36#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -416)
      (vA0 := st0.data.regs.X2 + 392#32) (vA1 := st0.data.regs.X2 + 440#32)
      (vA2 := st0.data.regs.X2 + 536#32) rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal0
  obtain ⟨n1, st1, ws1, h1, hPc1, hAbi1, hMem1⟩ :=
    arr_fe_sub_slot (base := base) (nCal := 268) (n := 12) (dst := 8) (s1 := 9) (s2 := 11)
      (vals := vals0) (wsSp := ws0)
      (frame := jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc0c hRa0c (by decide) ((hAbi0c .sp rfl).trans hSp0) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp0] using hA0_1)
      (by rw [addSlot_addr]; simpa [hSp0] using hA1_1)
      (by rw [addSlot_addr]; simpa [hSp0] using hA2_1)
      (by rw [hV9, fe12Val_ofNat_p384 hT9Lt]; exact hT9Lt)
      (by rw [hV11, fe12Val_ofNat_p384 hV2Lt]; exact hV2Lt)
      (by rw [hDm0c]; fperm)
  rw [hV9, hV11, fe12Val_ofNat_p384 hT9Lt, fe12Val_ofNat_p384 hV2Lt] at hMem1
  let x3 := fpSub t9 v2
  let vals1 := fe12Upd vals0 8 (fe12OfNat x3)
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1), hCal0]
  -- Call 2: `fe_sub(slot 10, slot 7, slot 8)` -> `v - x3`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hA2_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090a3e#32, 2, .ADDI .a0 .sp (.int64 488)),
        (0x60090a40#32, 2, .ADDI .a1 .sp (.int64 344)),
        (0x60090a42#32, 2, .ADDI .a2 .sp (.int64 392)) ])
      (by decide +kernel) hPc1 (pcCall := 0x60090a44#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -430)
      (vA0 := st1.data.regs.X2 + 488#32) (vA1 := st1.data.regs.X2 + 344#32)
      (vA2 := st1.data.regs.X2 + 392#32) rfl
  have hv1_7 : vals1 7 = fe12OfNat v := by simp [vals1, hV7, fe12Upd]
  have hv1_8 : vals1 8 = fe12OfNat x3 := by simp [vals1]
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  obtain ⟨n2, st2, ws2, h2, hPc2, hAbi2, hMem2⟩ :=
    arr_fe_sub_slot (base := base) (nCal := 268) (n := 12) (dst := 10) (s1 := 7) (s2 := 8)
      (vals := vals1) (wsSp := ws1)
      (frame := jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc1c hRa1c (by decide) ((hAbi1c .sp rfl).trans hSp1) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp1] using hA0_2)
      (by rw [addSlot_addr]; simpa [hSp1] using hA1_2)
      (by rw [addSlot_addr]; simpa [hSp1] using hA2_2)
      (by rw [hv1_7, fe12Val_ofNat_p384 hVLt]; exact hVLt)
      (by rw [hv1_8, fe12Val_ofNat_p384 (fpSub_lt _ _)]; exact fpSub_lt _ _)
      (by rw [hDm1c]; exact hMem1)
  rw [hv1_7, hv1_8, fe12Val_ofNat_p384 hVLt, fe12Val_ofNat_p384 (fpSub_lt _ _)] at hMem2
  let vx3 := fpSub v x3
  let vals2 := fe12Upd vals1 10 (fe12OfNat vx3)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2), hCal1]
  -- Call 3: `fe_mul(slot 9, slot 4, slot 10)` -> `r * (v - x3)`
  obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hA2_3, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090a4c#32, 2, .ADDI .a0 .sp (.int64 440)),
        (0x60090a4e#32, 2, .ADDI .a1 .sp (.int64 200)),
        (0x60090a50#32, 2, .ADDI .a2 .sp (.int64 488)) ])
      (by decide +kernel) hPc2 (pcCall := 0x60090a52#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -472)
      (vA0 := st2.data.regs.X2 + 440#32) (vA1 := st2.data.regs.X2 + 200#32)
      (vA2 := st2.data.regs.X2 + 488#32) rfl
  have hv2_4 : vals2 4 = fe12OfNat r := by simp [vals2, vals1, hV4, fe12Upd]
  have hv2_10 : vals2 10 = fe12OfNat vx3 := by simp [vals2]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  obtain ⟨n3, st3, ws3, h3, hPc3, hAbi3, hMem3⟩ :=
    arr_fe_mul_slot (base := base) (nCal := 268) (n := 12) (dst := 9) (s1 := 4) (s2 := 10)
      (vals := vals2) (wsSp := ws2)
      (frame := jacSep pOut oldX oldY oldZ ⋆ (jacSep pP x y z ⋆ restF))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hArrAl hArrWrap hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp2] using hA0_3)
      (by rw [addSlot_addr]; simpa [hSp2] using hA1_3)
      (by rw [addSlot_addr]; simpa [hSp2] using hA2_3)
      (by rw [hv2_4, fe12Val_ofNat_p384 hRLt]; exact hRLt)
      (by rw [hv2_10, fe12Val_ofNat_p384 (fpSub_lt _ _)]; exact fpSub_lt _ _)
      (by rw [hDm2c]; exact hMem2)
  rw [hv2_4, hv2_10, fe12Val_ofNat_p384 hRLt, fe12Val_ofNat_p384 (fpSub_lt _ _)] at hMem3
  let rvx := montMul r vx3
  let vals3 := fe12Upd vals2 9 (fe12OfNat rvx)
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  -- Call 4: `fe_mul(slot 11, s3 = &p.y, slot 6)` -> `y * hhh`
  obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hA2_4, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090a5a#32, 2, .ADDI .a0 .sp (.int64 536)),
        (0x60090a5c#32, 2, .ADDI .a2 .sp (.int64 296)),
        (0x60090a5e#32, 2, .ADD .a1 .x0 .s3) ])
      (by decide +kernel) hPc3 (pcCall := 0x60090a60#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -486)
      (vA0 := st3.data.regs.X2 + 536#32) (vA1 := 0#32 + st3.data.regs.X19)
      (vA2 := st3.data.regs.X2 + 296#32) rfl
  have hv3_6 : vals3 6 = fe12OfNat hhh := by simp [vals3, vals2, vals1, hV6, fe12Upd]
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  have hS3_3 : st3.data.regs.X19 = pP + 48#32 := congrArg P384Callee.s3 hCal3
  obtain ⟨n4, st4, ws4, h4, hPc4, hAbi4, hMem4⟩ :=
    arr_fe_mul_ext1 (base := base) (nCal := 268) (n := 12) (dst := 11) (src := 6) (vals := vals3)
      (wsSp := ws3) (a := y)
      (frame := jacSep pOut oldX oldY oldZ ⋆
        (fe12Sep pP x ⋆ (fe12Sep (pP + 96#32) z ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl
      (by rw [addSlot_addr]; simpa [hSp3] using hA0_4) (by simpa [hS3_3] using hA1_4)
      (by rw [addSlot_addr]; simpa [hSp3] using hA2_4) hPYAl hPYWrap hYLt
      (by rw [hv3_6, fe12Val_ofNat_p384 hH3Lt]; exact hH3Lt)
      (by rw [hDm3c]; unfold jacSep at hMem3 ⊢; fperm)
  rw [hv3_6, fe12Val_ofNat_p384 hH3Lt] at hMem4
  let yh3 := montMul (fe12Val y) hhh
  let vals4 := fe12Upd vals3 11 (fe12OfNat yh3)
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  -- Call 5: `fe_sub(pOut + 48, slot 9, slot 11)` -> `y3`
  obtain ⟨st4c, hC5, hPc4c, hRa4c, hA0_5, hA1_5, hA2_5, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090a68#32, 4, .ADDI .a0 .s2 (.int64 48)),
        (0x60090a6c#32, 2, .ADDI .a1 .sp (.int64 440)),
        (0x60090a6e#32, 2, .ADDI .a2 .sp (.int64 536)) ])
      (by decide +kernel) hPc4 (pcCall := 0x60090a70#32) (target := PC_FE_SUB)
      (hi := 0) (lo := -474)
      (vA0 := st4.data.regs.X18 + 48#32) (vA1 := st4.data.regs.X2 + 440#32)
      (vA2 := st4.data.regs.X2 + 536#32) rfl
  have hv4_9 : vals4 9 = fe12OfNat rvx := by simp [vals4, vals3, fe12Upd]
  have hv4_11 : vals4 11 = fe12OfNat yh3 := by simp [vals4]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  have hS2_4 : st4.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal4
  obtain ⟨n5, st5, ws5, h5, hPc5, hAbi5, hMem5⟩ :=
    arr_fe_sub_to_out (base := base) (nCal := 268) (n := 12) (s1 := 9) (s2 := 11)
      (vals := vals4) (wsSp := ws4) (old := oldY)
      (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 96#32) oldZ ⋆
        (jacSep pP x y z ⋆ restF)))
      (by omega) (by omega) (by omega) (by omega) (by omega) hArrAl hArrWrap hOutYWrap
      hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl
      (by simpa [hS2_4] using hA0_5)
      (by rw [addSlot_addr]; simpa [hSp4] using hA1_5)
      (by rw [addSlot_addr]; simpa [hSp4] using hA2_5)
      (by rw [hv4_9, fe12Val_ofNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by rw [hv4_11, fe12Val_ofNat_p384 (montMul_lt _ _)]; exact montMul_lt _ _)
      (by rw [hDm4c]; unfold jacSep at hMem4 ⊢; fperm)
  rw [hv4_9, hv4_11, fe12Val_ofNat_p384 (montMul_lt _ _),
      fe12Val_ofNat_p384 (montMul_lt _ _)] at hMem5
  let y3 := fpSub rvx yh3
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  -- Call 6: `fe_mul(pOut + 96, s4 = &p.z, slot 3)` -> `z3`
  obtain ⟨st5c, hC6, hPc5c, hRa5c, hA0_6, hA1_6, hA2_6, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090a78#32, 4, .ADDI .a0 .s2 (.int64 96)),
        (0x60090a7c#32, 2, .ADDI .a2 .sp (.int64 152)),
        (0x60090a7e#32, 2, .ADD .a1 .x0 .s4) ])
      (by decide +kernel) hPc5 (pcCall := 0x60090a80#32) (target := PC_FE_MUL)
      (hi := 0) (lo := -518)
      (vA0 := st5.data.regs.X18 + 96#32) (vA1 := 0#32 + st5.data.regs.X20)
      (vA2 := st5.data.regs.X2 + 152#32) rfl
  have hv4_3 : vals4 3 = fe12OfNat h := by simp [vals4, vals3, vals2, vals1, hV3, fe12Upd]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  have hS2_5 : st5.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal5
  have hS4_5 : st5.data.regs.X20 = pP + 96#32 := congrArg P384Callee.s4 hCal5
  obtain ⟨n6, st6, ws6, h6, hPc6, hAbi6, hMem6⟩ :=
    arr_fe_mul_ext_to_out (base := base) (pOut := pOut + 96#32) (nCal := 268) (n := 12)
      (src := 3) (vals := vals4) (wsSp := ws5) (old := oldZ) (a := z)
      (frame := fe12Sep pOut oldX ⋆ (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆
        (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ restF))))
      (by omega) (by omega) (by omega) hArrAl hArrWrap hOutZWrap hPZAl hPZWrap
      hPc5c hRa5c (by decide) ((hAbi5c .sp rfl).trans hSp5) hSpBAl
      (by simpa [hS2_5] using hA0_6) (by simpa [hS4_5] using hA1_6)
      (by rw [addSlot_addr]; simpa [hSp5] using hA2_6) hZLt
      (by rw [hv4_3, fe12Val_ofNat_p384 hHLt]; exact hHLt)
      (by rw [hDm5c]; unfold jacSep at hMem5; fperm)
  rw [hv4_3, fe12Val_ofNat_p384 hHLt] at hMem6
  let z3 := montMul (fe12Val z) h
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6), hCal5]
  -- Call 7: `memcpy(pOut, slot 8, 48)` -> `x3`, then `JAL +18` to `0x6009_0aaa`
  obtain ⟨st6c, hC7, hPc6c, hRa6c, hA0_7, hA1_7, hA2_7, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090a88#32, 2, .ADDI .a1 .sp (.int64 392)),
        (0x60090a8a#32, 4, .ADDI .a2 .x0 (.int64 48)),
        (0x60090a8e#32, 2, .ADD .a0 .x0 .s2) ])
      (by decide +kernel) hPc6 (pcCall := 0x60090a90#32) (target := PC_MEMCPY)
      (hi := 0) (lo := 1490)
      (vA0 := 0#32 + st6.data.regs.X18) (vA1 := st6.data.regs.X2 + 392#32)
      (vA2 := 0#32 + 48#32) rfl
  have hv4_8 : vals4 8 = fe12OfNat x3 := by simp [vals4, vals3, vals2, hv1_8, fe12Upd]
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  have hS2_6 : st6.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal6
  obtain ⟨n7, st7a, h7, hPc7a, hAbi7, hMem7a⟩ :=
    arr_memcpy_to_out (base := base) (pOut := pOut) (n := 12) (src := 8) (vals := vals4)
      (old := oldX)
      (frame := stackSep spB 268 ws6 ⋆ (fe12Sep (pOut + 48#32) (fe12OfNat y3) ⋆
        (fe12Sep (pOut + 96#32) (fe12OfNat z3) ⋆ (jacSep pP x y z ⋆ (P384RodataSep ⋆ restF)))))
      (by omega) hArrWrap (by omega) hPc6c hRa6c (by decide)
      (by simpa [hS2_6] using hA0_7)
      (by rw [addSlot_addr]; simpa [hSp6] using hA1_7) (by simpa using hA2_7)
      (by rw [hDm6c]; unfold jacSep; fperm)
  rw [hv4_8] at hMem7a
  obtain ⟨st7, hJmp, hPc7, hR7, hDm7⟩ :=
    p384Step_j_at 0x60090a98#32 0x60090aaa#32 2 18 hPc7a
  have hCal7 : p384CalleeOfRf st7.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [hR7, p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  exact ⟨_, st7, ws6, vals4,
    ((((((hC1.trans h1).trans (hC2.trans h2)).trans (hC3.trans h3)).trans
      (hC4.trans h4)).trans (hC5.trans h5)).trans (hC6.trans h6)).trans
      ((hC7.trans h7).trans hJmp),
    hPc7, hCal7, by
      rw [hDm7]
      unfold jacSep at hMem7a ⊢
      dsimp only [base] at hMem7a
      fperm⟩

/-! ## 6. Shared Epilogue (`0x6009_0aaa..0x6009_0ac4`) -/

private theorem pt_add_epilogue {st0 stE : MachineState 32}
    {ra sp pOut pP pQ : BitVec 32} {rx ry rz x y z qx qy : Fe12}
    {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 1680 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv5 : wSv 5 = ra)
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
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 420 wsSp' ⋆
        (jacSep pOut rx ry rz ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 608#32
  have hSpB : spB + 608#32 = sp := BitVec.sub_add_cancel sp 608#32
  have hSpBToNat : spB.toNat = sp.toNat - 608 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 608 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd24 : (spB + 584#32) + 24#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub584 : (spB + 584#32) + (-584#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let frEpi : Mem 32 → Prop :=
    stackSep spB 268 wsCal ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
    (fe12Arr (spB + 8#32) 12 valsE ⋆
    (jacSep pOut rx ry rz ⋆ (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame))))))
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 584#32) 6 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 584#32) (-584#32))
  have hSpE : stE.data.regs.get .sp = spB := congrArg P384Callee.sp hCalE
  have hME : (⟨0x60090aaa#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 584#32) (-584#32)) rfl (by rw [hSpE]; exact hSvSub584.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 146) (n := 6) (m := 152) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frEpi, spB]; fperm)⟩
  let spP24 : BitVec 32 := (spB + 584#32) + ((-584#32 : BitVec 32) + 608#32)
  let cFExp : P384Callee :=
    { p384CalleeOfRf stE.data.regs with
      sp := spP24, s0 := wSv 4, s1 := wSv 3, s2 := wSv 2, s3 := wSv 1, s4 := wSv 0 }
  obtain ⟨regsF, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint chk_addEpi hME
      (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r)) (wSv 5, cFExp) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
    (hAgF .ra).1.trans ((congrArg Prod.fst hOutF).trans hSv5)
  have hRet := p384Step_ret_at 0x60090ac4#32 2 hPcF hRaF hRaAl
  have hAbiF : P384AbiPreserved st0.data.regs stF.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCalF : p384CalleeOfSym regsF = cFExp := congrArg Prod.snd hOutF
    rw [p384CalleeOfRf_eq_of_agree hAgF, hCalF]
    dsimp only [cFExp, spP24]
    rw [hCalE, hSv0, hSv1, hSv2, hSv3, hSv4,
      show ((-584#32 : BitVec 32) + 608#32) = 24#32 from rfl, hSvAdd24]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 268) (nPad := 2) (nSlots := 12) (nSave := 6)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSvF) (vals := valsE)
      (frame := jacSep pOut rx ry rz ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ frame))))
      (dmem := stF.data.dmem) (by omega)
      (by
        dsimp only [frEpi, spB] at hMemF ⊢
        rw [show BitVec.ofNat 32 (4 * (2 + 12 * 12 + 6)) = 608#32 from rfl,
          show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
          show BitVec.ofNat 32 (4 * (2 + 12 * 12)) = 584#32 from rfl]
        fperm)
  exact ⟨_, ⟨stF.data, p384Pc64 ra⟩, wsSp', hPF.trans hRet, rfl, hRaF, hAbiF, hMerged⟩

/-! ## 7. Nonzero-`Z` Dispatch Helper (`0x6009_09bc..0x6009_0aaa`) -/

private theorem ptAddMixedMont_eq_dbl {x y z qx qy : Nat}
    (hZ0 : z ≠ 0)
    (hH : fpSub (montMul qx (montSqr z)) x = 0)
    (hR : fpSub (montMul qy (montMul z (montSqr z))) y = 0) :
    ptAddMixedMont ⟨x, y, z⟩ (qx, qy) = ptDoubleMont ⟨x, y, z⟩ := by
  unfold ptAddMixedMont
  simp only [hZ0, hH, hR, ↓reduceIte]

private theorem ptAddMixedMont_eq_inf {x y z qx qy : Nat}
    (hZ0 : z ≠ 0)
    (hH : fpSub (montMul qx (montSqr z)) x = 0)
    (hR : fpSub (montMul qy (montMul z (montSqr z))) y ≠ 0) :
    ptAddMixedMont ⟨x, y, z⟩ (qx, qy) = JacPt.inf := by
  unfold ptAddMixedMont
  simp only [hZ0, hH, hR, ↓reduceIte]

private theorem ptAddMixedMont_eq_gen {x y z qx qy : Nat}
    (hZ0 : z ≠ 0)
    (hH : fpSub (montMul qx (montSqr z)) x ≠ 0) :
    ptAddMixedMont ⟨x, y, z⟩ (qx, qy) =
      let z1z1 := montSqr z
      let h := fpSub (montMul qx z1z1) x
      let r := fpSub (montMul qy (montMul z z1z1)) y
      let hh := montSqr h
      let hhh := montMul h hh
      let v := montMul x hh
      let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd v v)
      let y3 := fpSub (montMul r (fpSub v x3)) (montMul y hhh)
      let z3 := montMul z h
      ⟨x3, y3, z3⟩ := by
  unfold ptAddMixedMont
  simp only [hZ0, hH, ↓reduceIte]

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
  -- Call `is_zero(slot 3 = h)`
  obtain ⟨st6c, hC1, hPc6c, hRa6c, hA0_1, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call1 (tr := [(0x600909bc#32, 2, .ADDI .a0 .sp (.int64 152))])
      (by decide +kernel) hPc6 (pcCall := 0x600909be#32) (target := PC_IS_ZERO)
      (hi := 0) (lo := 448) (vA0 := st6.data.regs.X2 + 152#32) rfl
  obtain ⟨rH, hOpH, _⟩ := fe12Arr_open1 (base := base) (n := 12) (j := 3) (vals := vals6) (by omega)
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  obtain ⟨nIzH, st7, hIzH, hPc7, _, hA0_7, hAbi7, hMem7⟩ :=
    is_zero_spec (pA := base + BitVec.ofNat 32 (48 * 3)) (a := vals6 3)
      (frame := stackSep spB 268 ws6 ⋆ (rH ⋆ (jacSep pOut oldX oldY oldZ ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))))
      hPc6c hRa6c (by decide)
      (by
        rw [addSlot_addr]
        simpa [hSp6] using hA0_1)
      (fe12Arr_slot_align hArrAl hArrWrap (by omega))
      (fe12Arr_slot_wrap hArrWrap (by omega))
      (by rw [hDm6c]; rw [hOpH] at hMem6; fperm)
  rw [hV3, fe12Val_ofNat_p384 hHLt] at hA0_7
  have hMem7' : st7.data.dmem =⋆ stackSep spB 268 ws6 ⋆
      (fe12Arr (spB + 8#32) 12 vals6 ⋆ (jacSep pOut oldX oldY oldZ ⋆
      (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))) := by
    dsimp only [base] at hOpH
    rw [hOpH]
    fperm
  have hCal7 : p384CalleeOfRf st7.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                s3 := pP + 48#32, s4 := pP + 96#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  have hBrH := p384Step_beq_at 0x600909c6#32 2 .a0 .x0 28 hPc7
  have hX0_7 : st7.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_7, hX0_7] at hBrH
  by_cases hH0 : h = 0
  · simp only [hH0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrH ⊢
    rw [show 0x600909c6#32 + BitVec.ofNat 32 2 = 0x600909c8#32 by decide] at hBrH
    -- Call `is_zero(slot 4 = r)`
    obtain ⟨st7c, hC2, hPc7c, hRa7c, hA0_2, hAbi7c, hDm7c⟩ :=
      p384Pure_then_call1 (tr := [(0x600909c8#32, 2, .ADDI .a0 .sp (.int64 200))])
        (by decide +kernel)
        (show (⟨st7.data, p384Pc64 0x600909c8#32⟩ : MachineState 32).pc =
          p384Pc64 0x600909c8#32 from rfl)
        (pcCall := 0x600909ca#32) (target := PC_IS_ZERO)
        (hi := 0) (lo := 436) (vA0 := st7.data.regs.X2 + 200#32) rfl
    obtain ⟨rR, hOpR, _⟩ :=
      fe12Arr_open1 (base := base) (n := 12) (j := 4) (vals := vals6) (by omega)
    have hSp7 : st7.data.regs.X2 = spB := congrArg P384Callee.sp hCal7
    obtain ⟨nIzR, st8, hIzR, hPc8, _, hA0_8, hAbi8, hMem8⟩ :=
      is_zero_spec (pA := base + BitVec.ofNat 32 (48 * 4)) (a := vals6 4)
        (frame := stackSep spB 268 ws6 ⋆ (rR ⋆ (jacSep pOut oldX oldY oldZ ⋆
          (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))))
        hPc7c hRa7c (by decide)
        (by
          rw [addSlot_addr]
          simpa [hSp7] using hA0_2)
        (fe12Arr_slot_align hArrAl hArrWrap (by omega))
        (fe12Arr_slot_wrap hArrWrap (by omega))
        (by rw [hDm7c]; rw [hOpR] at hMem7'; fperm)
    rw [hV4, fe12Val_ofNat_p384 hRLt] at hA0_8
    have hMem8' : st8.data.dmem =⋆ stackSep spB 268 ws6 ⋆
        (fe12Arr (spB + 8#32) 12 vals6 ⋆ (jacSep pOut oldX oldY oldZ ⋆
        (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF))))) := by
      dsimp only [base] at hOpR
      rw [hOpR]
      fperm
    have hCal8 : p384CalleeOfRf st8.data.regs =
        { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                  s3 := pP + 48#32, s4 := pP + 96#32 } := by
      rw [p384CalleeOfRf_eq_of_abi (hAbi7c.trans hAbi8), hCal7]
    have hBrR := p384Step_beq_at 0x600909d2#32 2 .a0 .x0 200 hPc8
    have hX0_8 : st8.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_8, hX0_8] at hBrR
    by_cases hR0 : r = 0
    · rw [ptAddMixedMont_eq_dbl hZ0 hH0 hR0]
      simp only [hR0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrR
      rw [show 0x600909d2#32 + BitVec.ofNat 32 2 = 0x600909d4#32 by decide] at hBrR
      -- Call `pt_double(pOut, pP)` + `JAL +202` -> `0x6009_0aaa`
      obtain ⟨st8c, hCD, hPc8c, hRa8c, hA0_D, hA1_D, hAbi8c, hDm8c⟩ :=
        p384Pure_then_call2 (tr :=
          [ (0x600909d4#32, 2, .ADD .a0 .x0 .s2),
            (0x600909d6#32, 2, .ADD .a1 .x0 .s0) ])
          (by decide +kernel)
          (show (⟨st8.data, p384Pc64 0x600909d4#32⟩ : MachineState 32).pc =
            p384Pc64 0x600909d4#32 from rfl)
          (pcCall := 0x600909d8#32) (target := PC_PT_DOUBLE)
          (hi := 0) (lo := 1172)
          (vA0 := 0#32 + st8.data.regs.X18) (vA1 := 0#32 + st8.data.regs.X8) rfl
      have hSp8 : st8.data.regs.X2 = spB := congrArg P384Callee.sp hCal8
      have hS0_8 : st8.data.regs.X8 = pP := congrArg P384Callee.s0 hCal8
      have hS2_8 : st8.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal8
      obtain ⟨nD, st9a, ws9, hD, hPc9a, _, hAbi9, hMem9a⟩ :=
        pt_double_spec (oldX := oldX) (oldY := oldY) (oldZ := oldZ) (x := x) (y := y) (z := z)
          (wsSp := ws6) (frame := fe12Arr (spB + 8#32) 12 vals6 ⋆ (affSep pQ qx qy ⋆ restF))
          hPc8c hRa8c (by decide) ((hAbi8c .sp rfl).trans hSp8) hSpBAl hSpBGe
          (by simpa [hS2_8] using hA0_D) (by simpa [hS0_8] using hA1_D)
          hOutWrap hPAl hPWrap hXLt hYLt hZLt (by rw [hDm8c]; fperm)
      obtain ⟨st9, hJmp, hPc9, hR9, hDm9⟩ :=
        p384Step_j_at 0x600909e0#32 0x60090aaa#32 2 202 hPc9a
      have hCal9 : p384CalleeOfRf st9.data.regs =
          { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                    s3 := pP + 48#32, s4 := pP + 96#32 } := by
        rw [hR9, p384CalleeOfRf_eq_of_abi (hAbi8c.trans hAbi9), hCal8]
      exact ⟨_, st9, ws9, vals6,
        ((((((hC1.trans hIzH).trans hBrH).trans (hC2.trans hIzR)).trans hBrR).trans
          (hCD.trans hD)).trans hJmp),
        hPc9, hCal9, by rw [hDm9]; fperm⟩
    · rw [ptAddMixedMont_eq_inf hZ0 hH0 hR0]
      simp only [hR0, ↓reduceIte, beq_self_eq_true] at hBrR
      rw [show 0x600909d2#32 + (200 : Int64).toBitVec.setWidth 32 = 0x60090a9a#32 by decide] at hBrR
      -- Call `memset(pOut, 0, 144)` -> falls through to `0x6009_0aaa`
      obtain ⟨st8c, hCM, hPc8c, hRa8c, hA0_M, hA1_M, hA2_M, hAbi8c, hDm8c⟩ :=
        p384Pure_then_call3 (tr :=
          [ (0x60090a9a#32, 4, .ADDI .a2 .x0 (.int64 144)),
            (0x60090a9e#32, 2, .ADD .a0 .x0 .s2),
            (0x60090aa0#32, 2, .ADDI .a1 .x0 (.int64 0)) ])
          (by decide +kernel)
          (show (⟨st8.data, p384Pc64 0x60090a9a#32⟩ : MachineState 32).pc =
            p384Pc64 0x60090a9a#32 from rfl)
          (pcCall := 0x60090aa2#32) (target := PC_MEMSET)
          (hi := 0) (lo := 1494)
          (vA0 := 0#32 + st8.data.regs.X18) (vA1 := 0#32 + 0#32) (vA2 := 0#32 + 144#32) rfl
      have hS2_8 : st8.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal8
      obtain ⟨nM, st9, hM, hPc9, _, _, hAbi9, hMem9⟩ :=
        memset_jac_zero_spec (oldX := oldX) (oldY := oldY) (oldZ := oldZ)
          (frame := stackSep spB 268 ws6 ⋆ (fe12Arr (spB + 8#32) 12 vals6 ⋆
            (jacSep pP x y z ⋆ (affSep pQ qx qy ⋆ (P384RodataSep ⋆ restF)))))
          hPc8c hRa8c (by decide)
          (by simpa [hS2_8] using hA0_M) (by simpa using hA1_M) (by simpa using hA2_M)
          hOutWrap (by rw [hDm8c]; fperm)
      have hCal9 : p384CalleeOfRf st9.data.regs =
          { c0 with sp := spB, s0 := pP, s1 := pQ + 48#32, s2 := pOut,
                    s3 := pP + 48#32, s4 := pP + 96#32 } := by
        rw [p384CalleeOfRf_eq_of_abi (hAbi8c.trans hAbi9), hCal8]
      have hZFe : fe12OfNat 0 = ZERO_FE := by
        apply fe12Val_injective
        rw [fe12Val_ZERO, fe12Val_ofNat_p384 p384_pos]
      exact ⟨_, st9, ws6, vals6,
        (((((hC1.trans hIzH).trans hBrH).trans (hC2.trans hIzR)).trans hBrR).trans
          (hCM.trans hM)),
        hPc9, hCal9, by simp only [JacPt.inf, hZFe]; fperm⟩
  · dsimp only
    rw [ptAddMixedMont_eq_gen hZ0 hH0]
    simp only [hH0, ↓reduceIte, beq_self_eq_true] at hBrH
    rw [show 0x600909c6#32 + (28 : Int64).toBitVec.setWidth 32 = 0x600909e2#32 by decide] at hBrH
    obtain ⟨nA, stA, wsA, valsA, hA, hPcA, hCalA, hVA3, hVA4, hVA6, hVA7, hVA9, hVA11, hMemA⟩ :=
      pt_add_main1 (st0 := ⟨st7.data, p384Pc64 0x600909e2#32⟩) (c0 := c0)
        (spB := spB) (pOut := pOut) (pP := pP) (pQ := pQ) (x := x) (y := y) (z := z)
        (ws0 := ws6) (vals0 := vals6)
        (restF := jacSep pOut oldX oldY oldZ ⋆ (affSep pQ qx qy ⋆ restF))
        rfl hCal7 hSpBAl hSpBGe hArrAl hArrWrap hPAl hPWrap hXLt hHLt hRLt hV3 hV4 (by fperm)
    obtain ⟨nB, stB, wsB, valsB, hB, hPcB, hCalB, hMemB⟩ :=
      pt_add_main2 (st0 := stA) (c0 := c0)
        (spB := spB) (pOut := pOut) (pP := pP) (pQ := pQ)
        (oldX := oldX) (oldY := oldY) (oldZ := oldZ) (x := x) (y := y) (z := z)
        (ws0 := wsA) (vals0 := valsA) (restF := affSep pQ qx qy ⋆ restF)
        hPcA hCalA hSpBAl hSpBGe hArrAl hArrWrap hOutWrap hPYAl hPYWrap hPZAl hPZWrap
        hYLt hZLt hHLt hRLt (montMul_lt _ _) (montMul_lt _ _) (fpSub_lt _ _) (fpAdd_lt _ _)
        hVA3 hVA4 hVA6 hVA7 hVA9 hVA11 (by fperm)
    exact ⟨_, stB, wsB, valsB, (((hC1.trans hIzH).trans hBrH).trans hA).trans hB,
      hPcB, hCalB, by fperm⟩

/-! ## 8. Main Lifting Theorem: `pt_add_spec` (`0x6009_08dc`, 1680 B = 420 words) -/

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
  have hSpB : spB + 608#32 = sp := BitVec.sub_add_cancel sp 608#32
  have hSpBToNat : spB.toNat = sp.toNat - 608 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 608 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrAl : (spB + 8#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hArrWrap : (spB + 8#32).toNat + 48 * 12 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hPYAl : (pP + 48#32).toNat % 4 = 0 := bv32_add_align4 hPAl (by decide) (by omega)
  have hPYWrap : (pP + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hPZAl : (pP + 96#32).toNat % 4 = 0 := bv32_add_align4 hPAl (by decide) (by omega)
  have hPZWrap : (pP + 96#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hQYAl : (pQ + 48#32).toNat % 4 = 0 := bv32_add_align4 hQAl (by decide) (by omega)
  have hQYWrap : (pQ + 48#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd24 : (spB + 584#32) + 24#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub584 : (spB + 584#32) + (-584#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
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
  -- Prologue + `is_zero(&p.z)`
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
      .sp (.ptr 0 (spB + 584#32) 24#32) rfl (by rw [hSp]; exact hSvAdd24.symm))
      .ra (.val ra) trivial hRa,
      p384Mem1_matches (bv32_word_valid_of_off (off := 146) (n := 6) (m := 152) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frPro, vals0, wPad0, spB]; fperm)⟩
  let spM584 : BitVec 32 := (spB + 584#32) + (-584#32 : BitVec 32)
  obtain ⟨regs0b, wSv, st0b, hP0b, hPc0b, hAg0b, hMem0b, hOut0b⟩ :=
    p384Trace_mem1_checkpoint chk_addPro1 hM0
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
    have hEq : p384CalleeOfSym regs0b = { c0 with sp := spM584 } :=
      congrArg (fun q => q.2.2.2.2.2.2.2.2.2) hOut0b
    rw [p384CalleeOfRf_eq_of_agree hAg0b, hEq]
    dsimp only [spM584]
    rw [hSvSub584]
  let c1Raw : P384Callee :=
    { p384CalleeOfRf st0b.data.regs with
      s0 := 0#32 + st0b.data.regs.X11, s1 := 0#32 + st0b.data.regs.X12,
      s2 := 0#32 + st0b.data.regs.X10, s4 := st0b.data.regs.X11 + 96#32 }
  obtain ⟨regs1, st1a, hP1b, hPc1a, hR1a, hOut1, hDm1a⟩ :=
    p384Trace_pure_checkpoint chk_addPro2 hPc0b
      (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (0#32 + (st0b.data.regs.X11 + 96#32), c1Raw) rfl
  have hP1a := hP0b.trans hP1b
  obtain ⟨st1, hCallIz, hPc1, hRa1, hR1b, hDm1b⟩ :=
    p384Step_call_at 0x60090902#32 PC_IS_ZERO 0 636 hPc1a
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pP, s1 := pQ, s2 := pOut, s4 := pP + 96#32 } := by
    have hEq : p384CalleeOfSym regs1 = c1Raw := congrArg Prod.snd hOut1
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1b)]
    unfold p384CalleeOfRf
    rw [hR1a .sp, hR1a .gp, hR1a .tp, hR1a .s0, hR1a .s1, hR1a .s2, hR1a .s3, hR1a .s4,
        hR1a .s5, hR1a .s6, hR1a .s7, hR1a .s8, hR1a .s9, hR1a .s10, hR1a .s11]
    change p384CalleeOfSym regs1 = _
    rw [hEq]
    dsimp only [c1Raw]
    rw [hCal0b, hA0_0b, hA1_0b, hA2_0b]
    simp
  obtain ⟨nIz, st2, hIz, hPc2, _, hA0_2, hAbi2, hMem2⟩ :=
    is_zero_spec (a := z)
      (frame := stackSep spB 268 wsSp ⋆ ((P384Region.word spB 2 wPad0).asSep ⋆
        (fe12Arr (spB + 8#32) 12 vals0 ⋆ ((P384Region.word (spB + 584#32) 6 wSv).asSep ⋆
        (jacSep pOut oldX oldY oldZ ⋆
        (fe12Sep pP x ⋆ (fe12Sep (pP + 48#32) y ⋆ (affSep pQ qx qy ⋆
        (P384RodataSep ⋆ frame)))))))))
      hPc1 hRa1 (by decide)
      (by
        simpa [hA1_0b] using ((hR1b .a0 (by decide)).trans
          ((hR1a .a0).trans (congrArg Prod.fst hOut1))))
      hPZAl hPZWrap
      (by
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
  · have hRes : ptAddMixedMont ⟨fe12Val x, fe12Val y, fe12Val z⟩ (fe12Val qx, fe12Val qy) =
        ⟨fe12Val qx, fe12Val qy, p384RMod⟩ := by
      unfold ptAddMixedMont
      simp [hZ0]
    dsimp only
    rw [hRes, fe12OfNat_fe12Val_self, fe12OfNat_fe12Val_self, fe12OfNat_p384RMod]
    simp only [hZ0, ↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true] at hBrZ
    rw [show 0x6009090a#32 + BitVec.ofNat 32 2 = 0x6009090c#32 by decide] at hBrZ
    obtain ⟨nZ, stF, wsSp', hZ, hPcF, hRaF, hAbiF, hMemF⟩ :=
      pt_add_z0_branch (st2 := ⟨st2.data, p384Pc64 0x6009090c#32⟩)
        hSp hSpAl hSpGe hRaAl hOutWrap hQWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 rfl hCal2
        (by
          dsimp only [spB] at hMem2
          unfold jacSep at hMem2 ⊢
          fperm)
    exact ⟨_, stF, wsSp', (((hP1a.trans hCallIz).trans hIz).trans hBrZ).trans hZ,
      hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [hZ0, ↓reduceIte, beq_self_eq_true] at hBrZ
    rw [show 0x6009090a#32 + (88 : Int64).toBitVec.setWidth 32 = 0x60090962#32 by decide] at hBrZ
    let restPad : Mem 32 → Prop :=
      (P384Region.word spB 2 wPad0).asSep ⋆ ((P384Region.word (spB + 584#32) 6 wSv).asSep ⋆ frame)
    obtain ⟨nS, st6, ws6, vals6, hS, hPc6, hCal6, hV3, hV4, hMem6⟩ :=
      pt_add_setup (st0 := ⟨st2.data, p384Pc64 0x60090962#32⟩) (c0 := c0)
        (spB := spB) (pOut := pOut) (pP := pP) (pQ := pQ)
        (x := x) (y := y) (z := z) (qx := qx) (qy := qy)
        (ws0 := wsSp) (vals0 := vals0)
        (restF := jacSep pOut oldX oldY oldZ ⋆ restPad)
        rfl hCal2 hSpBAl (by omega) hArrAl hArrWrap hPAl hPWrap hPYAl hPYWrap hPZAl hPZWrap
        hQAl hQWrap hQYAl hQYWrap hXLt hYLt hZLt hQxLt hQyLt
        (by
          dsimp only [restPad]
          unfold jacSep at hMem2 ⊢
          fperm)
    obtain ⟨nD, stE, wsE, valsE, hD, hPcE, hCalE, hMemE⟩ :=
      pt_add_nonzero_dispatch (st6 := st6) (c0 := c0)
        (spB := spB) (pOut := pOut) (pP := pP) (pQ := pQ)
        (oldX := oldX) (oldY := oldY) (oldZ := oldZ)
        (x := x) (y := y) (z := z) (qx := qx) (qy := qy)
        (ws6 := ws6) (vals6 := vals6) (restF := restPad)
        hPc6 hCal6 hSpBAl (by omega) hArrAl hArrWrap hOutWrap hPAl hPWrap hPYAl hPYWrap
        hPZAl hPZWrap hXLt hYLt hZLt hZ0 hV3 hV4
        (by dsimp only [restPad] at hMem6 ⊢; fperm)
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      pt_add_epilogue hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4 hSv5
        hPcE hCalE (by dsimp only [restPad] at hMemE; fperm)
    exact ⟨_, stF, wsSp',
      ((((((hP1a.trans hCallIz).trans hIz).trans hBrZ).trans hS).trans hD).trans hE),
      hPcF, hRaF, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
