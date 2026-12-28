/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384VerifyLoop
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proofs for `verify_p384_prehash_der` & `_start` (`P384VerifyProof`)

Exact machine-code lifting directly over `P384SafeSteps`:
1. `verify_p384_prehash_der_spec` (`0x6009_053c`, 2,928 B = 732 words stack):
   returns `a0 = if verifyP384PrehashDerSpec sec1 prehash der then 0#32 else 1#32`!
2. `start_spec` (`0x6009_0000`, 18 B, 2,944 B = 736 words stack):
   exact BaoWeb firmware entry-point lifting!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Helper 1: Scalar Preparation (`0x6009_05aa..0x6009_061e`) -/

private theorem beBytesVal_lt_R384_48 (bs : Nat → UInt8) :
    beBytesVal ((List.range 48).map bs) < R384 := by
  have h1 := beBytesVal_lt ((List.range 48).map bs)
  simp only [List.length_map, List.length_range] at h1
  have h3 : (256 : Nat) ^ 48 = R384 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    exact congrArg (2 ^ ·) (by decide : 8 * 48 = 384)
  exact lt_of_lt_of_eq h1 h3

private theorem jacToAffineMont_some_lt {P : JacPt} {px py : Nat}
    (h : jacToAffineMont P = some (px, py)) : px < p384 ∧ py < p384 := by
  unfold jacToAffineMont at h
  split at h
  · cases h
  · cases h
    exact ⟨montMul_lt _ _, montMul_lt _ _⟩

private theorem jacPt_eta (P : JacPt) : (⟨P.X, P.Y, P.Z⟩ : JacPt) = P := rfl

private theorem optAffXModN_eq_shamirVerifyMont (Q : Nat × Nat) (u1 u2 : Nat) :
    optAffXModN (jacToAffineMont (shamirLoopMont (toMont Gx, toMont Gy) Q
      (jacToAffineMont (ptAddMixedMont ⟨toMont Gx, toMont Gy, p384RMod⟩ Q)) u1 u2 384 JacPt.inf)) =
    shamirVerifyMont Q u1 u2 := by
  unfold shamirVerifyMont
  dsimp +zetaHave only
  generalize jacToAffineMont (shamirLoopMont (toMont Gx, toMont Gy) Q
    (jacToAffineMont (ptAddMixedMont ⟨toMont Gx, toMont Gy, p384RMod⟩ Q)) u1 u2 384 JacPt.inf) = r
  cases r <;> rfl

private theorem verifyP384PrehashDerSpec_none_pk {sec1 prehash der : List UInt8}
    (h : parseSec1PubkeySpec sec1 = none) :
    verifyP384PrehashDerSpec sec1 prehash der = false := by
  unfold verifyP384PrehashDerSpec
  split
  · rfl
  · rw [h]

private theorem verifyP384PrehashDerSpec_none_sig {sec1 prehash der : List UInt8}
    (h : parseDerSigSpec der = none) :
    verifyP384PrehashDerSpec sec1 prehash der = false := by
  unfold verifyP384PrehashDerSpec
  split
  · rfl
  · rw [h]
    cases parseSec1PubkeySpec sec1 <;> rfl

private theorem verifyP384PrehashDerSpec_some {sec1 prehash der : List UInt8} {Q : Nat × Nat}
    {r s : Nat} (hLen : prehash.length = 48)
    (hPk : parseSec1PubkeySpec sec1 = some Q) (hSig : parseDerSigSpec der = some (r, s)) :
    verifyP384PrehashDerSpec sec1 prehash der =
      verifyP384Inner Q (reduceModNSpec (beBytesVal prehash)) r s := by
  unfold verifyP384PrehashDerSpec
  rw [ite_eq_right (by omega), hPk, hSig]

private theorem fe12Arr10_open_3456 (spB : BitVec 32) (vals : Nat → Fe12) :
    ∃ rRest : Mem 32 → Prop,
      fe12Arr (spB + 100#32) 10 vals =
        fe12Sep (spB + 244#32) (vals 3) ⋆ (fe12Sep (spB + 292#32) (vals 4) ⋆
        (affSep (spB + 340#32) (vals 5) (vals 6) ⋆ rRest)) := by
  refine ⟨fe12Sep (spB + 100#32) (vals 0) ⋆ (fe12Sep (spB + 148#32) (vals 1) ⋆
    (fe12Sep (spB + 196#32) (vals 2) ⋆ (fe12Sep (spB + 436#32) (vals 7) ⋆
    (fe12Sep (spB + 484#32) (vals 8) ⋆ (fe12Sep (spB + 532#32) (vals 9) ⋆
    (P384Region.word 0#32 0 (fun _ => 0#32)).asSep))))), ?_⟩
  unfold affSep
  simp only [fe12Arr, BitVec.add_assoc,
    show (100#32 + 48#32 : BitVec 32) = 148#32 from rfl,
    show (148#32 + 48#32 : BitVec 32) = 196#32 from rfl,
    show (196#32 + 48#32 : BitVec 32) = 244#32 from rfl,
    show (244#32 + 48#32 : BitVec 32) = 292#32 from rfl,
    show (292#32 + 48#32 : BitVec 32) = 340#32 from rfl,
    show (340#32 + 48#32 : BitVec 32) = 388#32 from rfl,
    show (388#32 + 48#32 : BitVec 32) = 436#32 from rfl,
    show (436#32 + 48#32 : BitVec 32) = 484#32 from rfl,
    show (484#32 + 48#32 : BitVec 32) = 532#32 from rfl]
  sep_perm

private theorem verify_scalar_u2 {st6 : MachineState 32} {spB pPre : BitVec 32}
    {cBase : P384Callee} {rNat sNat wNat : Nat} {preBs : Nat → UInt8}
    {vals4 : Nat → Fe12} {hFe ty0 tz0 : Fe12} {ws6 : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1680 ≤ spB.toNat) (hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32)
    (hRLt : rNat < n384) (hWLt : wNat < n384)
    (hV2 : vals4 2 = fe12OfNat wNat)
    (hPc6 : st6.pc = p384Pc64 0x6009060a#32)
    (hCal6 : p384CalleeOfRf st6.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre, s3 := spB + 244#32 })
    (hMem6' : st6.data.dmem =⋆ stackSep spB 420 ws6 ⋆
      (fe12Arr (spB + 100#32) 10 vals4 ⋆ (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
      (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))) :
    let u2Fe := fe12OfNat (scMontMul rNat wNat)
    ∃ n st7 ws7, P384SafeSteps n st6 st7 ∧
      st7.pc = p384Pc64 0x6009061e#32 ∧
      p384CalleeOfRf st7.data.regs =
        { cBase with
          sp := spB, s0 := spB + 1160#32, s2 := pPre,
          s3 := spB + 244#32, s4 := spB + 292#32 } ∧
      st7.data.dmem =⋆ stackSep spB 420 ws7 ⋆
        (fe12Arr (spB + 100#32) 10 (fe12Upd vals4 4 u2Fe) ⋆ (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
        (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  have hArr2 : (spB + 100#32) + BitVec.ofNat 32 (48 * 2) = spB + 196#32 := by
    rw [BitVec.add_assoc]; rfl
  have hArr4 : (spB + 100#32) + BitVec.ofNat 32 (48 * 4) = spB + 292#32 := by
    rw [BitVec.add_assoc]; rfl
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  let c7Raw : P384Callee := { p384CalleeOfRf st6.data.regs with s4 := st6.data.regs.X2 + 292#32 }
  obtain ⟨r7a, st7a, hP7a, hPc7a, hR7a, hOut7a, hDm7a⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x6009060a#32, 2, .ADDI .a0 .sp (.int64 292)),
        (0x6009060c#32, 4, .ADDI .a1 .sp (.int64 1112)),
        (0x60090610#32, 2, .ADDI .a2 .sp (.int64 196)),
        (0x60090612#32, 4, .ADDI .s4 .sp (.int64 292)) ])
      (by decide +kernel) hPc6
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st6.data.regs.X2 + 292#32, st6.data.regs.X2 + 1112#32, st6.data.regs.X2 + 196#32, c7Raw) rfl
  obtain ⟨st7c, hCall7, hPc7c, hRa7c, hR7c, hDm7c⟩ :=
    p384Step_call_at 0x60090616#32 PC_SC_MUL 0 1240 hPc7a
  have hCal7c : p384CalleeOfRf st7c.data.regs =
      { cBase with
        sp := spB, s0 := spB + 1160#32, s2 := pPre,
        s3 := spB + 244#32, s4 := spB + 292#32 } := by
    have hEq : p384CalleeOfSym r7a = c7Raw := congrArg (fun q => q.2.2.2) hOut7a
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR7c)]
    unfold p384CalleeOfRf
    rw [hR7a .sp, hR7a .gp, hR7a .tp, hR7a .s0, hR7a .s1, hR7a .s2, hR7a .s3, hR7a .s4, hR7a .s5,
        hR7a .s6, hR7a .s7, hR7a .s8, hR7a .s9, hR7a .s10, hR7a .s11]
    change p384CalleeOfSym r7a = _
    rw [hEq]
    dsimp only [c7Raw]
    rw [hCal6, hSp6]
  obtain ⟨r42, hOp42, hCl42⟩ :=
    fe12Arr_open2 (base := spB + 100#32) (n := 10) (dst := 4) (src := 2) (vals := vals4)
      (by omega) (by omega) (by omega)
  rw [hArr4, hArr2] at hOp42 hCl42
  have hRVal : fe12Val (fe12OfNat rNat) = rNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hRLt n384_lt_R384)
  have hWVal : fe12Val (fe12OfNat wNat) = wNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hWLt n384_lt_R384)
  have hSp7c : st7c.data.regs.get .sp = spB := congrArg P384Callee.sp hCal7c
  have hStk7 := stackSep_borrow spB 364 56 ws6 (by omega)
  obtain ⟨nU2, st7, ws7a, hU2, hPc7, _, hAbi7, hMem7⟩ :=
    sc_mul_spec (wsSp := fun i => ws6 (364 + i)) (old := vals4 4) (a := fe12OfNat rNat)
      (b := vals4 2)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 56)) 364 ws6 ⋆ (r42 ⋆
        (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
        (fe12Sep ((spB + 1112#32) + 48#32) (fe12OfNat sNat) ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ frame)))))
      hPc7c hRa7c (by decide) hSp7c hSpBAl (by omega)
      (by simpa [hSp6] using ((hR7c .a0 (by decide)).trans
        ((hR7a .a0).trans (congrArg Prod.fst hOut7a))))
      (by simpa [hSp6] using ((hR7c .a1 (by decide)).trans
        ((hR7a .a1).trans (congrArg (fun q => q.2.1) hOut7a))))
      (by simpa [hSp6] using ((hR7c .a2 (by decide)).trans
        ((hR7a .a2).trans (congrArg (fun q => q.2.2.1) hOut7a))))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hRVal]; exact hRLt) (by rw [hV2, hWVal]; exact hWLt)
      (by
        rw [hDm7c, hDm7a]
        rw [show (420 : Nat) = 364 + 56 from rfl, hStk7, hOp42] at hMem6'
        unfold affSep at hMem6'
        fperm)
  rw [hRVal, hV2, hWVal] at hMem7
  rw [hV2] at hCl42
  let u2Fe : Fe12 := fe12OfNat (scMontMul rNat wNat)
  obtain ⟨ws7, hMem7'⟩ := stackSep_return (spB := spB) (nDrop := 364) (nUse := 56) (by omega)
    (dmem := st7.data.dmem)
    (frame := fe12Arr (spB + 100#32) 10 (fe12Upd vals4 4 u2Fe) ⋆
      (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
      (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))
    (by rw [← hCl42 u2Fe]; unfold affSep; fperm)
  rw [show (364 + 56 : Nat) = 420 from rfl] at hMem7'
  exact ⟨_, st7, ws7, (hP7a.trans hCall7).trans hU2, hPc7,
    by rw [p384CalleeOfRf_eq_of_abi hAbi7, hCal7c], hMem7'⟩

private theorem verify_scalar_prep {st0 : MachineState 32} {spB pPre : BitVec 32}
    {cBase : P384Callee} {rNat sNat : Nat} {preBs : Nat → UInt8}
    {vals0 : Nat → Fe12} {tmpZ oldR oldS : Fe12}
    {wsCal : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1680 ≤ spB.toNat) (hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32)
    (hPreWrap : pPre.toNat + 48 ≤ 2 ^ 32)
    (hRLt : rNat < n384) (hSLt : sNat < n384)
    (hPc : st0.pc = p384Pc64 0x600905aa#32)
    (hCal : p384CalleeOfRf st0.data.regs = { cBase with sp := spB, s2 := pPre })
    (hMem : st0.data.dmem =⋆ stackSep spB 420 wsCal ⋆
      (fe12Arr (spB + 100#32) 10 vals0 ⋆
      ((P384Region.word (spB + 824#32) 1 (fun _ => 0#32)).asSep ⋆
      (affSep (spB + 828#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.word (spB + 924#32) 11 (fun i =>
        if i < 12 then fe12Words tmpZ i else 0#32)).asSep ⋆
      (affSep (spB + 1112#32) oldR oldS ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n st1 wsCal' vals1 tx1 ty1 tz1, P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 0x6009061e#32 ∧
      p384CalleeOfRf st1.data.regs =
        { cBase with
          sp := spB, s0 := spB + 1160#32, s2 := pPre,
          s3 := spB + 244#32, s4 := spB + 292#32 } ∧
      vals1 3 = fe12OfNat (scMontMul (reduceModNSpec (beBytesVal ((List.range 48).map preBs)))
        (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod)) ∧
      vals1 4 = fe12OfNat (scMontMul rNat
        (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod)) ∧
      st1.data.dmem =⋆ stackSep spB 420 wsCal' ⋆
        (fe12Arr (spB + 100#32) 10 vals1 ⋆
        (jacSep (spB + 824#32) tx1 ty1 tz1 ⋆
        (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  have hArr10 : (spB + 100#32) + BitVec.ofNat 32 (48 * 0) = spB + 100#32 := by simp
  have hArr1 : (spB + 100#32) + BitVec.ofNat 32 (48 * 1) = spB + 148#32 := by
    rw [BitVec.add_assoc]; rfl
  have hArr2 : (spB + 100#32) + BitVec.ofNat 32 (48 * 2) = spB + 196#32 := by
    rw [BitVec.add_assoc]; rfl
  have hArr3 : (spB + 100#32) + BitVec.ofNat 32 (48 * 3) = spB + 244#32 := by
    rw [BitVec.add_assoc]; rfl
  have hArr4 : (spB + 100#32) + BitVec.ofNat 32 (48 * 4) = spB + 292#32 := by
    rw [BitVec.add_assoc]; rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  -- Step 1: `s0 = spB + 1160`; `memcpy(spB + 1112, spB + 828, 96)`
  let c1Raw : P384Callee := { p384CalleeOfRf st0.data.regs with s0 := st0.data.regs.X2 + 1160#32 }
  obtain ⟨r1a, st1a, hP1a, hPc1a, hR1a, hOut1a, hDm1a⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x600905aa#32, 4, .ADDI .s0 .sp (.int64 1160)),
        (0x600905ae#32, 2, .ADDI .a1 .sp (.int64 828)),
        (0x600905b0#32, 4, .ADDI .a0 .sp (.int64 1112)),
        (0x600905b4#32, 4, .ADDI .a2 .x0 (.int64 96)) ])
      (by decide +kernel) hPc
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st0.data.regs.X2 + 1112#32, st0.data.regs.X2 + 828#32, 0#32 + 96#32, c1Raw) rfl
  obtain ⟨st1c, hCall1, hPc1c, hRa1c, hR1c, hDm1c⟩ :=
    p384Step_call_at 0x600905b8#32 PC_MEMCPY 1 (-1366) hPc1a
  have hCal1c : p384CalleeOfRf st1c.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre } := by
    have hEq : p384CalleeOfSym r1a = c1Raw := congrArg (fun q => q.2.2.2) hOut1a
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1c)]
    unfold p384CalleeOfRf
    rw [hR1a .sp, hR1a .gp, hR1a .tp, hR1a .s0, hR1a .s1, hR1a .s2, hR1a .s3, hR1a .s4, hR1a .s5,
        hR1a .s6, hR1a .s7, hR1a .s8, hR1a .s9, hR1a .s10, hR1a .s11]
    change p384CalleeOfSym r1a = _
    rw [hEq]
    dsimp only [c1Raw]
    rw [hCal, hSp0]
  obtain ⟨nCp, st1, hCp, hPc1, _, _, hAbi1, hMem1⟩ :=
    memcpy_aff_spec (oldX := oldR) (oldY := oldS) (x := fe12OfNat rNat) (y := fe12OfNat sNat)
      (frame := stackSep spB 420 wsCal ⋆ (fe12Arr (spB + 100#32) 10 vals0 ⋆
        ((P384Region.word (spB + 824#32) 1 (fun _ => 0#32)).asSep ⋆
        ((P384Region.word (spB + 924#32) 11 (fun i =>
          if i < 12 then fe12Words tmpZ i else 0#32)).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame))))))
      hPc1c hRa1c (by decide)
      (by simpa [hSp0] using ((hR1c .a0 (by decide)).trans
        ((hR1a .a0).trans (congrArg Prod.fst hOut1a))))
      (by simpa [hSp0] using ((hR1c .a1 (by decide)).trans
        ((hR1a .a1).trans (congrArg (fun q => q.2.1) hOut1a))))
      (by simpa using ((hR1c .a2 (by decide)).trans
        ((hR1a .a2).trans (congrArg (fun q => q.2.2.1) hOut1a))))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hDm1c, hDm1a]; fperm)
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi1, hCal1c]
  -- Merge `spB + 824..968` into `jacSep (spB + 824)`
  obtain ⟨tx0, ty0, tz0, hTmpM⟩ := jacSep_merge_optAff (spB + 824#32) 0#32 (fe12OfNat rNat)
    (fe12OfNat sNat) (fun i => if i < 12 then fe12Words tmpZ i else 0#32)
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl,
    show (spB + 824#32) + 100#32 = spB + 924#32 by rw [BitVec.add_assoc]; rfl] at hTmpM
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  have hS2_1 : st1.data.regs.X18 = pPre := congrArg P384Callee.s2 hCal1
  -- Step 2: `fe_from_be_bytes(spB + 824, pPre)` -> `h_fe`
  obtain ⟨st1c2, hC2, hPc1c2, hRa1c2, hA0_2, hA1_2, hAbi1c2, hDm1c2⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x600905c0#32, 2, .ADDI .a0 .sp (.int64 824)),
        (0x600905c2#32, 2, .ADD .a1 .x0 .s2) ])
      (by decide +kernel) hPc1 (pcCall := 0x600905c4#32) (target := PC_FE_FROM_BE_BYTES)
      (hi := 0) (lo := -736)
      (vA0 := st1.data.regs.X2 + 824#32) (vA1 := 0#32 + st1.data.regs.X18) rfl
  have hStk2 := stackSep_borrow spB 416 4 wsCal (by omega)
  obtain ⟨nBe, st2, ws2a, hBe, hPc2, _, hAbi2, hMem2⟩ :=
    fe_from_be_bytes_spec (old := tx0) (bs := preBs) (wsSp := fun i => wsCal (416 + i))
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 4)) 416 wsCal ⋆
        (fe12Arr (spB + 100#32) 10 vals0 ⋆
        (fe12Sep ((spB + 824#32) + 48#32) ty0 ⋆ (fe12Sep ((spB + 824#32) + 96#32) tz0 ⋆
        (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆ (P384RodataSep ⋆ frame))))))
      hPc1c2 hRa1c2 (by decide) ((hAbi1c2 .sp rfl).trans hSp1) hSpBAl (by omega)
      (by simpa [hSp1] using hA0_2) (by simpa [hS2_1] using hA1_2)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) hPreWrap
      (by
        rw [hDm1c2]
        have hM1' : st1.data.dmem =⋆ stackSep (spB - BitVec.ofNat 32 (4 * 4)) 416 wsCal ⋆
            (stackSep spB 4 (fun i => wsCal (416 + i)) ⋆
            (jacSep (spB + 824#32) tx0 ty0 tz0 ⋆ (fe12Arr (spB + 100#32) 10 vals0 ⋆
            (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
            ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))) := by
          rw [show (420 : Nat) = 416 + 4 from rfl, hStk2] at hMem1
          rw [← hTmpM]
          fperm
        unfold jacSep at hM1'
        fperm)
  let hNat := beBytesVal ((List.range 48).map preBs)
  let hFe : Fe12 := fe12OfNat hNat
  have hHVal : fe12Val hFe = hNat := fe12Val_fe12OfNat_of_lt (beBytesVal_lt_R384_48 preBs)
  obtain ⟨ws2, hMem2'⟩ := stackSep_return (spB := spB) (nDrop := 416) (nUse := 4) (by omega)
    (dmem := st2.data.dmem)
    (frame := fe12Arr (spB + 100#32) 10 vals0 ⋆ (fe12Sep (spB + 824#32) hFe ⋆
      (fe12Sep ((spB + 824#32) + 48#32) ty0 ⋆ (fe12Sep ((spB + 824#32) + 96#32) tz0 ⋆
      (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
    (by fperm)
  rw [show (416 + 4 : Nat) = 420 from rfl] at hMem2'
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi1c2.trans hAbi2), hCal1]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  -- Step 3: `reduce_mod_n(slot 0 = spB + 100, spB + 824)` -> `e`
  obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x600905cc#32, 2, .ADDI .a0 .sp (.int64 100)),
        (0x600905ce#32, 2, .ADDI .a1 .sp (.int64 824)) ])
      (by decide +kernel) hPc2 (pcCall := 0x600905d0#32) (target := PC_REDUCE_MOD_N)
      (hi := 0) (lo := -1468)
      (vA0 := st2.data.regs.X2 + 100#32) (vA1 := st2.data.regs.X2 + 824#32) rfl
  obtain ⟨r0s, hOp0s, hCl0s⟩ :=
    fe12Arr_open1 (base := spB + 100#32) (n := 10) (j := 0) (vals := vals0) (by omega)
  rw [hArr10] at hOp0s hCl0s
  have hStk3 := stackSep_borrow spB 384 36 ws2 (by omega)
  obtain ⟨nRed, st3, ws3a, hRed, hPc3, _, hAbi3, hMem3⟩ :=
    reduce_mod_n_spec (wsSp := fun i => ws2 (384 + i)) (old := vals0 0) (a := hFe)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 36)) 384 ws2 ⋆ (r0s ⋆
        (fe12Sep ((spB + 824#32) + 48#32) ty0 ⋆ (fe12Sep ((spB + 824#32) + 96#32) tz0 ⋆
        (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ frame))))))
      hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl (by omega)
      (by simpa [hSp2] using hA0_3) (by simpa [hSp2] using hA1_3)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by
        rw [hDm2c]
        rw [show (420 : Nat) = 384 + 36 from rfl, hStk3, hOp0s] at hMem2'
        fperm)
  rw [hHVal] at hMem3
  let eNat := reduceModNSpec hNat
  have hELt : eNat < n384 := by
    dsimp only [eNat]
    rw [reduceModNSpec_eq (beBytesVal_lt_R384_48 preBs)]
    exact Nat.mod_lt _ n384_pos
  let eFe : Fe12 := fe12OfNat eNat
  have hEVal : fe12Val eFe = eNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hELt n384_lt_R384)
  let vals1 := fe12Upd vals0 0 eFe
  obtain ⟨ws3, hMem3'⟩ := stackSep_return (spB := spB) (nDrop := 384) (nUse := 36) (by omega)
    (dmem := st3.data.dmem)
    (frame := fe12Arr (spB + 100#32) 10 vals1 ⋆ (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
      (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))
    (by rw [← hCl0s eFe]; unfold jacSep; fperm)
  rw [show (384 + 36 : Nat) = 420 from rfl] at hMem3'
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  have hS0_3 : st3.data.regs.X8 = spB + 1160#32 := congrArg P384Callee.s0 hCal3
  -- Step 4: `sc_mul(slot 1 = spB + 148, s0 = spB + 1160, RO_R2_MOD_N)` -> `s_mont`
  obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hA2_4, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x600905d8#32, 4, .LUI .a2 (.int64 393361)),
        (0x600905dc#32, 4, .ADDI .a2 .a2 (.int64 580)),
        (0x600905e0#32, 2, .ADDI .a0 .sp (.int64 148)),
        (0x600905e2#32, 2, .ADD .a1 .x0 .s0) ])
      (by decide +kernel) hPc3 (pcCall := 0x600905e4#32) (target := PC_SC_MUL)
      (hi := 0) (lo := 1290)
      (vA0 := st3.data.regs.X2 + 148#32) (vA1 := 0#32 + st3.data.regs.X8)
      (vA2 := RO_R2_MOD_N) rfl
  obtain ⟨r1s, hOp1s, hCl1s⟩ :=
    fe12Arr_open1 (base := spB + 100#32) (n := 10) (j := 1) (vals := vals1) (by omega)
  rw [hArr1] at hOp1s hCl1s
  obtain ⟨roNR2, hRoNR2⟩ := rodata_pull_N_R2N
  have hSVal : fe12Val (fe12OfNat sNat) = sNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hSLt n384_lt_R384)
  have hStk4 := stackSep_borrow spB 364 56 ws3 (by omega)
  obtain ⟨nSm, st4, ws4a, hSm, hPc4, _, hAbi4, hMem4⟩ :=
    sc_mul_n_spec (wsSp := fun i => ws3 (364 + i)) (old := vals1 1) (a := fe12OfNat sNat)
      (b := R2_MOD_N_FE)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 56)) 364 ws3 ⋆ (r1s ⋆
        (jacSep (spB + 824#32) hFe ty0 tz0 ⋆ (fe12Sep (spB + 1112#32) (fe12OfNat rNat) ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ (roNR2 ⋆ frame))))))
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl (by omega)
      (by simpa [hSp3] using hA0_4) (by simpa [hS0_3] using hA1_4) hA2_4
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by decide) (by decide)
      (by rw [hSVal]; exact hSLt) (by rw [fe12Val_R2_MOD_N]; exact n384R2_lt)
      (by
        rw [hDm3c]
        rw [show (420 : Nat) = 364 + 56 from rfl, hStk4, hOp1s, hRoNR2] at hMem3'
        unfold affSep at hMem3'
        rw [show (spB + 1112#32) + 48#32 = spB + 1160#32 by rw [BitVec.add_assoc]; rfl] at hMem3'
        fperm)
  rw [hSVal, fe12Val_R2_MOD_N] at hMem4
  let sMontNat := scMontMul sNat n384R2
  let sMontFe : Fe12 := fe12OfNat sMontNat
  have hSMontVal : fe12Val sMontFe = sMontNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (Nat.mod_lt _ n384_pos) n384_lt_R384)
  let vals2 := fe12Upd vals1 1 sMontFe
  obtain ⟨ws4, hMem4'⟩ := stackSep_return (spB := spB) (nDrop := 364) (nUse := 56) (by omega)
    (dmem := st4.data.dmem)
    (frame := fe12Arr (spB + 100#32) 10 vals2 ⋆ (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
      (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))
    (by
      rw [← hCl1s sMontFe, hRoNR2]
      unfold affSep
      rw [show (spB + 1112#32) + 48#32 = spB + 1160#32 by rw [BitVec.add_assoc]; rfl]
      fperm)
  rw [show (364 + 56 : Nat) = 420 from rfl] at hMem4'
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  -- Step 5: `sc_inv(slot 2 = spB + 196, slot 1 = spB + 148)` -> `w_mont`
  obtain ⟨st4c, hC5, hPc4c, hRa4c, hA0_5, hA1_5, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x600905ec#32, 2, .ADDI .a0 .sp (.int64 196)),
        (0x600905ee#32, 2, .ADDI .a1 .sp (.int64 148)) ])
      (by decide +kernel) hPc4 (pcCall := 0x600905f0#32) (target := PC_SC_INV)
      (hi := 0) (lo := 1238)
      (vA0 := st4.data.regs.X2 + 196#32) (vA1 := st4.data.regs.X2 + 148#32) rfl
  obtain ⟨r21, hOp21, hCl21⟩ :=
    fe12Arr_open2 (base := spB + 100#32) (n := 10) (dst := 2) (src := 1) (vals := vals2)
      (by omega) (by omega) (by omega)
  rw [hArr2, hArr1] at hOp21 hCl21
  have hv2_1 : vals2 1 = sMontFe := by simp [vals2]
  have hStk5 := stackSep_borrow spB 328 92 ws4 (by omega)
  obtain ⟨nInv, st5, ws5a, hInv, hPc5, _, hAbi5, hMem5⟩ :=
    sc_inv_spec (wsSp := fun i => ws4 (328 + i)) (old := vals2 2) (a := vals2 1)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 92)) 328 ws4 ⋆ (r21 ⋆
        (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
        (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ frame)))))
      hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4) hSpBAl (by omega)
      (by simpa [hSp4] using hA0_5) (by simpa [hSp4] using hA1_5)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hv2_1, hSMontVal]; exact Nat.mod_lt _ n384_pos)
      (by
        rw [hDm4c]
        rw [show (420 : Nat) = 328 + 92 from rfl, hStk5, hOp21] at hMem4'
        fperm)
  have hSMontLt : sMontNat < n384 := Nat.mod_lt _ n384_pos
  rw [hv2_1, hSMontVal, ← montPowSpec_scInv hSMontLt] at hMem5
  rw [hv2_1] at hCl21
  let wNat := montPowSpec scMontMul sMontNat (n384 - 2) n384RMod
  have hWLt : wNat < n384 := by
    dsimp only [wNat]
    rw [montPowSpec_scInv hSMontLt]
    exact Nat.mod_lt _ n384_pos
  let wFe : Fe12 := fe12OfNat wNat
  have hWVal : fe12Val wFe = wNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hWLt n384_lt_R384)
  let vals3 := fe12Upd vals2 2 wFe
  obtain ⟨ws5, hMem5'⟩ := stackSep_return (spB := spB) (nDrop := 328) (nUse := 92) (by omega)
    (dmem := st5.data.dmem)
    (frame := fe12Arr (spB + 100#32) 10 vals3 ⋆ (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
      (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))
    (by rw [← hCl21 wFe]; fperm)
  rw [show (328 + 92 : Nat) = 420 from rfl] at hMem5'
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  -- Step 6: `s3 = spB + 244`; `sc_mul(slot 3 = spB + 244, slot 0 = e, slot 2 = w)` -> `u1`
  let c6Raw : P384Callee := { p384CalleeOfRf st5.data.regs with s3 := st5.data.regs.X2 + 244#32 }
  obtain ⟨r6a, st6a, hP6a, hPc6a, hR6a, hOut6a, hDm6a⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x600905f8#32, 2, .ADDI .a0 .sp (.int64 244)),
        (0x600905fa#32, 2, .ADDI .a1 .sp (.int64 100)),
        (0x600905fc#32, 2, .ADDI .a2 .sp (.int64 196)),
        (0x600905fe#32, 4, .ADDI .s3 .sp (.int64 244)) ])
      (by decide +kernel) hPc5
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st5.data.regs.X2 + 244#32, st5.data.regs.X2 + 100#32, st5.data.regs.X2 + 196#32, c6Raw) rfl
  obtain ⟨st6c, hCall6, hPc6c, hRa6c, hR6c, hDm6c⟩ :=
    p384Step_call_at 0x60090602#32 PC_SC_MUL 0 1260 hPc6a
  have hCal6c : p384CalleeOfRf st6c.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre, s3 := spB + 244#32 } := by
    have hEq : p384CalleeOfSym r6a = c6Raw := congrArg (fun q => q.2.2.2) hOut6a
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR6c)]
    unfold p384CalleeOfRf
    rw [hR6a .sp, hR6a .gp, hR6a .tp, hR6a .s0, hR6a .s1, hR6a .s2, hR6a .s3, hR6a .s4, hR6a .s5,
        hR6a .s6, hR6a .s7, hR6a .s8, hR6a .s9, hR6a .s10, hR6a .s11]
    change p384CalleeOfSym r6a = _
    rw [hEq]
    dsimp only [c6Raw]
    rw [hCal5, hSp5]
  obtain ⟨r302, hOp302, hCl302⟩ :=
    fe12Arr_open3 (base := spB + 100#32) (n := 10) (dst := 3) (s1 := 0) (s2 := 2) (vals := vals3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hArr3, hArr10, hArr2] at hOp302 hCl302
  have hv3_0 : vals3 0 = eFe := by simp [vals3, vals2, vals1, fe12Upd]
  have hv3_2 : vals3 2 = wFe := by simp [vals3]
  have hSp6c : st6c.data.regs.get .sp = spB := congrArg P384Callee.sp hCal6c
  have hStk6 := stackSep_borrow spB 364 56 ws5 (by omega)
  obtain ⟨nU1, st6, ws6a, hU1, hPc6, _, hAbi6, hMem6⟩ :=
    sc_mul_spec (wsSp := fun i => ws5 (364 + i)) (old := vals3 3) (a := vals3 0) (b := vals3 2)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 56)) 364 ws5 ⋆ (r302 ⋆
        (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
        (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ frame)))))
      hPc6c hRa6c (by decide) hSp6c hSpBAl (by omega)
      (by simpa [hSp5] using ((hR6c .a0 (by decide)).trans
        ((hR6a .a0).trans (congrArg Prod.fst hOut6a))))
      (by simpa [hSp5] using ((hR6c .a1 (by decide)).trans
        ((hR6a .a1).trans (congrArg (fun q => q.2.1) hOut6a))))
      (by simpa [hSp5] using ((hR6c .a2 (by decide)).trans
        ((hR6a .a2).trans (congrArg (fun q => q.2.2.1) hOut6a))))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hv3_0, hEVal]; exact hELt) (by rw [hv3_2, hWVal]; exact hWLt)
      (by
        rw [hDm6c, hDm6a]
        rw [show (420 : Nat) = 364 + 56 from rfl, hStk6, hOp302] at hMem5'
        fperm)
  rw [hv3_0, hv3_2, hEVal, hWVal] at hMem6
  rw [hv3_0, hv3_2] at hCl302
  let u1Fe : Fe12 := fe12OfNat (scMontMul eNat wNat)
  let vals4 := fe12Upd vals3 3 u1Fe
  obtain ⟨ws6, hMem6'⟩ := stackSep_return (spB := spB) (nDrop := 364) (nUse := 56) (by omega)
    (dmem := st6.data.dmem)
    (frame := fe12Arr (spB + 100#32) 10 vals4 ⋆ (jacSep (spB + 824#32) hFe ty0 tz0 ⋆
      (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))
    (by rw [← hCl302 u1Fe]; fperm)
  rw [show (364 + 56 : Nat) = 420 from rfl] at hMem6'
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { cBase with sp := spB, s0 := spB + 1160#32, s2 := pPre, s3 := spB + 244#32 } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi6, hCal6c]
  let u2Fe : Fe12 := fe12OfNat (scMontMul rNat wNat)
  let vals5 := fe12Upd vals4 4 u2Fe
  obtain ⟨n7, st7, ws7, h7, hPc7, hCal7, hMem7'⟩ :=
    verify_scalar_u2 (st6 := st6) (spB := spB) (pPre := pPre) (cBase := cBase)
      (rNat := rNat) (sNat := sNat) (wNat := wNat) (preBs := preBs) (vals4 := vals4)
      (hFe := hFe) (ty0 := ty0) (tz0 := tz0) (ws6 := ws6) (frame := frame)
      hSpBAl hSpBGe hSpBWrap hRLt hWLt (by simp [vals4, hv3_2, wFe, fe12Upd]) hPc6 hCal6 hMem6'
  exact ⟨_, st7, ws7, vals5, hFe, ty0, tz0,
    (((((((hP1a.trans hCall1).trans hCp).trans (hC2.trans hBe)).trans
      (hC3.trans hRed)).trans (hC4.trans hSm)).trans (hC5.trans hInv)).trans
      (((hP6a.trans hCall6).trans hU1).trans h7)),
    hPc7, hCal7,
    by
      have h1 : vals5 3 = u1Fe := by simp [vals5, vals4, fe12Upd]
      rw [h1],
    by
      have h2 : vals5 4 = u2Fe := by simp [vals5]
      rw [h2],
    hMem7'⟩

/-! ## 2. Helper 2: Generator & `G + Q` Precomputation (`0x6009_061e..0x6009_06ba`) -/

private theorem verify_table_prep_tail {st7 : MachineState 32} {spB : BitVec 32}
    {cBase : P384Callee} {qX qY gqX gqY accX0 accY0 accZ0 tmpX tmpY tmpZ : Fe12}
    {vals5 : Nat → Fe12} {gqTag : BitVec 32} {ws7 : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSpBAl : spB.toNat % 4 = 0) (hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32)
    (hPc7 : st7.pc = p384Pc64 0x6009069e#32)
    (hCal7 : p384CalleeOfRf st7.data.regs =
      { cBase with
        sp := spB, s0 := RO_GY_MONT, s2 := RO_GX_MONT,
        s3 := spB + 244#32, s4 := spB + 292#32 })
    (hMem7 : st7.data.dmem =⋆ stackSep spB 420 ws7 ⋆
      (affSep (spB + 4#32) qX qY ⋆ (fe12Arr (spB + 100#32) 10 vals5 ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
      (affSep (spB + 584#32) gqX gqY ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
      (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n st9, P384SafeSteps n st7 st9 ∧
      st9.pc = p384Pc64 0x600906ba#32 ∧
      p384CalleeOfRf st9.data.regs =
        { cBase with
          sp := spB, s0 := RO_GY_MONT, s2 := spB + 584#32,
          s3 := spB + 244#32, s4 := spB + 292#32, s5 := 12#32,
          s6 := gqTag, s7 := -1#32 } ∧
      st9.data.dmem =⋆ stackSep spB 420 ws7 ⋆
        (affSep (spB + 4#32) qX qY ⋆ (fe12Arr (spB + 100#32) 10 vals5 ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
        (affSep (spB + 584#32) gqX gqY ⋆ (jacSep (spB + 680#32) ZERO_FE ZERO_FE ZERO_FE ⋆
        (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆ (P384RodataSep ⋆ frame))))))) := by
  have hSp7 : st7.data.regs.X2 = spB := congrArg P384Callee.sp hCal7
  obtain ⟨st7c, hC8, hPc7c, hRa7c, hA0_8, hA1_8, hA2_8, hAbi7c, hDm7c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009069e#32, 2, .ADDI .a0 .sp (.int64 680)),
        (0x600906a0#32, 4, .ADDI .a2 .x0 (.int64 144)),
        (0x600906a4#32, 2, .ADDI .a1 .x0 (.int64 0)) ])
      (by decide +kernel) hPc7 (pcCall := 0x600906a6#32) (target := PC_MEMSET)
      (hi := 1) (lo := -1582)
      (vA0 := st7.data.regs.X2 + 680#32) (vA1 := 0#32 + 0#32) (vA2 := 0#32 + 144#32) rfl
  obtain ⟨nMs, st8, hMs, hPc8, _, _, hAbi8, hMem8⟩ :=
    memset_jac_zero_spec (oldX := accX0) (oldY := accY0) (oldZ := accZ0)
      (frame := stackSep spB 420 ws7 ⋆ (affSep (spB + 4#32) qX qY ⋆
        (fe12Arr (spB + 100#32) 10 vals5 ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
        (affSep (spB + 584#32) gqX gqY ⋆
        (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆ (P384RodataSep ⋆ frame)))))))
      hPc7c hRa7c (by decide)
      (by simpa [hSp7] using hA0_8) (by simpa using hA1_8) (by simpa using hA2_8)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hDm7c]; fperm)
  have hCal8 : p384CalleeOfRf st8.data.regs = p384CalleeOfRf st7.data.regs :=
    p384CalleeOfRf_eq_of_abi (hAbi7c.trans hAbi8)
  obtain ⟨st9a, hLw, hPc9a, hS6_9a, hR9a, hMem9a⟩ :=
    p384Step_lw_off (pc := 0x600906ae#32) (base := spB) (sz := 4) (rd := .s6) (breg := .sp)
      (imm := 580) (w := gqTag)
      (frame := stackSep spB 420 ws7 ⋆ (affSep (spB + 4#32) qX qY ⋆
        (fe12Arr (spB + 100#32) 10 vals5 ⋆ (affSep (spB + 584#32) gqX gqY ⋆
        (jacSep (spB + 680#32) ZERO_FE ZERO_FE ZERO_FE ⋆
        (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆ (P384RodataSep ⋆ frame)))))))
      (by decide) (by decide) (by decide +kernel) (by decide) hPc8
      ((congrArg P384Callee.sp hCal8).trans hSp7)
      (by change (spB + 580#32).toNat % 4 = 0; exact bv32_add_align4 hSpBAl (by decide) (by omega))
      (by change (spB + 580#32).toNat + 4 ≤ 2 ^ 32; rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by fperm)
  let c9Raw : P384Callee :=
    { p384CalleeOfRf st9a.data.regs with
      s5 := 0#32 + 12#32, s2 := st9a.data.regs.X2 + 584#32,
      s7 := 0#32 + (-1 : Int64).toBitVec.setWidth 32 }
  obtain ⟨r9, st9, hP9, hPc9, hR9, hOut9, hDm9⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x600906b2#32, 2, .ADDI .s5 .x0 (.int64 12)),
        (0x600906b4#32, 4, .ADDI .s2 .sp (.int64 584)),
        (0x600906b8#32, 2, .ADDI .s7 .x0 (.int64 (-1))) ])
      (by decide +kernel) (by simpa using hPc9a) (fun r => p384CalleeOfSym r) c9Raw rfl
  have hCal9a : p384CalleeOfRf st9a.data.regs =
      { cBase with
        sp := spB, s0 := RO_GY_MONT, s2 := RO_GX_MONT,
        s3 := spB + 244#32, s4 := spB + 292#32, s6 := gqTag } := by
    unfold p384CalleeOfRf
    rw [hR9a .sp (by decide), hR9a .gp (by decide), hR9a .tp (by decide), hR9a .s0 (by decide),
        hR9a .s1 (by decide), hR9a .s2 (by decide), hR9a .s3 (by decide), hR9a .s4 (by decide),
        hR9a .s5 (by decide), hS6_9a, hR9a .s7 (by decide), hR9a .s8 (by decide),
        hR9a .s9 (by decide), hR9a .s10 (by decide), hR9a .s11 (by decide)]
    have hC := hCal8.trans hCal7
    have hSp' := congrArg P384Callee.sp hC
    have hGp' := congrArg P384Callee.gp hC
    have hTp' := congrArg P384Callee.tp hC
    have hS0' := congrArg P384Callee.s0 hC
    have hS1' := congrArg P384Callee.s1 hC
    have hS2' := congrArg P384Callee.s2 hC
    have hS3' := congrArg P384Callee.s3 hC
    have hS4' := congrArg P384Callee.s4 hC
    have hS5' := congrArg P384Callee.s5 hC
    have hS7' := congrArg P384Callee.s7 hC
    have hS8' := congrArg P384Callee.s8 hC
    have hS9' := congrArg P384Callee.s9 hC
    have hS10' := congrArg P384Callee.s10 hC
    have hS11' := congrArg P384Callee.s11 hC
    dsimp only [p384CalleeOfRf] at hSp' hGp' hTp' hS0' hS1' hS2' hS3' hS4'
    dsimp only [p384CalleeOfRf] at hS5' hS7' hS8' hS9' hS10' hS11'
    simp [hSp', hGp', hTp', hS0', hS1', hS2', hS3', hS4', hS5', hS7', hS8', hS9', hS10', hS11']
  have hCal9 : p384CalleeOfRf st9.data.regs =
      { cBase with
        sp := spB, s0 := RO_GY_MONT, s2 := spB + 584#32,
        s3 := spB + 244#32, s4 := spB + 292#32, s5 := 12#32,
        s6 := gqTag, s7 := -1#32 } := by
    unfold p384CalleeOfRf
    rw [hR9 .sp, hR9 .gp, hR9 .tp, hR9 .s0, hR9 .s1, hR9 .s2, hR9 .s3, hR9 .s4, hR9 .s5,
        hR9 .s6, hR9 .s7, hR9 .s8, hR9 .s9, hR9 .s10, hR9 .s11]
    change p384CalleeOfSym r9 = _
    rw [hOut9]
    dsimp only [c9Raw]
    have hSp9a : st9a.data.regs.X2 = spB := congrArg P384Callee.sp hCal9a
    rw [hCal9a, hSp9a]
    simp
  exact ⟨_, st9, (hC8.trans hMs).trans (hLw.trans hP9), by simpa using hPc9, hCal9,
    by rw [hDm9]; fperm⟩

private theorem verify_table_prep {st0 : MachineState 32} {spB : BitVec 32}
    {cBase : P384Callee} {qX qY : Fe12} {vals0 : Nat → Fe12} {gqTag0 : BitVec 32}
    {gqX0 gqY0 accX0 accY0 accZ0 tmpX0 tmpY0 tmpZ0 : Fe12}
    {wsCal : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1680 ≤ spB.toNat) (hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32)
    (hQ : fe12Val qX < p384 ∧ fe12Val qY < p384)
    (hPc : st0.pc = p384Pc64 0x6009061e#32)
    (hCal : p384CalleeOfRf st0.data.regs =
      { cBase with sp := spB, s3 := spB + 244#32, s4 := spB + 292#32 })
    (hMem : st0.data.dmem =⋆ stackSep spB 420 wsCal ⋆
      (affSep (spB + 4#32) qX qY ⋆
      (fe12Arr (spB + 100#32) 10 vals0 ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep (spB + 584#32) gqX0 gqY0 ⋆
      (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
      (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n st1 wsCal' vals1 gqX gqY tmpX tmpY tmpZ, P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 0x600906ba#32 ∧
      p384CalleeOfRf st1.data.regs =
        { cBase with
          sp := spB, s0 := RO_GY_MONT, s2 := spB + 584#32,
          s3 := spB + 244#32, s4 := spB + 292#32, s5 := 12#32,
          s6 := gqTagOf (jacToAffineMont (ptAddMixedMont ⟨toMont Gx, toMont Gy, p384RMod⟩
            (fe12Val qX, fe12Val qY))),
          s7 := -1#32 } ∧
      vals1 3 = vals0 3 ∧
      vals1 4 = vals0 4 ∧
      vals1 5 = GX_MONT_FE ∧
      vals1 6 = GY_MONT_FE ∧
      (∀ p, jacToAffineMont (ptAddMixedMont ⟨toMont Gx, toMont Gy, p384RMod⟩
          (fe12Val qX, fe12Val qY)) = some p →
        fe12Val gqX = p.1 ∧ fe12Val gqY = p.2 ∧ p.1 < p384 ∧ p.2 < p384) ∧
      st1.data.dmem =⋆ stackSep spB 420 wsCal' ⋆
        (affSep (spB + 4#32) qX qY ⋆
        (fe12Arr (spB + 100#32) 10 vals1 ⋆
        ((P384Region.word (spB + 580#32) 1
            (fun _ => gqTagOf (jacToAffineMont (ptAddMixedMont ⟨toMont Gx, toMont Gy, p384RMod⟩
              (fe12Val qX, fe12Val qY))))).asSep ⋆
        (affSep (spB + 584#32) gqX gqY ⋆
        (jacSep (spB + 680#32) ZERO_FE ZERO_FE ZERO_FE ⋆
        (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆ (P384RodataSep ⋆ frame))))))) := by
  have hArr5 : (spB + 100#32) + BitVec.ofNat 32 (48 * 5) = spB + 340#32 := by
    rw [BitVec.add_assoc]; rfl
  have hArr6 : (spB + 100#32) + BitVec.ofNat 32 (48 * 6) = spB + 388#32 := by
    rw [BitVec.add_assoc]; rfl
  have hArr7 : (spB + 100#32) + BitVec.ofNat 32 (48 * 7) = spB + 436#32 := by
    rw [BitVec.add_assoc]; rfl
  have hArr8 : (spB + 100#32) + BitVec.ofNat 32 (48 * 8) = spB + 484#32 := by
    rw [BitVec.add_assoc]; rfl
  have hArr9 : (spB + 100#32) + BitVec.ofNat 32 (48 * 9) = spB + 532#32 := by
    rw [BitVec.add_assoc]; rfl
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  obtain ⟨roGxGy, hRoGxGy⟩ := rodata_pull_GX_GY
  obtain ⟨roRMod, hRoRMod⟩ := rodata_pull_R_MOD_P
  -- Copy 1: `s2 = RO_GX_MONT`; `memcpy(slot 5 = spB + 340, RO_GX_MONT, 48)`
  let c1Raw : P384Callee := { p384CalleeOfRf st0.data.regs with s2 := RO_GX_MONT }
  obtain ⟨r1a, st1a, hP1a, hPc1a, hR1a, hOut1a, hDm1a⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x6009061e#32, 4, .LUI .s2 (.int64 393361)),
        (0x60090622#32, 4, .ADDI .s2 .s2 (.int64 628)),
        (0x60090626#32, 2, .ADDI .a0 .sp (.int64 340)),
        (0x60090628#32, 4, .ADDI .a2 .x0 (.int64 48)),
        (0x6009062c#32, 2, .ADD .a1 .x0 .s2) ])
      (by decide +kernel) hPc
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st0.data.regs.X2 + 340#32, 0#32 + RO_GX_MONT, 0#32 + 48#32, c1Raw) rfl
  obtain ⟨st1c, hCall1, hPc1c, hRa1c, hR1c, hDm1c⟩ :=
    p384Step_call_at 0x6009062e#32 PC_MEMCPY 1 (-1484) hPc1a
  have hCal1c : p384CalleeOfRf st1c.data.regs =
      { cBase with sp := spB, s2 := RO_GX_MONT, s3 := spB + 244#32, s4 := spB + 292#32 } := by
    have hEq : p384CalleeOfSym r1a = c1Raw := congrArg (fun q => q.2.2.2) hOut1a
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1c)]
    unfold p384CalleeOfRf
    rw [hR1a .sp, hR1a .gp, hR1a .tp, hR1a .s0, hR1a .s1, hR1a .s2, hR1a .s3, hR1a .s4, hR1a .s5,
        hR1a .s6, hR1a .s7, hR1a .s8, hR1a .s9, hR1a .s10, hR1a .s11]
    change p384CalleeOfSym r1a = _
    rw [hEq]
    dsimp only [c1Raw]
    rw [hCal]
  obtain ⟨r5s, hOp5s, hCl5s⟩ :=
    fe12Arr_open1 (base := spB + 100#32) (n := 10) (j := 5) (vals := vals0) (by omega)
  rw [hArr5] at hOp5s hCl5s
  obtain ⟨nCp1, st1, hCp1, hPc1, _, _, hAbi1, hMem1⟩ :=
    memcpy_fe12_spec (xDst := vals0 5) (xSrc := GX_MONT_FE)
      (frame := stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆ (r5s ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
        (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
        (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆
        (fe12Sep RO_GY_MONT GY_MONT_FE ⋆ (roGxGy ⋆ frame)))))))))
      hPc1c hRa1c (by decide)
      (by simpa [hSp0] using ((hR1c .a0 (by decide)).trans
        ((hR1a .a0).trans (congrArg Prod.fst hOut1a))))
      (by simpa using ((hR1c .a1 (by decide)).trans
        ((hR1a .a1).trans (congrArg (fun q => q.2.1) hOut1a))))
      (by simpa using ((hR1c .a2 (by decide)).trans
        ((hR1a .a2).trans (congrArg (fun q => q.2.2.1) hOut1a))))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) (by decide)
      (by rw [hDm1c, hDm1a]; rw [hOp5s, hRoGxGy] at hMem; fperm)
  let vals1 := fe12Upd vals0 5 GX_MONT_FE
  have hMem1' : st1.data.dmem =⋆ stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆
      (fe12Arr (spB + 100#32) 10 vals1 ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
      (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆ (P384RodataSep ⋆ frame))))))) := by
    rw [← hCl5s GX_MONT_FE, hRoGxGy]; fperm
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { cBase with sp := spB, s2 := RO_GX_MONT, s3 := spB + 244#32, s4 := spB + 292#32 } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi1, hCal1c]
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  -- Copy 2: `s0 = RO_GY_MONT`; `memcpy(slot 6 = spB + 388, RO_GY_MONT, 48)`
  let c2Raw : P384Callee := { p384CalleeOfRf st1.data.regs with s0 := RO_GY_MONT }
  obtain ⟨r2a, st2a, hP2a, hPc2a, hR2a, hOut2a, hDm2a⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x60090636#32, 2, .ADDI .a0 .sp (.int64 388)),
        (0x60090638#32, 4, .LUI .s0 (.int64 393361)),
        (0x6009063c#32, 4, .ADDI .s0 .s0 (.int64 676)),
        (0x60090640#32, 4, .ADDI .a2 .x0 (.int64 48)),
        (0x60090644#32, 2, .ADD .a1 .x0 .s0) ])
      (by decide +kernel) hPc1
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st1.data.regs.X2 + 388#32, 0#32 + RO_GY_MONT, 0#32 + 48#32, c2Raw) rfl
  obtain ⟨st2c, hCall2, hPc2c, hRa2c, hR2c, hDm2c⟩ :=
    p384Step_call_at 0x60090646#32 PC_MEMCPY 1 (-1508) hPc2a
  have hCal2c : p384CalleeOfRf st2c.data.regs =
      { cBase with
        sp := spB, s0 := RO_GY_MONT, s2 := RO_GX_MONT,
        s3 := spB + 244#32, s4 := spB + 292#32 } := by
    have hEq : p384CalleeOfSym r2a = c2Raw := congrArg (fun q => q.2.2.2) hOut2a
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR2c)]
    unfold p384CalleeOfRf
    rw [hR2a .sp, hR2a .gp, hR2a .tp, hR2a .s0, hR2a .s1, hR2a .s2, hR2a .s3, hR2a .s4, hR2a .s5,
        hR2a .s6, hR2a .s7, hR2a .s8, hR2a .s9, hR2a .s10, hR2a .s11]
    change p384CalleeOfSym r2a = _
    rw [hEq]
    dsimp only [c2Raw]
    rw [hCal1]
  obtain ⟨r6s, hOp6s, hCl6s⟩ :=
    fe12Arr_open1 (base := spB + 100#32) (n := 10) (j := 6) (vals := vals1) (by omega)
  rw [hArr6] at hOp6s hCl6s
  obtain ⟨nCp2, st2, hCp2, hPc2, _, _, hAbi2, hMem2⟩ :=
    memcpy_fe12_spec (xDst := vals1 6) (xSrc := GY_MONT_FE)
      (frame := stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆ (r6s ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
        (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
        (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆
        (fe12Sep RO_GX_MONT GX_MONT_FE ⋆ (roGxGy ⋆ frame)))))))))
      hPc2c hRa2c (by decide)
      (by simpa [hSp1] using ((hR2c .a0 (by decide)).trans
        ((hR2a .a0).trans (congrArg Prod.fst hOut2a))))
      (by simpa using ((hR2c .a1 (by decide)).trans
        ((hR2a .a1).trans (congrArg (fun q => q.2.1) hOut2a))))
      (by simpa using ((hR2c .a2 (by decide)).trans
        ((hR2a .a2).trans (congrArg (fun q => q.2.2.1) hOut2a))))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) (by decide)
      (by rw [hDm2c, hDm2a]; rw [hOp6s, hRoGxGy] at hMem1'; fperm)
  let vals2 := fe12Upd vals1 6 GY_MONT_FE
  have hMem2' : st2.data.dmem =⋆ stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆
      (fe12Arr (spB + 100#32) 10 vals2 ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
      (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆ (P384RodataSep ⋆ frame))))))) := by
    rw [← hCl6s GY_MONT_FE, hRoGxGy]; fperm
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { cBase with
        sp := spB, s0 := RO_GY_MONT, s2 := RO_GX_MONT,
        s3 := spB + 244#32, s4 := spB + 292#32 } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2, hCal2c]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  have hS2_2 : st2.data.regs.X18 = RO_GX_MONT := congrArg P384Callee.s2 hCal2
  -- Copy 3: `memcpy(slot 7 = spB + 436, s2 = RO_GX_MONT, 48)`
  obtain ⟨st2c3, hC3, hPc2c3, hRa2c3, hA0_3, hA1_3, hA2_3, hAbi2c3, hDm2c3⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009064e#32, 2, .ADDI .a0 .sp (.int64 436)),
        (0x60090650#32, 4, .ADDI .a2 .x0 (.int64 48)),
        (0x60090654#32, 2, .ADD .a1 .x0 .s2) ])
      (by decide +kernel) hPc2 (pcCall := 0x60090656#32) (target := PC_MEMCPY)
      (hi := 1) (lo := -1524)
      (vA0 := st2.data.regs.X2 + 436#32) (vA1 := 0#32 + st2.data.regs.X18) (vA2 := 0#32 + 48#32) rfl
  obtain ⟨r7s, hOp7s, hCl7s⟩ :=
    fe12Arr_open1 (base := spB + 100#32) (n := 10) (j := 7) (vals := vals2) (by omega)
  rw [hArr7] at hOp7s hCl7s
  obtain ⟨nCp3, st3, hCp3, hPc3, _, _, hAbi3, hMem3⟩ :=
    memcpy_fe12_spec (xDst := vals2 7) (xSrc := GX_MONT_FE)
      (frame := stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆ (r7s ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
        (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
        (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆
        (fe12Sep RO_GY_MONT GY_MONT_FE ⋆ (roGxGy ⋆ frame)))))))))
      hPc2c3 hRa2c3 (by decide)
      (by simpa [hSp2] using hA0_3) (by simpa [hS2_2] using hA1_3) (by simpa using hA2_3)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) (by decide)
      (by rw [hDm2c3]; rw [hOp7s, hRoGxGy] at hMem2'; fperm)
  let vals3 := fe12Upd vals2 7 GX_MONT_FE
  have hMem3' : st3.data.dmem =⋆ stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆
      (fe12Arr (spB + 100#32) 10 vals3 ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
      (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆ (P384RodataSep ⋆ frame))))))) := by
    rw [← hCl7s GX_MONT_FE, hRoGxGy]; fperm
  have hCal3 : p384CalleeOfRf st3.data.regs = p384CalleeOfRf st2.data.regs :=
    p384CalleeOfRf_eq_of_abi (hAbi2c3.trans hAbi3)
  have hSp3 : st3.data.regs.X2 = spB := (congrArg P384Callee.sp hCal3).trans hSp2
  have hS0_3 : st3.data.regs.X8 = RO_GY_MONT := congrArg P384Callee.s0 (hCal3.trans hCal2)
  -- Copy 4: `memcpy(slot 8 = spB + 484, s0 = RO_GY_MONT, 48)`
  obtain ⟨st3c4, hC4, hPc3c4, hRa3c4, hA0_4, hA1_4, hA2_4, hAbi3c4, hDm3c4⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009065e#32, 2, .ADDI .a0 .sp (.int64 484)),
        (0x60090660#32, 4, .ADDI .a2 .x0 (.int64 48)),
        (0x60090664#32, 2, .ADD .a1 .x0 .s0) ])
      (by decide +kernel) hPc3 (pcCall := 0x60090666#32) (target := PC_MEMCPY)
      (hi := 1) (lo := -1540)
      (vA0 := st3.data.regs.X2 + 484#32) (vA1 := 0#32 + st3.data.regs.X8) (vA2 := 0#32 + 48#32) rfl
  obtain ⟨r8s, hOp8s, hCl8s⟩ :=
    fe12Arr_open1 (base := spB + 100#32) (n := 10) (j := 8) (vals := vals3) (by omega)
  rw [hArr8] at hOp8s hCl8s
  obtain ⟨nCp4, st4, hCp4, hPc4, _, _, hAbi4, hMem4⟩ :=
    memcpy_fe12_spec (xDst := vals3 8) (xSrc := GY_MONT_FE)
      (frame := stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆ (r8s ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
        (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
        (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆
        (fe12Sep RO_GX_MONT GX_MONT_FE ⋆ (roGxGy ⋆ frame)))))))))
      hPc3c4 hRa3c4 (by decide)
      (by simpa [hSp3] using hA0_4) (by simpa [hS0_3] using hA1_4) (by simpa using hA2_4)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) (by decide)
      (by rw [hDm3c4]; rw [hOp8s, hRoGxGy] at hMem3'; fperm)
  let vals4 := fe12Upd vals3 8 GY_MONT_FE
  have hMem4' : st4.data.dmem =⋆ stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆
      (fe12Arr (spB + 100#32) 10 vals4 ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
      (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆ (P384RodataSep ⋆ frame))))))) := by
    rw [← hCl8s GY_MONT_FE, hRoGxGy]; fperm
  have hCal4 : p384CalleeOfRf st4.data.regs = p384CalleeOfRf st2.data.regs :=
    (p384CalleeOfRf_eq_of_abi (hAbi3c4.trans hAbi4)).trans hCal3
  have hSp4 : st4.data.regs.X2 = spB := (congrArg P384Callee.sp hCal4).trans hSp2
  -- Copy 5: `memcpy(slot 9 = spB + 532, RO_R_MOD_P, 48)`
  obtain ⟨st4c5, hC5, hPc4c5, hRa4c5, hA0_5, hA1_5, hA2_5, hAbi4c5, hDm4c5⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009066e#32, 2, .ADDI .a0 .sp (.int64 532)),
        (0x60090670#32, 4, .LUI .a1 (.int64 393361)),
        (0x60090674#32, 4, .ADDI .a1 .a1 (.int64 484)),
        (0x60090678#32, 4, .ADDI .a2 .x0 (.int64 48)) ])
      (by decide +kernel) hPc4 (pcCall := 0x6009067c#32) (target := PC_MEMCPY)
      (hi := 1) (lo := -1562)
      (vA0 := st4.data.regs.X2 + 532#32) (vA1 := RO_R_MOD_P) (vA2 := 0#32 + 48#32) rfl
  obtain ⟨r9s, hOp9s, hCl9s⟩ :=
    fe12Arr_open1 (base := spB + 100#32) (n := 10) (j := 9) (vals := vals4) (by omega)
  rw [hArr9] at hOp9s hCl9s
  obtain ⟨nCp5, st5, hCp5, hPc5, _, _, hAbi5, hMem5⟩ :=
    memcpy_fe12_spec (xDst := vals4 9) (xSrc := R_MOD_P_FE)
      (frame := stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆ (r9s ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
        (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
        (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆ (roRMod ⋆ frame))))))))
      hPc4c5 hRa4c5 (by decide)
      (by simpa [hSp4] using hA0_5) hA1_5 (by simpa using hA2_5)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) (by decide)
      (by rw [hDm4c5]; rw [hOp9s, hRoRMod] at hMem4'; fperm)
  let vals5 := fe12Upd vals4 9 R_MOD_P_FE
  have hMem5' : st5.data.dmem =⋆ stackSep spB 420 wsCal ⋆ (affSep (spB + 4#32) qX qY ⋆
      (fe12Arr (spB + 100#32) 10 vals5 ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
      (jacSep (spB + 824#32) tmpX0 tmpY0 tmpZ0 ⋆ (P384RodataSep ⋆ frame))))))) := by
    rw [← hCl9s R_MOD_P_FE, hRoRMod]; fperm
  have hCal5 : p384CalleeOfRf st5.data.regs = p384CalleeOfRf st2.data.regs :=
    (p384CalleeOfRf_eq_of_abi (hAbi4c5.trans hAbi5)).trans hCal4
  have hSp5 : st5.data.regs.X2 = spB := (congrArg P384Callee.sp hCal5).trans hSp2
  -- Step 6: `pt_add(spB + 824, spB + 436, spB + 4)` -> `g_jac + Q`
  obtain ⟨st5c, hC6, hPc5c, hRa5c, hA0_6, hA1_6, hA2_6, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090684#32, 2, .ADDI .a0 .sp (.int64 824)),
        (0x60090686#32, 2, .ADDI .a1 .sp (.int64 436)),
        (0x60090688#32, 2, .ADDI .a2 .sp (.int64 4)) ])
      (by decide +kernel) hPc5 (pcCall := 0x6009068a#32) (target := PC_PT_ADD)
      (hi := 0) (lo := 594)
      (vA0 := st5.data.regs.X2 + 824#32) (vA1 := st5.data.regs.X2 + 436#32)
      (vA2 := st5.data.regs.X2 + 4#32) rfl
  obtain ⟨r789, hOp789, _⟩ :=
    fe12Arr_open3 (base := spB + 100#32) (n := 10) (dst := 7) (s1 := 8) (s2 := 9) (vals := vals5)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hArr7, hArr8, hArr9] at hOp789
  have hv5_7 : vals5 7 = GX_MONT_FE := by simp [vals5, vals4, vals3, fe12Upd]
  have hv5_8 : vals5 8 = GY_MONT_FE := by simp [vals5, vals4, fe12Upd]
  have hv5_9 : vals5 9 = R_MOD_P_FE := by simp [vals5]
  have hGJacSep : fe12Arr (spB + 100#32) 10 vals5 =
      jacSep (spB + 436#32) GX_MONT_FE GY_MONT_FE R_MOD_P_FE ⋆ r789 := by
    rw [hOp789, hv5_7, hv5_8, hv5_9]
    unfold jacSep
    rw [show (spB + 436#32) + 48#32 = spB + 484#32 by rw [BitVec.add_assoc]; rfl,
      show (spB + 436#32) + 96#32 = spB + 532#32 by rw [BitVec.add_assoc]; rfl]
    sep_perm
  obtain ⟨nAdd, st6, ws6, hAdd, hPc6, _, hAbi6, hMem6⟩ :=
    pt_add_spec (wsSp := wsCal) (oldX := tmpX0) (oldY := tmpY0) (oldZ := tmpZ0)
      (x := GX_MONT_FE) (y := GY_MONT_FE) (z := R_MOD_P_FE) (qx := qX) (qy := qY)
      (frame := r789 ⋆ ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
        (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆ frame))))
      hPc5c hRa5c (by decide) ((hAbi5c .sp rfl).trans hSp5) hSpBAl hSpBGe
      (by simpa [hSp5] using hA0_6) (by simpa [hSp5] using hA1_6) (by simpa [hSp5] using hA2_6)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [fe12Val_GX_MONT]; exact Nat.mod_lt _ p384_pos)
      (by rw [fe12Val_GY_MONT]; exact Nat.mod_lt _ p384_pos)
      (by rw [fe12Val_R_MOD_P]; decide) hQ.1 hQ.2
      (by rw [hDm5c]; rw [hGJacSep] at hMem5'; fperm)
  rw [fe12Val_GX_MONT, fe12Val_GY_MONT, fe12Val_R_MOD_P] at hMem6
  have hGqJacCan :
      (ptAddMixedMont ⟨toMont Gx, toMont Gy, p384RMod⟩ (fe12Val qX, fe12Val qY)).canonical :=
    ptAddMixedMont_canonical hQ
  generalize ptAddMixedMont ⟨toMont Gx, toMont Gy, p384RMod⟩ (fe12Val qX, fe12Val qY) = gqJac
    at hMem6 hGqJacCan ⊢
  have hCal6 : p384CalleeOfRf st6.data.regs = p384CalleeOfRf st2.data.regs :=
    (p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6)).trans hCal5
  have hSp6 : st6.data.regs.X2 = spB := (congrArg P384Callee.sp hCal6).trans hSp2
  -- Step 7: `jac_to_affine(spB + 580, spB + 824)` -> `gq`
  obtain ⟨st6c, hC7, hPc6c, hRa6c, hA0_7, hA1_7, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090692#32, 2, .ADDI .a0 .sp (.int64 580)),
        (0x60090694#32, 2, .ADDI .a1 .sp (.int64 824)) ])
      (by decide +kernel) hPc6 (pcCall := 0x60090696#32) (target := PC_JAC_TO_AFFINE)
      (hi := 0) (lo := -1564)
      (vA0 := st6.data.regs.X2 + 580#32) (vA1 := st6.data.regs.X2 + 824#32) rfl
  have hStk7 := stackSep_borrow spB 264 156 ws6 (by omega)
  have hJXV : fe12Val (fe12OfNat gqJac.X) = gqJac.X :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hGqJacCan.1 p384_lt_R384)
  have hJYV : fe12Val (fe12OfNat gqJac.Y) = gqJac.Y :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hGqJacCan.2.1 p384_lt_R384)
  have hJZV : fe12Val (fe12OfNat gqJac.Z) = gqJac.Z :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hGqJacCan.2.2 p384_lt_R384)
  obtain ⟨nJ, st7, ws7a, hJ, hPc7, _, hAbi7, hRes7⟩ :=
    jac_to_affine_spec (wsSp := fun i => ws6 (264 + i))
      (oldTag := gqTag0) (oldX := gqX0) (oldY := gqY0)
      (x := fe12OfNat gqJac.X) (y := fe12OfNat gqJac.Y) (z := fe12OfNat gqJac.Z)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 156)) 264 ws6 ⋆
        (affSep (spB + 4#32) qX qY ⋆ (fe12Arr (spB + 100#32) 10 vals5 ⋆
        (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆ frame))))
      hPc6c hRa6c (by decide) ((hAbi6c .sp rfl).trans hSp6) hSpBAl (by omega)
      (by simpa [hSp6] using hA0_7) (by simpa [hSp6] using hA1_7)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hJXV]; exact hGqJacCan.1) (by rw [hJYV]; exact hGqJacCan.2.1)
      (by rw [hJZV]; exact hGqJacCan.2.2)
      (by
        rw [hDm6c, show (spB + 580#32) + 4#32 = spB + 584#32 by rw [BitVec.add_assoc]; rfl]
        rw [show (420 : Nat) = 264 + 156 from rfl, hStk7] at hMem6
        rw [hGJacSep]
        fperm)
  rw [hJXV, hJYV, hJZV, jacPt_eta gqJac,
    show (spB + 580#32) + 4#32 = spB + 584#32 by rw [BitVec.add_assoc]; rfl] at hRes7
  have hCal7 : p384CalleeOfRf st7.data.regs = p384CalleeOfRf st2.data.regs :=
    (p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7)).trans hCal6
  have hSp7 : st7.data.regs.X2 = spB := (congrArg P384Callee.sp hCal7).trans hSp2
  -- Extract uniform `(gqX, gqY)` across `none` / `some p`
  have hGqEx : ∃ gqX gqY : Fe12,
      (∀ p, jacToAffineMont gqJac = some p →
        fe12Val gqX = p.1 ∧ fe12Val gqY = p.2 ∧ p.1 < p384 ∧ p.2 < p384) ∧
      ∃ ws7, st7.data.dmem =⋆ stackSep spB 420 ws7 ⋆
        (affSep (spB + 4#32) qX qY ⋆ (fe12Arr (spB + 100#32) 10 vals5 ⋆
        ((P384Region.word (spB + 580#32) 1
            (fun _ => gqTagOf (jacToAffineMont gqJac))).asSep ⋆
        (affSep (spB + 584#32) gqX gqY ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
        (jacSep (spB + 824#32) (fe12OfNat gqJac.X) (fe12OfNat gqJac.Y) (fe12OfNat gqJac.Z) ⋆
        (P384RodataSep ⋆ frame))))))) := by
    cases hJA : jacToAffineMont gqJac with
    | none =>
      rw [hJA] at hRes7
      dsimp only at hRes7
      obtain ⟨ws7, hM7⟩ := stackSep_return (spB := spB) (nDrop := 264) (nUse := 156)
        (wsBot := ws6) (wsUse := ws7a) (by omega)
        (dmem := st7.data.dmem)
        (frame := affSep (spB + 4#32) qX qY ⋆ (fe12Arr (spB + 100#32) 10 vals5 ⋆
          ((P384Region.word (spB + 580#32) 1 (fun _ => 0#32)).asSep ⋆
          (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
          (jacSep (spB + 824#32) (fe12OfNat gqJac.X) (fe12OfNat gqJac.Y) (fe12OfNat gqJac.Z) ⋆
          (P384RodataSep ⋆ frame))))))) (by fperm)
      rw [show (264 + 156 : Nat) = 420 from rfl] at hM7
      exact ⟨gqX0, gqY0, (fun _ h => by cases h), ws7, hM7⟩
    | some p =>
      rcases p with ⟨px, py⟩
      rw [hJA] at hRes7
      dsimp only at hRes7
      have hPBounds : px < p384 ∧ py < p384 := jacToAffineMont_some_lt hJA
      obtain ⟨ws7, hM7⟩ := stackSep_return (spB := spB) (nDrop := 264) (nUse := 156)
        (wsBot := ws6) (wsUse := ws7a) (by omega)
        (dmem := st7.data.dmem)
        (frame := affSep (spB + 4#32) qX qY ⋆ (fe12Arr (spB + 100#32) 10 vals5 ⋆
          ((P384Region.word (spB + 580#32) 1 (fun _ => 1#32)).asSep ⋆
          (affSep (spB + 584#32) (fe12OfNat px) (fe12OfNat py) ⋆
          (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
          (jacSep (spB + 824#32) (fe12OfNat gqJac.X) (fe12OfNat gqJac.Y) (fe12OfNat gqJac.Z) ⋆
          (P384RodataSep ⋆ frame))))))) (by fperm)
      rw [show (264 + 156 : Nat) = 420 from rfl] at hM7
      exact ⟨fe12OfNat px, fe12OfNat py,
        fun p' hp => by
          cases hp
          exact ⟨fe12Val_fe12OfNat_of_lt (Nat.lt_trans hPBounds.1 p384_lt_R384),
            fe12Val_fe12OfNat_of_lt (Nat.lt_trans hPBounds.2 p384_lt_R384), hPBounds.1, hPBounds.2⟩,
        ws7, hM7⟩
  obtain ⟨gqX, gqY, hGqOk, ws7, hMem7⟩ := hGqEx
  obtain ⟨nT, st9, hT, hPc9, hCal9, hMem9⟩ :=
    verify_table_prep_tail (st7 := st7) (spB := spB) (cBase := cBase) (qX := qX) (qY := qY)
      (gqX := gqX) (gqY := gqY) (accX0 := accX0) (accY0 := accY0) (accZ0 := accZ0)
      (tmpX := fe12OfNat gqJac.X) (tmpY := fe12OfNat gqJac.Y) (tmpZ := fe12OfNat gqJac.Z)
      (vals5 := vals5) (gqTag := gqTagOf (jacToAffineMont gqJac)) (ws7 := ws7) (frame := frame)
      hSpBAl hSpBWrap hPc7 (hCal7.trans hCal2) hMem7
  exact ⟨_, st9, ws7, vals5, gqX, gqY, fe12OfNat gqJac.X, fe12OfNat gqJac.Y, fe12OfNat gqJac.Z,
    (((((((((hP1a.trans hCall1).trans hCp1).trans ((hP2a.trans hCall2).trans hCp2)).trans
      (hC3.trans hCp3)).trans (hC4.trans hCp4)).trans (hC5.trans hCp5)).trans
      (hC6.trans hAdd)).trans (hC7.trans hJ)).trans hT),
    hPc9, hCal9,
    by simp [vals5, vals4, vals3, vals2, vals1, fe12Upd],
    by simp [vals5, vals4, vals3, vals2, vals1, fe12Upd],
    by simp [vals5, vals4, vals3, vals2, vals1, fe12Upd],
    by simp [vals5, vals4, vals3, vals2, fe12Upd],
    hGqOk, hMem9⟩

/-! ## 3. Main Lifting Theorem: `verify_p384_prehash_der_spec` (`0x6009_053c`, 2928 B stack) -/

private theorem verify_body_after_parse {st0 st5 : MachineState 32}
    {ra sp pPre pDer : BitVec 32} {derLen qxm qym rNat sNat : Nat}
    {preBs : Nat → UInt8} {ws4 wPad0 wTmp11 wSv : Nat → BitVec 32}
    {vals0 : Nat → Fe12} {gqTag0 : BitVec 32}
    {gqX0 gqY0 accX0 accY0 accZ0 rAffX0 rAffY0 xNorm0 rFe0 sFe0 : Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2928 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hPreWrap : pPre.toNat + 48 ≤ 2 ^ 32)
    (hQxLt : qxm < p384) (hQyLt : qym < p384)
    (hRLt : rNat < n384) (hSLt : sNat < n384)
    (hSv0 : wSv 0 = st0.data.regs.X24) (hSv1 : wSv 1 = st0.data.regs.X23)
    (hSv2 : wSv 2 = st0.data.regs.X22) (hSv3 : wSv 3 = st0.data.regs.X21)
    (hSv4 : wSv 4 = st0.data.regs.X20) (hSv5 : wSv 5 = st0.data.regs.X19)
    (hSv6 : wSv 6 = st0.data.regs.X18) (hSv7 : wSv 7 = st0.data.regs.X9)
    (hSv8 : wSv 8 = st0.data.regs.X8) (hSv9 : wSv 9 = ra)
    (hPc5 : st5.pc = p384Pc64 0x600905aa#32)
    (hCal5 : p384CalleeOfRf st5.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 1248#32, s0 := pDer, s1 := BitVec.ofNat 32 derLen, s2 := pPre })
    (hMem5 : st5.data.dmem =⋆
      stackSep (sp - 1248#32) 420 ws4 ⋆
      ((P384Region.word (sp - 1248#32) 1 wPad0).asSep ⋆
      (affSep ((sp - 1248#32) + 4#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆
      (fe12Arr ((sp - 1248#32) + 100#32) 10 vals0 ⋆
      ((P384Region.word ((sp - 1248#32) + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep ((sp - 1248#32) + 584#32) gqX0 gqY0 ⋆
      (jacSep ((sp - 1248#32) + 680#32) accX0 accY0 accZ0 ⋆
      ((P384Region.word ((sp - 1248#32) + 824#32) 1 (fun _ => 0#32)).asSep ⋆
      (affSep ((sp - 1248#32) + 828#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
      ((P384Region.word ((sp - 1248#32) + 924#32) 11 wTmp11).asSep ⋆
      (affSep ((sp - 1248#32) + 968#32) rAffX0 rAffY0 ⋆
      (fe12Sep ((sp - 1248#32) + 1064#32) xNorm0 ⋆
      (affSep ((sp - 1248#32) + 1112#32) rFe0 sFe0 ⋆
      ((P384Region.word ((sp - 1248#32) + 1208#32) 10 wSv).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)))))))))))))))) :
    ∃ steps stF wsSp', P384SafeSteps steps st5 stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      stF.data.regs.get .a0 =
        (if verifyP384Inner (qxm, qym) (reduceModNSpec (beBytesVal ((List.range 48).map preBs)))
            rNat sNat then 0#32 else 1#32) ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 732 wsSp' ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆ (P384RodataSep ⋆ frame)) := by
  let spB : BitVec 32 := sp - 1248#32
  have hSpBToNat : spB.toNat = sp.toNat - 1248 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32 := by have := sp.isLt; omega
  let c0 := p384CalleeOfRf st0.data.regs
  let tmpZ1 : Fe12 := wordsToFe12 wTmp11
  have hTmp11Eq : (P384Region.word (spB + 924#32) 11 wTmp11).asSep =
      (P384Region.word (spB + 924#32) 11
        (fun i => if i < 12 then fe12Words tmpZ1 i else 0#32)).asSep :=
    wordRegion_congr (fun i hi => by
      simp [show i < 12 by omega, tmpZ1, fe12Words, wordsToFe12])
  let restPrep : Mem 32 → Prop :=
    (P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆
    ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
    (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
    (affSep (spB + 968#32) rAffX0 rAffY0 ⋆ (fe12Sep (spB + 1064#32) xNorm0 ⋆
    ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆ frame)))))))
  obtain ⟨nSc, st6, ws6, vals6, tx6, ty6, tz6, hSc, hPc6, hCal6, hV6_3, hV6_4, hMem6⟩ :=
    verify_scalar_prep (st0 := st5) (spB := spB)
      (cBase := { c0 with s0 := pDer, s1 := BitVec.ofNat 32 derLen })
      (rNat := rNat) (sNat := sNat) (preBs := preBs) (vals0 := vals0)
      (tmpZ := tmpZ1) (oldR := rFe0) (oldS := sFe0)
      (wsCal := ws4) (frame := restPrep)
      hSpBAl (by omega) hSpBWrap hPreWrap hRLt hSLt hPc5
      (by simpa using hCal5)
      (by dsimp only [spB, restPrep] at hMem5 hTmp11Eq ⊢; rw [hTmp11Eq] at hMem5; fperm)
  have hQxVal : fe12Val (fe12OfNat qxm) = qxm :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hQxLt p384_lt_R384)
  have hQyVal : fe12Val (fe12OfNat qym) = qym :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hQyLt p384_lt_R384)
  let restTbl : Mem 32 → Prop :=
    (P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 968#32) rAffX0 rAffY0 ⋆
    (fe12Sep (spB + 1064#32) xNorm0 ⋆ (affSep (spB + 1112#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
    ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆
    ((P384Region.byte pPre 48 preBs).asSep ⋆ frame)))))
  obtain ⟨nTb, st7, ws7, vals7, gqX, gqY, tx7, ty7, tz7, hTb, hPc7, hCal7,
      hV7_3, hV7_4, hV7_5, hV7_6, hGqOk, hMem7⟩ :=
    verify_table_prep (st0 := st6) (spB := spB)
      (cBase := { c0 with s0 := spB + 1160#32, s1 := BitVec.ofNat 32 derLen, s2 := pPre })
      (qX := fe12OfNat qxm) (qY := fe12OfNat qym) (vals0 := vals6) (gqTag0 := gqTag0)
      (gqX0 := gqX0) (gqY0 := gqY0) (accX0 := accX0) (accY0 := accY0) (accZ0 := accZ0)
      (tmpX0 := tx6) (tmpY0 := ty6) (tmpZ0 := tz6) (wsCal := ws6) (frame := restTbl)
      hSpBAl (by omega) hSpBWrap ⟨by rw [hQxVal]; exact hQxLt, by rw [hQyVal]; exact hQyLt⟩
      hPc6 (by simpa using hCal6)
      (by dsimp only [restPrep, restTbl] at hMem6 ⊢; fperm)
  obtain ⟨rArrRest, hArrSpEq⟩ := fe12Arr10_open_3456 spB vals7
  let gJac : JacPt := ⟨toMont Gx, toMont Gy, p384RMod⟩
  have hGqOptEq :
      jacToAffineMont (ptAddMixedMont gJac (fe12Val (fe12OfNat qxm), fe12Val (fe12OfNat qym))) =
      jacToAffineMont (ptAddMixedMont gJac (qxm, qym)) := by rw [hQxVal, hQyVal]
  rw [hGqOptEq] at hCal7 hGqOk hMem7
  generalize hGqDef : jacToAffineMont (ptAddMixedMont gJac (qxm, qym)) = gqOpt at hCal7 hGqOk hMem7
  obtain ⟨nLp, st8, ws8, tx8, ty8, tz8, hLp, hPc8, hSp8, hGp8, hTp8, hS9_8, hS10_8, hS11_8,
    hMem8⟩ :=
    verify_shamir_loop (st0 := st7) (spB := spB)
      (cBase := { c0 with s0 := RO_GY_MONT, s1 := BitVec.ofNat 32 derLen })
      (u1Fe := vals7 3) (u2Fe := vals7 4) (qX := fe12OfNat qxm) (qY := fe12OfNat qym)
      (gX := GX_MONT_FE) (gY := GY_MONT_FE) (gqX := gqX) (gqY := gqY) (gqOpt := gqOpt)
      (tmpX := tx7) (tmpY := ty7) (tmpZ := tz7) (wsCal := ws7)
      (frame := rArrRest ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTagOf gqOpt)).asSep ⋆ restTbl))
      hSpBAl (by omega) hSpBWrap
      ⟨by rw [hQxVal]; exact hQxLt, by rw [hQyVal]; exact hQyLt⟩
      ⟨by rw [fe12Val_GX_MONT]; exact Nat.mod_lt _ p384_pos,
       by rw [fe12Val_GY_MONT]; exact Nat.mod_lt _ p384_pos⟩
      (by cases h : gqOpt with | none => trivial | some p => exact hGqOk p h)
      hPc7 hCal7
      (by rw [hArrSpEq, hV7_5, hV7_6] at hMem7; fperm)
  have hU1Val : fe12Val (vals7 3) =
      scMontMul (reduceModNSpec (beBytesVal ((List.range 48).map preBs)))
        (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod) := by
    rw [hV7_3, hV6_3]
    exact fe12Val_fe12OfNat_of_lt (Nat.lt_trans (Nat.mod_lt _ n384_pos) n384_lt_R384)
  have hU2Val : fe12Val (vals7 4) =
      scMontMul rNat (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod) := by
    rw [hV7_4, hV6_4]
    exact fe12Val_fe12OfNat_of_lt (Nat.lt_trans (Nat.mod_lt _ n384_pos) n384_lt_R384)
  rw [fe12Val_GX_MONT, fe12Val_GY_MONT, hQxVal, hQyVal, hU1Val, hU2Val] at hMem8
  have hAccCan : (shamirLoopMont (toMont Gx, toMont Gy) (qxm, qym) gqOpt
      (scMontMul (reduceModNSpec (beBytesVal ((List.range 48).map preBs)))
        (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod))
      (scMontMul rNat (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod))
      384 JacPt.inf).canonical := by
    apply shamirLoopMont_canonical
    · exact ⟨Nat.mod_lt _ p384_pos, Nat.mod_lt _ p384_pos⟩
    · exact ⟨hQxLt, hQyLt⟩
    · intro p hp
      have h := hGqOk p hp
      exact ⟨h.2.2.1, h.2.2.2⟩
    · exact ⟨p384_pos, p384_pos, p384_pos⟩
  generalize hAccDef : shamirLoopMont (toMont Gx, toMont Gy) (qxm, qym) gqOpt
    (scMontMul (reduceModNSpec (beBytesVal ((List.range 48).map preBs)))
      (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod))
    (scMontMul rNat (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod))
    384 JacPt.inf = accPt at hMem8 hAccCan
  obtain ⟨nFin, stF, wsSp', hFin, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
    verify_final_check (st0 := st0) (stF0 := st8) (ra := ra) (sp := sp)
      (wsCal := ws8) (wPad0 := wPad0) (wSv := wSv)
      (qX := fe12OfNat qxm) (qY := fe12OfNat qym) (gqX := gqX) (gqY := gqY)
      (tmpX := tx8) (tmpY := ty8) (tmpZ := tz8) (rAffX := rAffX0) (rAffY := rAffY0)
      (xNorm := xNorm0) (sFe := fe12OfNat sNat) (vals := vals7) (gqTag := gqTagOf gqOpt)
      (accPt := accPt) (rNat := rNat)
      (frame := (P384Region.byte pPre 48 preBs).asSep ⋆ frame)
      hSp hSpAl hSpGe hRaAl hAccCan hRLt
      hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9
      hPc8 hSp8 hGp8 hTp8 hS9_8 hS10_8 hS11_8
      (by
        dsimp only [spB, restTbl] at hArrSpEq hMem8 ⊢
        rw [hArrSpEq, hV7_5, hV7_6]
        fperm)
  have hOptEq : optAffXModN (jacToAffineMont accPt) =
      shamirVerifyMont (qxm, qym)
        (scMontMul (reduceModNSpec (beBytesVal ((List.range 48).map preBs)))
          (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod))
        (scMontMul rNat (montPowSpec scMontMul (scMontMul sNat n384R2) (n384 - 2) n384RMod)) := by
    rw [← hAccDef, ← hGqDef]
    exact optAffXModN_eq_shamirVerifyMont (qxm, qym) _ _
  have hA0F' : stF.data.regs.get .a0 =
      (if verifyP384Inner (qxm, qym) (reduceModNSpec (beBytesVal ((List.range 48).map preBs)))
          rNat sNat then 0#32 else 1#32) := by
    rw [hA0F, hOptEq]
    rfl
  exact ⟨_, stF, wsSp', ((hSc.trans hTb).trans hLp).trans hFin,
    hPcF, hRaF, hA0F', hAbiF, by fperm⟩

private noncomputable abbrev trVerPro1 : List (BitVec 32 × Nat × Operation) :=
  [ (0x6009053c#32, 4, .ADDI .sp .sp (.int64 (-1248))),
    (0x60090540#32, 4, .ADDI .a5 .sp (.int64 1152)),
    (0x60090544#32, 4, .SW .ra ⟨.a5, .int64 92⟩),
    (0x60090548#32, 2, .SW .s0 ⟨.a5, .int64 88⟩),
    (0x6009054a#32, 2, .SW .s1 ⟨.a5, .int64 84⟩),
    (0x6009054c#32, 4, .SW .s2 ⟨.a5, .int64 80⟩),
    (0x60090550#32, 4, .SW .s3 ⟨.a5, .int64 76⟩) ]

private noncomputable abbrev trVerPro2 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090554#32, 4, .SW .s4 ⟨.a5, .int64 72⟩),
    (0x60090558#32, 4, .SW .s5 ⟨.a5, .int64 68⟩),
    (0x6009055c#32, 4, .SW .s6 ⟨.a5, .int64 64⟩),
    (0x60090560#32, 4, .SW .s7 ⟨.a5, .int64 60⟩),
    (0x60090564#32, 4, .SW .s8 ⟨.a5, .int64 56⟩) ]

private noncomputable abbrev trVerPro3 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090568#32, 2, .ADD .s1 .x0 .a4),
    (0x6009056a#32, 2, .ADD .s0 .x0 .a3),
    (0x6009056c#32, 2, .ADD .s2 .x0 .a2),
    (0x6009056e#32, 2, .ADD .a2 .x0 .a1),
    (0x60090570#32, 2, .ADD .a1 .x0 .a0),
    (0x60090572#32, 2, .ADDI .a0 .sp (.int64 824)) ]

private theorem chk_verPro1 : p384CheckTrace trVerPro1 := by decide +kernel
private theorem chk_verPro2 : p384CheckTrace trVerPro2 := by decide +kernel
private theorem chk_verPro3 : p384CheckTrace trVerPro3 := by decide +kernel

private theorem verify_after_pubkey {st0 st3 : MachineState 32}
    {ra sp pSec pPre pDer : BitVec 32} {secLen derLen qxm qym : Nat}
    {secBs preBs derBs : Nat → UInt8} {ws1 wPad0 wTmp11 wSv : Nat → BitVec 32}
    {vals0 : Nat → Fe12} {gqTag0 : BitVec 32}
    {gqX0 gqY0 accX0 accY0 accZ0 rAffX0 rAffY0 xNorm0 rFe0 sFe0 : Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2928 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hPreWrap : pPre.toNat + 48 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32)
    (hPkSpec : parseSec1PubkeySpec ((List.range secLen).map secBs) = some (qxm, qym))
    (hQxLt : qxm < p384) (hQyLt : qym < p384)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s8)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s7)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s6)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv6 : wSv 6 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv7 : wSv 7 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv8 : wSv 8 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv9 : wSv 9 = ra)
    (hPc3 : st3.pc = p384Pc64 0x60090594#32)
    (hCal3 : p384CalleeOfRf st3.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 1248#32, s0 := pDer, s1 := BitVec.ofNat 32 derLen, s2 := pPre })
    (hMem3 : st3.data.dmem =⋆
      affSep ((sp - 1248#32) + 4#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆
      (affSep ((sp - 1248#32) + 828#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆
      (stackSep (sp - 1248#32) 420 ws1 ⋆
      ((P384Region.word ((sp - 1248#32) + 824#32) 1 (fun _ => 0#32)).asSep ⋆
      ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆
      ((P384Region.word (sp - 1248#32) 1 wPad0).asSep ⋆
      (fe12Arr ((sp - 1248#32) + 100#32) 10 vals0 ⋆
      ((P384Region.word ((sp - 1248#32) + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep ((sp - 1248#32) + 584#32) gqX0 gqY0 ⋆
      (jacSep ((sp - 1248#32) + 680#32) accX0 accY0 accZ0 ⋆
      ((P384Region.word ((sp - 1248#32) + 924#32) 11 wTmp11).asSep ⋆
      (affSep ((sp - 1248#32) + 968#32) rAffX0 rAffY0 ⋆
      (fe12Sep ((sp - 1248#32) + 1064#32) xNorm0 ⋆
      (affSep ((sp - 1248#32) + 1112#32) rFe0 sFe0 ⋆
      ((P384Region.word ((sp - 1248#32) + 1208#32) 10 wSv).asSep ⋆
      ((P384Region.byte pSec secLen secBs).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ frame)))))))))))))))))) :
    let ok := verifyP384PrehashDerSpec ((List.range secLen).map secBs)
      ((List.range 48).map preBs) ((List.range derLen).map derBs)
    ∃ n stF wsSp', P384SafeSteps n st3 stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      stF.data.regs.get .a0 = (if ok then 0#32 else 1#32) ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 732 wsSp' ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 1248#32
  have hSpBToNat : spB.toNat = sp.toNat - 1248 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32 := by have := sp.isLt; omega
  let c0 := p384CalleeOfRf st0.data.regs
  have hPreLen : ((List.range 48).map preBs).length = 48 := by simp
  let inputsF : Mem 32 → Prop :=
    (P384Region.byte pSec secLen secBs).asSep ⋆
    ((P384Region.byte pPre 48 preBs).asSep ⋆
    ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))
  let restQ : Mem 32 → Prop :=
    (P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 100#32) 10 vals0 ⋆
    ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
    (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
    ((P384Region.word (spB + 924#32) 11 wTmp11).asSep ⋆ (affSep (spB + 968#32) rAffX0 rAffY0 ⋆
    (fe12Sep (spB + 1064#32) xNorm0 ⋆ (affSep (spB + 1112#32) rFe0 sFe0 ⋆
    ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆
    ((P384Region.byte pSec secLen secBs).asSep ⋆
    ((P384Region.byte pPre 48 preBs).asSep ⋆ frame)))))))))))
  have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
  have hS0_3 : st3.data.regs.X8 = pDer := congrArg P384Callee.s0 hCal3
  have hS1_3 : st3.data.regs.X9 = BitVec.ofNat 32 derLen := congrArg P384Callee.s1 hCal3
  obtain ⟨st3c, hCSig, hPc3c, hRa3c, hA0_S, hA1_S, hA2_S, hAbi3c, hDm3c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090594#32, 2, .ADDI .a0 .sp (.int64 824)),
        (0x60090596#32, 2, .ADD .a1 .x0 .s0),
        (0x60090598#32, 2, .ADD .a2 .x0 .s1) ])
      (by decide +kernel) hPc3 (pcCall := 0x6009059a#32) (target := PC_PARSE_DER_SIG)
      (hi := 0) (lo := -898)
      (vA0 := st3.data.regs.X2 + 824#32) (vA1 := 0#32 + st3.data.regs.X8)
      (vA2 := 0#32 + st3.data.regs.X9) rfl
  have hStkSig := stackSep_borrow spB 332 88 ws1 (by omega)
  obtain ⟨nSig, st4, ws4a, hSig, hPc4, _, hAbi4, hRes4⟩ :=
    parse_der_sig_spec (wsSp := fun i => ws1 (332 + i))
      (oldTag := 0#32) (oldR := fe12OfNat qxm) (oldS := fe12OfNat qym) (bs := derBs)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 88)) 332 ws1 ⋆
        (affSep (spB + 4#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆ restQ))
      hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl (by omega)
      (by simpa [hSp3] using hA0_S) (by simpa [hS0_3] using hA1_S) (by simpa [hS1_3] using hA2_S)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) hDerNz hDerWrap
      (by
        rw [hDm3c, show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl]
        dsimp only [spB, restQ] at hMem3 ⊢
        rw [show (420 : Nat) = 332 + 88 from rfl, hStkSig] at hMem3
        fperm)
  rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl] at hRes4
  have hCal4 : p384CalleeOfRf st4.data.regs =
      { c0 with sp := spB, s0 := pDer, s1 := BitVec.ofNat 32 derLen, s2 := pPre } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
  cases hSigSpec : parseDerSigSpec ((List.range derLen).map derBs) with
  | none =>
    rw [verifyP384PrehashDerSpec_none_sig hSigSpec]
    rw [hSigSpec] at hRes4
    dsimp only at hRes4
    obtain ⟨ws4, hMem4⟩ := stackSep_return (spB := spB) (nDrop := 332) (nUse := 88)
      (wsBot := ws1) (wsUse := ws4a) (by omega)
      (dmem := st4.data.dmem)
      (frame := (P384Region.word (spB + 824#32) 1 (fun _ => 1#32)).asSep ⋆
        (affSep (spB + 828#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆
        (affSep (spB + 4#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆ restQ)))))
      (by fperm)
    rw [show (332 + 88 : Nat) = 420 from rfl] at hMem4
    obtain ⟨st5, hLw2, hPc5, hA0_5, hR5, hMem5⟩ :=
      p384Step_lw_off (pc := 0x600905a2#32) (base := spB) (sz := 4) (rd := .a0) (breg := .sp)
        (imm := 824) (w := 1#32)
        (frame := stackSep spB 420 ws4 ⋆ (affSep (spB + 828#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆
          ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆
          (affSep (spB + 4#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆ restQ)))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc4
        (congrArg P384Callee.sp hCal4)
        (by change (spB + 824#32).toNat % 4 = 0;
            exact bv32_add_align4 hSpBAl (by decide) (by omega))
        (by change (spB + 824#32).toNat + 4 ≤ 2 ^ 32; rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by fperm)
    have hBr2 := p384Step_bne_at 0x600905a6#32 4 .a0 .x0 506 (by simpa using hPc5)
    have hX0_5 : st5.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_5, hX0_5] at hBr2
    simp only [show (1#32 != 0#32) = true by decide, ↓reduceIte] at hBr2
    rw [show 0x600905a6#32 + (506 : Int64).toBitVec.setWidth 32 = 0x600907a0#32 by decide] at hBr2
    obtain ⟨tx1, ty1, tz1, hTmpM⟩ := jacSep_merge_optAff (spB + 824#32) 1#32 (fe12OfNat qxm)
      (fe12OfNat qym) wTmp11 (by rw [bv32_add_toNat_of_le (by omega)]; omega)
    rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl,
      show (spB + 824#32) + 100#32 = spB + 924#32 by rw [BitVec.add_assoc]; rfl] at hTmpM
    obtain ⟨wBody, hBodyM⟩ := verifyBody302_merge spB wPad0 (fe12OfNat qxm) (fe12OfNat qym)
      vals0 gqTag0 gqX0 gqY0 accX0 accY0 accZ0 tx1 ty1 tz1 rAffX0 rAffY0 xNorm0 rFe0 sFe0 (by omega)
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
      verify_err_7a0 (stE := ⟨st5.data, p384Pc64 0x600907a0#32⟩) (wBody := wBody) (frame := inputsF)
        hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9 rfl
        ((hR5 .sp (by decide)).trans (congrArg P384Callee.sp hCal4))
        ((hR5 .gp (by decide)).trans (congrArg P384Callee.gp hCal4))
        ((hR5 .tp (by decide)).trans (congrArg P384Callee.tp hCal4))
        ((hR5 .s9 (by decide)).trans (congrArg P384Callee.s9 hCal4))
        ((hR5 .s10 (by decide)).trans (congrArg P384Callee.s10 hCal4))
        ((hR5 .s11 (by decide)).trans (congrArg P384Callee.s11 hCal4))
        (by
          dsimp only [spB, restQ, inputsF] at hBodyM hTmpM hMem5 ⊢
          rw [← hBodyM, ← hTmpM]
          fperm)
    exact ⟨_, stF, wsSp', (((hCSig.trans hSig).trans hLw2).trans hBr2).trans hE,
      hPcF, hRaF, by simpa using hA0F, hAbiF, hMemF⟩
  | some rs =>
    rcases rs with ⟨rNat, sNat⟩
    have hRSRng := parseDerSigSpec_range hSigSpec
    rw [hSigSpec] at hRes4
    dsimp only at hRes4
    obtain ⟨ws4, hMem4⟩ := stackSep_return (spB := spB) (nDrop := 332) (nUse := 88)
      (wsBot := ws1) (wsUse := ws4a) (by omega)
      (dmem := st4.data.dmem)
      (frame := (P384Region.word (spB + 824#32) 1 (fun _ => 0#32)).asSep ⋆
        (affSep (spB + 828#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆
        (affSep (spB + 4#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆ restQ)))))
      (by fperm)
    rw [show (332 + 88 : Nat) = 420 from rfl] at hMem4
    obtain ⟨st5, hLw2, hPc5, hA0_5, hR5, hMem5⟩ :=
      p384Step_lw_off (pc := 0x600905a2#32) (base := spB) (sz := 4) (rd := .a0) (breg := .sp)
        (imm := 824) (w := 0#32)
        (frame := stackSep spB 420 ws4 ⋆ (affSep (spB + 828#32) (fe12OfNat rNat) (fe12OfNat sNat) ⋆
          ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆
          (affSep (spB + 4#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆ restQ)))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc4
        (congrArg P384Callee.sp hCal4)
        (by change (spB + 824#32).toNat % 4 = 0;
            exact bv32_add_align4 hSpBAl (by decide) (by omega))
        (by change (spB + 824#32).toNat + 4 ≤ 2 ^ 32; rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by fperm)
    have hBr2 := p384Step_bne_at 0x600905a6#32 4 .a0 .x0 506 (by simpa using hPc5)
    have hX0_5 : st5.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_5, hX0_5] at hBr2
    simp only [show (0#32 != 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte] at hBr2
    rw [show 0x600905a6#32 + BitVec.ofNat 32 4 = 0x600905aa#32 by decide] at hBr2
    have hCal5 : p384CalleeOfRf st5.data.regs =
        { c0 with sp := spB, s0 := pDer, s1 := BitVec.ofNat 32 derLen, s2 := pPre } := by
      rw [← hCal4]
      unfold p384CalleeOfRf
      rw [hR5 .sp (by decide), hR5 .gp (by decide), hR5 .tp (by decide), hR5 .s0 (by decide),
          hR5 .s1 (by decide), hR5 .s2 (by decide), hR5 .s3 (by decide), hR5 .s4 (by decide),
          hR5 .s5 (by decide), hR5 .s6 (by decide), hR5 .s7 (by decide), hR5 .s8 (by decide),
          hR5 .s9 (by decide), hR5 .s10 (by decide), hR5 .s11 (by decide)]
    rw [verifyP384PrehashDerSpec_some hPreLen hPkSpec hSigSpec]
    obtain ⟨nB, stF, wsSp', hB, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
      verify_body_after_parse (st0 := st0) (st5 := ⟨st5.data, p384Pc64 0x600905aa#32⟩)
        (ra := ra) (sp := sp) (pPre := pPre) (pDer := pDer) (derLen := derLen)
        (qxm := qxm) (qym := qym) (rNat := rNat) (sNat := sNat) (preBs := preBs)
        (ws4 := ws4) (wPad0 := wPad0) (wTmp11 := wTmp11) (wSv := wSv) (vals0 := vals0)
        (gqTag0 := gqTag0) (gqX0 := gqX0) (gqY0 := gqY0) (accX0 := accX0) (accY0 := accY0)
        (accZ0 := accZ0) (rAffX0 := rAffX0) (rAffY0 := rAffY0) (xNorm0 := xNorm0)
        (rFe0 := rFe0) (sFe0 := sFe0)
        (frame := (P384Region.byte pSec secLen secBs).asSep ⋆
          ((P384Region.byte pDer derLen derBs).asSep ⋆ frame))
        hSp hSpAl hSpGe hRaAl hPreWrap hQxLt hQyLt hRSRng.2.1 hRSRng.2.2.2
        hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9 rfl hCal5
        (by dsimp only [spB, restQ] at hMem5 ⊢; fperm)
    exact ⟨_, stF, wsSp', (((hCSig.trans hSig).trans hLw2).trans hBr2).trans hB,
      hPcF, hRaF, hA0F, hAbiF, by fperm⟩

/-- Exact RV32IMAC lifting of `verify_p384_prehash_der` (`0x6009_053c`, 2,928 B = 732 words stack).
Panic-free, OOB-free, ABI-preserving, and returns `a0 = 0#32` **if and only if**
`verifyP384PrehashDerSpec sec1 prehash der = true` (and `1#32` otherwise)! -/
theorem verify_p384_prehash_der_spec {st0 : MachineState 32}
    {ra sp pSec pPre pDer : BitVec 32} {secLen derLen : Nat}
    {secBs preBs derBs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_VERIFY_P384_PREHASH_DER)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2928 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pSec) (hA1 : st0.data.regs.get .a1 = BitVec.ofNat 32 secLen)
    (hA2 : st0.data.regs.get .a2 = pPre)
    (hA3 : st0.data.regs.get .a3 = pDer) (hA4 : st0.data.regs.get .a4 = BitVec.ofNat 32 derLen)
    (hSecWrap : pSec.toNat + secLen < 2 ^ 32)
    (hPreWrap : pPre.toNat + 48 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 732 wsSp ⋆
      ((P384Region.byte pSec secLen secBs).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆
      ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame))))) :
    let ok := verifyP384PrehashDerSpec
      ((List.range secLen).map secBs)
      ((List.range 48).map preBs)
      ((List.range derLen).map derBs)
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = (if ok then 0#32 else 1#32) ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 732 wsSp' ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 1248#32
  have hSpB : spB + 1248#32 = sp := BitVec.sub_add_cancel sp 1248#32
  have hSpBToNat : spB.toNat = sp.toNat - 1248 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAl : (spB + 1208#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hSvWrap : (spB + 1208#32).toNat + 40 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd40 : (spB + 1208#32) + 40#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub1208 : (spB + 1208#32) + (-1208#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]; simp
  have hSvSub56 : (spB + 1208#32) + (-56#32 : BitVec 32) = spB + 1152#32 := by
    rw [BitVec.add_assoc]; rfl
  let c0 := p384CalleeOfRf st0.data.regs
  -- Split `stackSep sp 732 wsSp` into `stackSep spB 420 ⋆ word spB 302 ⋆ word (spB+1208) 10`
  have hStkSp := stackSep_split sp 420 312 wsSp (by omega)
  rw [show (420 + 312 : Nat) = 732 from rfl,
    show BitVec.ofNat 32 (4 * 312) = 1248#32 from rfl] at hStkSp
  have hFrSp := wordRegion_split_add spB 302 10 (fun i => wsSp (420 + i)) (by omega)
  rw [show (302 + 10 : Nat) = 312 from rfl,
    show BitVec.ofNat 32 (4 * 302) = 1208#32 from rfl] at hFrSp
  let wBody0 : Nat → BitVec 32 := fun i => wsSp (420 + i)
  let wSvInit : Nat → BitVec 32 := fun i => wsSp (420 + (302 + i))
  let inputsF : Mem 32 → Prop :=
    (P384Region.byte pSec secLen secBs).asSep ⋆ ((P384Region.byte pPre 48 preBs).asSep ⋆
    ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))
  let frPro : Mem 32 → Prop := stackSep spB 420 wsSp ⋆
  ((P384Region.word spB 302 wBody0).asSep ⋆ inputsF)
  -- Prologue Trace 1 (`SW ra, s0..s3`)
  let mP1 : P384Mem := { P384Mem.empty with r0 := .word (spB + 1208#32) 10 wSvInit }
  let crP1 := (CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB + 1208#32) 40#32)
  have hMP1 : (⟨PC_VERIFY_P384_PREHASH_DER, crP1, mP1⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mP1 st0.data.regs)
      .sp (.ptr 0 (spB + 1208#32) 40#32) rfl (by rw [hSp]; exact hSvAdd40.symm),
      p384Mem1_matches ⟨hSvAl, hSvWrap⟩ (by
        rw [hStkSp, hFrSp] at hMem
        dsimp only [frPro, spB, wBody0, wSvInit, inputsF]
        fperm)⟩
  obtain ⟨rP1, wSv1, stP1, hP1, hPcP1, hAgP1, hMemP1, hOutP1⟩ :=
    p384Trace_mem1_checkpoint chk_verPro1 hMP1
      (fun regs w => (w 5, w 6, w 7, w 8, w 9,
        (regs.get .a0).eval, (regs.get .a1).eval, (regs.get .a2).eval,
        (regs.get .a3).eval, (regs.get .a4).eval, (regs.get .a5).eval, p384CalleeOfSym regs))
      (c0.s3, c0.s2, c0.s1, c0.s0, st0.data.regs.X1,
        st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12,
        st0.data.regs.X13, st0.data.regs.X14, (spB + 1208#32) + (-56#32),
        { c0 with sp := (spB + 1208#32) + (-1208#32) }) rfl
  have hA5P1 : stP1.data.regs.get .a5 = spB + 1152#32 :=
    ((hAgP1 .a5).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2.2.2.1) hOutP1)).trans hSvSub56
  -- Prologue Trace 2 (`SW s4..s8`)
  let mP2 : P384Mem := { P384Mem.empty with r0 := .word (spB + 1208#32) 10 wSv1 }
  let crP2 := (CryptoRegsV2.ofRegFile stP1.data.regs).set .a5 (.ptr 0 (spB + 1208#32) (-56#32))
  have hMP2 : (⟨0x60090554#32, crP2, mP2⟩ : P384SymState).Matches frPro stP1 :=
    ⟨hPcP1, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mP2 stP1.data.regs)
      .a5 (.ptr 0 (spB + 1208#32) (-56#32)) rfl (by rw [hA5P1]; exact hSvSub56.symm),
      p384Mem1_matches ⟨hSvAl, hSvWrap⟩ hMemP1⟩
  obtain ⟨rP2, wSv, stP2, hP2, hPcP2, hAgP2, hMemP2, hOutP2⟩ :=
    p384Trace_mem1_checkpoint chk_verPro2 hMP2
      (fun regs w => (w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9,
        (regs.get .a0).eval, (regs.get .a1).eval, (regs.get .a2).eval,
        (regs.get .a3).eval, (regs.get .a4).eval, p384CalleeOfSym regs))
      (stP1.data.regs.X24, stP1.data.regs.X23, stP1.data.regs.X22, stP1.data.regs.X21,
        stP1.data.regs.X20, wSv1 5, wSv1 6, wSv1 7, wSv1 8, wSv1 9,
        stP1.data.regs.X10, stP1.data.regs.X11, stP1.data.regs.X12,
        stP1.data.regs.X13, stP1.data.regs.X14, p384CalleeOfRf stP1.data.regs) rfl
  have hCalP1 : p384CalleeOfRf stP1.data.regs = { c0 with sp := spB } := by
    have hEq : p384CalleeOfSym rP1 = { c0 with sp := (spB + 1208#32) + (-1208#32) } :=
      congrArg (fun q => q.2.2.2.2.2.2.2.2.2.2.2) hOutP1
    rw [p384CalleeOfRf_eq_of_agree hAgP1, hEq, hSvSub1208]
  have hCalP2 : p384CalleeOfRf stP2.data.regs = { c0 with sp := spB } := by
    have hEq : p384CalleeOfSym rP2 = p384CalleeOfRf stP1.data.regs :=
      congrArg (fun q => q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hOutP2
    rw [p384CalleeOfRf_eq_of_agree hAgP2, hEq, hCalP1]
  have hSv0 : wSv 0 = c0.s8 := (congrArg Prod.fst hOutP2).trans (congrArg P384Callee.s8 hCalP1)
  have hSv1 : wSv 1 = c0.s7 := (congrArg (fun q => q.2.1) hOutP2).trans
    (congrArg P384Callee.s7 hCalP1)
  have hSv2 : wSv 2 = c0.s6 := (congrArg (fun q => q.2.2.1) hOutP2).trans
    (congrArg P384Callee.s6 hCalP1)
  have hSv3 : wSv 3 = c0.s5 := (congrArg (fun q => q.2.2.2.1) hOutP2).trans
    (congrArg P384Callee.s5 hCalP1)
  have hSv4 : wSv 4 = c0.s4 := (congrArg (fun q => q.2.2.2.2.1) hOutP2).trans
    (congrArg P384Callee.s4 hCalP1)
  have hSv5 : wSv 5 = c0.s3 := (congrArg (fun q => q.2.2.2.2.2.1) hOutP2).trans
    (congrArg Prod.fst hOutP1)
  have hSv6 : wSv 6 = c0.s2 := (congrArg (fun q => q.2.2.2.2.2.2.1) hOutP2).trans
    (congrArg (fun q => q.2.1) hOutP1)
  have hSv7 : wSv 7 = c0.s1 := (congrArg (fun q => q.2.2.2.2.2.2.2.1) hOutP2).trans
    (congrArg (fun q => q.2.2.1) hOutP1)
  have hSv8 : wSv 8 = c0.s0 := (congrArg (fun q => q.2.2.2.2.2.2.2.2.1) hOutP2).trans
    (congrArg (fun q => q.2.2.2.1) hOutP1)
  have hSv9 : wSv 9 = ra := (congrArg (fun q => q.2.2.2.2.2.2.2.2.2.1) hOutP2).trans
    ((congrArg (fun q => q.2.2.2.2.1) hOutP1).trans hRa)
  have hA0P2 : stP2.data.regs.X10 = pSec :=
    ((hAgP2 .a0).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2.2.2.1) hOutP2)).trans
      (((hAgP1 .a0).1.trans (congrArg (fun q => q.2.2.2.2.2.1) hOutP1)).trans hA0)
  have hA1P2 : stP2.data.regs.X11 = BitVec.ofNat 32 secLen :=
    ((hAgP2 .a1).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2.2.2.2.1) hOutP2)).trans
      (((hAgP1 .a1).1.trans (congrArg (fun q => q.2.2.2.2.2.2.1) hOutP1)).trans hA1)
  have hA2P2 : stP2.data.regs.X12 = pPre :=
    ((hAgP2 .a2).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2.2.2.2.2.1) hOutP2)).trans
      (((hAgP1 .a2).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.1) hOutP1)).trans hA2)
  have hA3P2 : stP2.data.regs.X13 = pDer :=
    ((hAgP2 .a3).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hOutP2)).trans
      (((hAgP1 .a3).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2.1) hOutP1)).trans hA3)
  have hA4P2 : stP2.data.regs.X14 = BitVec.ofNat 32 derLen :=
    ((hAgP2 .a4).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hOutP2)).trans
      (((hAgP1 .a4).1.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2.2.1) hOutP1)).trans hA4)
  -- Prologue Trace 3 (moves into `s0, s1, s2, a0, a1, a2`) + Call `parse_sec1_pubkey`
  let cP3Raw : P384Callee :=
    { p384CalleeOfRf stP2.data.regs with
      s1 := 0#32 + stP2.data.regs.X14, s0 := 0#32 + stP2.data.regs.X13,
      s2 := 0#32 + stP2.data.regs.X12 }
  obtain ⟨rP3, stP3, hP3, hPcP3, hRP3, hOutP3, hDmP3⟩ :=
    p384Trace_pure_checkpoint chk_verPro3 hPcP2
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (stP2.data.regs.X2 + 824#32, 0#32 + stP2.data.regs.X10, 0#32 + stP2.data.regs.X11, cP3Raw) rfl
  obtain ⟨st1c, hCallPk, hPc1c, hRa1c, hR1c, hDm1c⟩ :=
    p384Step_call_at 0x60090574#32 PC_PARSE_SEC1_PUBKEY 0 (-574) hPcP3
  have hCal1c : p384CalleeOfRf st1c.data.regs =
      { c0 with sp := spB, s0 := pDer, s1 := BitVec.ofNat 32 derLen, s2 := pPre } := by
    have hEq : p384CalleeOfSym rP3 = cP3Raw := congrArg (fun q => q.2.2.2) hOutP3
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1c)]
    unfold p384CalleeOfRf
    rw [hRP3 .sp, hRP3 .gp, hRP3 .tp, hRP3 .s0, hRP3 .s1, hRP3 .s2, hRP3 .s3, hRP3 .s4, hRP3 .s5,
        hRP3 .s6, hRP3 .s7, hRP3 .s8, hRP3 .s9, hRP3 .s10, hRP3 .s11]
    change p384CalleeOfSym rP3 = _
    rw [hEq]
    dsimp only [cP3Raw]
    rw [hCalP2, hA2P2, hA3P2, hA4P2]
    simp
  -- Split 302-word body & split `spB + 824..968` for `parse_sec1_pubkey`
  obtain ⟨wPad0, qX0, qY0, vals0, gqTag0, gqX0, gqY0, accX0, accY0, accZ0,
      tmpX0, tmpY0, tmpZ0, rAffX0, rAffY0, xNorm0, rFe0, sFe0, hBodySp⟩ :=
    verifyBody302_split spB wBody0 (by omega)
  obtain ⟨tag0, ax0, ay0, wTmp11, hTmpSp⟩ :=
    jacSep_split_optAff (spB + 824#32) tmpX0 tmpY0 tmpZ0
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl,
    show (spB + 824#32) + 100#32 = spB + 924#32 by rw [BitVec.add_assoc]; rfl] at hTmpSp
  have hStkPk := stackSep_borrow spB 224 196 wsSp (by omega)
  have hSpP2 : stP2.data.regs.X2 = spB := congrArg P384Callee.sp hCalP2
  let restPk : Mem 32 → Prop :=
    (P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX0 qY0 ⋆
    (fe12Arr (spB + 100#32) 10 vals0 ⋆ ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
    (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
    ((P384Region.word (spB + 924#32) 11 wTmp11).asSep ⋆ (affSep (spB + 968#32) rAffX0 rAffY0 ⋆
    (fe12Sep (spB + 1064#32) xNorm0 ⋆ (affSep (spB + 1112#32) rFe0 sFe0 ⋆
    ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆
    ((P384Region.byte pPre 48 preBs).asSep ⋆
    ((P384Region.byte pDer derLen derBs).asSep ⋆ frame))))))))))))
  have hSp1c : st1c.data.regs.get .sp = spB := congrArg P384Callee.sp hCal1c
  obtain ⟨nPk, st1, ws1a, hPk, hPc1, _, hAbi1, hRes1⟩ :=
    parse_sec1_pubkey_spec (wsSp := fun i => wsSp (224 + i))
      (oldTag := tag0) (oldX := ax0) (oldY := ay0) (bs := secBs)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 196)) 224 wsSp ⋆ restPk)
      hPc1c hRa1c (by decide) hSp1c hSpBAl (by omega)
      (by simpa [hSpP2] using ((hR1c .a0 (by decide)).trans
        ((hRP3 .a0).trans (congrArg Prod.fst hOutP3))))
      (by simpa [hA0P2] using ((hR1c .a1 (by decide)).trans
        ((hRP3 .a1).trans (congrArg (fun q => q.2.1) hOutP3))))
      (by simpa [hA1P2] using ((hR1c .a2 (by decide)).trans
        ((hRP3 .a2).trans (congrArg (fun q => q.2.2.1) hOutP3))))
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega) hSecWrap
      (by
        rw [hDm1c, hDmP3, show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl]
        dsimp only [frPro, inputsF] at hMemP2
        rw [show (420 : Nat) = 224 + 196 from rfl, hStkPk, hBodySp, hTmpSp] at hMemP2
        dsimp only [restPk]
        fperm)
  rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl] at hRes1
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { c0 with sp := spB, s0 := pDer, s1 := BitVec.ofNat 32 derLen, s2 := pPre } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi1, hCal1c]
  have hPreLen : ((List.range 48).map preBs).length = 48 := by simp
  dsimp only
  cases hPkSpec : parseSec1PubkeySpec ((List.range secLen).map secBs) with
  | none =>
    rw [verifyP384PrehashDerSpec_none_pk hPkSpec]
    rw [hPkSpec] at hRes1
    dsimp only at hRes1
    obtain ⟨ws1, hMem1⟩ := stackSep_return (spB := spB) (nDrop := 224) (nUse := 196)
      (wsBot := wsSp) (wsUse := ws1a) (by omega)
      (dmem := st1.data.dmem)
      (frame := (P384Region.word (spB + 824#32) 1 (fun _ => 1#32)).asSep ⋆
        (affSep (spB + 828#32) ax0 ay0 ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆ (P384RodataSep ⋆ restPk))))
      (by fperm)
    rw [show (224 + 196 : Nat) = 420 from rfl] at hMem1
    obtain ⟨st2, hLw1, hPc2, hA0_2, hR2, hMem2⟩ :=
      p384Step_lw_off (pc := 0x6009057c#32) (base := spB) (sz := 4) (rd := .a0) (breg := .sp)
        (imm := 824) (w := 1#32)
        (frame := stackSep spB 420 ws1 ⋆ (affSep (spB + 828#32) ax0 ay0 ⋆
          ((P384Region.byte pSec secLen secBs).asSep ⋆ (P384RodataSep ⋆ restPk))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc1
        (congrArg P384Callee.sp hCal1)
        (by change (spB + 824#32).toNat % 4 = 0;
            exact bv32_add_align4 hSpBAl (by decide) (by omega))
        (by change (spB + 824#32).toNat + 4 ≤ 2 ^ 32; rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by fperm)
    have hBr1 := p384Step_bne_at 0x60090580#32 4 .a0 .x0 544 (by simpa using hPc2)
    have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_2, hX0_2] at hBr1
    simp only [show (1#32 != 0#32) = true by decide, ↓reduceIte] at hBr1
    rw [show 0x60090580#32 + (544 : Int64).toBitVec.setWidth 32 = 0x600907a0#32 by decide] at hBr1
    obtain ⟨tx1, ty1, tz1, hTmpM⟩ := jacSep_merge_optAff (spB + 824#32) 1#32 ax0 ay0 wTmp11
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
    rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl,
      show (spB + 824#32) + 100#32 = spB + 924#32 by rw [BitVec.add_assoc]; rfl] at hTmpM
    obtain ⟨wBody, hBodyM⟩ := verifyBody302_merge spB wPad0 qX0 qY0 vals0 gqTag0 gqX0 gqY0
      accX0 accY0 accZ0 tx1 ty1 tz1 rAffX0 rAffY0 xNorm0 rFe0 sFe0 (by omega)
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
      verify_err_7a0 (stE := ⟨st2.data, p384Pc64 0x600907a0#32⟩) (wBody := wBody) (frame := inputsF)
        hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9 rfl
        ((hR2 .sp (by decide)).trans (congrArg P384Callee.sp hCal1))
        ((hR2 .gp (by decide)).trans (congrArg P384Callee.gp hCal1))
        ((hR2 .tp (by decide)).trans (congrArg P384Callee.tp hCal1))
        ((hR2 .s9 (by decide)).trans (congrArg P384Callee.s9 hCal1))
        ((hR2 .s10 (by decide)).trans (congrArg P384Callee.s10 hCal1))
        ((hR2 .s11 (by decide)).trans (congrArg P384Callee.s11 hCal1))
        (by
          dsimp only [spB, restPk, inputsF] at hBodyM hTmpM hMem2 ⊢
          rw [← hBodyM, ← hTmpM]
          fperm)
    exact ⟨_, stF, wsSp',
      ((((((hP1.trans hP2).trans hP3).trans hCallPk).trans hPk).trans hLw1).trans hBr1).trans hE,
      hPcF, hRaF, by simpa using hA0F, hAbiF, hMemF⟩
  | some Q =>
    rcases Q with ⟨qxm, qym⟩
    have hQOn := parseSec1PubkeySpec_onCurve hPkSpec
    have hQxLt : qxm < p384 := hQOn.1
    have hQyLt : qym < p384 := hQOn.2.1
    rw [hPkSpec] at hRes1
    dsimp only at hRes1
    obtain ⟨ws1, hMem1⟩ := stackSep_return (spB := spB) (nDrop := 224) (nUse := 196)
      (wsBot := wsSp) (wsUse := ws1a) (by omega)
      (dmem := st1.data.dmem)
      (frame := (P384Region.word (spB + 824#32) 1 (fun _ => 0#32)).asSep ⋆
        (affSep (spB + 828#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆ (P384RodataSep ⋆ restPk))))
      (by fperm)
    rw [show (224 + 196 : Nat) = 420 from rfl] at hMem1
    obtain ⟨st2, hLw1, hPc2, hA0_2, hR2, hMem2⟩ :=
      p384Step_lw_off (pc := 0x6009057c#32) (base := spB) (sz := 4) (rd := .a0) (breg := .sp)
        (imm := 824) (w := 0#32)
        (frame := stackSep spB 420 ws1 ⋆ (affSep (spB + 828#32) (fe12OfNat qxm) (fe12OfNat qym) ⋆
          ((P384Region.byte pSec secLen secBs).asSep ⋆ (P384RodataSep ⋆ restPk))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc1
        (congrArg P384Callee.sp hCal1)
        (by change (spB + 824#32).toNat % 4 = 0;
            exact bv32_add_align4 hSpBAl (by decide) (by omega))
        (by change (spB + 824#32).toNat + 4 ≤ 2 ^ 32; rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by fperm)
    have hBr1 := p384Step_bne_at 0x60090580#32 4 .a0 .x0 544 (by simpa using hPc2)
    have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_2, hX0_2] at hBr1
    simp only [show (0#32 != 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte] at hBr1
    rw [show 0x60090580#32 + BitVec.ofNat 32 4 = 0x60090584#32 by decide] at hBr1
    have hCal2 : p384CalleeOfRf st2.data.regs =
        { c0 with sp := spB, s0 := pDer, s1 := BitVec.ofNat 32 derLen, s2 := pPre } := by
      rw [← hCal1]
      unfold p384CalleeOfRf
      rw [hR2 .sp (by decide), hR2 .gp (by decide), hR2 .tp (by decide), hR2 .s0 (by decide),
          hR2 .s1 (by decide), hR2 .s2 (by decide), hR2 .s3 (by decide), hR2 .s4 (by decide),
          hR2 .s5 (by decide), hR2 .s6 (by decide), hR2 .s7 (by decide), hR2 .s8 (by decide),
          hR2 .s9 (by decide), hR2 .s10 (by decide), hR2 .s11 (by decide)]
    have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
    -- Call 2: `memcpy(spB + 4, spB + 828, 96)` -> `Q = (fe12OfNat qxm, fe12OfNat qym)`
    obtain ⟨st2c, hCQ, hPc2c, hRa2c, hA0_Q, hA1_Q, hA2_Q, hAbi2c, hDm2c⟩ :=
      p384Pure_then_call3 (tr :=
        [ (0x60090584#32, 2, .ADDI .a1 .sp (.int64 828)),
          (0x60090586#32, 2, .ADDI .a0 .sp (.int64 4)),
          (0x60090588#32, 4, .ADDI .a2 .x0 (.int64 96)) ])
        (by decide +kernel)
        (show (⟨st2.data, p384Pc64 0x60090584#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090584#32 from rfl)
        (pcCall := 0x6009058c#32) (target := PC_MEMCPY) (hi := 1) (lo := -1322)
        (vA0 := st2.data.regs.X2 + 4#32) (vA1 := st2.data.regs.X2 + 828#32)
        (vA2 := 0#32 + 96#32) rfl
    let restQ : Mem 32 → Prop :=
      (P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 100#32) 10 vals0 ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag0)).asSep ⋆
      (affSep (spB + 584#32) gqX0 gqY0 ⋆ (jacSep (spB + 680#32) accX0 accY0 accZ0 ⋆
      ((P384Region.word (spB + 924#32) 11 wTmp11).asSep ⋆ (affSep (spB + 968#32) rAffX0 rAffY0 ⋆
      (fe12Sep (spB + 1064#32) xNorm0 ⋆ (affSep (spB + 1112#32) rFe0 sFe0 ⋆
      ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆
      ((P384Region.byte pSec secLen secBs).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆ frame)))))))))))
    obtain ⟨nCpQ, st3, hCpQ, hPc3, _, _, hAbi3, hMem3⟩ :=
      memcpy_aff_spec (oldX := qX0) (oldY := qY0) (x := fe12OfNat qxm) (y := fe12OfNat qym)
        (frame := stackSep spB 420 ws1 ⋆ ((P384Region.word (spB + 824#32) 1 (fun _ => 0#32)).asSep ⋆
          ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ restQ))))
        hPc2c hRa2c (by decide)
        (by simpa [hSp2] using hA0_Q) (by simpa [hSp2] using hA1_Q) (by simpa using hA2_Q)
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [hDm2c]; dsimp only [restPk] at hMem2; dsimp only [restQ]; fperm)
    have hCal3 : p384CalleeOfRf st3.data.regs =
        { c0 with sp := spB, s0 := pDer, s1 := BitVec.ofNat 32 derLen, s2 := pPre } := by
      rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
    obtain ⟨nA, stF, wsSp', hA, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
      verify_after_pubkey (st0 := st0) (st3 := st3) (ra := ra) (sp := sp) (pSec := pSec)
        (pPre := pPre) (pDer := pDer) (secLen := secLen) (derLen := derLen)
        (qxm := qxm) (qym := qym) (secBs := secBs) (preBs := preBs) (derBs := derBs)
        (ws1 := ws1) (wPad0 := wPad0) (wTmp11 := wTmp11) (wSv := wSv) (vals0 := vals0)
        (gqTag0 := gqTag0) (gqX0 := gqX0) (gqY0 := gqY0) (accX0 := accX0) (accY0 := accY0)
        (accZ0 := accZ0) (rAffX0 := rAffX0) (rAffY0 := rAffY0) (xNorm0 := xNorm0)
        (rFe0 := rFe0) (sFe0 := sFe0) (frame := frame)
        hSp hSpAl hSpGe hRaAl hPreWrap hDerNz hDerWrap hPkSpec hQxLt hQyLt
        hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9 hPc3 hCal3
        (by dsimp only [spB, restQ] at hMem3 ⊢; exact hMem3)
    exact ⟨_, stF, wsSp',
      (((((((hP1.trans hP2).trans hP3).trans hCallPk).trans hPk).trans hLw1).trans hBr1).trans
        (hCQ.trans hCpQ)).trans hA,
      hPcF, hRaF, hA0F, hAbiF, hMemF⟩

/-! ## 4. Firmware Entry-Point Lifting: `start_spec` (`0x6009_0000`, 18 B, 2944 B stack) -/

private noncomputable abbrev trStartPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090000#32, 2, .ADDI .sp .sp (.int64 (-16))),
    (0x60090002#32, 2, .SW .ra ⟨.sp, .int64 12⟩) ]

private noncomputable abbrev trStartEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x6009000c#32, 2, .LW .ra ⟨.sp, .int64 12⟩),
    (0x6009000e#32, 2, .ADDI .sp .sp (.int64 16)) ]

private theorem chk_startPro : p384CheckTrace trStartPro := by decide +kernel
private theorem chk_startEpi : p384CheckTrace trStartEpi := by decide +kernel

/-- Exact RV32IMAC lifting of BaoWeb firmware entry point `_start` (`0x6009_0000`, 18 B,
2,944 B = 736 words peak stack). Calls `verify_p384_prehash_der` directly and returns
`a0 = if verifyP384PrehashDerSpec sec1 prehash der then 0#32 else 1#32`! -/
theorem start_spec {st0 : MachineState 32}
    {ra sp pSec pPre pDer : BitVec 32} {secLen derLen : Nat}
    {secBs preBs derBs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_START)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2944 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pSec) (hA1 : st0.data.regs.get .a1 = BitVec.ofNat 32 secLen)
    (hA2 : st0.data.regs.get .a2 = pPre)
    (hA3 : st0.data.regs.get .a3 = pDer) (hA4 : st0.data.regs.get .a4 = BitVec.ofNat 32 derLen)
    (hSecWrap : pSec.toNat + secLen < 2 ^ 32)
    (hPreWrap : pPre.toNat + 48 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 736 wsSp ⋆
      ((P384Region.byte pSec secLen secBs).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆
      ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame))))) :
    let ok := verifyP384PrehashDerSpec
      ((List.range secLen).map secBs)
      ((List.range 48).map preBs)
      ((List.range derLen).map derBs)
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = (if ok then 0#32 else 1#32) ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 736 wsSp' ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 16#32
  have hSpB : spB + 16#32 = sp := BitVec.sub_add_cancel sp 16#32
  have hSpBToNat : spB.toNat = sp.toNat - 16 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 16 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hStkSp := stackSep_split sp 732 4 wsSp (by omega)
  rw [show (732 + 4 : Nat) = 736 from rfl, show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl] at hStkSp
  let inputsF : Mem 32 → Prop :=
    (P384Region.byte pSec secLen secBs).asSep ⋆ ((P384Region.byte pPre 48 preBs).asSep ⋆
    ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))
  let m0 : P384Mem := { P384Mem.empty with r0 := .word spB 4 (fun i => wsSp (732 + i)) }
  let cr0 := (CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 spB 16#32)
  have hM0 : (⟨PC_START, cr0, m0⟩ : P384SymState).Matches (stackSep spB 732 wsSp ⋆ inputsF) st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      .sp (.ptr 0 spB 16#32) rfl (by rw [hSp]; exact hSpB.symm),
      p384Mem1_matches ⟨hSpBAl, hSpBWrap⟩ (by
        rw [hStkSp] at hMem
        dsimp only [spB, inputsF]
        fperm)⟩
  obtain ⟨r1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_startPro hM0
      (fun regs w => (w 3, (regs.get .a0).eval, (regs.get .a1).eval, (regs.get .a2).eval,
        (regs.get .a3).eval, (regs.get .a4).eval, p384CalleeOfSym regs))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12,
        st0.data.regs.X13, st0.data.regs.X14, { p384CalleeOfRf st0.data.regs with
          sp := spB + 0#32 }) rfl
  obtain ⟨st1, hCall, hPc1, hRa1, hR1b, hDm1b⟩ :=
    p384Step_call_at 0x60090004#32 PC_VERIFY_P384_PREHASH_DER 0 1336 hPc1a
  have hCal1 : p384CalleeOfRf st1.data.regs = { p384CalleeOfRf st0.data.regs with sp := spB } := by
    have hEq : p384CalleeOfSym r1 = { p384CalleeOfRf st0.data.regs with sp := spB + 0#32 } :=
      congrArg (fun q => q.2.2.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR1b),
      p384CalleeOfRf_eq_of_agree hAg1, hEq]
    simp
  have hSp1 : st1.data.regs.get .sp = spB := congrArg P384Callee.sp hCal1
  obtain ⟨nV, st2, ws2, hV, hPc2, _, hA0_2, hAbi2, hMem2⟩ :=
    verify_p384_prehash_der_spec (wsSp := wsSp) (frame := (P384Region.word spB 4 wSv).asSep ⋆ frame)
      hPc1 hRa1 (by decide) hSp1 hSpBAl (by omega)
      ((hR1b .a0 (by decide)).trans ((hAg1 .a0).1.trans
        ((congrArg (fun q => q.2.1) hOut1).trans hA0)))
      ((hR1b .a1 (by decide)).trans ((hAg1 .a1).1.trans
        ((congrArg (fun q => q.2.2.1) hOut1).trans hA1)))
      ((hR1b .a2 (by decide)).trans ((hAg1 .a2).1.trans
        ((congrArg (fun q => q.2.2.2.1) hOut1).trans hA2)))
      ((hR1b .a3 (by decide)).trans ((hAg1 .a3).1.trans
        ((congrArg (fun q => q.2.2.2.2.1) hOut1).trans hA3)))
      ((hR1b .a4 (by decide)).trans ((hAg1 .a4).1.trans
        ((congrArg (fun q => q.2.2.2.2.2.1) hOut1).trans hA4)))
      hSecWrap hPreWrap hDerNz hDerWrap
      (by rw [hDm1b]; dsimp only [inputsF] at hMem1a; fperm)
  have hCal2 : p384CalleeOfRf st2.data.regs = { p384CalleeOfRf st0.data.regs with sp := spB } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2, hCal1]
  have hSp2 : st2.data.regs.get .sp = spB := congrArg P384Callee.sp hCal2
  let mE : P384Mem := { P384Mem.empty with r0 := .word spB 4 wSv }
  let crE := (CryptoRegsV2.ofRegFile st2.data.regs).set .sp (.ptr 0 spB 0#32)
  have hME : (⟨0x6009000c#32, crE, mE⟩ : P384SymState).Matches
    (stackSep spB 732 ws2 ⋆ inputsF) st2 :=
    ⟨hPc2, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE st2.data.regs)
      .sp (.ptr 0 spB 0#32) rfl (by rw [hSp2]; simp [RVal.eval]),
      p384Mem1_matches ⟨hSpBAl, hSpBWrap⟩ (by dsimp only [inputsF]; fperm)⟩
  obtain ⟨rE, wSvE, st3, hPE, hPc3, hAg3, hMem3, hOut3⟩ :=
    p384Trace_mem1_checkpoint chk_startEpi hME
      (fun regs _ => ((regs.get .ra).eval, (regs.get .a0).eval, p384CalleeOfSym regs))
      (wSv 3, st2.data.regs.X10, { p384CalleeOfRf st2.data.regs with sp := spB + 16#32 }) rfl
  have hRa3 : st3.data.regs.get .ra = ra :=
    ((hAg3 .ra).1.trans (congrArg Prod.fst hOut3)).trans ((congrArg Prod.fst hOut1).trans hRa)
  have hA0_3 : st3.data.regs.get .a0 =
      (if verifyP384PrehashDerSpec ((List.range secLen).map secBs) ((List.range 48).map preBs)
          ((List.range derLen).map derBs) then 0#32 else 1#32) :=
    ((hAg3 .a0).1.trans (congrArg (fun q => q.2.1) hOut3)).trans hA0_2
  have hCal3 : p384CalleeOfRf st3.data.regs = p384CalleeOfRf st0.data.regs := by
    have hEq : p384CalleeOfSym rE = { p384CalleeOfRf st2.data.regs with sp := spB + 16#32 } :=
      congrArg (fun q => q.2.2) hOut3
    rw [p384CalleeOfRf_eq_of_agree hAg3, hEq, hCal2, hSpB]
    unfold p384CalleeOfRf
    rw [hSp]
  have hRet := p384Step_ret_at 0x60090010#32 2 hPc3 hRa3 hRaAl
  obtain ⟨wsSp', hMerged⟩ := stackSep_merge_exists (sp := sp) (nCal := 732) (nFrame := 4)
    (by omega) (dmem := st3.data.dmem) (frame := inputsF)
    (by
      rw [show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl]
      dsimp only [spB] at hMem3 ⊢
      fperm)
  rw [show (732 + 4 : Nat) = 736 from rfl] at hMerged
  exact ⟨_, ⟨st3.data, p384Pc64 ra⟩, wsSp', (((hP1a.trans hCall).trans hV).trans hPE).trans hRet,
    rfl, hRa3, hA0_3, p384AbiPreserved_of_calleeEq hCal3, hMerged⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
