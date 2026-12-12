/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveBase

/-!
# Phase-2B Tier 3A: Curve25519 Niels Conversion & Point Doubling
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveOps`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proofs directly over `Boot0Steps` on `bao1x-boot0.img`,
parameterized over `CurveBaseContracts` (discharged with zero assumptions in
`Boot0Ed25519CurveClosed.lean`):

1. `bao1xBoot0_ed_as_projective_niels_correct` (`0x6001_1180`, 61 insns)
2. `bao1xBoot0_proj_double_correct` (`0x6001_0e04`, 120 insns)
3. Shared `CurveAt` step combinators (`stepAdd10`, `stepMemset0`, `stepAsProj`, `stepAsExt`,
   `stepCtEq`, `stepBlackBox`, `stepDouble`) for `Boot0Ed25519CurveProof`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

private theorem emptyMemV2_c (dmem : Mem 32) :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep; dsimp only
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]

abbrev cAluRunCheck {α : Type} (n : Nat) (rf : RegFile 32)
    (pc0 spV : BitVec 32) (c0 : CurveCal12) (proj : CryptoRegsV2 → α)
    (pc1 sp1 : BitVec 32) (c1 : CurveCal12) (out : α) : Prop :=
  (cryptoSymRunV2 n ⟨pc0,
    mkCryptoRegsV2 rf
      [(.sp, .val spV), (.s0, .val c0.s0), (.s1, .val c0.s1), (.s2, .val c0.s2),
       (.s3, .val c0.s3), (.s4, .val c0.s4), (.s5, .val c0.s5), (.s6, .val c0.s6),
       (.s7, .val c0.s7), (.s8, .val c0.s8), (.s9, .val c0.s9), (.s10, .val c0.s10),
       (.s11, .val c0.s11)],
    ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map
    (fun cs => match cs with
      | ⟨pc, regs, mem⟩ => (mem, pc, (regs.get .sp).eval, cal12OfSym regs, proj regs)) =
    some (⟨.empty, .empty, .empty, .empty, .empty, .empty⟩, pc1, sp1, c1, out)

private theorem cAluRun_curveAt {α : Type} {env : MmioEnv 32} {st0 s : MmioState 32}
    (n : Nat) {pc0 spV : BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (proj : CryptoRegsV2 → α) (pc1 sp1 : BitVec 32) (c1 : CurveCal12) (out : α)
    (hAt : CurveAt env st0 s pc0 spV c0 M)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 spV c0 proj pc1 sp1 c1 out) :
    ∃ (s1 : MmioState 32) (regs1 : CryptoRegsV2),
      CurveAt env st0 s1 pc1 sp1 c1 M ∧
      (∀ r : Reg, s1.mach.data.regs.get r = (regs1.get r).eval) ∧ proj regs1 = out := by
  rcases hAt with ⟨⟨k0, hB0⟩, hL0, hPc, hSp, hCal, hMem⟩
  let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 s.mach.data.regs
    [(.sp, .val spV), (.s0, .val c0.s0), (.s1, .val c0.s1), (.s2, .val c0.s2), (.s3, .val c0.s3),
     (.s4, .val c0.s4), (.s5, .val c0.s5), (.s6, .val c0.s6), (.s7, .val c0.s7), (.s8, .val c0.s8),
     (.s9, .val c0.s9), (.s10, .val c0.s10), (.s11, .val c0.s11)]
  have hAg : r0.agrees mE s.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s1 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s2 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s3 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s4 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s5 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s6 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s7 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s8 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s9 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s10 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s11 hCal, trivial⟩
  obtain ⟨⟨_, regs1, mem1⟩, st1, hB, hLog, ⟨hPc1, hRegs1, hMem1⟩, hEq⟩ :=
    cryptoSymRunV2_checkpoint env n ⟨pc0, r0, mE⟩ (Eq s.mach.data.dmem) s
      (fun cs => match cs with
        | ⟨pc, regs, mem⟩ => (mem, pc, (regs.get .sp).eval, cal12OfSym regs, proj regs))
      (mE, pc1, sp1, c1, out) ⟨hPc, hAg, emptyMemV2_c _⟩ hRun
  have hMEq : mem1 = mE := congrArg Prod.fst hEq; subst hMEq
  have hDmem : st1.mach.data.dmem = s.mach.data.dmem := by
    rcases hMem1 with ⟨_, _, _, _, _, _, hSep⟩
    dsimp only [mE] at hSep; unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hSep
    dsimp only at hSep; simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at hSep
    exact hSep.symm
  exact ⟨st1, regs1, ⟨⟨_, hB0.trans hB⟩, hLog.trans hL0,
    hPc1.trans (congrArg pc64 (congrArg (fun x => x.2.1) hEq)),
    (hRegs1 .sp).1.trans (congrArg (fun x => x.2.2.1) hEq),
    (cal12_of_agrees hRegs1).trans (congrArg (fun x => x.2.2.2.1) hEq),
    by rw [hDmem]; exact hMem⟩,
    fun r => (hRegs1 r).1, congrArg (fun x => x.2.2.2.2) hEq⟩

theorem enterSave5Run {α : Type} {env : MmioEnv 32} {st : MmioState 32}
    (fr : Mem 32 → Prop) {pc0 spF svOff a0V a1V ra : BitVec 32} {svInit : Nat → BitVec 32}
    (n : Nat) (proj : CryptoRegsV2 → α) (pc1 sp1e : BitVec 32) (c1 : CurveCal12) (out : α)
    (hPc : st.mach.pc = pc64 pc0) (hSp : st.mach.data.regs.get .sp = (spF + svOff) + 20#32)
    (hA0 : st.mach.data.regs.get .a0 = a0V) (hA1 : st.mach.data.regs.get .a1 = a1V)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hVSv : WordNoWrap (spF + svOff) 5)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + svOff) 5 svInit).asSep ⋆ fr)
    (hSp1 : sp1e = spF)
    (hRun : (cryptoSymRunV2 n ⟨pc0,
      mkCryptoRegsV2 st.mach.data.regs
        [(.sp, .ptr 0 (spF + svOff) 20#32), (.a0, .val a0V), (.a1, .val a1V), (.ra, .val ra)],
      ⟨.word (spF + svOff) 5 svInit, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
          let w := match r0 with | .word _ _ f => f | _ => svInit
          (pc, (regs.get .sp).eval, cal12OfSym regs, proj regs,
           (w 0, w 1, w 2, w 3, w 4),
           (r0.base, r0.size, match r0 with | .word _ _ _ => true | _ => false),
           r1, r2, r3, r4, r5)) =
      some (pc1, sp1e, c1, out,
            (st.mach.data.regs.X19, st.mach.data.regs.X18, st.mach.data.regs.X9,
             st.mach.data.regs.X8, ra),
            (spF + svOff, 20, true), .empty, .empty, .empty, .empty, .empty)) :
    ∃ (st1 : MmioState 32) (regs1 : CryptoRegsV2) (svW : Nat → BitVec 32),
      CurveAt env st st1 pc1 spF c1 ((CryptoRegionV2.word (spF + svOff) 5 svW).asSep ⋆ fr) ∧
      (∀ r : Reg, st1.mach.data.regs.get r = (regs1.get r).eval) ∧ proj regs1 = out ∧
      svW 0 = st.mach.data.regs.X19 ∧ svW 1 = st.mach.data.regs.X18 ∧
      svW 2 = st.mach.data.regs.X9 ∧ svW 3 = st.mach.data.regs.X8 ∧ svW 4 = ra := by
  obtain ⟨⟨_, regs1, ⟨r0_0, r1_0, r2_0, r3_0, r4_0, r5_0⟩⟩, st1, hB, hL, ⟨hPc1, hR1, hM1⟩, hCk⟩ :=
    cryptoSymRunV2_checkpoint env n _ fr st _ _
      ⟨hPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨by simp, hSp, rfl⟩
        · exact ⟨by simp, hA0, trivial⟩
        · exact ⟨by simp, hA1, trivial⟩
        · exact ⟨by simp, hRa, trivial⟩,
        cryptoMemV2_mk1_matches hVSv.toValid hMem⟩ hRun
  have hPcE := congrArg Prod.fst hCk
  have hSpE := congrArg (fun x => x.2.1) hCk
  have hCalE := congrArg (fun x => x.2.2.1) hCk
  have hOutE := congrArg (fun x => x.2.2.2.1) hCk
  have hSvE := congrArg (fun x => x.2.2.2.2.1) hCk
  have hMt := congrArg (fun x => x.2.2.2.2.2.1) hCk
  have hr1 := congrArg (fun x => x.2.2.2.2.2.2.1) hCk
  have hr2 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk
  have hr3 := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk
  have hr4 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCk
  have hr5 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hCk
  dsimp only at hPcE hSpE hCalE hOutE hSvE hMt hr1 hr2 hr3 hr4 hr5
  cases r0_0 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.2.2) hMt; cases hBad
  | word bSv nSv svW =>
    have hb : bSv = spF + svOff := congrArg Prod.fst hMt
    have hn : 4 * nSv = 20 := congrArg (fun x => x.2.1) hMt
    subst bSv; have hn' : nSv = 5 := by omega
    subst hn'; rw [hr1, hr2, hr3, hr4, hr5] at hM1
    exact ⟨st1, regs1, svW, ⟨⟨_, hB⟩, hL, hPc1.trans (congrArg pc64 hPcE),
      ((hR1 .sp).1.trans hSpE).trans hSp1, (cal12_of_agrees hR1).trans hCalE,
      (cryptoMemV2_mk1_unmatch hM1).2⟩, fun r => (hR1 r).1, hOutE,
      congrArg Prod.fst hSvE, congrArg (fun x => x.2.1) hSvE, congrArg (fun x => x.2.2.1) hSvE,
      congrArg (fun x => x.2.2.2.1) hSvE, congrArg (fun x => x.2.2.2.2) hSvE⟩

theorem exitSave5Run {env : MmioEnv 32} {st0 s : MmioState 32} (fr : Mem 32 → Prop)
    {M : Mem 32 → Prop} {pcE spF svOff ra : BitVec 32} {svW : Nat → BitVec 32} {c0 : CurveCal12}
    (n : Nat) (pcRet a0Out : BitVec 32)
    (hRetDec : boot0FetchDecode pcRet = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hAl : ra.toNat % 2 = 0) (hVSv : WordNoWrap (spF + svOff) 5)
    (hAt : CurveAt env st0 s pcE spF c0 M)
    (hMF : M = (CryptoRegionV2.word (spF + svOff) 5 svW).asSep ⋆ fr)
    (hSv0 : svW 0 = st0.mach.data.regs.X19) (hSv1 : svW 1 = st0.mach.data.regs.X18)
    (hSv2 : svW 2 = st0.mach.data.regs.X9) (hSv3 : svW 3 = st0.mach.data.regs.X8)
    (hSv4 : svW 4 = ra)
    (hHi : c0.s4 = st0.mach.data.regs.X20 ∧ c0.s5 = st0.mach.data.regs.X21 ∧
           c0.s6 = st0.mach.data.regs.X22 ∧ c0.s7 = st0.mach.data.regs.X23 ∧
           c0.s8 = st0.mach.data.regs.X24 ∧ c0.s9 = st0.mach.data.regs.X25 ∧
           c0.s10 = st0.mach.data.regs.X26 ∧ c0.s11 = st0.mach.data.regs.X27)
    (hSpE : (spF + svOff) + (-svOff) = spF)
    (hRun : (cryptoSymRunV2 n ⟨pcE,
      mkCryptoRegsV2 s.mach.data.regs [(.sp, .ptr 0 (spF + svOff) (-svOff))],
      ⟨.word (spF + svOff) 5 svW, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, mem⟩ =>
          (mem, pc, (regs.get .sp).eval, (regs.get .ra).eval, (regs.get .a0).eval,
           cal12OfSym regs)) =
      some (⟨.word (spF + svOff) 5 svW, .empty, .empty, .empty, .empty, .empty⟩,
            pcRet, (spF + svOff) + 20#32, svW 4, a0Out,
            { cal12OfRf s.mach.data.regs with
              s0 := svW 3, s1 := svW 2, s2 := svW 1, s3 := svW 0 })) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st0 st' ∧ st'.mmioLog = st0.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = (spF + svOff) + 20#32 ∧ st'.mach.data.regs.get .a0 = a0Out ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st0.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + svOff) 5 svW).asSep ⋆ fr) := by
  let mE : CryptoMemV2 := ⟨.word (spF + svOff) 5 svW, .empty, .empty, .empty, .empty, .empty⟩
  obtain ⟨⟨_, _, memE⟩, st1, hBE, hLE, ⟨hPc1, hR1, hM1⟩, hCk⟩ :=
    cryptoSymRunV2_checkpoint env n _ fr s _ _
      ⟨hAt.2.2.1, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by simp, hAt.2.2.2.1.trans hSpE.symm, rfl⟩,
        cryptoMemV2_mk1_matches hVSv.toValid (hMF ▸ hAt.2.2.2.2.2)⟩ hRun
  have hMeq : memE = mE := congrArg Prod.fst hCk; subst hMeq
  obtain ⟨st2, hRet, hLRet, hPc2, hR2, hD2⟩ := boot0Step_ret env
    (hPc1.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk)))
    (((hR1 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCk)).trans hSv4) hAl hRetDec
  rcases hAt.1 with ⟨k0, hB0⟩; rcases hHi with ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hCal1 := (cal12_of_agrees hR1).trans (congrArg (fun x => x.2.2.2.2.2) hCk)
  dsimp only at hCal1
  refine ⟨_, st2, hB0.trans (hBE.trans (.step hRet (.refl (cfg := bao1xCfg) st2))),
    by rw [hLRet, hLE, hAt.2.1], hPc2,
    by rw [hR2]; exact (hR1 .sp).1.trans (congrArg (fun x => x.2.2.1) hCk),
    by rw [hR2]; exact (hR1 .a0).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk),
    curveCalleeRegs_of_cal12_eq (by
      rw [hR2, hCal1, hAt.2.2.2.2.1, hSv3, hSv2, hSv1, hSv0, h4, h5, h6, h7, h8, h9, h10, h11]
      rfl),
    by rw [hD2]; exact (cryptoMemV2_mk1_unmatch hM1).2⟩

theorem enterSave6Run {α : Type} {env : MmioEnv 32} {st : MmioState 32}
    (fr : Mem 32 → Prop) {pc0 spF svOff a0V a1V a2V ra : BitVec 32} {svInit : Nat → BitVec 32}
    (n : Nat) (proj : CryptoRegsV2 → α) (pc1 sp1e : BitVec 32) (c1 : CurveCal12) (out : α)
    (hPc : st.mach.pc = pc64 pc0) (hSp : st.mach.data.regs.get .sp = (spF + svOff) + 24#32)
    (hA0 : st.mach.data.regs.get .a0 = a0V) (hA1 : st.mach.data.regs.get .a1 = a1V)
    (hA2 : st.mach.data.regs.get .a2 = a2V) (hRa : st.mach.data.regs.get .ra = ra)
    (hVSv : WordNoWrap (spF + svOff) 6)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + svOff) 6 svInit).asSep ⋆ fr)
    (hSp1 : sp1e = spF)
    (hRun : (cryptoSymRunV2 n ⟨pc0,
      mkCryptoRegsV2 st.mach.data.regs
        [(.sp, .ptr 0 (spF + svOff) 24#32), (.a0, .val a0V), (.a1, .val a1V), (.a2, .val a2V),
         (.ra, .val ra)],
      ⟨.word (spF + svOff) 6 svInit, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
          let w := match r0 with | .word _ _ f => f | _ => svInit
          (pc, (regs.get .sp).eval, cal12OfSym regs, proj regs,
           (w 0, w 1, w 2, w 3, w 4, w 5),
           (r0.base, r0.size, match r0 with | .word _ _ _ => true | _ => false),
           r1, r2, r3, r4, r5)) =
      some (pc1, sp1e, c1, out,
            (st.mach.data.regs.X20, st.mach.data.regs.X19, st.mach.data.regs.X18,
             st.mach.data.regs.X9, st.mach.data.regs.X8, ra),
            (spF + svOff, 24, true), .empty, .empty, .empty, .empty, .empty)) :
    ∃ (st1 : MmioState 32) (regs1 : CryptoRegsV2) (svW : Nat → BitVec 32),
      CurveAt env st st1 pc1 spF c1 ((CryptoRegionV2.word (spF + svOff) 6 svW).asSep ⋆ fr) ∧
      (∀ r : Reg, st1.mach.data.regs.get r = (regs1.get r).eval) ∧ proj regs1 = out ∧
      svW 0 = st.mach.data.regs.X20 ∧ svW 1 = st.mach.data.regs.X19 ∧
      svW 2 = st.mach.data.regs.X18 ∧ svW 3 = st.mach.data.regs.X9 ∧
      svW 4 = st.mach.data.regs.X8 ∧ svW 5 = ra := by
  obtain ⟨⟨_, regs1, ⟨r0_0, r1_0, r2_0, r3_0, r4_0, r5_0⟩⟩, st1, hB, hL, ⟨hPc1, hR1, hM1⟩, hCk⟩ :=
    cryptoSymRunV2_checkpoint env n _ fr st _ _
      ⟨hPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp, hSp, rfl⟩
        · exact ⟨by simp, hA0, trivial⟩
        · exact ⟨by simp, hA1, trivial⟩
        · exact ⟨by simp, hA2, trivial⟩
        · exact ⟨by simp, hRa, trivial⟩,
        cryptoMemV2_mk1_matches hVSv.toValid hMem⟩ hRun
  have hPcE := congrArg Prod.fst hCk
  have hSpE := congrArg (fun x => x.2.1) hCk
  have hCalE := congrArg (fun x => x.2.2.1) hCk
  have hOutE := congrArg (fun x => x.2.2.2.1) hCk
  have hSvE := congrArg (fun x => x.2.2.2.2.1) hCk
  have hMt := congrArg (fun x => x.2.2.2.2.2.1) hCk
  have hr1 := congrArg (fun x => x.2.2.2.2.2.2.1) hCk
  have hr2 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk
  have hr3 := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk
  have hr4 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCk
  have hr5 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hCk
  dsimp only at hPcE hSpE hCalE hOutE hSvE hMt hr1 hr2 hr3 hr4 hr5
  cases r0_0 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.2.2) hMt; cases hBad
  | word bSv nSv svW =>
    have hb : bSv = spF + svOff := congrArg Prod.fst hMt
    have hn : 4 * nSv = 24 := congrArg (fun x => x.2.1) hMt
    subst bSv; have hn' : nSv = 6 := by omega
    subst hn'; rw [hr1, hr2, hr3, hr4, hr5] at hM1
    exact ⟨st1, regs1, svW, ⟨⟨_, hB⟩, hL, hPc1.trans (congrArg pc64 hPcE),
      ((hR1 .sp).1.trans hSpE).trans hSp1, (cal12_of_agrees hR1).trans hCalE,
      (cryptoMemV2_mk1_unmatch hM1).2⟩, fun r => (hR1 r).1, hOutE,
      congrArg Prod.fst hSvE, congrArg (fun x => x.2.1) hSvE, congrArg (fun x => x.2.2.1) hSvE,
      congrArg (fun x => x.2.2.2.1) hSvE, congrArg (fun x => x.2.2.2.2.1) hSvE,
      congrArg (fun x => x.2.2.2.2.2) hSvE⟩

theorem exitSave6Run {env : MmioEnv 32} {st0 s : MmioState 32} (fr : Mem 32 → Prop)
    {M : Mem 32 → Prop} {pcE spF svOff ra : BitVec 32} {svW : Nat → BitVec 32} {c0 : CurveCal12}
    (n : Nat) (pcRet : BitVec 32)
    (hRetDec : boot0FetchDecode pcRet = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hAl : ra.toNat % 2 = 0) (hVSv : WordNoWrap (spF + svOff) 6)
    (hAt : CurveAt env st0 s pcE spF c0 M)
    (hMF : M = (CryptoRegionV2.word (spF + svOff) 6 svW).asSep ⋆ fr)
    (hSv0 : svW 0 = st0.mach.data.regs.X20) (hSv1 : svW 1 = st0.mach.data.regs.X19)
    (hSv2 : svW 2 = st0.mach.data.regs.X18) (hSv3 : svW 3 = st0.mach.data.regs.X9)
    (hSv4 : svW 4 = st0.mach.data.regs.X8) (hSv5 : svW 5 = ra)
    (hHi : c0.s5 = st0.mach.data.regs.X21 ∧ c0.s6 = st0.mach.data.regs.X22 ∧
           c0.s7 = st0.mach.data.regs.X23 ∧ c0.s8 = st0.mach.data.regs.X24 ∧
           c0.s9 = st0.mach.data.regs.X25 ∧ c0.s10 = st0.mach.data.regs.X26 ∧
           c0.s11 = st0.mach.data.regs.X27)
    (hSpE : (spF + svOff) + (-svOff) = spF)
    (hRun : (cryptoSymRunV2 n ⟨pcE,
      mkCryptoRegsV2 s.mach.data.regs [(.sp, .ptr 0 (spF + svOff) (-svOff))],
      ⟨.word (spF + svOff) 6 svW, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, mem⟩ =>
          (mem, pc, (regs.get .sp).eval, (regs.get .ra).eval, cal12OfSym regs)) =
      some (⟨.word (spF + svOff) 6 svW, .empty, .empty, .empty, .empty, .empty⟩,
            pcRet, (spF + svOff) + 24#32, svW 5,
            { cal12OfRf s.mach.data.regs with
              s0 := svW 4, s1 := svW 3, s2 := svW 2, s3 := svW 1, s4 := svW 0 })) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st0 st' ∧ st'.mmioLog = st0.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = (spF + svOff) + 24#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st0.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + svOff) 6 svW).asSep ⋆ fr) := by
  let mE : CryptoMemV2 := ⟨.word (spF + svOff) 6 svW, .empty, .empty, .empty, .empty, .empty⟩
  obtain ⟨⟨_, _, memE⟩, st1, hBE, hLE, ⟨hPc1, hR1, hM1⟩, hCk⟩ :=
    cryptoSymRunV2_checkpoint env n _ fr s _ _
      ⟨hAt.2.2.1, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by simp, hAt.2.2.2.1.trans hSpE.symm, rfl⟩,
        cryptoMemV2_mk1_matches hVSv.toValid (hMF ▸ hAt.2.2.2.2.2)⟩ hRun
  have hMeq : memE = mE := congrArg Prod.fst hCk; subst hMeq
  obtain ⟨st2, hRet, hLRet, hPc2, hR2, hD2⟩ := boot0Step_ret env
    (hPc1.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk)))
    (((hR1 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCk)).trans hSv5) hAl hRetDec
  rcases hAt.1 with ⟨k0, hB0⟩; rcases hHi with ⟨h5, h6, h7, h8, h9, h10, h11⟩
  have hCal1 := (cal12_of_agrees hR1).trans (congrArg (fun x => x.2.2.2.2) hCk)
  dsimp only at hCal1
  refine ⟨_, st2, hB0.trans (hBE.trans (.step hRet (.refl (cfg := bao1xCfg) st2))),
    by rw [hLRet, hLE, hAt.2.1], hPc2,
    by rw [hR2]; exact (hR1 .sp).1.trans (congrArg (fun x => x.2.2.1) hCk),
    curveCalleeRegs_of_cal12_eq (by
      rw [hR2, hCal1, hAt.2.2.2.2.1, hSv4, hSv3, hSv2, hSv1, hSv0, h5, h6, h7, h8, h9, h10, h11]
      rfl),
    by rw [hD2]; exact (cryptoMemV2_mk1_unmatch hM1).2⟩

theorem stepMemcpyRun {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pD pS pc0 : BitVec 32} {calWords : Nat}
    {cW dInit sW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVD : WordNoWrap pD 10) (hVS : WordNoWrap pS 10) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pD 10 dInit).asSep ⋆ (CryptoRegionV2.word pS 10 sW).asSep ⋆ fr)
    (hA0e : a0e = pD) (hA1e : a1e = pS)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      0x6001_3df4#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e, 40#32)) :
    ∃ (s' : MmioState 32) (cW' dW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pD 10 dW').asSep ⋆ (CryptoRegionV2.word pS 10 sW).asSep ⋆ fr) ∧
      (∀ i < 10, dW' i = sW i) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ 0x6001_3df4#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw cb.hMemcpyPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', dW', hB2, hL2, hPc2, hSp2, hC2, hM2, hEq⟩ :=
    cb.memcpy40 s1 ((CryptoRegionV2.word spCal (calWords - cb.memcpyStack) cW).asSep ⋆ fr)
      _ pD pS _ dInit sW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVD hVS hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - cb.memcpyStack then cW i else tW' (i - (calWords - cb.memcpyStack))
  refine ⟨s2, cW', dW', ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hEq⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

theorem stepSubRun {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pA pB pc0 : BitVec 32} {calWords : Nat}
    {cW aW bW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.subStack ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVA : WordNoWrap pA 10) (hVB : WordNoWrap pB 10) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hA0e : a0e = pA) (hA1e : a1e = pB)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_SUB_ASSIGN (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pA 10 outW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feSub (feVal aW) (feVal bW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ PC_FE2625_SUB_ASSIGN _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw cb.hSubPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hBnd⟩ :=
    cb.subAssign s1 ((CryptoRegionV2.word spCal (calWords - cb.subStack) cW).asSep ⋆ fr)
      _ pA pB _ aW bW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVA hVB hBA hBB hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - cb.subStack then cW i else tW' (i - (calWords - cb.subStack))
  refine ⟨s2, cW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hBnd⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

theorem stepMulRun {env : MmioEnv 32}
    {st0 s : MmioState 32} {spCal pO pA pB pc0 : BitVec 32} {calWords : Nat}
    {cW oInit aW bW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e a1e a2e : BitVec 32) (c1 : CurveCal12)
    (hLe : 224 ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVO : WordNoWrap pO 10) (hVA : WordNoWrap pA 10)
    (hVB : WordNoWrap pB 10) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 10 oInit).asSep ⋆ (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hA0e : a0e = pO) (hA1e : a1e = pA) (hA2e : a2e = pB)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      0x6000_f630#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e, a2e)) :
    ∃ (s' : MmioState 32) (cW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆ (CryptoRegionV2.word pO 10 outW).asSep ⋆
         (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feMul (feVal aW) (feVal bW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ 0x6000_f630#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw (by decide : 0 < 224) (calW := cW) hLe hVC
  have h896 : BitVec.ofNat 32 (4 * 224) = 896#32 := rfl; rw [h896] at hSpT
  rw [hSpEq, sep_rot4] at hM1
  obtain ⟨s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, _, hMod, hBnd⟩ :=
    bao1xBoot0_fe2625_mul_mod_p25519 env s1
      ((CryptoRegionV2.word spCal (calWords - 224) cW).asSep ⋆ fr) _ pO pA pB _ oInit aW bW raC
      hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      (((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO)).trans hA2e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT.toValid hVO.toValid hVA.toValid hVB.toValid
      hBA hBB hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 224 then cW i else tW' (i - (calWords - 224))
  refine ⟨s2, cW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hBnd⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot4]; exact hM2

private theorem stepSq {env : MmioEnv 32}
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW oInit inW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : 68 ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVO : WordNoWrap pO 20) (hVI : WordNoWrap pIn 10)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 20 oInit).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr)
    (hBI : Fe2625Bnd (2 ^ 27) inW)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      0x6001_05d2#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    let L := dalekSqInternalSpec (fun i => inW i.val)
    ∃ (s' : MmioState 32) (cW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pO 20 outW).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr) ∧
      (∀ i : Fin 10, outW (2 * i.val) = u64Lo (L i)) ∧
      (∀ i : Fin 10, outW (2 * i.val + 1) = u64Hi (L i)) ∧
      (∀ i : Fin 10, (L i).toNat < 2 ^ 63) ∧ fe2625Val64 L % p25519 = feSqr (feVal inW) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ 0x6001_05d2#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw (by decide : 0 < 68) (calW := cW) hLe hVC
  have h272 : BitVec.ofNat 32 (4 * 68) = 272#32 := rfl; rw [h272] at hSpT
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hLo, hHi, hBnd, hMod⟩ :=
    bao1xBoot0_fe2625_square_internal_correct env s1
      ((CryptoRegionV2.word spCal (calWords - 68) cW).asSep ⋆ fr) _ pO pIn _ oInit inW raC hPc1
      (hSp1.trans hSpT.symm) (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT.toValid hVO.toValid hVI.toValid hBI hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 68 then cW i else tW' (i - (calWords - 68))
  refine ⟨s2, cW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hLo, hHi, hBnd, hMod⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

private theorem stepRed {env : MmioEnv 32}
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW oInit inW : Nat → BitVec 32} {L : Fin 10 → BitVec 64} {c0 : CurveCal12}
    {M : Mem 32 → Prop} (fr : Mem 32 → Prop) (n : Nat)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : 8 ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVO : WordNoWrap pO 10) (hVI : WordNoWrap pIn 20)
    (hLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 63) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 10 oInit).asSep ⋆ (CryptoRegionV2.word pIn 20 inW).asSep ⋆ fr)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_REDUCE (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' outW inW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pO 10 outW).asSep ⋆ (CryptoRegionV2.word pIn 20 inW').asSep ⋆ fr) ∧
      feVal outW % p25519 = fe2625Val64 L % p25519 ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ PC_FE2625_REDUCE _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw (by decide : 0 < 8) (calW := cW) hLe hVC
  have h32 : BitVec.ofNat 32 (4 * 8) = 32#32 := rfl; rw [h32] at hSpT
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨s2, tW', outW, inW', hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hBnd⟩ :=
    bao1xBoot0_fe2625_reduce63_mod_p25519 env s1
      ((CryptoRegionV2.word spCal (calWords - 8) cW).asSep ⋆ fr) _ pO pIn _ oInit inW L raC hPc1
      (hSp1.trans hSpT.symm) (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT.toValid hVO.toValid hVI.toValid
      hLo hHi hBnd hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 8 then cW i else tW' (i - (calWords - 8))
  refine ⟨s2, cW', outW, inW', ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hBnd⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

theorem stepAdd10 {env : MmioEnv 32} {st0 s : MmioState 32}
    {pc0 spV pD pS : BitVec 32} {Ba Bb : Nat} {dW sW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop) (n : Nat)
    (pcLp : BitVec 32) (rDst rSrc rEnd rT1 rT2 : Reg) (dE sE eE : BitVec 32) (c1 : CurveCal12)
    (hNe : rDst ≠ .x0 ∧ rSrc ≠ .x0 ∧ rEnd ≠ .x0 ∧ rT1 ≠ .x0 ∧ rT2 ≠ .x0 ∧
           rDst ≠ rSrc ∧ rDst ≠ rEnd ∧ rDst ≠ rT1 ∧ rDst ≠ rT2 ∧
           rSrc ≠ rEnd ∧ rSrc ≠ rT1 ∧ rSrc ≠ rT2 ∧ rEnd ≠ rT1 ∧ rEnd ≠ rT2 ∧ rT1 ≠ rT2)
    (hBody : boot0CheckTrace (add10Body pcLp rDst rSrc rT1 rT2))
    (hBne : boot0FetchDecode (pcLp + 12#32) = some (4, ⟨.BNE rDst rEnd (.int64 (-12))⟩))
    (hPcAl : (pcLp + 12#32 + (-12 : Int64).toBitVec.setWidth 32).toNat % 2 = 0)
    (hBack : pcLp + 12#32 + (-12 : Int64).toBitVec.setWidth 32 = pcLp)
    (hDom : (rDst = .s0 ∨ rDst = .s1) ∧ (rSrc = .s0 ∨ rSrc = .s1 ∨ rSrc = .a0 ∨ rSrc = .a1) ∧
            (rT1 = .a0 ∨ rT1 = .a1 ∨ rT1 = .a2 ∨ rT1 = .a3) ∧
            (rT2 = .a0 ∨ rT2 = .a1 ∨ rT2 = .a2 ∨ rT2 = .a3))
    (hVD : WordNoWrap pD 10) (hVS : WordNoWrap pS 10)
    (hAt : CurveAt env st0 s pc0 spV c0 M)
    (hMF : M = (CryptoRegionV2.word pD 10 dW).asSep ⋆ (CryptoRegionV2.word pS 10 sW).asSep ⋆ fr)
    (hBD : Fe2625Bnd Ba dW) (hBS : Fe2625Bnd Bb sW) (hSum : Bb + Ba ≤ 2 ^ 32)
    (hDst : dE = pD) (hSrc : sE = pS) (hEnd : eE = pD + 40#32)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 spV c0
      (fun r => ((r.get rDst).eval, (r.get rSrc).eval, (r.get rEnd).eval))
      pcLp spV c1 (dE, sE, eE)) :
    let c2 : CurveCal12 :=
      { c1 with
        s0 := if rDst == .s0 then pD + 40#32 else if rSrc == .s0 then pS + 40#32 else c1.s0,
        s1 := if rDst == .s1 then pD + 40#32 else if rSrc == .s1 then pS + 40#32 else c1.s1 }
    ∃ (s' : MmioState 32) (outW : Nat → BitVec 32),
      CurveAt env st0 s' (pcLp + 16#32) spV c2
        ((CryptoRegionV2.word pD 10 outW).asSep ⋆ (CryptoRegionV2.word pS 10 sW).asSep ⋆ fr) ∧
      feVal outW = feVal dW + feVal sW ∧ Fe2625Bnd (Bb + Ba) outW := by
  obtain ⟨s1, _, hAt1, hR1, hO⟩ := cAluRun_curveAt n _ pcLp spV c1 _ (hAt.reframe hMF) hRun
  rcases hDom with ⟨hDR, hSR, hT1, hT2⟩
  obtain ⟨s2, hBLp, hLLp, hPc2, hD2, hS2, hRLp, hM2⟩ :=
    fe2625_add10_loop_sound env pcLp rDst rSrc rEnd rT1 rT2 hNe hBody hBne hPcAl hBack s1 fr pD pS
      dW sW hAt1.2.2.1 (((hR1 rDst).trans (congrArg Prod.fst hO)).trans hDst)
      (((hR1 rSrc).trans (congrArg (fun x => x.2.1) hO)).trans hSrc)
      (((hR1 rEnd).trans (congrArg (fun x => x.2.2) hO)).trans hEnd)
      hVD.toValid hVS.toValid hAt1.2.2.2.2.2
  have hPres : ∀ r ∈ [Reg.sp, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      s2.mach.data.regs.get r = s1.mach.data.regs.get r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; apply hRLp
    · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hDR with rfl|rfl
      <;> decide
    · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hSR with rfl|rfl|rfl|rfl <;> decide
    · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hT1 with rfl|rfl|rfl|rfl <;> decide
    · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hT2 with rfl|rfl|rfl|rfl <;> decide
  let outW : Nat → BitVec 32 := fun i => if i < 10 then sW i + dW i else dW i
  rcases hAt1.1 with ⟨_, hB1⟩
  refine ⟨s2, outW, ⟨⟨_, hB1.trans hBLp⟩, hLLp.trans hAt1.2.1, hPc2,
    (hPres .sp (by simp)).trans hAt1.2.2.2.1, ?_, hM2⟩,
    by rw [feVal_congr outW (fun i => sW i + dW i) (fun i hi => by dsimp only [outW]; simp [hi]),
           (feVal_add_limbs sW dW hBS hBD hSum).2, Nat.add_comm],
    fun i hi => by dsimp only [outW]; simp only [hi, ↓reduceIte]
                   exact (feVal_add_limbs sW dW hBS hBD hSum).1 i hi⟩
  apply CurveCal12.ext
  · rcases hDR with rfl | rfl
    · exact hD2
    · rcases hSR with rfl | rfl | rfl | rfl
      · exact hS2
      · exact absurd rfl hNe.2.2.2.2.2.1
      · exact (hRLp .s0 (by decide) (by decide) (by rcases hT1 with rfl|rfl|rfl|rfl <;> decide)
          (by rcases hT2 with rfl|rfl|rfl|rfl
            <;> decide)).trans (congrArg CurveCal12.s0 hAt1.2.2.2.2.1)
      · exact (hRLp .s0 (by decide) (by decide) (by rcases hT1 with rfl|rfl|rfl|rfl <;> decide)
          (by rcases hT2 with rfl|rfl|rfl|rfl
            <;> decide)).trans (congrArg CurveCal12.s0 hAt1.2.2.2.2.1)
  · rcases hDR with rfl | rfl
    · rcases hSR with rfl | rfl | rfl | rfl
      · exact absurd rfl hNe.2.2.2.2.2.1
      · exact hS2
      · exact (hRLp .s1 (by decide) (by decide) (by rcases hT1 with rfl|rfl|rfl|rfl <;> decide)
          (by rcases hT2 with rfl|rfl|rfl|rfl
            <;> decide)).trans (congrArg CurveCal12.s1 hAt1.2.2.2.2.1)
      · exact (hRLp .s1 (by decide) (by decide) (by rcases hT1 with rfl|rfl|rfl|rfl <;> decide)
          (by rcases hT2 with rfl|rfl|rfl|rfl
            <;> decide)).trans (congrArg CurveCal12.s1 hAt1.2.2.2.2.1)
    · exact hD2
  · exact (hPres .s2 (by simp)).trans (congrArg CurveCal12.s2 hAt1.2.2.2.2.1)
  · exact (hPres .s3 (by simp)).trans (congrArg CurveCal12.s3 hAt1.2.2.2.2.1)
  · exact (hPres .s4 (by simp)).trans (congrArg CurveCal12.s4 hAt1.2.2.2.2.1)
  · exact (hPres .s5 (by simp)).trans (congrArg CurveCal12.s5 hAt1.2.2.2.2.1)
  · exact (hPres .s6 (by simp)).trans (congrArg CurveCal12.s6 hAt1.2.2.2.2.1)
  · exact (hPres .s7 (by simp)).trans (congrArg CurveCal12.s7 hAt1.2.2.2.2.1)
  · exact (hPres .s8 (by simp)).trans (congrArg CurveCal12.s8 hAt1.2.2.2.2.1)
  · exact (hPres .s9 (by simp)).trans (congrArg CurveCal12.s9 hAt1.2.2.2.2.1)
  · exact (hPres .s10 (by simp)).trans (congrArg CurveCal12.s10 hAt1.2.2.2.2.1)
  · exact (hPres .s11 (by simp)).trans (congrArg CurveCal12.s11 hAt1.2.2.2.2.1)

theorem stepMemset0 {env : MmioEnv 32} (so : SmallOrderContracts env)
    {st0 s : MmioState 32} {spCal pD pc0 : BitVec 32} {calWords : Nat}
    {cW dInit : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e : BitVec 32) (c1 : CurveCal12)
    (hLe : so.memsetStack ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVD : WordNoWrap pD 10) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pD 10 dInit).asSep ⋆ fr) (hA0e : a0e = pD)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      0x6001_3dfc#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, 0#32, 40#32)) :
    ∃ (s' : MmioState 32) (cW' dW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pD 10 dW').asSep ⋆ fr) ∧
      feVal dW' = 0 ∧ Fe2625Bnd (2 ^ 26) dW' := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ 0x6001_3dfc#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw so.hMemsetPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot2] at hM1
  obtain ⟨_, s2, tW', dW', hB2, hL2, hPc2, hSp2, hC2, hM2, hZ⟩ :=
    so.memsetZero40 s1 ((CryptoRegionV2.word spCal (calWords - so.memsetStack) cW).asSep ⋆ fr)
      _ pD _ dInit raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      ((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO))
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVD hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - so.memsetStack then cW i else tW' (i - (calWords - so.memsetStack))
  refine ⟨s2, cW', dW', ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩,
    by rw [feVal_congr dW' (fun _ => 0#32) hZ]; decide,
    fun i hi => by rw [hZ i hi]; decide⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot2]; exact hM2

theorem stepAsProj {env : MmioEnv 32} (so : SmallOrderContracts env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 xW yW zW tW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : so.asProjStack ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVO : ProjPointValid pO) (hVI : ExtPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ProjPointRegion pO o0 o1 o2 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr)
    (hBX : Fe2625Bnd (2 ^ 27) xW) (hBY : Fe2625Bnd (2 ^ 27) yW)
    (hBZ : Fe2625Bnd (2 ^ 27) zW) (hBT : Fe2625Bnd (2 ^ 27) tW)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      0x6001_0db8#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' pxW pyW pzW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ProjPointRegion pO pxW pyW pzW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr) ∧
      feVal pxW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal pyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal pzW % p25519 = feMul (feVal zW) (feVal tW) ∧
      Fe2625Bnd (2 ^ 26) pxW ∧ Fe2625Bnd (2 ^ 26) pyW ∧ Fe2625Bnd (2 ^ 26) pzW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ 0x6001_0db8#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw so.hAsProjPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', pxW, pyW, pzW, hB2, hL2, hPc2, hSp2, hC2, hM2, hx, hy, hz, hbx, hby, hbz⟩ :=
    so.completedAsProj s1 ((CryptoRegionV2.word spCal (calWords - so.asProjStack) cW).asSep ⋆ fr)
      _ pO pIn _ o0 o1 o2 xW yW zW tW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVO hVI hBX hBY hBZ hBT hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - so.asProjStack then cW i else tW' (i - (calWords - so.asProjStack))
  refine ⟨s2, cW', pxW, pyW, pzW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hx, hy, hz, hbx, hby, hbz⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

theorem stepAsExt {env : MmioEnv 32} (so : SmallOrderContracts env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : so.asExtStack ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVI : ExtPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr)
    (hBX : Fe2625Bnd (2 ^ 27) xW) (hBY : Fe2625Bnd (2 ^ 27) yW)
    (hBZ : Fe2625Bnd (2 ^ 27) zW) (hBT : Fe2625Bnd (2 ^ 27) tW)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      0x6001_0f6a#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' exW eyW ezW etW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO exW eyW ezW etW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr) ∧
      feVal exW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal eyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal ezW % p25519 = feMul (feVal zW) (feVal tW) ∧
      feVal etW % p25519 = feMul (feVal xW) (feVal yW) ∧
      Fe2625Bnd (2 ^ 26) exW ∧ Fe2625Bnd (2 ^ 26) eyW ∧
      Fe2625Bnd (2 ^ 26) ezW ∧ Fe2625Bnd (2 ^ 26) etW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ 0x6001_0f6a#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw so.hAsExtPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', ex, ey, ez, et, hB2, hL2, hPc2, hSp2, hC2, hM2, hx, hy, hz, ht,
          hbx, hby, hbz, hbt⟩ :=
    so.completedAsExt s1 ((CryptoRegionV2.word spCal (calWords - so.asExtStack) cW).asSep ⋆ fr)
      _ pO pIn _ o0 o1 o2 o3 xW yW zW tW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVO hVI hBX hBY hBZ hBT hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - so.asExtStack then cW i else tW' (i - (calWords - so.asExtStack))
  refine ⟨s2, cW', ex, ey, ez, et, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hx, hy, hz, ht, hbx, hby, hbz, hbt⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

theorem stepCtEq {env : MmioEnv 32} (so : SmallOrderContracts env)
    {st0 s : MmioState 32} {spCal pA pB pc0 : BitVec 32} {calWords : Nat}
    {cW aW bW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : so.ctEqStack ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVA : WordNoWrap pA 10) (hVB : WordNoWrap pB 10)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hBA : Fe2625Bnd (2 ^ 26) aW) (hBB : Fe2625Bnd (2 ^ 26) bW)
    (hA0e : a0e = pA) (hA1e : a1e = pB)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      0x6000_f0ac#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      (s'.mach.data.regs.get .a0 = 0#32 ∨ s'.mach.data.regs.get .a0 = 1#32) ∧
      (s'.mach.data.regs.get .a0 = 1#32 ↔ feVal aW % p25519 = feVal bW % p25519) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ 0x6000_f0ac#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw so.hCtEqPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', hB2, hL2, hPc2, hSp2, hC2, hM2, hBool, hIff⟩ :=
    so.feCtEq s1 ((CryptoRegionV2.word spCal (calWords - so.ctEqStack) cW).asSep ⋆ fr)
      _ pA pB _ aW bW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVA hVB hBA hBB hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - so.ctEqStack then cW i else tW' (i - (calWords - so.ctEqStack))
  refine ⟨s2, cW', ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hBool, hIff⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

/-- Direct ZERO-assumption `subtle::black_box` (`0x6000_df28`, 5 steps) combinator! -/
theorem stepBlackBox {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pc0 : BitVec 32} {calWords : Nat}
    {cW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e : BitVec 32) (c1 : CurveCal12)
    (hLe : 4 ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆ fr)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval))
      0x6000_df28#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e)) :
    ∃ (s' : MmioState 32) (cW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆ fr) ∧
      s'.mach.data.regs.get .a0 = (a0e.setWidth 8).zeroExtend 32 := by
  have hBB : boot0FetchDecode 0x6000_df34#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ 0x6000_df28#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw (by decide : 0 < 4) (calW := cW) hLe hVC
  let sp4 := spCal + BitVec.ofNat 32 (4 * (calWords - 4))
  obtain ⟨bs0, hBs⟩ := wordRegionV2_exists_byte sp4 4 (fun i => cW (calWords - 4 + i))
  have hM1' : s1.mach.data.dmem =⋆ (CryptoRegionV2.byte sp4 16 bs0).asSep ⋆
      ((CryptoRegionV2.word spCal (calWords - 4) cW).asSep ⋆ fr) := by
    rw [hSpEq, hBs, Std.ExtHashMap.sep_assoc,
        Std.ExtHashMap.sep_comm (CryptoRegionV2.word spCal (calWords - 4) cW).asSep,
        Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm fr] at hM1; exact hM1
  let m0 : CryptoMemV2 := ⟨.byte sp4 16 bs0, .empty, .empty, .empty, .empty, .empty⟩
  let r0 :=
    mkCryptoRegsV2 s1.mach.data.regs [(.sp, .ptr 0 sp4 16#32), (.a0, .val a0e), (.ra, .val raC)]
  let sumB (cs : CryptoSymStateV2) := match cs with
    | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
      (pc, (regs.get .sp).eval, (regs.get .ra).eval, (regs.get .a0).eval, cal12OfSym regs,
       (r0.base, r0.size, match r0 with | .byte _ _ _ => true | _ => false), r1, r2, r3, r4, r5)
  obtain ⟨⟨_, _, ⟨r0b, r1b, r2b, r3b, r4b, r5b⟩⟩, s2, hB2, hL2, ⟨hPc2, hR2, hM2⟩, hCk⟩ :=
    cryptoSymRunV2_checkpoint env 4 ⟨0x6000_df28#32, r0, m0⟩ _ s1 sumB
      (0x6000_df34#32, sp4 + 16#32, raC, (a0e.setWidth 8).zeroExtend 32,
        cal12OfRf s1.mach.data.regs,
       (sp4, 16, true), .empty, .empty, .empty, .empty, .empty)
      ⟨hPc1, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by simp, hSp1.trans hSpT.symm, rfl⟩
        · exact ⟨by simp, (hR1 .a0).trans (congrArg Prod.snd hO), trivial⟩
        · exact ⟨by simp, (hR1 .ra).trans (congrArg Prod.fst hO), trivial⟩,
        cryptoMemV2_mk1_matches (Nat.le_of_lt hVT.2) hM1'⟩ rfl
  dsimp only [sumB] at hCk
  cases r0b with
  | empty | word _ _ _ | wordTree _ _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.2.2.2.2.2.1.2.2) hCk; cases hBad
  | byte bB nB bs1 =>
    have hbB : bB = sp4 := congrArg (fun x => x.2.2.2.2.2.1.1) hCk
    have hnB : nB = 16 := congrArg (fun x => x.2.2.2.2.2.1.2.1) hCk
    subst bB; subst hnB
    have h1 : r1b = .empty := congrArg (fun x => x.2.2.2.2.2.2.1) hCk
    have h2 : r2b = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk
    have h3 : r3b = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk
    have h4 : r4b = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCk
    have h5 : r5b = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hCk
    have hPcB : _ = 0x6000_df34#32 := congrArg Prod.fst hCk
    have hSpB : _ = sp4 + 16#32 := congrArg (fun x => x.2.1) hCk
    have hRaB : _ = raC := congrArg (fun x => x.2.2.1) hCk
    have hA0B : _ = (a0e.setWidth 8).zeroExtend 32 := congrArg (fun x => x.2.2.2.1) hCk
    have hCalB : _ = cal12OfRf s1.mach.data.regs := congrArg (fun x => x.2.2.2.2.1) hCk
    dsimp only [sumB] at hPcB hSpB hRaB hA0B hCalB
    rw [h1, h2, h3, h4, h5] at hM2
    obtain ⟨s3, hRet, hL3, hPc3, hR3, hD3⟩ := boot0Step_ret env
      (hPc2.trans (congrArg pc64 hPcB)) ((hR2 .ra).1.trans hRaB) hAl hBB
    obtain ⟨tW', hW4⟩ := byte16_to_word4 sp4 bs1
    let cW' : Nat → BitVec 32 :=
      fun i => if i < calWords - 4 then cW i else tW' (i - (calWords - 4))
    refine ⟨s3, cW', ⟨⟨_, hB1.trans (hB2.trans (.step hRet (.refl (cfg := bao1xCfg) s3)))⟩,
      by rw [hL3, hL2, hL1], hPc3,
      by rw [hR3, (hR2 .sp).1, hSpB]; exact hSpT,
      by rw [hR3, (cal12_of_agrees hR2).trans hCalB]; exact hC1,
      by rw [hD3, ← glue_top_stack cW tW' hLe (by have := hVC.2; omega)]
         have hS := (cryptoMemV2_mk1_unmatch hM2).2; rw [hW4] at hS
         rw [Std.ExtHashMap.sep_assoc,
             Std.ExtHashMap.sep_comm (CryptoRegionV2.word spCal (calWords - 4) cW).asSep,
             Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm fr]; exact hS⟩,
      by rw [hR3]; exact (hR2 .a0).1.trans hA0B⟩

/-! ## 3. `EdwardsPoint::as_projective_niels` (`0x6001_1180`, 61 insns) -/

private theorem chk_niels_all :
    boot0CheckTrace (add10Body 0x6001_11aa#32 .s0 .a1 .a2 .a3) ∧
    boot0FetchDecode (0x6001_11aa#32 + 12#32) = some (4, ⟨.BNE .s0 .a0 (.int64 (-12))⟩) ∧
    boot0FetchDecode 0x6001_1230#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private noncomputable def roD2W : Nat → BitVec 32 :=
  fun i => boot0U32At (RODATA_EDWARDS_D2_OFF + 4 * i)
private theorem hD2Eq : (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep =
    (CryptoRegionV2.word 0x6001_6858#32 10 roD2W).asSep := rodata_d2_eq_word
private theorem hD2Bnd : Fe2625Bnd (2 ^ 26) roD2W := rodata_d2_bnd
private theorem hD2Val : feVal roD2W = ed2D := rodata_d2_val

/-- Universal machine-code proof of `EdwardsPoint::as_projective_niels` (`0x6001_1180`, 61 insns):
computes `(Y+X, Y-X, Z, 2*d*T) mod p25519` using certified `.rodata` `EDWARDS_D2`,
`bao1xBoot0_fe2625_mul_mod_p25519`, and `CurveBaseContracts` (discharged in `CurveClosed`). -/
theorem bao1xBoot0_ed_as_projective_niels_correct (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (calWords : Nat)
    (hCal : cb.memcpyStack ≤ calWords ∧ cb.subStack ≤ calWords ∧ 224 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut pIn : BitVec 32) (calW stkW : Nat → BitVec 32)
    (o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_AS_PROJ_NIELS)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 28)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 28)
    (hVOut : ExtPointValid pOut) (hVIn : ExtPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 28 stkW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    let N := extToProjNiels P
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' ypxW ymxW zOutW t2dW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 28)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 28 stkW').asSep ⋆
        ExtPointRegion pOut ypxW ymxW zOutW t2dW ⋆ ExtPointRegion pIn xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) ∧
      feVal ypxW % p25519 = N.YpX ∧ feVal ymxW % p25519 = N.YmX ∧
      feVal zOutW % p25519 = N.Z ∧ feVal t2dW % p25519 = N.T2d ∧
      Fe2625Bnd (2 ^ 27) ypxW ∧ Fe2625Bnd (2 ^ 26) ymxW ∧
      Fe2625Bnd (2 ^ 26) zOutW ∧ Fe2625Bnd (2 ^ 26) t2dW := by
  intro P N
  obtain ⟨hcLp, hcBne, hcRet⟩ := chk_niels_all
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  let c0 := cal12OfRf st.mach.data.regs
  have hSpF : (spF + 92#32) + 20#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 28)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (92#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 (4 * 28) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  let rC w := (CryptoRegionV2.word spCal calWords w).asSep
  let rPad := (CryptoRegionV2.word spF 3 stkW).asSep
  let rS (o : Nat) w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rO (o : Nat) w := (CryptoRegionV2.word (pOut + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rI (o : Nat) w := (CryptoRegionV2.word (pIn + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rD2 := (CryptoRegionV2.word 0x6001_6858#32 10 roD2W).asSep
  let stk3 := fun i => stkW (3 + i); let stk13 := fun i => stkW (13 + i)
  have hSplitStk : (CryptoRegionV2.word spF 28 stkW).asSep =
      rPad ⋆ rS 3 stk3 ⋆ rS 13 stk13 ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 23)) 5 (fun i => stkW (23 + i))).asSep := by
    dsimp only [rPad, rS, stk3, stk13]
    rw [wordRegionV2_split_at spF 3 25 stkW (by decide),
        wordRegionV2_split_at (spF + BitVec.ofNat 32 (4 * 3)) 10 15 (fun i => stkW (3 + i))
          (by decide),
        wordRegionV2_split_at (spF + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 10)) 10 5
          (fun i => stkW (3 + (10 + i))) (by decide)]
    rw [show spF + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 10) =
      spF + BitVec.ofNat 32 (4 * 13) by
          rw [BitVec.add_assoc]; rfl,
        show spF + BitVec.ofNat 32 (4 * 13) + BitVec.ofNat 32 (4 * 10) =
          spF + BitVec.ofNat 32 (4 * 23) by
          rw [BitVec.add_assoc]; rfl,
        show (fun i => stkW (3 + (10 + i))) = fun i => stkW (13 + i) from
          funext fun i => by congr 1; omega,
        show (fun i => stkW (3 + (10 + (10 + i)))) = fun i => stkW (23 + i) from
          funext fun i => by congr 1; omega]; ac_rfl
  have hVSl : ∀ o m (_w : Nat → BitVec 32), 0 < m → o + m ≤ 28 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m _ hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVO : ∀ o (_w : Nat → BitVec 32), o + 10 ≤ 40 →
      WordNoWrap (pOut + BitVec.ofNat 32 (4 * o)) 10 := fun o _ h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVOut (by decide) h
  have hVI : ∀ o (_w : Nat → BitVec 32), o + 10 ≤ 40 →
      WordNoWrap (pIn + BitVec.ofNat 32 (4 * o)) 10 := fun o _ h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVIn (by decide) h
  have hExtO : ∀ a b c d, ExtPointRegion pOut a b c d = rO 0 a ⋆ rO 10 b ⋆ rO 20 c ⋆ rO 30 d := by
    intro a b c d; unfold ExtPointRegion; dsimp only [rO]
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hExtI : ExtPointRegion pIn xW yW zW tW = rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW := by
    unfold ExtPointRegion; dsimp only [rI]
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  let fr0 := rC calW ⋆ rPad ⋆ rS 3 stk3 ⋆ rS 13 stk13 ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆
    rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ rD2 ⋆ frame
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 23)) 5 (fun i => stkW (23 + i))).asSep ⋆
        fr0 := by
    rw [hSplitStk, hExtO, hExtI, hD2Eq] at hMem
    dsimp only [fr0, rC, rD2]; refine Eq.mp (congrFun ?_ _) hMem; ac_rfl
  let c0P : CurveCal12 :=
    { c0 with s0 := (spF + 92#32) + (-80 : Int64).toBitVec.setWidth 32,
              s1 := 0#32 + pIn, s2 := pIn + 40#32, s3 := 0#32 + pOut }
  obtain ⟨st1, _, svW, hAt1, hR1, hO1, hsv0, hsv1, hsv2, hsv3, hsv4⟩ :=
    enterSave5Run fr0 15
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      0x6001_3df4#32 ((spF + 92#32) + (-92 : Int64).toBitVec.setWidth 32) c0P
      (0x6001_11a6#32,
        (spF + 92#32) + (-80 : Int64).toBitVec.setWidth 32, 0#32 + (pIn + 40#32), 40#32)
      hPc (hSp.trans hSpF.symm) hA0 hA1 hRa (hVSl 23 5 stkW (by decide) (by decide)) hM0
      (by rw [BitVec.add_assoc]; simp) rfl
  let rSv := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 23)) 5 svW).asSep
  let c1 : CurveCal12 := { c0 with s0 := spF + 12#32, s1 := pIn, s2 := pIn + 40#32, s3 := pOut }
  have hAt1' : CurveAt env st st1 0x6001_3df4#32 spF c1 (rSv ⋆ fr0) := hAt1.updCal (by
    dsimp only [c0P, c1, c0]
    exact CurveCal12.ext (by rw [BitVec.add_assoc]; rfl) (BitVec.zero_add pIn) rfl
      (BitVec.zero_add pOut) rfl rfl rfl rfl rfl rfl rfl rfl)
  -- Call 1: memcpy(spF+12, pIn+40, 40) -> S0 := Y
  obtain ⟨_, hVTM1, hSpTM1, hSpEqM1⟩ := carve_top_stack_nw cb.hMemcpyPos (calW := calW) hCal.1 hVCal
  let frM1 := rSv ⋆ rPad ⋆ rS 13 stk13 ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆
    rI 0 xW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ rD2 ⋆ frame
  have hM1' : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - cb.memcpyStack)))
        cb.memcpyStack (fun i => calW (calWords - cb.memcpyStack + i))).asSep ⋆
      rS 3 stk3 ⋆ rI 10 yW ⋆
      ((CryptoRegionV2.word spCal (calWords - cb.memcpyStack) calW).asSep ⋆ frM1) := by
    have hM := hAt1'.2.2.2.2.2; dsimp only [fr0, frM1] at hM ⊢
    have hM' : st1.mach.data.dmem =⋆ rC calW ⋆ rS 3 stk3 ⋆ rI 10 yW ⋆ frM1 := by
      dsimp only [frM1]; refine Eq.mp (congrFun ?_ _) hM; ac_rfl
    dsimp only [rC] at hM'; rw [hSpEqM1, sep_rot3] at hM'; exact hM'
  obtain ⟨_, st2, tW1, s0W1, hB1, hL1, hPc2, hSp2, hC2', hM2', hs0Eq1⟩ :=
    cb.memcpy40 st1 ((CryptoRegionV2.word spCal (calWords - cb.memcpyStack) calW).asSep ⋆ frM1)
      _ (spF + BitVec.ofNat 32 (4 * 3)) (pIn + BitVec.ofNat 32 (4 * 10)) _ stk3 yW 0x6001_11a6#32
      hAt1'.2.2.1 (hAt1'.2.2.2.1.trans hSpTM1.symm)
      (by rw [(hR1 .a0).trans (congrArg (fun x => x.2.1) hO1), BitVec.add_assoc]; rfl)
      (by simpa using (hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO1))
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO1))
      ((hR1 .ra).trans (congrArg Prod.fst hO1)) (by decide)
      hVTM1 (hVSl 3 10 stkW (by decide) (by decide)) (hVI 10 yW (by decide)) hM1'
  let cW1 : Nat → BitVec 32 := fun i =>
    if i < calWords - cb.memcpyStack then calW i else tW1 (i - (calWords - cb.memcpyStack))
  have hAt2 : CurveAt env st st2 0x6001_11a6#32 spF c1 (rC cW1 ⋆ rS 3 s0W1 ⋆ rI 10 yW ⋆ frM1) := by
    rcases hAt1'.1 with ⟨_, hB0⟩
    refine ⟨⟨_, hB0.trans hB1⟩, hL1.trans hAt1'.2.1, hPc2, hSp2.trans hSpTM1,
      (cal12_eq_of_curveCalleeRegs hC2').trans hAt1'.2.2.2.2.1, ?_⟩
    dsimp only [rC, rS, rI]
    rw [← glue_top_stack calW tW1 hCal.1 (by have := hVCal.2; omega), sep_rot3]
    exact hM2'
  -- Loop 1 + Calls 2..7
  obtain ⟨st3, ypxW, hAt3, hYpXVal, hYpXBnd⟩ :=
    stepAdd10 (rC cW1 ⋆ rPad ⋆ rS 13 stk13 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆
      rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ rD2 ⋆ frame) 2
    0x6001_11aa#32 .s0 .a1 .a0 .a2 .a3 (spF + 12#32) (0#32 + pIn) (spF + 52#32) c1
    (by decide) hcLp hcBne (by decide) rfl (by decide)
    (hVSl 3 10 s0W1 (by decide) (by decide)) (hVI 0 xW (by decide)) hAt2
    (by dsimp only [frM1, rC, rS, rO, rI, rPad, rD2, rSv]; ac_rfl)
    (fun i hi => by rw [hs0Eq1 i hi]; exact hBY i hi) hBX (by decide)
    rfl (by simp) (by rw [BitVec.add_assoc spF]; rfl) rfl
  let c2 : CurveCal12 := { c1 with s0 := spF + BitVec.ofNat 32 (4 * 3) + 40#32 }
  obtain ⟨st4, cW2, s1W1, hAt4, hs1Eq1⟩ :=
    stepMemcpyRun cb (rPad ⋆ rS 3 ypxW ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆
      rI 20 zW ⋆ rI 30 tW ⋆ rD2 ⋆ frame) 5
    0x6001_11ca#32 (spF + 52#32) (0#32 + (pIn + 40#32)) c2 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVSl 13 10 stk13 (by decide) (by decide)) (hVI 10 yW (by decide)) (by decide) hAt3
    (by dsimp only [rC, rS, rO, rI, rPad, rD2, rSv]; ac_rfl) rfl (by simp) rfl
  obtain ⟨st5, cW3, ymxW, hAt5, hYmXMod, hYmXBnd⟩ :=
    stepSubRun cb (rPad ⋆ rS 3 ypxW ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 10 yW ⋆
      rI 20 zW ⋆ rI 30 tW ⋆ rD2 ⋆ frame) 4
    0x6001_11d6#32 (spF + 52#32) (0#32 + pIn) c2 hCal.2.1 ⟨hVCal.1, hVCal.2⟩
    (hVSl 13 10 s1W1 (by decide) (by decide)) (hVI 0 xW (by decide)) (by decide) hAt4
    (by dsimp only [rC, rS, rO, rI, rPad, rD2, rSv]; ac_rfl)
    (fun i hi => by rw [hs1Eq1 i hi]; exact Nat.lt_trans (hBY i hi) (by decide))
    (fun i hi => Nat.lt_trans (hBX i hi) (by decide)) rfl (by simp) rfl
  obtain ⟨st6, cW4, zOutW, hAt6, hzEq⟩ :=
    stepMemcpyRun cb (rPad ⋆ rS 3 ypxW ⋆ rS 13 ymxW ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 30 o3 ⋆
      rI 0 xW ⋆ rI 10 yW ⋆ rI 30 tW ⋆ rD2 ⋆ frame) 5
    0x6001_11ea#32 (pOut + 80#32) (pIn + 80#32) c2 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVO 20 o2 (by decide)) (hVI 20 zW (by decide)) (by decide) hAt5
    (by dsimp only [rC, rS, rO, rI, rPad, rD2, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨st7, cW5, t2dW, hAt7, hT2dMod, hT2dBnd⟩ :=
    stepMulRun (rPad ⋆ rS 3 ypxW ⋆ rS 13 ymxW ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 zOutW ⋆ rI 0 xW ⋆
      rI 10 yW ⋆ rI 20 zW ⋆ frame) 6
    0x6001_1202#32 (pOut + 120#32) (pIn + 120#32) 0x6001_6858#32 c2 hCal.2.2 ⟨hVCal.1, hVCal.2⟩
    (hVO 30 o3 (by decide)) (hVI 30 tW (by decide)) ⟨by decide, by decide⟩ (by decide) hAt6
    (by dsimp only [rC, rS, rO, rI, rPad, rD2, rSv]; ac_rfl)
    (fun i hi => Nat.lt_trans (hBT i hi) (by decide))
    (fun i hi => Nat.lt_trans (hD2Bnd i hi) (by decide)) rfl rfl rfl rfl
  obtain ⟨st8, cW6, ypxOutW, hAt8, hYpxEq⟩ :=
    stepMemcpyRun cb (rPad ⋆ rS 13 ymxW ⋆ rSv ⋆ rO 10 o1 ⋆ rO 20 zOutW ⋆ rO 30 t2dW ⋆ rI 0 xW ⋆
      rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ rD2 ⋆ frame) 5
    0x6001_1212#32 (0#32 + pOut) (spF + 12#32) c2 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVO 0 o0 (by decide)) (hVSl 3 10 ypxW (by decide) (by decide)) (by decide) hAt7
    (by dsimp only [rC, rS, rO, rI, rPad, rD2, rSv]; ac_rfl) (by simp) rfl rfl
  obtain ⟨st9, cW7, ymxOutW, hAt9, hYmxEq⟩ :=
    stepMemcpyRun cb (rPad ⋆ rS 3 ypxW ⋆ rSv ⋆ rO 0 ypxOutW ⋆ rO 20 zOutW ⋆ rO 30 t2dW ⋆ rI 0 xW ⋆
      rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ rD2 ⋆ frame) 5
    0x6001_1224#32 (pOut + 40#32) (spF + 52#32) c2 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVO 10 o1 (by decide)) (hVSl 13 10 ymxW (by decide) (by decide)) (by decide) hAt8
    (by dsimp only [rC, rS, rO, rI, rPad, rD2, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨kF, stF, hBF, hLF, hPcF, hSpOut, _, hCalF, hMemF⟩ :=
    exitSave5Run (rC cW7 ⋆ rPad ⋆ rS 3 ypxW ⋆ rS 13 ymxW ⋆ rO 0 ypxOutW ⋆ rO 10 ymxOutW ⋆
      rO 20 zOutW ⋆ rO 30 t2dW ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ rD2 ⋆ frame)
      6 0x6001_1230#32 st9.mach.data.regs.X10 hcRet hRaAl
      (hVSl 23 5 svW (by decide) (by decide)) hAt9
      (by dsimp only [rC, rS, rO, rI, rPad, rD2, rSv]; ac_rfl)
      hsv0 hsv1 hsv2 hsv3 hsv4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [BitVec.add_assoc]; simp) rfl
  obtain ⟨wA, hwA⟩ := glue2 (b := spF) (n1 := 3) (n2 := 10) stkW ypxW (by decide)
  obtain ⟨wB, hwB⟩ := glue2 (b := spF) (n1 := 13) (n2 := 10) wA ymxW (by decide)
  obtain ⟨stkW', hwC⟩ := glue2 (b := spF) (n1 := 23) (n2 := 5) wB svW (by decide)
  refine ⟨kF, stF, cW7, stkW', ypxOutW, ymxOutW, zOutW, t2dW, hBF, hLF, hPcF, hSpOut.trans hSpF,
    hCalF, ?_,
    by rw [feVal_congr ypxOutW ypxW hYpxEq, hYpXVal, feVal_congr s0W1 yW hs0Eq1]; rfl,
    by rw [feVal_congr ymxOutW ymxW hYmxEq, hYmXMod, feVal_congr s1W1 yW hs1Eq1]; rfl,
    by rw [feVal_congr zOutW zW hzEq]; rfl,
    by rw [hT2dMod, hD2Val]
       change (feVal tW * ed2D) % p25519 = (ed2D * feVal tW) % p25519; rw [Nat.mul_comm],
    fun i hi => by rw [hYpxEq i hi]; exact hYpXBnd i hi,
    fun i hi => by rw [hYmxEq i hi]; exact hYmXBnd i hi,
    fun i hi => by rw [hzEq i hi]; exact hBZ i hi, hT2dBnd⟩
  rw [← hwC, ← hwB, ← hwA, hExtO, hExtI, hD2Eq]
  dsimp only [rC, rPad, rS, rO, rI, rD2, rSv] at hMemF ⊢
  refine Eq.mp (congrFun ?_ _) hMemF; ac_rfl

/-! ## 4. `ProjectivePoint::double` (`0x6001_0e04`, 120 insns, via `CurveBaseContracts`) -/

private theorem chk_dbl_all :
    boot0CheckTrace (add10Body 0x6001_0e9a#32 .s0 .s1 .a1 .a2) ∧
    boot0FetchDecode (0x6001_0e9a#32 + 12#32) = some (4, ⟨.BNE .s0 .a0 (.int64 (-12))⟩) ∧
    boot0CheckTrace (add10Body 0x6001_0ed8#32 .s0 .a0 .a2 .a3) ∧
    boot0FetchDecode (0x6001_0ed8#32 + 12#32) = some (4, ⟨.BNE .s0 .a1 (.int64 (-12))⟩) ∧
    boot0FetchDecode 0x6001_0f68#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-- Universal machine-code proof of `ProjectivePoint::double` (`0x6001_0e04`, 120 insns):
directly composes `bao1xBoot0_fe2625_square_internal_correct` ×4 +
`bao1xBoot0_fe2625_reduce63_mod_p25519` ×4 (parameterized over `CurveBaseContracts`, discharged
with zero assumptions in `Boot0Ed25519CurveClosed.lean`). -/
theorem bao1xBoot0_proj_double_correct (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (calWords : Nat)
    (hCal : cb.memcpyStack ≤ calWords ∧ cb.subStack ≤ calWords ∧ 68 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut pIn : BitVec 32) (calW stkW : Nat → BitVec 32)
    (o0 o1 o2 o3 xW yW zW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_PROJ_DOUBLE)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 88)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 88)
    (hVOut : ExtPointValid pOut) (hVIn : ProjPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 88 stkW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ProjPointRegion pIn xW yW zW ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, 0⟩
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 88)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 88 stkW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ProjPointRegion pIn xW yW zW ⋆ frame) ∧
      let C : CurveCompletedPoint := ⟨feVal cxW, feVal cyW, feVal czW, feVal ctW⟩
      let D := edPointDouble P
      feMul C.X C.T = feMul (p25519 - 1) D.X ∧ feMul C.Y C.Z = feMul (p25519 - 1) D.Y ∧
      feMul C.Z C.T = feMul (p25519 - 1) D.Z ∧ feMul C.X C.Y = feMul (p25519 - 1) D.T ∧
      C.toExtended.Equiv D ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  intro P
  obtain ⟨hcLp2, hcBn2, hcLp3, hcBn3, hcRet⟩ := chk_dbl_all
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  let c0 := cal12OfRf st.mach.data.regs; have h8 : 8 ≤ calWords := by omega
  have hSpF : (spF + 332#32) + 20#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 88)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (332#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 (4 * 88) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  let rC w := (CryptoRegionV2.word spCal calWords w).asSep
  let rPad2 := (CryptoRegionV2.word spF 2 stkW).asSep
  let rS (o : Nat) w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rTmp w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 62)) 20 w).asSep
  let rPad1 :=
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 82)) 1 (fun i => stkW (82 + i))).asSep
  let rO (o : Nat) w := (CryptoRegionV2.word (pOut + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rI (o : Nat) w := (CryptoRegionV2.word (pIn + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let stk2 := fun i => stkW (2 + i); let stk12 := fun i => stkW (12 + i)
  let stk22 := fun i => stkW (22 + i); let stk32 := fun i => stkW (32 + i)
  let stk42 := fun i => stkW (42 + i); let stk52 := fun i => stkW (52 + i)
  have hSplitStk : (CryptoRegionV2.word spF 88 stkW).asSep =
      rPad2 ⋆ rS 2 stk2 ⋆ rS 12 stk12 ⋆ rS 22 stk22 ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆ rS 52 stk52 ⋆
      rTmp (fun i => stkW (62 + i)) ⋆ rPad1 ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 83)) 5 (fun i => stkW (83 + i))).asSep := by
    dsimp only [rPad2, rS, rTmp, rPad1, stk2, stk12, stk22, stk32, stk42, stk52]
    have hS : ∀ (b : BitVec 32) (a n1 n2 : Nat), 4 * (n1 + n2) ≤ 2 ^ 32 →
        (CryptoRegionV2.word b (n1 + n2) (fun i => stkW (a + i))).asSep =
        (CryptoRegionV2.word b n1 (fun i => stkW (a + i))).asSep ⋆
        (CryptoRegionV2.word (b + BitVec.ofNat 32 (4 * n1)) n2
          (fun i => stkW ((a + n1) + i))).asSep :=
      fun b a n1 n2 hSz => by
        rw [wordRegionV2_split_at b n1 n2 (fun i => stkW (a + i)) hSz]
        congr 1; exact wordRegionV2_congr _ _ _ _ (fun i _ => by congr 1; omega)
    have h0 := hS spF 0 2 86 (by decide); simp only [Nat.zero_add] at h0
    have h1 := hS (spF + BitVec.ofNat 32 (4 * 2)) 2 10 76 (by decide)
    have h2 := hS (spF + BitVec.ofNat 32 (4 * 12)) 12 10 66 (by decide)
    have h3 := hS (spF + BitVec.ofNat 32 (4 * 22)) 22 10 56 (by decide)
    have h4 := hS (spF + BitVec.ofNat 32 (4 * 32)) 32 10 46 (by decide)
    have h5 := hS (spF + BitVec.ofNat 32 (4 * 42)) 42 10 36 (by decide)
    have h6 := hS (spF + BitVec.ofNat 32 (4 * 52)) 52 10 26 (by decide)
    have h7 := hS (spF + BitVec.ofNat 32 (4 * 62)) 62 20 6 (by decide)
    have h8s := hS (spF + BitVec.ofNat 32 (4 * 82)) 82 1 5 (by decide)
    rw [show spF + BitVec.ofNat 32 (4 * 2) + BitVec.ofNat 32 (4 * 10) =
      spF + BitVec.ofNat 32 (4 * 12) by rw [BitVec.add_assoc]; rfl] at h1
    rw [show spF + BitVec.ofNat 32 (4 * 12) + BitVec.ofNat 32 (4 * 10) =
      spF + BitVec.ofNat 32 (4 * 22) by rw [BitVec.add_assoc]; rfl] at h2
    rw [show spF + BitVec.ofNat 32 (4 * 22) + BitVec.ofNat 32 (4 * 10) =
      spF + BitVec.ofNat 32 (4 * 32) by rw [BitVec.add_assoc]; rfl] at h3
    rw [show spF + BitVec.ofNat 32 (4 * 32) + BitVec.ofNat 32 (4 * 10) =
      spF + BitVec.ofNat 32 (4 * 42) by rw [BitVec.add_assoc]; rfl] at h4
    rw [show spF + BitVec.ofNat 32 (4 * 42) + BitVec.ofNat 32 (4 * 10) =
      spF + BitVec.ofNat 32 (4 * 52) by rw [BitVec.add_assoc]; rfl] at h5
    rw [show spF + BitVec.ofNat 32 (4 * 52) + BitVec.ofNat 32 (4 * 10) =
      spF + BitVec.ofNat 32 (4 * 62) by rw [BitVec.add_assoc]; rfl] at h6
    rw [show spF + BitVec.ofNat 32 (4 * 62) + BitVec.ofNat 32 (4 * 20) =
      spF + BitVec.ofNat 32 (4 * 82) by rw [BitVec.add_assoc]; rfl] at h7
    rw [show spF + BitVec.ofNat 32 (4 * 82) + BitVec.ofNat 32 (4 * 1) =
      spF + BitVec.ofNat 32 (4 * 83) by rw [BitVec.add_assoc]; rfl] at h8s
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8s]; ac_rfl
  have hVSl : ∀ o m (_w : Nat → BitVec 32), 0 < m → o + m ≤ 88 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m _ hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVO : ∀ o (_w : Nat → BitVec 32), o + 10 ≤ 40 →
      WordNoWrap (pOut + BitVec.ofNat 32 (4 * o)) 10 := fun o _ h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVOut (by decide) h
  have hVI : ∀ o (_w : Nat → BitVec 32), o + 10 ≤ 30 →
      WordNoWrap (pIn + BitVec.ofNat 32 (4 * o)) 10 := fun o _ h =>
    wordNoWrap_offset (n := 30) (off := o) (m := 10) hVIn (by decide) h
  have hExtO : ∀ a b c d, ExtPointRegion pOut a b c d = rO 0 a ⋆ rO 10 b ⋆ rO 20 c ⋆ rO 30 d := by
    intro a b c d; unfold ExtPointRegion; dsimp only [rO]
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hProjI : ProjPointRegion pIn xW yW zW = rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW := by
    unfold ProjPointRegion; dsimp only [rI]
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  let fr0 := rC calW ⋆ rPad2 ⋆ rS 2 stk2 ⋆ rS 12 stk12 ⋆ rS 22 stk22 ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆
    rS 52 stk52 ⋆ rTmp (fun i => stkW (62 + i)) ⋆ rPad1 ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆
    rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 83)) 5 (fun i => stkW (83 + i))).asSep ⋆
        fr0 := by
    rw [hSplitStk, hExtO, hProjI] at hMem; dsimp only [fr0, rC]
    refine Eq.mp (congrFun ?_ _) hMem; ac_rfl
  let c0P : CurveCal12 := { c0 with s2 := 0#32 + pOut, s3 := 0#32 + pIn }
  obtain ⟨st1, _, svW, hAt1, hR1, hO1, hsv0, hsv1, hsv2, hsv3, hsv4⟩ :=
    enterSave5Run fr0 11
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      0x6001_05d2#32 ((spF + 332#32) + (-332 : Int64).toBitVec.setWidth 32) c0P
      (0x6001_0e28#32, (spF + 332#32) + (-84 : Int64).toBitVec.setWidth 32, pIn)
      hPc (hSp.trans hSpF.symm) hA0 hA1 hRa (hVSl 83 5 stkW (by decide) (by decide)) hM0
      (by rw [BitVec.add_assoc]; simp) rfl
  let rSv := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 83)) 5 svW).asSep
  let c1 : CurveCal12 := { c0 with s2 := pOut, s3 := pIn }
  have hAt1' : CurveAt env st st1 0x6001_05d2#32 spF c1 (rSv ⋆ fr0) :=
    hAt1.updCal (by
      dsimp only [c0P, c1, c0]
      exact CurveCal12.ext rfl rfl (BitVec.zero_add pOut) (BitVec.zero_add pIn)
        rfl rfl rfl rfl rfl rfl rfl rfl)
  -- Call 0: square_internal(spF+248, pIn+0) -> L_X
  obtain ⟨_, hVTS0, hSpTS0, hSpEqS0⟩ := carve_top_stack_nw (by decide : 0 < 68) (calW :=
    calW) hCal.2.2 hVCal
  have h272 : BitVec.ofNat 32 (4 * 68) = 272#32 := rfl; rw [h272] at hSpTS0
  let frS0 := rSv ⋆ rPad2 ⋆ rS 2 stk2 ⋆ rS 12 stk12 ⋆ rS 22 stk22 ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆
    rS 52 stk52 ⋆ rPad1 ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame
  have hMS0 : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 68))) 68
        (fun i => calW (calWords - 68 + i))).asSep ⋆ rTmp (fun i => stkW (62 + i)) ⋆ rI 0 xW ⋆
      ((CryptoRegionV2.word spCal (calWords - 68) calW).asSep ⋆ frS0) := by
    have hM := hAt1'.2.2.2.2.2; dsimp only [fr0, frS0] at hM ⊢
    have hM' : st1.mach.data.dmem =⋆ rC calW ⋆ rTmp (fun i => stkW (62 + i)) ⋆ rI 0 xW ⋆ frS0 := by
      dsimp only [frS0]; refine Eq.mp (congrFun ?_ _) hM; ac_rfl
    dsimp only [rC] at hM'; rw [hSpEqS0, sep_rot3] at hM'; exact hM'
  obtain ⟨st2, tW0, tmpW0, hB1, hL1, hPc2, hSp2, hC2', hM2', hXLo, hXHi, hXB63, hXMod⟩ :=
    bao1xBoot0_fe2625_square_internal_correct env st1
      ((CryptoRegionV2.word spCal (calWords - 68) calW).asSep ⋆ frS0) _
      (spF + BitVec.ofNat 32 (4 * 62)) (pIn + BitVec.ofNat 32 (4 * 0)) _
        (fun i => stkW (62 + i)) xW 0x6001_0e28#32
      hAt1'.2.2.1 (hAt1'.2.2.2.1.trans hSpTS0.symm)
      (by rw [(hR1 .a0).trans (congrArg (fun x => x.2.1) hO1), BitVec.add_assoc]; rfl)
      (by rw [(hR1 .a1).trans (congrArg (fun x => x.2.2) hO1)]; simp)
      ((hR1 .ra).trans (congrArg Prod.fst hO1)) (by decide)
      hVTS0.toValid (hVSl 62 20 stkW (by decide) (by decide)).toValid (hVI 0 xW (by decide)).toValid
      (fun i hi => Nat.lt_trans (hBX i hi) (by decide)) hMS0
  let cW1 : Nat → BitVec 32 :=
    fun i => if i < calWords - 68 then calW i else tW0 (i - (calWords - 68))
  have hAt2 : CurveAt env st st2 0x6001_0e28#32 spF c1 (rC cW1 ⋆ rTmp tmpW0 ⋆ rI 0 xW ⋆ frS0) := by
    rcases hAt1'.1 with ⟨_, hB0⟩
    refine ⟨⟨_, hB0.trans hB1⟩, hL1.trans hAt1'.2.1, hPc2, hSp2.trans hSpTS0,
      (cal12_eq_of_curveCalleeRegs hC2').trans hAt1'.2.2.2.2.1, ?_⟩
    dsimp only [rC, rTmp, rI]
    rw [← glue_top_stack calW tW0 hCal.2.2 (by have := hVCal.2; omega), sep_rot3]
    exact hM2'
  let c2 : CurveCal12 := { c1 with s0 := spF + 248#32, s1 := pIn + 40#32 }
  let c3 : CurveCal12 := { c2 with s0 := spF + 248#32 + 80#32 }
  let c4 : CurveCal12 := { c3 with s0 := spF + 168#32 }
  let c5 : CurveCal12 := { c4 with s0 := spF + 168#32 + 40#32, s1 := pIn + 40#32 + 40#32 }
  let c6 : CurveCal12 := { c5 with s0 := spF + 208#32 }
  let c7 : CurveCal12 := { c6 with s0 := spF + 208#32 + 40#32 }
  obtain ⟨st3, cW2, xxW, tmpW1, hAt3, hXXMod, hXXBnd⟩ :=
    stepRed (rPad2 ⋆ rS 12 stk12 ⋆ rS 22 stk22 ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆ rS 52 stk52 ⋆ rPad1 ⋆
      rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame) 4
    0x6001_0e34#32 (spF + 8#32) (spF + 248#32) c1 h8 ⟨hVCal.1, hVCal.2⟩
    (hVSl 2 10 stk2 (by decide) (by decide)) (hVSl 62 20 tmpW0 (by decide) (by decide))
    hXLo hXHi hXB63 (by decide) hAt2
    (by dsimp only [frS0, rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨st4, cW3, tmpW2, hAt4, hYLo, hYHi, hYB63, hYMod⟩ :=
    stepSq (rPad2 ⋆ rS 2 xxW ⋆ rS 12 stk12 ⋆ rS 22 stk22 ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆ rS 52 stk52 ⋆
      rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 20 zW ⋆ frame) 6
    0x6001_0e46#32 (spF + 248#32) (0#32 + (pIn + 40#32)) c2 hCal.2.2 ⟨hVCal.1, hVCal.2⟩
    (hVSl 62 20 tmpW1 (by decide) (by decide)) (hVI 10 yW (by decide)) (by decide) hAt3
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl)
    (fun i hi => Nat.lt_trans (hBY i hi) (by decide)) rfl (by simp) rfl
  obtain ⟨st5, cW4, yyW, tmpW3, hAt5, hYYMod, hYYBnd⟩ :=
    stepRed (rPad2 ⋆ rS 2 xxW ⋆ rS 22 stk22 ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆ rS 52 stk52 ⋆ rPad1 ⋆
      rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame) 4
    0x6001_0e52#32 (spF + 48#32) (spF + 248#32) c2 h8 ⟨hVCal.1, hVCal.2⟩
    (hVSl 12 10 stk12 (by decide) (by decide)) (hVSl 62 20 tmpW2 (by decide) (by decide))
    hYLo hYHi hYB63 (by decide) hAt4
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨st6, cW5, tmpW4, hAt6, hZLo, hZHi, _, hZMod⟩ :=
    stepSq (rPad2 ⋆ rS 2 xxW ⋆ rS 12 yyW ⋆ rS 22 stk22 ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆ rS 52 stk52 ⋆
      rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ frame) 4
    0x6001_0e60#32 (spF + 248#32) (pIn + 80#32) c2 hCal.2.2 ⟨hVCal.1, hVCal.2⟩
    (hVSl 62 20 tmpW3 (by decide) (by decide)) (hVI 20 zW (by decide)) (by decide) hAt5
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl)
    (fun i hi => Nat.lt_trans (hBZ i hi) (by decide)) rfl rfl rfl
  obtain ⟨st6b, _, hAt6b, hR6b, hO6b⟩ :=
    cAluRun_curveAt 1 (fun r => (r.get .a0).eval) 0x6001_0e62#32 spF c2 (spF + 328#32) hAt6 rfl
  obtain ⟨st7, tmpW5, hBSh, hLSh, hPc7, hSp7, hC7, hM7, hZ2Lo, hZ2Hi⟩ :=
    fe2625_shl1_loop64_sound env st6b (rC cW5 ⋆ rPad2 ⋆ rS 2 xxW ⋆ rS 12 yyW ⋆ rS 22 stk22 ⋆
      rS 32 stk32 ⋆ rS 42 stk42 ⋆ rS 52 stk52 ⋆ rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆
      rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame) (spF + BitVec.ofNat 32 (4 * 62)) tmpW4
      (dalekSqInternalSpec (fun i => zW i.val)) hAt6b.2.2.1
      (congrArg CurveCal12.s0 hAt6b.2.2.2.2.1)
      (by rw [(hR6b .a0).trans hO6b, BitVec.add_assoc spF]; rfl)
      (hVSl 62 20 tmpW4 (by decide) (by decide)).toValid hZLo hZHi
      (by have hM := hAt6b.2.2.2.2.2; dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv] at hM ⊢
          refine Eq.mp (congrFun ?_ _) hM; ac_rfl)
  have hAt7 : CurveAt env st st7 0x6001_0e7a#32 spF c3 (rTmp tmpW5 ⋆ (rC cW5 ⋆ rPad2 ⋆ rS 2 xxW ⋆
    rS 12 yyW ⋆ rS 22 stk22 ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆ rS 52 stk52 ⋆ rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆
    rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame)) := by
    rcases hAt6b.1 with ⟨_, hB6b⟩
    exact ⟨⟨_, hB6b.trans hBSh⟩, hLSh.trans hAt6b.2.1, hPc7, hSp7.trans hAt6b.2.2.2.1,
      by rw [hC7, hAt6b.2.2.2.2.1], hM7⟩
  have hLZ62 := dalekSqInternalSpec_lt_2_62 (fun j => zW j.val) (fun i => hBZ i.val i.isLt)
  have hLZ2N : ∀ i : Fin 10, (dalekSqInternalSpec (fun j => zW j.val) i <<< 1).toNat =
      2 * (dalekSqInternalSpec (fun j => zW j.val) i).toNat := fun i => by
    have hi := hLZ62 i
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)]
  have hLZ2Val : fe2625Val64 (fun i => dalekSqInternalSpec (fun j => zW j.val) i <<< 1) =
      fe2625Val64 (dalekSqInternalSpec (fun j => zW j.val)) +
      fe2625Val64 (dalekSqInternalSpec (fun j => zW j.val)) := by
    unfold fe2625Val64
    rw [hLZ2N ⟨0, by decide⟩, hLZ2N ⟨1, by decide⟩, hLZ2N ⟨2, by decide⟩, hLZ2N ⟨3, by decide⟩,
        hLZ2N ⟨4, by decide⟩, hLZ2N ⟨5, by decide⟩, hLZ2N ⟨6, by decide⟩, hLZ2N ⟨7, by decide⟩,
        hLZ2N ⟨8, by decide⟩, hLZ2N ⟨9, by decide⟩]; simp only [Nat.two_mul, Nat.add_mul]; ac_rfl
  obtain ⟨st8, cW6, zz2W, tmpW6, hAt8, hZZ2Mod', hZZ2Bnd⟩ :=
    stepRed (rPad2 ⋆ rS 2 xxW ⋆ rS 12 yyW ⋆ rS 32 stk32 ⋆ rS 42 stk42 ⋆ rS 52 stk52 ⋆ rPad1 ⋆ rSv ⋆
      rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame) 4
    0x6001_0e86#32 (spF + 88#32) (spF + 248#32) c3 h8 ⟨hVCal.1, hVCal.2⟩
    (hVSl 22 10 stk22 (by decide) (by decide)) (hVSl 62 20 tmpW5 (by decide)
      (by decide)) hZ2Lo hZ2Hi
    (fun i => by rw [hLZ2N i]; have := hLZ62 i; omega) (by decide) hAt7
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨st9, cW7, xpyInit, hAt9, hxpyEq⟩ :=
    stepMemcpyRun cb (rPad2 ⋆ rS 2 xxW ⋆ rS 12 yyW ⋆ rS 22 zz2W ⋆ rS 32 stk32 ⋆ rS 52 stk52 ⋆
      rTmp tmpW6 ⋆ rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 10 yW ⋆ rI 20 zW ⋆
      frame) 6
    0x6001_0e98#32 (spF + 168#32) (0#32 + pIn) c4 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVSl 42 10 stk42 (by decide) (by decide)) (hVI 0 xW (by decide)) (by decide) hAt8
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl (by simp) rfl
  obtain ⟨st10, xpyW, hAt10, hXpYVal, hXpYBnd⟩ :=
    stepAdd10 (rC cW7 ⋆ rPad2 ⋆ rS 2 xxW ⋆ rS 12 yyW ⋆ rS 22 zz2W ⋆ rS 32 stk32 ⋆ rS 52 stk52 ⋆
      rTmp tmpW6 ⋆ rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 20 zW ⋆
      frame) 1
    0x6001_0e9a#32 .s0 .s1 .a0 .a1 .a2 (spF + 168#32) (pIn + 40#32) (spF + 208#32) c4
    (by decide) hcLp2 hcBn2 (by decide) rfl (by decide)
    (hVSl 42 10 xpyInit (by decide) (by decide)) (hVI 10 yW (by decide)) hAt9
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl)
    (fun i hi => by rw [hxpyEq i hi]; exact hBX i hi) hBY (by decide)
    rfl rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
  obtain ⟨st11, cW8, tmpW7, hAt11, hXYLo, hXYHi, hXYB63, hXYMod⟩ :=
    stepSq (rPad2 ⋆ rS 2 xxW ⋆ rS 12 yyW ⋆ rS 22 zz2W ⋆ rS 32 stk32 ⋆ rS 52 stk52 ⋆ rPad1 ⋆ rSv ⋆
      rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame) 4
    0x6001_0eb6#32 (spF + 248#32) (spF + 168#32) c5 hCal.2.2 ⟨hVCal.1, hVCal.2⟩
    (hVSl 62 20 tmpW6 (by decide) (by decide)) (hVSl 42 10 xpyW (by decide) (by decide)) (by decide)
    hAt10 (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) hXpYBnd rfl rfl rfl
  obtain ⟨st12, cW9, xysqW, tmpW8, hAt12, hXYSqMod, hXYSqBnd⟩ :=
    stepRed (rPad2 ⋆ rS 2 xxW ⋆ rS 12 yyW ⋆ rS 22 zz2W ⋆ rS 42 xpyW ⋆ rS 52 stk52 ⋆ rPad1 ⋆ rSv ⋆
      rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame) 4
    0x6001_0ec2#32 (spF + 128#32) (spF + 248#32) c5 h8 ⟨hVCal.1, hVCal.2⟩
    (hVSl 32 10 stk32 (by decide) (by decide)) (hVSl 62 20 tmpW7 (by decide) (by decide))
    hXYLo hXYHi hXYB63 (by decide) hAt11
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨st13, cW10, ypxxInit, hAt13, hypxxEq⟩ :=
    stepMemcpyRun cb (rPad2 ⋆ rS 2 xxW ⋆ rS 22 zz2W ⋆ rS 32 xysqW ⋆ rS 42 xpyW ⋆ rTmp tmpW8 ⋆
      rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆
      frame) 6
    0x6001_0ed4#32 (spF + 208#32) (spF + 48#32) c6 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVSl 52 10 stk52 (by decide) (by decide)) (hVSl 12 10 yyW (by decide) (by decide)) (by decide)
    hAt12 (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨st14, ypxxW, hAt14, hYPXXVal, hYPXXBnd⟩ :=
    stepAdd10 (rC cW10 ⋆ rPad2 ⋆ rS 12 yyW ⋆ rS 22 zz2W ⋆ rS 32 xysqW ⋆ rS 42 xpyW ⋆ rTmp tmpW8 ⋆
      rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆
      frame) 2
    0x6001_0ed8#32 .s0 .a0 .a1 .a2 .a3 (spF + 208#32) (spF + 8#32) (spF + 248#32) c6
    (by decide) hcLp3 hcBn3 (by decide) rfl (by decide)
    (hVSl 52 10 ypxxInit (by decide) (by decide)) (hVSl 2 10 xxW (by decide) (by decide)) hAt13
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl)
    (fun i hi => by rw [hypxxEq i hi]; exact hYYBnd i hi) hXXBnd (by decide)
    rfl rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
  obtain ⟨st15, cW11, ymxxW, hAt15, hYMXXMod, hYMXXBnd⟩ :=
    stepSubRun cb (rPad2 ⋆ rS 22 zz2W ⋆ rS 32 xysqW ⋆ rS 42 xpyW ⋆ rS 52 ypxxW ⋆ rTmp tmpW8 ⋆
      rPad1 ⋆ rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆
      frame) 4
    0x6001_0ef4#32 (spF + 48#32) (spF + 8#32) c7 hCal.2.1 ⟨hVCal.1, hVCal.2⟩
    (hVSl 12 10 yyW (by decide) (by decide)) (hVSl 2 10 xxW (by decide) (by decide)) (by decide)
    hAt14 (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl)
    (fun i hi => Nat.lt_trans (hYYBnd i hi) (by decide))
    (fun i hi => Nat.lt_trans (hXXBnd i hi) (by decide)) rfl rfl rfl
  obtain ⟨st16, cW12, xOutS, hAt16, hXOutMod, hXOutBnd⟩ :=
    stepSubRun cb (rPad2 ⋆ rS 2 xxW ⋆ rS 12 ymxxW ⋆ rS 22 zz2W ⋆ rS 42 xpyW ⋆ rTmp tmpW8 ⋆ rPad1 ⋆
      rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame) 4
    0x6001_0f00#32 (spF + 128#32) (spF + 208#32) c7 hCal.2.1 ⟨hVCal.1, hVCal.2⟩
    (hVSl 32 10 xysqW (by decide) (by decide)) (hVSl 52 10 ypxxW (by decide) (by decide))
      (by decide)
    hAt15 (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl)
    (fun i hi => Nat.lt_trans (hXYSqBnd i hi) (by decide)) hYPXXBnd rfl rfl rfl
  obtain ⟨st17, cW13, tOutS, hAt17, hTOutMod, hTOutBnd⟩ :=
    stepSubRun cb (rPad2 ⋆ rS 2 xxW ⋆ rS 32 xOutS ⋆ rS 42 xpyW ⋆ rS 52 ypxxW ⋆ rTmp tmpW8 ⋆ rPad1 ⋆
      rSv ⋆ rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ frame) 4
    0x6001_0f0c#32 (spF + 88#32) (spF + 48#32) c7 hCal.2.1 ⟨hVCal.1, hVCal.2⟩
    (hVSl 22 10 zz2W (by decide) (by decide)) (hVSl 12 10 ymxxW (by decide) (by decide)) (by decide)
    hAt16 (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl)
    (fun i hi => Nat.lt_trans (hZZ2Bnd i hi) (by decide))
    (fun i hi => Nat.lt_trans (hYMXXBnd i hi) (by decide)) rfl rfl rfl
  obtain ⟨st18, cW14, cxW, hAt18, hCxEq⟩ :=
    stepMemcpyRun cb (rPad2 ⋆ rS 2 xxW ⋆ rS 12 ymxxW ⋆ rS 22 tOutS ⋆ rS 42 xpyW ⋆ rS 52 ypxxW ⋆
      rTmp tmpW8 ⋆ rPad1 ⋆ rSv ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆
      frame) 5
    0x6001_0f1c#32 (0#32 + pOut) (spF + 128#32) c7 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVO 0 o0 (by decide)) (hVSl 32 10 xOutS (by decide) (by decide)) (by decide) hAt17
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) (by simp) rfl rfl
  obtain ⟨st19, cW15, cyW, hAt19, hCyEq⟩ :=
    stepMemcpyRun cb (rPad2 ⋆ rS 2 xxW ⋆ rS 12 ymxxW ⋆ rS 22 tOutS ⋆ rS 32 xOutS ⋆ rS 42 xpyW ⋆
      rTmp tmpW8 ⋆ rPad1 ⋆ rSv ⋆ rO 0 cxW ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆
      frame) 5
    0x6001_0f2e#32 (pOut + 40#32) (spF + 208#32) c7 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVO 10 o1 (by decide)) (hVSl 52 10 ypxxW (by decide) (by decide)) (by decide) hAt18
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨st20, cW16, czW, hAt20, hCzEq⟩ :=
    stepMemcpyRun cb (rPad2 ⋆ rS 2 xxW ⋆ rS 22 tOutS ⋆ rS 32 xOutS ⋆ rS 42 xpyW ⋆ rS 52 ypxxW ⋆
      rTmp tmpW8 ⋆ rPad1 ⋆ rSv ⋆ rO 0 cxW ⋆ rO 10 cyW ⋆ rO 30 o3 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆
      frame) 5
    0x6001_0f40#32 (pOut + 80#32) (spF + 48#32) c7 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVO 20 o2 (by decide)) (hVSl 12 10 ymxxW (by decide) (by decide)) (by decide) hAt19
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨st21, cW17, ctW, hAt21, hCtEq⟩ :=
    stepMemcpyRun cb (rPad2 ⋆ rS 2 xxW ⋆ rS 12 ymxxW ⋆ rS 32 xOutS ⋆ rS 42 xpyW ⋆ rS 52 ypxxW ⋆
      rTmp tmpW8 ⋆ rPad1 ⋆ rSv ⋆ rO 0 cxW ⋆ rO 10 cyW ⋆ rO 20 czW ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆
      frame) 5
    0x6001_0f52#32 (pOut + 120#32) (spF + 88#32) c7 hCal.1 ⟨hVCal.1, hVCal.2⟩
    (hVO 30 o3 (by decide)) (hVSl 22 10 tOutS (by decide) (by decide)) (by decide) hAt20
    (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl) rfl rfl rfl
  obtain ⟨kF, stF, hBF, hLF, hPcF, hSpOut, _, hCalF, hMemF⟩ :=
    exitSave5Run (rC cW17 ⋆ rPad2 ⋆ rS 2 xxW ⋆ rS 12 ymxxW ⋆ rS 22 tOutS ⋆ rS 32 xOutS ⋆
      rS 42 xpyW ⋆
      rS 52 ypxxW ⋆ rTmp tmpW8 ⋆ rPad1 ⋆ rO 0 cxW ⋆ rO 10 cyW ⋆ rO 20 czW ⋆ rO 30 ctW ⋆ rI 0 xW ⋆
      rI 10 yW ⋆ rI 20 zW ⋆ frame) 6 0x6001_0f68#32 st21.mach.data.regs.X10 hcRet hRaAl
      (hVSl 83 5 svW (by decide) (by decide)) hAt21
      (by dsimp only [rC, rS, rTmp, rO, rI, rPad2, rPad1, rSv]; ac_rfl)
      hsv0 hsv1 hsv2 hsv3 hsv4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [BitVec.add_assoc]; simp) rfl
  obtain ⟨g1, hg1⟩ := glue2 (b := spF) (n1 := 2) (n2 := 10) stkW xxW (by decide)
  obtain ⟨g2, hg2⟩ := glue2 (b := spF) (n1 := 12) (n2 := 10) g1 ymxxW (by decide)
  obtain ⟨g3, hg3⟩ := glue2 (b := spF) (n1 := 22) (n2 := 10) g2 tOutS (by decide)
  obtain ⟨g4, hg4⟩ := glue2 (b := spF) (n1 := 32) (n2 := 10) g3 xOutS (by decide)
  obtain ⟨g5, hg5⟩ := glue2 (b := spF) (n1 := 42) (n2 := 10) g4 xpyW (by decide)
  obtain ⟨g6, hg6⟩ := glue2 (b := spF) (n1 := 52) (n2 := 10) g5 ypxxW (by decide)
  obtain ⟨g7, hg7⟩ := glue2 (b := spF) (n1 := 62) (n2 := 20) g6 tmpW8 (by decide)
  obtain ⟨g8, hg8⟩ := glue2 (b := spF) (n1 := 82) (n2 := 1) g7 (fun i => stkW (82 + i)) (by decide)
  obtain ⟨stkW', hg9⟩ := glue2 (b := spF) (n1 := 83) (n2 := 5) g8 svW (by decide)
  have hXX : feVal xxW % p25519 = feSqr P.X := hXXMod.trans hXMod
  have hYY : feVal yyW % p25519 = feSqr P.Y := hYYMod.trans hYMod
  have hZZ2 : feVal zz2W % p25519 = feAdd (feSqr P.Z) (feSqr P.Z) := by
    rw [hZZ2Mod', hLZ2Val]
    exact feAdd_mod_congr (hZMod.trans (feSqr_mod_p _).symm) (hZMod.trans (feSqr_mod_p _).symm)
  have hXYSq : feVal xysqW % p25519 = feSqr (feAdd P.X P.Y) := by
    rw [hXYSqMod, hXYMod, hXpYVal, feVal_congr xpyInit xW hxpyEq]
    exact feSqr_mod_congr (feAdd_mod_p P.X P.Y).symm
  have hYPXX : feVal ypxxW % p25519 = feAdd (feSqr P.Y) (feSqr P.X) := by
    rw [hYPXXVal, feVal_congr ypxxInit yyW hypxxEq]
    exact feAdd_mod_congr (hYY.trans (feSqr_mod_p _).symm) (hXX.trans (feSqr_mod_p _).symm)
  have hYMXX : feVal ymxxW % p25519 = feSub (feSqr P.Y) (feSqr P.X) := by
    rw [hYMXXMod]
    exact feSub_mod_congr (hYY.trans (feSqr_mod_p _).symm) (hXX.trans (feSqr_mod_p _).symm)
  have hD := dalekDouble_spec_eq_neg_edDouble P ⟨feVal cxW, feVal cyW, feVal czW, feVal ctW⟩
    (by rw [feVal_congr cxW xOutS hCxEq, hXOutMod]
        exact feSub_mod_congr (hXYSq.trans (feSqr_mod_p _).symm)
          (hYPXX.trans (feAdd_mod_p _ _).symm))
    (by rw [feVal_congr cyW ypxxW hCyEq]; exact hYPXX)
    (by rw [feVal_congr czW ymxxW hCzEq]; exact hYMXX)
    (by rw [feVal_congr ctW tOutS hCtEq, hTOutMod]
        exact feSub_mod_congr (hZZ2.trans (feAdd_mod_p _ _).symm)
          (hYMXX.trans (feSub_mod_p _ _).symm))
  refine ⟨kF, stF, cW17, stkW', cxW, cyW, czW, ctW, hBF, hLF, hPcF, hSpOut.trans hSpF, hCalF, ?_,
    hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2,
    fun i hi => by rw [hCxEq i hi]; exact hXOutBnd i hi,
    fun i hi => by rw [hCyEq i hi]; exact hYPXXBnd i hi,
    fun i hi => by rw [hCzEq i hi]; exact hYMXXBnd i hi,
    fun i hi => by rw [hCtEq i hi]; exact hTOutBnd i hi⟩
  rw [← hg9, ← hg8, ← hg7, ← hg6, ← hg5, ← hg4, ← hg3, ← hg2, ← hg1, hExtO, hProjI]
  dsimp only [rC, rPad2, rS, rTmp, rPad1, rO, rI, rSv] at hMemF ⊢
  refine Eq.mp (congrFun ?_ _) hMemF; ac_rfl

/-- `ProjectivePoint::double` step combinator (parameterized over `CurveBaseContracts`). -/
theorem stepDouble {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 xW yW zW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (n : Nat) (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack + 88 ≤ calWords ∧ cb.subStack + 88 ≤ calWords ∧ 156 ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVI : ProjPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ProjPointRegion pIn xW yW zW ⋆ fr)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : cAluRunCheck n s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_PROJ_DOUBLE (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    let D := edPointDouble ⟨feVal xW, feVal yW, feVal zW, 0⟩
    ∃ (s' : MmioState 32) (cW' cxW cyW czW ctW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO cxW cyW czW ctW ⋆ ProjPointRegion pIn xW yW zW ⋆ fr) ∧
      feMul (feVal cxW) (feVal ctW) = feMul (p25519 - 1) D.X ∧
      feMul (feVal cyW) (feVal czW) = feMul (p25519 - 1) D.Y ∧
      feMul (feVal czW) (feVal ctW) = feMul (p25519 - 1) D.Z ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    cAluRun_curveAt n _ PC_PROJ_DOUBLE _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨hVL, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 88) (calW := cW) (by omega) hVC
  have hSp' : spCal + BitVec.ofNat 32 (4 * (calWords - 88 + 88)) =
      spCal + BitVec.ofNat 32 (4 * calWords) := by congr 2; omega
  rw [hSpEq] at hM1
  obtain ⟨_, s2, lW', tW', cxW, cyW, czW, ctW, hB2, hL2, hPc2, hSp2, hC2, hM2,
          hx, hy, hz, _, _, hbx, hby, hbz, hbt⟩ :=
    bao1xBoot0_proj_double_correct env cb (calWords - 88) ⟨by omega, by omega, by omega⟩
      s1 fr spCal pO pIn cW _ o0 o1 o2 o3 xW yW zW raC hPc1 (hSp1.trans hSp'.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVL hVT hVO hVI hBX hBY hBZ
      (by simp only [Std.ExtHashMap.sep_assoc] at hM1 ⊢; exact hM1)
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 88 then lW' i else tW' (i - (calWords - 88))
  refine ⟨s2, cW', cxW, cyW, czW, ctW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSp',
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hx, hy, hz, hbx, hby, hbz, hbt⟩
  rw [← glue_top_stack lW' tW' (by omega) (by have := hVC.2; omega)]
  simp only [Std.ExtHashMap.sep_assoc] at hM2 ⊢; exact hM2

end

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_as_projective_niels_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_as_projective_niels_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_proj_double_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_proj_double_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
