/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveOps
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Phase-2B Tier 3A: Curve25519 Group Operations & Semantic `is_small_order`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proofs directly over `Boot0Steps` on `bao1x-boot0.img`,
parameterized over `CurveBaseContracts` / `SmallOrderContracts` (instantiated with zero
assumptions in `Boot0Ed25519CurveClosed.lean`):

1. `bao1xBoot0_fe2625_reduce63_mod_p25519` (`0x6000_f326`, 178 insns, re-exported)
2. `bao1xBoot0_ed_as_projective_niels_correct` (`0x6001_1180`, 61 insns, re-exported)
3. `bao1xBoot0_proj_double_correct` (`0x6001_0e04`, 120 insns, re-exported)
4. `bao1xBoot0_ed_is_small_order_correct` (`0x6001_1ad8`, 113 insns)
5. `bao1xBoot0_ed_add_niels_correct` (`0x6001_0c24`, 136 insns)
6. `bao1xBoot0_ed_sub_niels_correct` (`0x6001_16ee`, 135 insns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

private theorem word_split_off (spF : BitVec 32) (o n1 o2 n2 n12 : Nat) (w : Nat → BitVec 32)
    (ho : o + n1 = o2 := by rfl) (hn : n1 + n2 = n12 := by rfl)
    (hSz : 4 * n12 ≤ 2 ^ 32 := by decide) :
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) n12 (fun i => w (o + i))).asSep =
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) n1 (fun i => w (o + i))).asSep ⋆
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o2)) n2 (fun i => w (o2 + i))).asSep := by
  subst ho; subst hn
  rw [wordRegionV2_split_at _ n1 n2 _ hSz, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  congr 1; exact wordRegionV2_congr _ _ _ _ fun i _ => by congr 1; omega

/-! ## 5. `EdwardsPoint::is_small_order` (`0x6001_1ad8`, 113 insns, FULL semantic proof) -/

private noncomputable def roOneW : Nat → BitVec 32 :=
  fun i => boot0U32At (RODATA_FE2625_ONE_OFF + 4 * i)
private theorem hOneEq : (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep =
    (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep := rodata_one_eq_word
private theorem hOneV : WordNoWrap 0x6001_6830#32 10 :=
  ⟨by decide, by decide⟩
private theorem hOneBnd : Fe2625Bnd (2 ^ 26) roOneW := rodata_one_bnd
private theorem hOneVal : feVal roOneW = 1 := rodata_one_val

private structure SoP1Out where
  st10 : MmioState 32
  cW9 : Nat → BitVec 32
  svW : Nat → BitVec 32
  qx : Nat → BitVec 32
  qy : Nat → BitVec 32
  qz : Nat → BitVec 32
  qt : Nat → BitVec 32
  c2x : Nat → BitVec 32
  c2y : Nat → BitVec 32
  c2z : Nat → BitVec 32
  c2t : Nat → BitVec 32
  p4x : Nat → BitVec 32
  p4y : Nat → BitVec 32
  p4z : Nat → BitVec 32
  c3x : Nat → BitVec 32
  c3y : Nat → BitVec 32
  c3z : Nat → BitVec 32
  c3t : Nat → BitVec 32

private structure SoP1Prop (env : MmioEnv 32) (calWords : Nat) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spCal pIn : BitVec 32) (stkW xW yW zW tW : Nat → BitVec 32)
    (ra : BitVec 32) (o : SoP1Out) : Prop where
  hAt : CurveAt env st o.st10 0x6001_1b6e#32 (spCal + BitVec.ofNat 32 (4 * calWords))
    { cal12OfRf st.mach.data.regs with s0 := pIn }
    ((CryptoRegionV2.word spCal calWords o.cW9).asSep ⋆
     ExtPointRegion (spCal + BitVec.ofNat 32 (4 * calWords) + BitVec.ofNat 32 (4 * 1))
       o.qx o.qy o.qz o.qt ⋆
     ExtPointRegion (spCal + BitVec.ofNat 32 (4 * calWords) + BitVec.ofNat 32 (4 * 41))
       o.c2x o.c2y o.c2z o.c2t ⋆
     ProjPointRegion (spCal + BitVec.ofNat 32 (4 * calWords) + BitVec.ofNat 32 (4 * 81))
       o.p4x o.p4y o.p4z ⋆
     ExtPointRegion (spCal + BitVec.ofNat 32 (4 * calWords) + BitVec.ofNat 32 (4 * 111))
       o.c3x o.c3y o.c3z o.c3t ⋆
     (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords) + BitVec.ofNat 32 (4 * 151))
       10 (fun i => stkW (151 + i))).asSep ⋆
     (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords) + BitVec.ofNat 32 (4 * 161))
       10 (fun i => stkW (161 + i))).asSep ⋆
     (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords) + BitVec.ofNat 32 (4 * 171))
       5 o.svW).asSep ⋆
     (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
     (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 1 stkW).asSep ⋆
     ExtPointRegion pIn xW yW zW tW ⋆ frame)
  hsv0 : o.svW 0 = st.mach.data.regs.X19
  hsv1 : o.svW 1 = st.mach.data.regs.X18
  hsv2 : o.svW 2 = st.mach.data.regs.X9
  hsv3 : o.svW 3 = st.mach.data.regs.X8
  hsv4 : o.svW 4 = ra
  hqx8 : feVal o.qx % p25519 =
    feMul (p25519 - 1) (edPointMul8 ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩).X
  hqy8 : feVal o.qy % p25519 =
    feMul (p25519 - 1) (edPointMul8 ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩).Y
  hqz8 : feVal o.qz % p25519 =
    feMul (p25519 - 1) (edPointMul8 ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩).Z
  hbqX : Fe2625Bnd (2 ^ 26) o.qx
  hbqY : Fe2625Bnd (2 ^ 26) o.qy
  hbqZ : Fe2625Bnd (2 ^ 26) o.qz

/-- Phase 1 of `EdwardsPoint::is_small_order` (`0x6001_1ad8 → 0x6001_1b6e`):
copies `P` to stack, runs `ProjectivePoint::double` ×3 + `as_projective` ×2 + `as_extended`,
producing `Q = (-1) · edPointMul8 P` at `spF + 4`. -/
private theorem is_small_order_phase1 (env : MmioEnv 32)
    (so : SmallOrderContracts env) (calWords : Nat)
    (hCal : so.base.memcpyStack + 88 ≤ calWords ∧ so.base.subStack + 88 ≤ calWords ∧
            224 ≤ calWords ∧ so.asProjStack ≤ calWords ∧ so.asExtStack ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pIn : BitVec 32) (calW stkW : Nat → BitVec 32)
    (xW yW zW tW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_IS_SMALL_ORDER)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 176)))
    (hA0 : st.mach.data.regs.get .a0 = pIn) (hRa : st.mach.data.regs.get .ra = ra)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 176)
    (hVIn : ExtPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 176 stkW).asSep ⋆
      ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) :
    ∃ o : SoP1Out, SoP1Prop env calWords st frame spCal pIn stkW xW yW zW tW ra o := by
  let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  let c0 := cal12OfRf st.mach.data.regs
  have hSpF : (spF + 684#32) + 20#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 176)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (684#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 (4 * 176) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  let rC w := (CryptoRegionV2.word spCal calWords w).asSep
  let rPad := (CryptoRegionV2.word spF 1 stkW).asSep
  let rS (o : Nat) w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rI (o : Nat) w := (CryptoRegionV2.word (pIn + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rOne := (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep
  let rQ0 := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 1)) 40 (fun i => stkW (1 + i))).asSep
  let rC0 :=
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 41)) 40 (fun i => stkW (41 + i))).asSep
  let rD0 :=
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 111)) 40 (fun i => stkW (111 + i))).asSep
  let stk81 := fun i => stkW (81 + i); let stk91 := fun i => stkW (91 + i)
  let stk101 := fun i => stkW (101 + i); let stk151 := fun i => stkW (151 + i)
  let stk161 := fun i => stkW (161 + i)
  have hSplitStk : (CryptoRegionV2.word spF 176 stkW).asSep =
      rPad ⋆ rQ0 ⋆ rC0 ⋆ rS 81 stk81 ⋆ rS 91 stk91 ⋆ rS 101 stk101 ⋆ rD0 ⋆
      rS 151 stk151 ⋆ rS 161 stk161 ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 171)) 5
        (fun i => stkW (171 + i))).asSep := by
    dsimp only [rPad, rQ0, rC0, rD0, rS, stk81, stk91, stk101, stk151, stk161]
    have h0 := word_split_off spF 0 1 1 175 176 stkW
    simp only [Nat.zero_add, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at h0
    rw [h0, word_split_off spF 1 40 41 135 175, word_split_off spF 41 40 81 95 135,
        word_split_off spF 81 10 91 85 95, word_split_off spF 91 10 101 75 85,
        word_split_off spF 101 10 111 65 75, word_split_off spF 111 40 151 25 65,
        word_split_off spF 151 10 161 15 25, word_split_off spF 161 10 171 5 15]
    sep_perm
  have hVSl : ∀ o m (_w : Nat → BitVec 32), 0 < m → o + m ≤ 176 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m _ hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVI : ∀ o (_w : Nat → BitVec 32), o + 10 ≤ 40 →
      WordNoWrap (pIn + BitVec.ofNat 32 (4 * o)) 10 := fun o _ h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVIn (by decide) h
  have hExtV : ∀ o, o + 40 ≤ 176 → ExtPointValid (spF + BitVec.ofNat 32 (4 * o)) := fun o ho =>
    hVSl o 40 (fun _ => 0#32) (by decide) ho
  have hProjV : ∀ o, o + 30 ≤ 176 → ProjPointValid (spF + BitVec.ofNat 32 (4 * o)) := fun o ho =>
    hVSl o 30 (fun _ => 0#32) (by decide) ho
  have hExtI : ExtPointRegion pIn xW yW zW tW = rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW := by
    unfold ExtPointRegion; dsimp only [rI]
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hProjUnf : ∀ (o o1 o2 : Nat) (a b c : Nat → BitVec 32),
      o1 = o + 10 → o2 = o + 20 →
      ProjPointRegion (spF + BitVec.ofNat 32 (4 * o)) a b c =
        rS o a ⋆ rS o1 b ⋆ rS o2 c := fun o o1 o2 a b c h1 h2 => by
    subst h1; subst h2; unfold ProjPointRegion; dsimp only [rS]
    rw [BitVec.add_assoc spF, BitVec.add_assoc spF,
        show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from rfl,
        show (80#32 : BitVec 32) = BitVec.ofNat 32 80 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 4 * o + 40 = 4 * (o + 10) by omega, show 4 * o + 80 = 4 * (o + 20) by omega]
  have hMc : so.base.memcpyStack ≤ calWords := by omega
  have hDblCal : so.base.memcpyStack + 88 ≤ calWords ∧ so.base.subStack + 88 ≤ calWords ∧
      156 ≤ calWords := ⟨hCal.1, hCal.2.1, by omega⟩
  let rFix := rPad ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ frame
  let fr0 := rC calW ⋆ rPad ⋆ rQ0 ⋆ rC0 ⋆ rS 81 stk81 ⋆ rS 91 stk91 ⋆ rS 101 stk101 ⋆ rD0 ⋆
    rS 151 stk151 ⋆ rS 161 stk161 ⋆ rI 0 xW ⋆ rI 10 yW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ rOne ⋆ frame
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 171)) 5 (fun i => stkW (171 + i))).asSep ⋆
        fr0 := by
    rw [hSplitStk, hExtI, hOneEq] at hMem
    dsimp only [fr0, rC, rOne]; fperm hMem
  let c0P : CurveCal12 := { c0 with s0 := 0#32 + pIn }
  obtain ⟨st1, _, svW, hAt1, hR1, hO1, hsv0, hsv1, hsv2, hsv3, hsv4⟩ :=
    enterSave5Run fr0 12
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      0x6001_3df4#32 ((spF + 684#32) + (-684 : Int64).toBitVec.setWidth 32) c0P
      (0x6001_1b04#32, (spF + 684#32) + (-320 : Int64).toBitVec.setWidth 32, pIn + 40#32, 40#32)
      hPc (hSp.trans hSpF.symm) hA0 rfl hRa (hVSl 171 5 stkW (by decide) (by decide)) hM0
      (by rw [BitVec.add_assoc]; simp) rfl
  let rSv := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 171)) 5 svW).asSep
  let c1 : CurveCal12 := { c0 with s0 := pIn }
  have hAt1' : CurveAt env st st1 0x6001_3df4#32 spF c1 (rSv ⋆ fr0) :=
    hAt1.updCal (by
      dsimp only [c0P, c1, c0]
      exact CurveCal12.ext (BitVec.zero_add pIn) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  obtain ⟨_, hVTM0, hSpTM0, hSpEqM0⟩ :=
    carve_top_stack_nw so.base.hMemcpyPos (calW := calW) hMc hVCal
  let frM0 := rSv ⋆ rPad ⋆ rQ0 ⋆ rC0 ⋆ rS 81 stk81 ⋆ rS 101 stk101 ⋆ rD0 ⋆
    rS 151 stk151 ⋆ rS 161 stk161 ⋆ rI 0 xW ⋆ rI 20 zW ⋆ rI 30 tW ⋆ rOne ⋆ frame
  have hM1' : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - so.base.memcpyStack)))
        so.base.memcpyStack (fun i => calW (calWords - so.base.memcpyStack + i))).asSep ⋆
      rS 91 stk91 ⋆ rI 10 yW ⋆
      ((CryptoRegionV2.word spCal (calWords - so.base.memcpyStack) calW).asSep ⋆ frM0) := by
    have hM := hAt1'.2.2.2.2.2; dsimp -failIfUnchanged only [fr0, frM0, rC] at hM ⊢
    rw [hSpEqM0] at hM; fperm hM
  obtain ⟨_, st2, tW0, py0, hB1, hL1, hPc2, hSp2, hC2', hM2', hpyEq⟩ :=
    so.base.memcpy40 st1 ((CryptoRegionV2.word spCal (calWords - so.base.memcpyStack) calW).asSep ⋆
      frM0)
      _ (spF + BitVec.ofNat 32 (4 * 91)) (pIn + BitVec.ofNat 32 (4 * 10)) _ stk91 yW 0x6001_1b04#32
      hAt1'.2.2.1 (hAt1'.2.2.2.1.trans hSpTM0.symm)
      (by rw [(hR1 .a0).trans (congrArg (fun x => x.2.1) hO1), BitVec.add_assoc]; rfl)
      ((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO1))
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO1))
      ((hR1 .ra).trans (congrArg Prod.fst hO1)) (by decide)
      hVTM0 (hVSl 91 10 stk91 (by decide) (by decide)) (hVI 10 yW (by decide)) hM1'
  let cW1 : Nat → BitVec 32 := fun i =>
    if i < calWords - so.base.memcpyStack then calW i
    else tW0 (i - (calWords - so.base.memcpyStack))
  have hAt2 : CurveAt env st st2 0x6001_1b04#32 spF c1 (rC cW1 ⋆ rS 91 py0 ⋆ rI 10 yW ⋆ frM0) := by
    rcases hAt1'.1 with ⟨_, hB0⟩
    refine ⟨⟨_, hB0.trans hB1⟩, hL1.trans hAt1'.2.1, hPc2, hSp2.trans hSpTM0,
      (cal12_eq_of_curveCalleeRegs hC2').trans hAt1'.2.2.2.2.1, ?_⟩
    dsimp only [rC, rS, rI]
    rw [← glue_top_stack calW tW0 hMc (by have := hVCal.2; omega)]; fperm hM2'
  obtain ⟨st3, cW2, pz0, hAt3, hpzEq⟩ :=
    stepMemcpyRun so.base 5 0x6001_1b16#32 (spF + 404#32) (pIn + 80#32) c1 hMc ⟨hVCal.1, hVCal.2⟩
      (hVSl 101 10 stk101 (by decide) (by decide)) (hVI 20 zW (by decide)) (by decide) hAt2
      (by sep_perm [frM0, rC, rS, rI]) rfl rfl rfl
  obtain ⟨st4, cW3, px0, hAt4, hpxEq⟩ :=
    stepMemcpyRun so.base 5 0x6001_1b26#32 (spF + 324#32) (0#32 + pIn) c1 hMc ⟨hVCal.1, hVCal.2⟩
      (hVSl 81 10 stk81 (by decide) (by decide)) (hVI 0 xW (by decide)) (by decide) hAt3
      (by sep_perm) rfl (by simp) rfl
  have hAt4' := hAt4.reframe (M2 := (CryptoRegionV2.word spCal calWords cW3).asSep ⋆
      ExtPointRegion (spF + BitVec.ofNat 32 (4 * 41)) (fun i => stkW (41 + i))
        (fun i => stkW (41 + (10 + i))) (fun i => stkW (41 + (20 + i)))
        (fun i => stkW (41 + (30 + i))) ⋆
      ProjPointRegion (spF + BitVec.ofNat 32 (4 * 81)) px0 py0 pz0 ⋆ (rQ0 ⋆ rD0 ⋆ rS 151 stk151 ⋆
        rS 161 stk161 ⋆ rSv ⋆ rOne ⋆ rFix)) (by
    rw [hProjUnf 81 91 101 _ _ _ rfl rfl,
      ← word40_eq_extPointRegion (spF + BitVec.ofNat 32 (4 * 41)) (fun i => stkW (41 + i))]
    dsimp only [rFix, rC0, rC, rS, rI]; sep_perm)
  obtain ⟨st5, cW4, c1x, c1y, c1z, c1t, hAt5, hc1x, hc1y, hc1z, hb1x, hb1y, hb1z, hb1t⟩ :=
    stepDouble so.base 4 0x6001_1b32#32 (spF + 164#32) (spF + 324#32) c1
      hDblCal ⟨hVCal.1, hVCal.2⟩ (hExtV 41 (by decide)) (hProjV 81 (by decide))
      (by decide) hAt4' (by sep_perm)
      (fun i hi => by rw [hpxEq i hi]; exact hBX i hi)
      (fun i hi => by rw [hpyEq i hi]; exact hBY i hi)
      (fun i hi => by rw [hpzEq i hi]; exact hBZ i hi) rfl rfl rfl
  obtain ⟨st6, cW5, p2x, p2y, p2z, hAt6, hp2x, hp2y, hp2z, hbp2x, hbp2y, hbp2z⟩ :=
    stepAsProj so 4 0x6001_1b3e#32 (spF + 324#32) (spF + 164#32) c1
      hCal.2.2.2.1 ⟨hVCal.1, hVCal.2⟩ (hProjV 81 (by decide)) (hExtV 41 (by decide)) (by decide)
      hAt5 (by sep_perm)
      (fun i hi => Nat.lt_trans (hb1x i hi) (by decide)) hb1y
      (fun i hi => Nat.lt_trans (hb1z i hi) (by decide))
      (fun i hi => Nat.lt_trans (hb1t i hi) (by decide)) rfl rfl rfl
  obtain ⟨st7, cW6, c2x, c2y, c2z, c2t, hAt7, hc2x, hc2y, hc2z, hb2x, hb2y, hb2z, hb2t⟩ :=
    stepDouble so.base 4 0x6001_1b4a#32 (spF + 164#32) (spF + 324#32) c1
      hDblCal ⟨hVCal.1, hVCal.2⟩ (hExtV 41 (by decide)) (hProjV 81 (by decide)) (by decide)
      hAt6 (by sep_perm) hbp2x hbp2y hbp2z rfl rfl rfl
  obtain ⟨st8, cW7, p4x, p4y, p4z, hAt8, hp4x, hp4y, hp4z, hbp4x, hbp4y, hbp4z⟩ :=
    stepAsProj so 4 0x6001_1b56#32 (spF + 324#32) (spF + 164#32) c1
      hCal.2.2.2.1 ⟨hVCal.1, hVCal.2⟩ (hProjV 81 (by decide)) (hExtV 41 (by decide)) (by decide)
      hAt7 (by sep_perm)
      (fun i hi => Nat.lt_trans (hb2x i hi) (by decide)) hb2y
      (fun i hi => Nat.lt_trans (hb2z i hi) (by decide))
      (fun i hi => Nat.lt_trans (hb2t i hi) (by decide)) rfl rfl rfl
  have hAt8' := hAt8.reframe (M2 := (CryptoRegionV2.word spCal calWords cW7).asSep ⋆
      ExtPointRegion (spF + BitVec.ofNat 32 (4 * 111)) (fun i => stkW (111 + i))
        (fun i => stkW (111 + (10 + i))) (fun i => stkW (111 + (20 + i)))
        (fun i => stkW (111 + (30 + i))) ⋆
      ProjPointRegion (spF + BitVec.ofNat 32 (4 * 81)) p4x p4y p4z ⋆ (rQ0 ⋆
        ExtPointRegion (spF + BitVec.ofNat 32 (4 * 41)) c2x c2y c2z c2t ⋆ rS 151 stk151 ⋆
        rS 161 stk161 ⋆ rSv ⋆ rOne ⋆ rFix)) (by
    dsimp only [rD0]; rw [word40_eq_extPointRegion]; sep_perm)
  obtain ⟨st9, cW8, c3x, c3y, c3z, c3t, hAt9, hc3x, hc3y, hc3z, hb3x, hb3y, hb3z, hb3t⟩ :=
    stepDouble so.base 4 0x6001_1b62#32 (spF + 444#32) (spF + 324#32) c1
      hDblCal ⟨hVCal.1, hVCal.2⟩ (hExtV 111 (by decide)) (hProjV 81 (by decide))
      (by decide) hAt8' (by sep_perm) hbp4x hbp4y hbp4z rfl rfl rfl
  have hAt9' := hAt9.reframe (M2 := (CryptoRegionV2.word spCal calWords cW8).asSep ⋆
      ExtPointRegion (spF + BitVec.ofNat 32 (4 * 1)) (fun i => stkW (1 + i))
        (fun i => stkW (1 + (10 + i))) (fun i => stkW (1 + (20 + i)))
        (fun i => stkW (1 + (30 + i))) ⋆
      ExtPointRegion (spF + BitVec.ofNat 32 (4 * 111)) c3x c3y c3z c3t ⋆
        (ExtPointRegion (spF + BitVec.ofNat 32 (4 * 41)) c2x c2y c2z c2t ⋆
        ProjPointRegion (spF + BitVec.ofNat 32 (4 * 81)) p4x p4y p4z ⋆ rS 151 stk151 ⋆
        rS 161 stk161 ⋆ rSv ⋆ rOne ⋆ rFix)) (by
    dsimp only [rQ0]; rw [word40_eq_extPointRegion]; sep_perm)
  obtain ⟨st10, cW9, qx, qy, qz, qt, hAt10, hqx, hqy, hqz, _, hbqX, hbqY, hbqZ, _⟩ :=
    stepAsExt so 4 0x6001_1b6e#32 (spF + 4#32) (spF + 444#32) c1
      hCal.2.2.2.2 ⟨hVCal.1, hVCal.2⟩ (hExtV 1 (by decide)) (hExtV 111 (by decide)) (by decide)
      hAt9' (by sep_perm) (fun i hi => Nat.lt_trans (hb3x i hi) (by decide)) hb3y
      (fun i hi => Nat.lt_trans (hb3z i hi) (by decide))
      (fun i hi => Nat.lt_trans (hb3t i hi) (by decide)) rfl rfl rfl
  have hD1 : edPointDouble ⟨feVal px0, feVal py0, feVal pz0, 0⟩ = edPointDouble P := by
    unfold edPointDouble; dsimp only [P]
    rw [feVal_congr px0 xW hpxEq, feVal_congr py0 yW hpyEq, feVal_congr pz0 zW hpzEq]
  have hD2 : edPointDouble ⟨feVal p2x, feVal p2y, feVal p2z, 0⟩ =
      edPointDouble (edPointDouble P) :=
    edPointDouble_scale_pm1 (edPointDouble P) ⟨feVal p2x, feVal p2y, feVal p2z, 0⟩
      (hp2x.trans (hc1x.trans (by rw [hD1])))
      (hp2y.trans (hc1y.trans (by rw [hD1]))) (hp2z.trans (hc1z.trans (by rw [hD1])))
  have hD3 : edPointDouble ⟨feVal p4x, feVal p4y, feVal p4z, 0⟩ = edPointMul8 P :=
    edPointDouble_scale_pm1 (edPointDouble (edPointDouble P)) ⟨feVal p4x, feVal p4y, feVal p4z, 0⟩
      (hp4x.trans (hc2x.trans (by rw [hD2]))) (hp4y.trans (hc2y.trans (by rw [hD2])))
      (hp4z.trans (hc2z.trans (by rw [hD2])))
  refine ⟨⟨st10, cW9, svW, qx, qy, qz, qt, c2x, c2y, c2z, c2t, p4x, p4y, p4z, c3x, c3y, c3z, c3t⟩,
    ⟨hAt10.reframe
      (by dsimp only [spF, rFix, rPad, rS, rSv, rOne, stk151, stk161]; rw [hExtI]; sep_perm),
     hsv0, hsv1, hsv2, hsv3, hsv4,
     hqx.trans (hc3x.trans (by rw [hD3])), hqy.trans (hc3y.trans (by rw [hD3])),
     hqz.trans (hc3z.trans (by rw [hD3])), hbqX, hbqY, hbqZ⟩⟩

private theorem glue4 (spF : BitVec 32) (o o1 o2 o3 : Nat) (a b c d : Nat → BitVec 32)
    (h1 : o1 = o + 10) (h2 : o2 = o + 20) (h3 : o3 = o + 30) :
    ∃ w, (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 a).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o1)) 10 b).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o2)) 10 c).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o3)) 10 d).asSep =
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 40 w).asSep := by
  subst h1; subst h2; subst h3
  obtain ⟨w1, hw1⟩ := glue2 (b := spF + BitVec.ofNat 32 (4 * o)) (n1 := 10) (n2 := 10) a b
    (by decide)
  obtain ⟨w2, hw2⟩ := glue2 (b := spF + BitVec.ofNat 32 (4 * o)) (n1 := 20) (n2 := 10) w1 c
    (by decide)
  obtain ⟨w3, hw3⟩ := glue2 (b := spF + BitVec.ofNat 32 (4 * o)) (n1 := 30) (n2 := 10) w2 d
    (by decide)
  refine ⟨w3, ?_⟩; rw [← hw3, ← hw2, ← hw1]
  rw [BitVec.add_assoc spF, BitVec.add_assoc spF, BitVec.add_assoc spF,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 4 * o + 4 * 10 = 4 * (o + 10) by omega,
      show 4 * o + 4 * 20 = 4 * (o + 20) by omega,
      show 4 * o + 4 * 30 = 4 * (o + 30) by omega]

private theorem glue3 (spF : BitVec 32) (o o1 o2 : Nat) (a b c : Nat → BitVec 32)
    (h1 : o1 = o + 10) (h2 : o2 = o + 20) :
    ∃ w, (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 a).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o1)) 10 b).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o2)) 10 c).asSep =
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 30 w).asSep := by
  subst h1; subst h2
  obtain ⟨w1, hw1⟩ := glue2 (b := spF + BitVec.ofNat 32 (4 * o)) (n1 := 10) (n2 := 10) a b
    (by decide)
  obtain ⟨w2, hw2⟩ := glue2 (b := spF + BitVec.ofNat 32 (4 * o)) (n1 := 20) (n2 := 10) w1 c
    (by decide)
  refine ⟨w2, ?_⟩; rw [← hw2, ← hw1]
  rw [BitVec.add_assoc spF, BitVec.add_assoc spF, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 4 * o + 4 * 10 = 4 * (o + 10) by omega,
      show 4 * o + 4 * 20 = 4 * (o + 20) by omega]

private theorem glueStk176 (spF : BitVec 32)
    (pad qx qy qz qt c0 c1 c2 c3 p0 p1 p2 d0 d1 d2 d3 t1 t2 sv : Nat → BitVec 32) :
    let rS (o : Nat) w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 w).asSep
    ∃ stkW', (CryptoRegionV2.word spF 1 pad).asSep ⋆
      (rS 1 qx ⋆ rS 11 qy ⋆ rS 21 qz ⋆ rS 31 qt) ⋆
      (rS 41 c0 ⋆ rS 51 c1 ⋆ rS 61 c2 ⋆ rS 71 c3) ⋆
      (rS 81 p0 ⋆ rS 91 p1 ⋆ rS 101 p2) ⋆
      (rS 111 d0 ⋆ rS 121 d1 ⋆ rS 131 d2 ⋆ rS 141 d3) ⋆
      rS 151 t1 ⋆ rS 161 t2 ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 171)) 5 sv).asSep =
      (CryptoRegionV2.word spF 176 stkW').asSep := by
  intro rS
  obtain ⟨qW, hq⟩ := glue4 spF 1 11 21 31 qx qy qz qt rfl rfl rfl
  obtain ⟨cW, hc⟩ := glue4 spF 41 51 61 71 c0 c1 c2 c3 rfl rfl rfl
  obtain ⟨pW, hp⟩ := glue3 spF 81 91 101 p0 p1 p2 rfl rfl
  obtain ⟨dW, hd⟩ := glue4 spF 111 121 131 141 d0 d1 d2 d3 rfl rfl rfl
  obtain ⟨g1, hg1⟩ := glue2 (b := spF) (n1 := 1) (n2 := 40) pad qW (by decide)
  obtain ⟨g2, hg2⟩ := glue2 (b := spF) (n1 := 41) (n2 := 40) g1 cW (by decide)
  obtain ⟨g3, hg3⟩ := glue2 (b := spF) (n1 := 81) (n2 := 30) g2 pW (by decide)
  obtain ⟨g4, hg4⟩ := glue2 (b := spF) (n1 := 111) (n2 := 40) g3 dW (by decide)
  obtain ⟨g5, hg5⟩ := glue2 (b := spF) (n1 := 151) (n2 := 10) g4 t1 (by decide)
  obtain ⟨g6, hg6⟩ := glue2 (b := spF) (n1 := 161) (n2 := 10) g5 t2 (by decide)
  obtain ⟨stkW', hg7⟩ := glue2 (b := spF) (n1 := 171) (n2 := 5) g6 sv (by decide)
  refine ⟨stkW', ?_⟩; dsimp only [rS]
  rw [hq, hc, hp, hd, ← hg7, ← hg6, ← hg5, ← hg4, ← hg3, ← hg2, ← hg1]

/-- Universal semantic machine-code proof of `EdwardsPoint::is_small_order` (`0x6001_1ad8`,
113 insns): directly composes `bao1xBoot0_proj_double_correct` ×3 +
`bao1xBoot0_fe2625_mul_mod_p25519` ×4 + `subtle::black_box` + `.rodata` `ONE` (`0x6001_6830`),
proving exact biconditional `a0 = 1#32 ↔ edIsSmallOrder P`. -/
public theorem bao1xBoot0_ed_is_small_order_correct (env : MmioEnv 32)
    (so : SmallOrderContracts env) (calWords : Nat)
    (hCal : so.base.memcpyStack + 88 ≤ calWords ∧ so.base.subStack + 88 ≤ calWords ∧
            224 ≤ calWords ∧ so.memsetStack ≤ calWords ∧ so.asProjStack ≤ calWords ∧
            so.asExtStack ≤ calWords ∧ so.ctEqStack ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pIn : BitVec 32) (calW stkW : Nat → BitVec 32)
    (xW yW zW tW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_IS_SMALL_ORDER)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 176)))
    (hA0 : st.mach.data.regs.get .a0 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 176)
    (hVIn : ExtPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 176 stkW).asSep ⋆
      ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 176)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 176 stkW').asSep ⋆
        ExtPointRegion pIn xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) ∧
      (st'.mach.data.regs.get .a0 = 0#32 ∨ st'.mach.data.regs.get .a0 = 1#32) ∧
      (st'.mach.data.regs.get .a0 = 1#32 ↔ edIsSmallOrder P) := by
  intro P
  have hcRet : boot0FetchDecode 0x6001_1c40#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hSpF : (spF + 684#32) + 20#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 176)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (684#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 (4 * 176) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  obtain ⟨o, hP1⟩ :=
    is_small_order_phase1 env so calWords ⟨hCal.1, hCal.2.1, hCal.2.2.1, hCal.2.2.2.2.1,
      hCal.2.2.2.2.2.1⟩ st frame spCal pIn calW stkW xW yW zW tW ra hPc hSp hA0 hRa
      hVCal hVStk hVIn hBX hBY hBZ hMem
  rcases o with ⟨st10, cW9, svW, qx, qy, qz, qt, c2x, c2y, c2z, c2t, p4x, p4y, p4z, c3x, c3y,
    c3z, c3t⟩
  rcases hP1 with ⟨hAt10, hsv0, hsv1, hsv2, hsv3, hsv4, hqx8, hqy8, hqz8, hbqX, hbqY, hbqZ⟩
  let rC w := (CryptoRegionV2.word spCal calWords w).asSep
  let rPad := (CryptoRegionV2.word spF 1 stkW).asSep
  let rS (o : Nat) w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rSv := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 171)) 5 svW).asSep
  let rOne := (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep
  let stk151 := fun i => stkW (151 + i); let stk161 := fun i => stkW (161 + i)
  let rFix := rPad ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame
  have hExtUnf : ∀ (o o1 o2 o3 : Nat) (a b c d : Nat → BitVec 32),
      o1 = o + 10 → o2 = o + 20 → o3 = o + 30 →
      ExtPointRegion (spF + BitVec.ofNat 32 (4 * o)) a b c d =
        rS o a ⋆ rS o1 b ⋆ rS o2 c ⋆ rS o3 d := fun o o1 o2 o3 a b c d h1 h2 h3 => by
    subst h1; subst h2; subst h3; unfold ExtPointRegion; dsimp only [rS]
    rw [BitVec.add_assoc spF, BitVec.add_assoc spF, BitVec.add_assoc spF,
        show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from rfl,
        show (80#32 : BitVec 32) = BitVec.ofNat 32 80 from rfl,
        show (120#32 : BitVec 32) = BitVec.ofNat 32 120 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 4 * o + 40 = 4 * (o + 10) by omega, show 4 * o + 80 = 4 * (o + 20) by omega,
        show 4 * o + 120 = 4 * (o + 30) by omega]
  have hProjUnf : ∀ (o o1 o2 : Nat) (a b c : Nat → BitVec 32),
      o1 = o + 10 → o2 = o + 20 →
      ProjPointRegion (spF + BitVec.ofNat 32 (4 * o)) a b c =
        rS o a ⋆ rS o1 b ⋆ rS o2 c := fun o o1 o2 a b c h1 h2 => by
    subst h1; subst h2; unfold ProjPointRegion; dsimp only [rS]
    rw [BitVec.add_assoc spF, BitVec.add_assoc spF,
        show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from rfl,
        show (80#32 : BitVec 32) = BitVec.ofNat 32 80 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 4 * o + 40 = 4 * (o + 10) by omega, show 4 * o + 80 = 4 * (o + 20) by omega]
  have hAt10' : CurveAt env st st10 0x6001_1b6e#32 spF
      { cal12OfRf st.mach.data.regs with s0 := pIn }
      (rC cW9 ⋆ (rS 1 qx ⋆ rS 11 qy ⋆ rS 21 qz ⋆ rS 31 qt) ⋆
       (rS 41 c2x ⋆ rS 51 c2y ⋆ rS 61 c2z ⋆ rS 71 c2t) ⋆
       (rS 81 p4x ⋆ rS 91 p4y ⋆ rS 101 p4z) ⋆
       (rS 111 c3x ⋆ rS 121 c3y ⋆ rS 131 c3z ⋆ rS 141 c3t) ⋆
       rS 151 stk151 ⋆ rS 161 stk161 ⋆ rSv ⋆ rOne ⋆ rFix) := hAt10.reframe (by
    dsimp only [spF, rC, rS, rSv, rOne, rFix, rPad, stk151, stk161] at *
    rw [hExtUnf 1 11 21 31 _ _ _ _ rfl rfl rfl, hExtUnf 41 51 61 71 _ _ _ _ rfl rfl rfl,
        hProjUnf 81 91 101 _ _ _ rfl rfl, hExtUnf 111 121 131 141 _ _ _ _ rfl rfl rfl]
    sep_perm)
  have hVSl : ∀ o m (_w : Nat → BitVec 32), 0 < m → o + m ≤ 176 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m _ hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hMc : so.base.memcpyStack ≤ calWords := by omega
  let c1 : CurveCal12 := { cal12OfRf st.mach.data.regs with s0 := pIn }
  let c2 : CurveCal12 := { c1 with s1 := 0x6001_6830#32, s2 := spF + 484#32 }
  let c3 : CurveCal12 := { c2 with s3 := spF + 524#32 }
  let c4 : CurveCal12 := { c3 with s1 := spF + 84#32 }
  obtain ⟨st11, cW10, idX, hAt11, hidXVal, hidXBnd⟩ :=
    stepMemset0 so 5 0x6001_1b7e#32 (spF + 444#32) c1 hCal.2.2.2.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 111 10 c3x (by decide) (by decide)) (by decide) hAt10' (by sep_perm [rC, rS]) rfl rfl
  obtain ⟨st12, cW11, idY, hAt12, hidYEq⟩ :=
    stepMemcpyRun so.base 8 0x6001_1b9a#32 (0#32 + (spF + 484#32)) 0x6001_6830#32 c2
      hMc ⟨hVCal.1, hVCal.2⟩ (hVSl 121 10 c3y (by decide) (by decide)) hOneV (by decide) hAt11
      (by sep_perm [rS, rOne]) (by simp) rfl rfl
  obtain ⟨st13, cW12, idZ, hAt13, hidZEq⟩ :=
    stepMemcpyRun so.base 6 0x6001_1bae#32 (0#32 + (spF + 524#32)) (0#32 + 0x6001_6830#32) c3
      hMc ⟨hVCal.1, hVCal.2⟩ (hVSl 131 10 c3z (by decide) (by decide)) hOneV (by decide) hAt12
      (by sep_perm [rS, rOne]) (by simp) (by simp) rfl
  obtain ⟨st14, cW13, idT, hAt14, _, _⟩ :=
    stepMemset0 so 5 0x6001_1bbe#32 (spF + 564#32) c3 hCal.2.2.2.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 141 10 c3t (by decide) (by decide)) (by decide) hAt13 (by sep_perm [rS]) rfl rfl
  have hidZBnd : Fe2625Bnd (2 ^ 27) idZ := fun i hi => by
    rw [hidZEq i hi]; exact Nat.lt_trans (hOneBnd i hi) (by decide)
  have hidYBnd : Fe2625Bnd (2 ^ 27) idY := fun i hi => by
    rw [hidYEq i hi]; exact Nat.lt_trans (hOneBnd i hi) (by decide)
  obtain ⟨st15, cW14, t1W, hAt15, ht1Mod, ht1Bnd⟩ :=
    stepMulRun 5 0x6001_1bcc#32 (spF + 604#32) (spF + 4#32) (0#32 + (spF + 524#32)) c3
      hCal.2.2.1 ⟨hVCal.1, hVCal.2⟩ (hVSl 151 10 stk151 (by decide) (by decide))
      (hVSl 1 10 qx (by decide) (by decide)) (hVSl 131 10 idZ (by decide) (by decide)) (by decide)
      hAt14 (by sep_perm [rS]) (fun i hi => Nat.lt_trans (hbqX i hi) (by decide)) hidZBnd
      rfl rfl (by simp) rfl
  obtain ⟨st16, cW15, t2W, hAt16, ht2Mod, ht2Bnd⟩ :=
    stepMulRun 6 0x6001_1bdc#32 (spF + 644#32) (spF + 444#32) (0#32 + (spF + 84#32)) c4
      hCal.2.2.1 ⟨hVCal.1, hVCal.2⟩ (hVSl 161 10 stk161 (by decide) (by decide))
      (hVSl 111 10 idX (by decide) (by decide)) (hVSl 21 10 qz (by decide) (by decide)) (by decide)
      hAt15 (by sep_perm [rS]) (fun i hi => Nat.lt_trans (hidXBnd i hi) (by decide))
      (fun i hi => Nat.lt_trans (hbqZ i hi) (by decide)) rfl rfl (by simp) rfl
  obtain ⟨st17, cW16, hAt17, hEqXB, hEqXIff⟩ :=
    stepCtEq so 4 0x6001_1be8#32 (spF + 604#32) (spF + 644#32) c4 hCal.2.2.2.2.2.2
      ⟨hVCal.1, hVCal.2⟩ (hVSl 151 10 t1W (by decide) (by decide))
      (hVSl 161 10 t2W (by decide) (by decide)) (by decide) hAt16 (by sep_perm [rS])
      ht1Bnd ht2Bnd rfl rfl rfl
  let eqX := st17.mach.data.regs.get .a0
  let c5 : CurveCal12 := { c4 with s0 := 0#32 + eqX }
  obtain ⟨st18, cW17, m3W, hAt18, hm3Mod, hm3Bnd⟩ :=
    stepMulRun 6 0x6001_1bf8#32 (spF + 324#32) (spF + 44#32) (0#32 + (spF + 524#32)) c5
      hCal.2.2.1 ⟨hVCal.1, hVCal.2⟩ (hVSl 81 10 p4x (by decide) (by decide))
      (hVSl 11 10 qy (by decide) (by decide)) (hVSl 131 10 idZ (by decide) (by decide)) (by decide)
      hAt17 (by sep_perm [rS]) (fun i hi => Nat.lt_trans (hbqY i hi) (by decide)) hidZBnd
      rfl rfl (by simp) rfl
  obtain ⟨st19, cW18, m4W, hAt19, hm4Mod, hm4Bnd⟩ :=
    stepMulRun 5 0x6001_1c06#32 (spF + 164#32) (0#32 + (spF + 484#32)) (0#32 + (spF + 84#32)) c5
      hCal.2.2.1 ⟨hVCal.1, hVCal.2⟩ (hVSl 41 10 c2x (by decide) (by decide))
      (hVSl 121 10 idY (by decide) (by decide)) (hVSl 21 10 qz (by decide) (by decide)) (by decide)
      hAt18 (by sep_perm [rS]) hidYBnd (fun i hi => Nat.lt_trans (hbqZ i hi) (by decide))
      rfl (by simp) (by simp) rfl
  obtain ⟨st20, cW19, hAt20, hEqYB, hEqYIff⟩ :=
    stepCtEq so 4 0x6001_1c12#32 (spF + 324#32) (spF + 164#32) c5 hCal.2.2.2.2.2.2
      ⟨hVCal.1, hVCal.2⟩ (hVSl 81 10 m3W (by decide) (by decide))
      (hVSl 41 10 m4W (by decide) (by decide)) (by decide) hAt19 (by sep_perm [rS])
      hm3Bnd hm4Bnd rfl rfl rfl
  let eqY := st20.mach.data.regs.get .a0
  obtain ⟨st21, cW20, hAt21, hBBA0⟩ :=
    stepBlackBox 4 0x6001_1c20#32 ((eqY &&& (0#32 + eqX)) &&& 255#32) c5 (by omega)
      ⟨hVCal.1, hVCal.2⟩ (by decide) hAt20 (by sep_perm) rfl
  obtain ⟨kF, stF, hBF, hLF, hPcF, hSpOut, hA0F, hCalF, hMemF⟩ :=
    exitSave5Run 8 0x6001_1c40#32
      (if (0#32 : BitVec 32).ult (st21.mach.data.regs.X10 &&& 255#32) then 1#32 else 0#32)
      hcRet hRaAl (hVSl 171 5 svW (by decide) (by decide)) hAt21 (by sep_perm [rSv])
      hsv0 hsv1 hsv2 hsv3 hsv4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [BitVec.add_assoc]; simp) rfl
  obtain ⟨stkW', hGlue⟩ :=
    glueStk176 spF stkW qx qy qz qt m4W c2y c2z c2t m3W p4y p4z idX idY idZ idT t1W t2W svW
  have hIff :=
    mul8_neg_check_iff_smallOrder P ⟨feVal qx, feVal qy, feVal qz, feVal qt⟩ hqx8 hqy8 hqz8
  have hXCheck : (eqX = 1#32) ↔ (feVal qx * 1) % p25519 = (0 * feVal qz) % p25519 := by
    rw [hEqXIff, ht1Mod, ht2Mod, feVal_congr idZ roOneW hidZEq, hOneVal, hidXVal]; rfl
  have hYCheck : (eqY = 1#32) ↔ (feVal qy * 1) % p25519 = (1 * feVal qz) % p25519 := by
    rw [hEqYIff, hm3Mod, hm4Mod, feVal_congr idZ roOneW hidZEq, feVal_congr idY roOneW hidYEq,
      hOneVal]
    rfl
  have hFinBit : (stF.mach.data.regs.get .a0 = 0#32 ∨ stF.mach.data.regs.get .a0 = 1#32) ∧
      (stF.mach.data.regs.get .a0 = 1#32 ↔ (eqX = 1#32 ∧ eqY = 1#32)) := by
    have hX10 : st21.mach.data.regs.X10 =
      (((eqY &&& (0#32 + eqX)) &&& 255#32).setWidth 8).zeroExtend 32 := hBBA0
    rw [hA0F, hX10]
    have hBit : ∀ (x y : BitVec 32), (x = 0#32 ∨ x = 1#32) → (y = 0#32 ∨ y = 1#32) →
        let b := if (0#32 : BitVec 32).ult
          ((((y &&& (0#32 + x)) &&& 255#32).setWidth 8).zeroExtend 32 &&& 255#32) then 1#32
          else 0#32
        (b = 0#32 ∨ b = 1#32) ∧ (b = 1#32 ↔ (x = 1#32 ∧ y = 1#32)) := fun x y hx hy => by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    exact hBit eqX eqY hEqXB hEqYB
  refine ⟨kF, stF, cW20, stkW', hBF, hLF, hPcF, hSpOut.trans hSpF, hCalF, ?_, hFinBit.1,
    hFinBit.2.trans ((and_congr hXCheck hYCheck).trans hIff)⟩
  dsimp only [rFix, rPad, rS, rOne] at hMemF
  change stF.mach.data.dmem =⋆ (CryptoRegionV2.word spCal calWords cW20).asSep ⋆
    (CryptoRegionV2.word spF 176 stkW').asSep ⋆
    ExtPointRegion pIn xW yW zW tW ⋆ (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame
  rw [← hGlue, hOneEq]; fperm hMemF

/-! ## 6. `EdwardsPoint + ProjectiveNielsPoint` (`0x6001_0c24`) & `-` (`0x6001_16ee`) -/

private theorem splitStk96 (spF : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word spF 96 w).asSep =
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 0)) 10 w).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 10)) 10 (fun i => w (10 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 20)) 10 (fun i => w (20 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 30)) 10 (fun i => w (30 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 40)) 10 (fun i => w (40 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 50)) 10 (fun i => w (50 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 60)) 10 (fun i => w (60 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 70)) 10 (fun i => w (70 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 80)) 10 (fun i => w (80 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 90)) 6 (fun i => w (90 + i))).asSep := by
  have h0 := word_split_off spF 0 10 10 86 96 w
  simp only [Nat.zero_add, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at h0 ⊢
  rw [h0, word_split_off spF 10 10 20 76 86, word_split_off spF 20 10 30 66 76,
      word_split_off spF 30 10 40 56 66, word_split_off spF 40 10 50 46 56,
      word_split_off spF 50 10 60 36 46, word_split_off spF 60 10 70 26 36,
      word_split_off spF 70 10 80 16 26, word_split_off spF 80 10 90 6 16]
  sep_perm

private theorem glueStk96 (spF : BitVec 32) (w0 w1 w2 w3 w4 w5 w6 w7 w8 sv : Nat → BitVec 32) :
    ∃ stkW' : Nat → BitVec 32,
      (CryptoRegionV2.word spF 10 w0).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 10)) 10 w1).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 20)) 10 w2).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 30)) 10 w3).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 40)) 10 w4).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 50)) 10 w5).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 60)) 10 w6).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 70)) 10 w7).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 80)) 10 w8).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 90)) 6 sv).asSep =
      (CryptoRegionV2.word spF 96 stkW').asSep := by
  obtain ⟨g1, h1⟩ := glue2 (b := spF) (n1 := 10) (n2 := 10) w0 w1 (by decide)
  obtain ⟨g2, h2⟩ := glue2 (b := spF) (n1 := 20) (n2 := 10) g1 w2 (by decide)
  obtain ⟨g3, h3⟩ := glue2 (b := spF) (n1 := 30) (n2 := 10) g2 w3 (by decide)
  obtain ⟨g4, h4⟩ := glue2 (b := spF) (n1 := 40) (n2 := 10) g3 w4 (by decide)
  obtain ⟨g5, h5⟩ := glue2 (b := spF) (n1 := 50) (n2 := 10) g4 w5 (by decide)
  obtain ⟨g6, h6⟩ := glue2 (b := spF) (n1 := 60) (n2 := 10) g5 w6 (by decide)
  obtain ⟨g7, h7⟩ := glue2 (b := spF) (n1 := 70) (n2 := 10) g6 w7 (by decide)
  obtain ⟨g8, h8⟩ := glue2 (b := spF) (n1 := 80) (n2 := 10) g7 w8 (by decide)
  obtain ⟨stkW', h9⟩ := glue2 (b := spF) (n1 := 90) (n2 := 6) g8 sv (by decide)
  refine ⟨stkW', ?_⟩
  rw [← h9, ← h8, ← h7, ← h6, ← h5, ← h4, ← h3, ← h2, ← h1]

/-- Shared prologue + `Y + X` / `Y - X` preparation for `add_niels` and `sub_niels`. -/
private theorem niels_enter_ypx_ymx (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (calWords : Nat)
    (hCal : cb.memcpyStack ≤ calWords ∧ cb.subStack ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (pcEntry ra0 pcAdd1 ra1 ra2 : BitVec 32)
    (spCal pOut pP pQ : BitVec 32) (calW stkW : Nat → BitVec 32)
    (o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 pcEntry)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 96)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hA2 : st.mach.data.regs.get .a2 = pQ) (hRa : st.mach.data.regs.get .ra = ra)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 96)
    (hVP : ExtPointValid pP)
    (hBPx : Fe2625Bnd (2 ^ 26) pxW) (hBPy : Fe2625Bnd (2 ^ 26) pyW)
    (hAl0 : ra0.toNat % 2 = 0) (hAl1 : ra1.toNat % 2 = 0) (hAl2 : ra2.toNat % 2 = 0)
    (hL1 : boot0CheckTrace (add10Body pcAdd1 .s1 .a1 .a2 .a3))
    (hB1 : boot0FetchDecode (pcAdd1 + 12#32) = some (4, ⟨.BNE .s1 .a0 (.int64 (-12))⟩))
    (hAlA1 : (pcAdd1 + 12#32 + (-12 : Int64).toBitVec.setWidth 32).toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 96 stkW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame)
    (hEnter :
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let svOff := BitVec.ofNat 32 (4 * 90)
      let svInit := fun i => stkW (90 + i)
      (cryptoSymRunV2 17 ⟨pcEntry,
        mkCryptoRegsV2 st.mach.data.regs
          [(.sp, .ptr 0 (spF + svOff) 24#32), (.a0, .val pOut), (.a1, .val pP), (.a2, .val pQ),
           (.ra, .val ra)],
        ⟨.word (spF + svOff) 6 svInit, .empty, .empty, .empty, .empty, .empty⟩⟩).map
        (fun cs => match cs with
          | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
            let w := match r0 with | .word _ _ f => f | _ => svInit
            (pc, (regs.get .sp).eval, cal12OfSym regs,
             ((regs.get .ra).eval, (regs.get .a0).eval, (regs.get .a1).eval, (regs.get .a2).eval),
             (w 0, w 1, w 2, w 3, w 4, w 5),
             (r0.base, r0.size, match r0 with | .word _ _ _ => true | _ => false),
             r1, r2, r3, r4, r5)) =
        some (0x6001_3df4#32, (spF + 360#32) + (-360 : Int64).toBitVec.setWidth 32,
              { cal12OfRf st.mach.data.regs with
                s0 := 0#32 + pP, s1 := (spF + 360#32) + (-200 : Int64).toBitVec.setWidth 32,
                s2 := 0#32 + pOut, s3 := pP + 40#32, s4 := 0#32 + pQ },
              (ra0, (spF + 360#32) + (-200 : Int64).toBitVec.setWidth 32,
               0#32 + (pP + 40#32), 40#32),
              (st.mach.data.regs.X20, st.mach.data.regs.X19, st.mach.data.regs.X18,
               st.mach.data.regs.X9, st.mach.data.regs.X8, ra),
              (spF + svOff, 24, true), .empty, .empty, .empty, .empty, .empty))
    (hRun1 : ∀ (rf : RegFile 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c1 := { cal12OfRf st.mach.data.regs with
        s0 := pP, s1 := spF + 160#32, s2 := pOut, s3 := pP + 40#32, s4 := pQ }
      cAluRunCheck 2 rf ra0 spF c1
        (fun r => ((r.get .s1).eval, (r.get .a1).eval, (r.get .a0).eval))
        pcAdd1 spF c1 (spF + 160#32, 0#32 + pP, spF + 200#32))
    (hRun2 : ∀ (rf : RegFile 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { cal12OfRf st.mach.data.regs with
        s0 := pP, s1 := spF + BitVec.ofNat 32 (4 * 40) + 40#32,
        s2 := pOut, s3 := pP + 40#32, s4 := pQ }
      cAluRunCheck 5 rf (pcAdd1 + 16#32) spF c2
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
        0x6001_3df4#32 spF c2 (ra1, spF + 200#32, 0#32 + (pP + 40#32), 40#32))
    (hRun3 : ∀ (rf : RegFile 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { cal12OfRf st.mach.data.regs with
        s0 := pP, s1 := spF + BitVec.ofNat 32 (4 * 40) + 40#32,
        s2 := pOut, s3 := pP + 40#32, s4 := pQ }
      cAluRunCheck 4 rf ra1 spF c2
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
        PC_FE2625_SUB_ASSIGN spF c2 (ra2, spF + 200#32, 0#32 + pP)) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    let rS (o : Nat) w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 w).asSep
    let rO (o : Nat) w := (CryptoRegionV2.word (pOut + BitVec.ofNat 32 (4 * o)) 10 w).asSep
    let rP (o : Nat) w := (CryptoRegionV2.word (pP + BitVec.ofNat 32 (4 * o)) 10 w).asSep
    let rQ (o : Nat) w := (CryptoRegionV2.word (pQ + BitVec.ofNat 32 (4 * o)) 10 w).asSep
    let c2 : CurveCal12 :=
      { cal12OfRf st.mach.data.regs with
        s0 := pP, s1 := spF + BitVec.ofNat 32 (4 * 40) + 40#32,
        s2 := pOut, s3 := pP + 40#32, s4 := pQ }
    ∃ (st5 : MmioState 32) (cW3 ypxW ymxW svW : Nat → BitVec 32),
      CurveAt env st st5 ra2 spF c2
        ((CryptoRegionV2.word spCal calWords cW3).asSep ⋆
         rS 0 stkW ⋆ rS 10 (fun i => stkW (10 + i)) ⋆ rS 20 (fun i => stkW (20 + i)) ⋆
         rS 30 (fun i => stkW (30 + i)) ⋆ rS 40 ypxW ⋆ rS 50 ymxW ⋆
         rS 60 (fun i => stkW (60 + i)) ⋆ rS 70 (fun i => stkW (70 + i)) ⋆
         rS 80 (fun i => stkW (80 + i)) ⋆
         (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 90)) 6 svW).asSep ⋆
         rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆
         rP 0 pxW ⋆ rP 10 pyW ⋆ rP 20 pzW ⋆ rP 30 ptW ⋆
         rQ 0 q0 ⋆ rQ 10 q1 ⋆ rQ 20 q2 ⋆ rQ 30 q3 ⋆ frame) ∧
      feVal ypxW = feVal pyW + feVal pxW ∧ Fe2625Bnd (2 ^ 27) ypxW ∧
      feVal ymxW % p25519 = feSub (feVal pyW) (feVal pxW) ∧ Fe2625Bnd (2 ^ 26) ymxW ∧
      svW 0 = st.mach.data.regs.X20 ∧ svW 1 = st.mach.data.regs.X19 ∧
      svW 2 = st.mach.data.regs.X18 ∧ svW 3 = st.mach.data.regs.X9 ∧
      svW 4 = st.mach.data.regs.X8 ∧ svW 5 = ra := by
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  let c0 := cal12OfRf st.mach.data.regs
  have hSpF : (spF + 360#32) + 24#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 96)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (360#32 : BitVec 32) + 24#32 = BitVec.ofNat 32 (4 * 96) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  let rC w := (CryptoRegionV2.word spCal calWords w).asSep
  let rS (o : Nat) w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rO (o : Nat) w := (CryptoRegionV2.word (pOut + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rP (o : Nat) w := (CryptoRegionV2.word (pP + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let rQ (o : Nat) w := (CryptoRegionV2.word (pQ + BitVec.ofNat 32 (4 * o)) 10 w).asSep
  let stk10 := fun i => stkW (10 + i); let stk20 := fun i => stkW (20 + i)
  let stk30 := fun i => stkW (30 + i); let stk40 := fun i => stkW (40 + i)
  let stk50 := fun i => stkW (50 + i); let stk60 := fun i => stkW (60 + i)
  let stk70 := fun i => stkW (70 + i); let stk80 := fun i => stkW (80 + i)
  have hVSl : ∀ o m (_w : Nat → BitVec 32), 0 < m → o + m ≤ 96 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m _ hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVP' : ∀ o (_w : Nat → BitVec 32), o + 10 ≤ 40 →
      WordNoWrap (pP + BitVec.ofNat 32 (4 * o)) 10 := fun o _ h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVP (by decide) h
  have hExtO : ExtPointRegion pOut o0 o1 o2 o3 = rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 := by
    unfold ExtPointRegion; dsimp only [rO]
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hExtP : ExtPointRegion pP pxW pyW pzW ptW =
      rP 0 pxW ⋆ rP 10 pyW ⋆ rP 20 pzW ⋆ rP 30 ptW := by
    unfold ExtPointRegion; dsimp only [rP]
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hExtQ : ExtPointRegion pQ q0 q1 q2 q3 = rQ 0 q0 ⋆ rQ 10 q1 ⋆ rQ 20 q2 ⋆ rQ 30 q3 := by
    unfold ExtPointRegion; dsimp only [rQ]
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  let fr0 := rC calW ⋆ rS 0 stkW ⋆ rS 10 stk10 ⋆ rS 20 stk20 ⋆ rS 30 stk30 ⋆ rS 40 stk40 ⋆
    rS 50 stk50 ⋆ rS 60 stk60 ⋆ rS 70 stk70 ⋆ rS 80 stk80 ⋆
    rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆
    rP 0 pxW ⋆ rP 10 pyW ⋆ rP 20 pzW ⋆ rP 30 ptW ⋆
    rQ 0 q0 ⋆ rQ 10 q1 ⋆ rQ 20 q2 ⋆ rQ 30 q3 ⋆ frame
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 90)) 6 (fun i => stkW (90 + i))).asSep ⋆
        fr0 := by
    change st.mach.data.dmem =⋆ rC calW ⋆ (CryptoRegionV2.word spF 96 stkW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame at hMem
    rw [splitStk96, hExtO, hExtP, hExtQ] at hMem
    dsimp only [fr0, rS, stk10, stk20, stk30, stk40, stk50, stk60, stk70, stk80]
    fperm hMem
  let c0P : CurveCal12 :=
    { c0 with s0 := 0#32 + pP, s1 := (spF + 360#32) + (-200 : Int64).toBitVec.setWidth 32,
              s2 := 0#32 + pOut, s3 := pP + 40#32, s4 := 0#32 + pQ }
  obtain ⟨st1, _, svW, hAt1, hR1, hO1, hsv0, hsv1, hsv2, hsv3, hsv4, hsv5⟩ :=
    enterSave6Run fr0 17
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      0x6001_3df4#32 ((spF + 360#32) + (-360 : Int64).toBitVec.setWidth 32) c0P
      (ra0, (spF + 360#32) + (-200 : Int64).toBitVec.setWidth 32, 0#32 + (pP + 40#32), 40#32)
      hPc (hSp.trans hSpF.symm) hA0 hA1 hA2 hRa (hVSl 90 6 stkW (by decide) (by decide)) hM0
      (by rw [BitVec.add_assoc]; simp) hEnter
  let rSv := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 90)) 6 svW).asSep
  let c1 : CurveCal12 :=
    { c0 with s0 := pP, s1 := spF + 160#32, s2 := pOut, s3 := pP + 40#32, s4 := pQ }
  have hAt1' : CurveAt env st st1 0x6001_3df4#32 spF c1 (rSv ⋆ fr0) := hAt1.updCal (by
    dsimp only [c0P, c1, c0]
    exact CurveCal12.ext (BitVec.zero_add pP) (by rw [BitVec.add_assoc]; rfl)
      (BitVec.zero_add pOut) rfl (BitVec.zero_add pQ) rfl rfl rfl rfl rfl rfl rfl)
  obtain ⟨_, hVTM0, hSpTM0, hSpEqM0⟩ := carve_top_stack_nw cb.hMemcpyPos (calW := calW) hCal.1 hVCal
  let frM0 := rSv ⋆ rS 0 stkW ⋆ rS 10 stk10 ⋆ rS 20 stk20 ⋆ rS 30 stk30 ⋆ rS 50 stk50 ⋆
    rS 60 stk60 ⋆ rS 70 stk70 ⋆ rS 80 stk80 ⋆
    rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆
    rP 0 pxW ⋆ rP 20 pzW ⋆ rP 30 ptW ⋆
    rQ 0 q0 ⋆ rQ 10 q1 ⋆ rQ 20 q2 ⋆ rQ 30 q3 ⋆ frame
  have hM1' : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - cb.memcpyStack)))
        cb.memcpyStack (fun i => calW (calWords - cb.memcpyStack + i))).asSep ⋆
      rS 40 stk40 ⋆ rP 10 pyW ⋆
      ((CryptoRegionV2.word spCal (calWords - cb.memcpyStack) calW).asSep ⋆ frM0) := by
    have hM := hAt1'.2.2.2.2.2; dsimp -failIfUnchanged only [fr0, frM0, rC] at hM ⊢
    rw [hSpEqM0] at hM; fperm hM
  obtain ⟨_, st2, tW0, s4Init, hBm0, hLm0, hPc2, hSp2, hC2', hM2', hs4Eq⟩ :=
    cb.memcpy40 st1 ((CryptoRegionV2.word spCal (calWords - cb.memcpyStack) calW).asSep ⋆ frM0)
      _ (spF + BitVec.ofNat 32 (4 * 40)) (pP + BitVec.ofNat 32 (4 * 10)) _ stk40 pyW ra0
      hAt1'.2.2.1 (hAt1'.2.2.2.1.trans hSpTM0.symm)
      (by rw [(hR1 .a0).trans (congrArg (fun x => x.2.1) hO1), BitVec.add_assoc]; rfl)
      (by simpa using (hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO1))
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO1))
      ((hR1 .ra).trans (congrArg Prod.fst hO1)) hAl0
      hVTM0 (hVSl 40 10 stk40 (by decide) (by decide)) (hVP' 10 pyW (by decide)) hM1'
  let cW1 : Nat → BitVec 32 := fun i =>
    if i < calWords - cb.memcpyStack then calW i else tW0 (i - (calWords - cb.memcpyStack))
  have hAt2 : CurveAt env st st2 ra0 spF c1 (rC cW1 ⋆ rS 40 s4Init ⋆ rP 10 pyW ⋆ frM0) := by
    rcases hAt1'.1 with ⟨_, hB0⟩
    refine ⟨⟨_, hB0.trans hBm0⟩, hLm0.trans hAt1'.2.1, hPc2, hSp2.trans hSpTM0,
      (cal12_eq_of_curveCalleeRegs hC2').trans hAt1'.2.2.2.2.1, ?_⟩
    dsimp only [rC, rS, rP]
    rw [← glue_top_stack calW tW0 hCal.1 (by have := hVCal.2; omega)]; fperm hM2'
  let c2 : CurveCal12 := { c1 with s1 := spF + BitVec.ofNat 32 (4 * 40) + 40#32 }
  have hBack1 : pcAdd1 + 12#32 + (-12 : Int64).toBitVec.setWidth 32 = pcAdd1 := by
    rw [BitVec.add_assoc]; simp
  obtain ⟨st3, ypxW, hAt3, hYpXVal, hYpXBnd⟩ :=
    stepAdd10 2 pcAdd1 .s1 .a1 .a0 .a2 .a3 (spF + 160#32) (0#32 + pP) (spF + 200#32) c1
      (by decide) hL1 hB1 hAlA1 hBack1 (by decide)
      (hVSl 40 10 s4Init (by decide) (by decide)) (hVP' 0 pxW (by decide)) hAt2
      (by sep_perm [frM0, rC, rS, rP])
      (fun i hi => by rw [hs4Eq i hi]; exact hBPy i hi) hBPx (by decide)
      rfl (by simp) (by rw [BitVec.add_assoc spF]; rfl) (hRun1 _)
  obtain ⟨st4, cW2, s5Init, hAt4, hs5Eq⟩ :=
    stepMemcpyRun cb 5 ra1 (spF + 200#32) (0#32 + (pP + 40#32)) c2 hCal.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 50 10 stk50 (by decide) (by decide)) (hVP' 10 pyW (by decide)) hAl1 hAt3
      (by sep_perm [rC, rS, rP]) rfl (by simp) (hRun2 _)
  obtain ⟨st5, cW3, ymxW, hAt5, hYmXMod, hYmXBnd⟩ :=
    stepSubRun cb 4 ra2 (spF + 200#32) (0#32 + pP) c2 hCal.2 ⟨hVCal.1, hVCal.2⟩
      (hVSl 50 10 s5Init (by decide) (by decide)) (hVP' 0 pxW (by decide)) hAl2 hAt4
      (by sep_perm [rC, rS, rP])
      (fun i hi => by rw [hs5Eq i hi]; exact Nat.lt_trans (hBPy i hi) (by decide))
      (fun i hi => Nat.lt_trans (hBPx i hi) (by decide)) rfl (by simp) (hRun3 _)
  refine ⟨st5, cW3, ypxW, ymxW, svW, hAt5.reframe (by
    dsimp only [spF, rC, rS, rO, rP, rQ, rSv, stk10, stk20, stk30, stk60, stk70, stk80] at *
    sep_perm),
    by rw [hYpXVal, feVal_congr s4Init pyW hs4Eq], hYpXBnd,
    by rw [hYmXMod, feVal_congr s5Init pyW hs5Eq], hYmXBnd,
    hsv0, hsv1, hsv2, hsv3, hsv4, hsv5⟩

/-- Shared 4-field output store + `exitSave6Run` + `glueStk96` epilogue for `add`/`sub_niels`. -/
private theorem niels_store4_exit (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (calWords : Nat) (hMc : cb.memcpyStack ≤ calWords)
    (st st17 : MmioState 32) (frame : Mem 32 → Prop)
    (pc17 ra1 ra2 ra3 ra4 pcRet : BitVec 32) (cLast : CurveCal12)
    (spCal pOut pP pQ : BitVec 32)
    (cW12 yS m1W ttW zzW ypxW ymxW tS xS zS svW : Nat → BitVec 32)
    (o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32) (ra : BitVec 32)
    (hRaAl : ra.toNat % 2 = 0)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 96)
    (hVOut : ExtPointValid pOut)
    (hAl1 : ra1.toNat % 2 = 0) (hAl2 : ra2.toNat % 2 = 0)
    (hAl3 : ra3.toNat % 2 = 0) (hAl4 : ra4.toNat % 2 = 0)
    (hcRet : boot0FetchDecode pcRet = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hsv0 : svW 0 = st.mach.data.regs.X20) (hsv1 : svW 1 = st.mach.data.regs.X19)
    (hsv2 : svW 2 = st.mach.data.regs.X18) (hsv3 : svW 3 = st.mach.data.regs.X9)
    (hsv4 : svW 4 = st.mach.data.regs.X8) (hsv5 : svW 5 = ra)
    (hHi : cLast.s5 = st.mach.data.regs.X21 ∧ cLast.s6 = st.mach.data.regs.X22 ∧
           cLast.s7 = st.mach.data.regs.X23 ∧ cLast.s8 = st.mach.data.regs.X24 ∧
           cLast.s9 = st.mach.data.regs.X25 ∧ cLast.s10 = st.mach.data.regs.X26 ∧
           cLast.s11 = st.mach.data.regs.X27)
    (hAt17 :
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let rS (o : Nat) w := (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) 10 w).asSep
      let rO (o : Nat) w := (CryptoRegionV2.word (pOut + BitVec.ofNat 32 (4 * o)) 10 w).asSep
      let rP (o : Nat) w := (CryptoRegionV2.word (pP + BitVec.ofNat 32 (4 * o)) 10 w).asSep
      let rQ (o : Nat) w := (CryptoRegionV2.word (pQ + BitVec.ofNat 32 (4 * o)) 10 w).asSep
      CurveAt env st st17 pc17 spF cLast
        ((CryptoRegionV2.word spCal calWords cW12).asSep ⋆
         rS 0 yS ⋆ rS 10 m1W ⋆ rS 20 ttW ⋆ rS 30 zzW ⋆ rS 40 ypxW ⋆ rS 50 ymxW ⋆
         rS 60 tS ⋆ rS 70 xS ⋆ rS 80 zS ⋆
         (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * 90)) 6 svW).asSep ⋆
         rO 0 o0 ⋆ rO 10 o1 ⋆ rO 20 o2 ⋆ rO 30 o3 ⋆
         rP 0 pxW ⋆ rP 10 pyW ⋆ rP 20 pzW ⋆ rP 30 ptW ⋆
         rQ 0 q0 ⋆ rQ 10 q1 ⋆ rQ 20 q2 ⋆ rQ 30 q3 ⋆ frame))
    (hR1 : ∀ (rf : RegFile 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      cAluRunCheck 5 rf pc17 spF cLast
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
        0x6001_3df4#32 spF cLast (ra1, 0#32 + pOut, spF + 280#32, 40#32))
    (hR2 : ∀ (rf : RegFile 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      cAluRunCheck 5 rf ra1 spF cLast
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
        0x6001_3df4#32 spF cLast (ra2, pOut + 40#32, 0#32 + spF, 40#32))
    (hR3 : ∀ (rf : RegFile 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      cAluRunCheck 5 rf ra2 spF cLast
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
        0x6001_3df4#32 spF cLast (ra3, pOut + 80#32, spF + 320#32, 40#32))
    (hR4 : ∀ (rf : RegFile 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      cAluRunCheck 5 rf ra3 spF cLast
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
        0x6001_3df4#32 spF cLast (ra4, pOut + 120#32, spF + 240#32, 40#32))
    (hRE : ∀ (rf : RegFile 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let svOff := BitVec.ofNat 32 (4 * 90)
      (cryptoSymRunV2 7 ⟨ra4,
        mkCryptoRegsV2 rf [(.sp, .ptr 0 (spF + svOff) (-svOff))],
        ⟨.word (spF + svOff) 6 svW, .empty, .empty, .empty, .empty, .empty⟩⟩).map
        (fun cs => match cs with
          | ⟨pc, regs, mem⟩ =>
            (mem, pc, (regs.get .sp).eval, (regs.get .ra).eval, cal12OfSym regs)) =
        some (⟨.word (spF + svOff) 6 svW, .empty, .empty, .empty, .empty, .empty⟩,
              pcRet, (spF + svOff) + 24#32, svW 5,
              { cal12OfRf rf with
                s0 := svW 4, s1 := svW 3, s2 := svW 2, s3 := svW 1, s4 := svW 0 })) :
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 96)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 96 stkW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
        ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) ∧
      (∀ i < 10, cxW i = xS i) ∧ (∀ i < 10, cyW i = yS i) ∧
      (∀ i < 10, czW i = zS i) ∧ (∀ i < 10, ctW i = tS i) := by
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hSpF : (spF + 360#32) + 24#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 96)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (360#32 : BitVec 32) + 24#32 = BitVec.ofNat 32 (4 * 96) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  have hVSl : ∀ o m (_w : Nat → BitVec 32), 0 < m → o + m ≤ 96 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m _ hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVO : ∀ o (_w : Nat → BitVec 32), o + 10 ≤ 40 →
      WordNoWrap (pOut + BitVec.ofNat 32 (4 * o)) 10 := fun o _ h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVOut (by decide) h
  dsimp only at hAt17
  obtain ⟨st18, cW13, cxW, hAt18, hCxEq⟩ :=
    stepMemcpyRun cb 5 ra1 (0#32 + pOut) (spF + 280#32) cLast hMc ⟨hVCal.1, hVCal.2⟩
      (hVO 0 o0 (by decide)) (hVSl 70 10 xS (by decide) (by decide)) hAl1 hAt17
      (by sep_perm) (by simp) rfl (hR1 _)
  obtain ⟨st19, cW14, cyW, hAt19, hCyEq⟩ :=
    stepMemcpyRun cb 5 ra2 (pOut + 40#32) (0#32 + spF) cLast hMc ⟨hVCal.1, hVCal.2⟩
      (hVO 10 o1 (by decide)) (hVSl 0 10 yS (by decide) (by decide)) hAl2 hAt18
      (by sep_perm) rfl (by simp) (hR2 _)
  obtain ⟨st20, cW15, czW, hAt20, hCzEq⟩ :=
    stepMemcpyRun cb 5 ra3 (pOut + 80#32) (spF + 320#32) cLast hMc ⟨hVCal.1, hVCal.2⟩
      (hVO 20 o2 (by decide)) (hVSl 80 10 zS (by decide) (by decide)) hAl3 hAt19
      (by sep_perm) rfl rfl (hR3 _)
  obtain ⟨st21, cW16, ctW, hAt21, hCtEq⟩ :=
    stepMemcpyRun cb 5 ra4 (pOut + 120#32) (spF + 240#32) cLast hMc ⟨hVCal.1, hVCal.2⟩
      (hVO 30 o3 (by decide)) (hVSl 60 10 tS (by decide) (by decide)) hAl4 hAt20
      (by sep_perm) rfl rfl (hR4 _)
  obtain ⟨kF, stF, hBF, hLF, hPcF, hSpOut, hCalF, hMemF⟩ :=
    exitSave6Run 7 pcRet hcRet hRaAl (hVSl 90 6 svW (by decide) (by decide)) hAt21
      (by sep_perm) hsv0 hsv1 hsv2 hsv3 hsv4 hsv5 hHi
      (by rw [BitVec.add_assoc]; simp) (hRE _)
  obtain ⟨stkW', hGlue⟩ := glueStk96 spF yS m1W ttW zzW ypxW ymxW tS xS zS svW
  refine ⟨kF, stF, cW16, stkW', cxW, cyW, czW, ctW, hBF, hLF, hPcF, hSpOut.trans hSpF, hCalF,
    ?_, hCxEq, hCyEq, hCzEq, hCtEq⟩
  unfold ExtPointRegion
  dsimp only [spF] at hGlue hMemF
  rw [← hGlue]
  rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl] at hMemF
  simp only [BitVec.add_zero] at hMemF
  fperm hMemF

private theorem chk_add_all :
    boot0CheckTrace (add10Body 0x6001_0c5e#32 .s1 .a1 .a2 .a3) ∧
    boot0FetchDecode (0x6001_0c5e#32 + 12#32) = some (4, ⟨.BNE .s1 .a0 (.int64 (-12))⟩) ∧
    boot0CheckTrace (add10Body 0x6001_0ce2#32 .s1 .s0 .a1 .a2) ∧
    boot0FetchDecode (0x6001_0ce2#32 + 12#32) = some (4, ⟨.BNE .s1 .a0 (.int64 (-12))⟩) ∧
    boot0CheckTrace (add10Body 0x6001_0d14#32 .s0 .s1 .a1 .a2) ∧
    boot0FetchDecode (0x6001_0d14#32 + 12#32) = some (4, ⟨.BNE .s0 .a0 (.int64 (-12))⟩) ∧
    boot0CheckTrace (add10Body 0x6001_0d3a#32 .s0 .a0 .a2 .a3) ∧
    boot0FetchDecode (0x6001_0d3a#32 + 12#32) = some (4, ⟨.BNE .s0 .a1 (.int64 (-12))⟩) ∧
    boot0FetchDecode 0x6001_0db6#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

public theorem bao1xBoot0_ed_add_niels_correct (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (calWords : Nat)
    (hCal : cb.memcpyStack ≤ calWords ∧ cb.subStack ≤ calWords ∧ 224 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut pP pQ : BitVec 32) (calW stkW : Nat → BitVec 32)
    (o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32) (Q : ExtPoint) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_ADD_NIELS)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 96)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hA2 : st.mach.data.regs.get .a2 = pQ)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 96)
    (hVOut : ExtPointValid pOut) (hVP : ExtPointValid pP) (hVQ : ExtPointValid pQ)
    (hBPx : Fe2625Bnd (2 ^ 26) pxW) (hBPy : Fe2625Bnd (2 ^ 26) pyW)
    (hBPz : Fe2625Bnd (2 ^ 26) pzW) (hBPt : Fe2625Bnd (2 ^ 26) ptW)
    (hBQ0 : Fe2625Bnd (2 ^ 27) q0) (hBQ1 : Fe2625Bnd (2 ^ 27) q1)
    (hBQ2 : Fe2625Bnd (2 ^ 27) q2) (hBQ3 : Fe2625Bnd (2 ^ 27) q3)
    (hQ0 : feVal q0 % p25519 = (extToProjNiels Q).YpX)
    (hQ1 : feVal q1 % p25519 = (extToProjNiels Q).YmX)
    (hQ2 : feVal q2 % p25519 = (extToProjNiels Q).Z)
    (hQ3 : feVal q3 % p25519 = (extToProjNiels Q).T2d)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 96 stkW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 96)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 96 stkW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
        ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) ∧
      (CurveCompletedPoint.mk (feVal cxW) (feVal cyW) (feVal czW) (feVal ctW)).toExtended =
        edPointAdd P Q ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (3 * 2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  intro P
  obtain ⟨hL1, hB1, hL2, hB2, hL3, hB3, hL4, hB4, hcRet⟩ := chk_add_all
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hVSl : ∀ o m, 0 < m → o + m ≤ 96 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVP' : ∀ o, o + 10 ≤ 40 → WordNoWrap (pP + BitVec.ofNat 32 (4 * o)) 10 := fun o h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVP (by decide) h
  have hVQ' : ∀ o, o + 10 ≤ 40 → WordNoWrap (pQ + BitVec.ofNat 32 (4 * o)) 10 := fun o h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVQ (by decide) h
  obtain ⟨st5, cW3, ypxW, ymxW, svW, hAt5, hYpXVal, hYpXBnd, hYmXMod, hYmXBnd,
          hsv0, hsv1, hsv2, hsv3, hsv4, hsv5⟩ :=
    niels_enter_ypx_ymx env cb calWords ⟨hCal.1, hCal.2.1⟩ st frame
      PC_ED_ADD_NIELS 0x6001_0c5a#32 0x6001_0c5e#32 0x6001_0c7e#32 0x6001_0c8a#32
      spCal pOut pP pQ calW stkW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 ra
      hPc hSp hA0 hA1 hA2 hRa hVCal hVStk hVP hBPx hBPy
      (by decide) (by decide) (by decide) hL1 hB1 (by decide) hMem
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  dsimp only at hAt5
  let c2 : CurveCal12 :=
    { cal12OfRf st.mach.data.regs with
      s0 := pP, s1 := spF + BitVec.ofNat 32 (4 * 40) + 40#32,
      s2 := pOut, s3 := pP + 40#32, s4 := pQ }
  let c3 : CurveCal12 := { c2 with s0 := spF + 120#32 }
  let c4 : CurveCal12 := { c3 with s1 := spF + 240#32 }
  let c5 : CurveCal12 := { c4 with
    s0 := spF + BitVec.ofNat 32 (4 * 30) + 40#32, s1 := spF + BitVec.ofNat 32 (4 * 60) + 40#32 }
  let c6 : CurveCal12 := { c5 with s0 := 0#32 + spF }
  let c7 : CurveCal12 := { c6 with s1 := spF + 40#32 }
  let c8 : CurveCal12 := { c7 with
    s0 := spF + BitVec.ofNat 32 (4 * 0) + 40#32, s1 := spF + BitVec.ofNat 32 (4 * 10) + 40#32 }
  let c9 : CurveCal12 := { c8 with s0 := spF + 320#32 }
  let c10 : CurveCal12 := { c9 with s0 := spF + BitVec.ofNat 32 (4 * 80) + 40#32 }
  obtain ⟨st6, cW4, ppW, hAt6, hPPMod, hPPBnd⟩ :=
    stepMulRun 5 0x6001_0c98#32 (0#32 + spF) (spF + 160#32) (0#32 + pQ) c2
      hCal.2.2 ⟨hVCal.1, hVCal.2⟩ (hVSl 0 10 (by decide) (by decide))
      (hVSl 40 10 (by decide) (by decide)) (hVQ' 0 (by decide)) (by decide) hAt5
      (by sep_perm) hYpXBnd hBQ0 (by simp) rfl (by simp) rfl
  obtain ⟨st7, cW5, mmW, hAt7, hMMMod, hMMBnd⟩ :=
    stepMulRun 5 0x6001_0ca8#32 (spF + 40#32) (spF + 200#32) (pQ + 40#32) c2
      hCal.2.2 ⟨hVCal.1, hVCal.2⟩ (hVSl 10 10 (by decide) (by decide))
      (hVSl 50 10 (by decide) (by decide)) (hVQ' 10 (by decide)) (by decide) hAt6
      (by sep_perm) (fun i hi => Nat.lt_trans (hYmXBnd i hi) (by decide)) hBQ1 rfl rfl rfl rfl
  obtain ⟨st8, cW6, ttW, hAt8, hTTMod, hTTBnd⟩ :=
    stepMulRun 5 0x6001_0cba#32 (spF + 80#32) (pP + 120#32) (pQ + 120#32) c2
      hCal.2.2 ⟨hVCal.1, hVCal.2⟩ (hVSl 20 10 (by decide) (by decide))
      (hVP' 30 (by decide)) (hVQ' 30 (by decide)) (by decide) hAt7
      (by sep_perm) (fun i hi => Nat.lt_trans (hBPt i hi) (by decide)) hBQ3 rfl rfl rfl rfl
  obtain ⟨st9, cW7, zzW, hAt9, hZZMod, hZZBnd⟩ :=
    stepMulRun 6 0x6001_0cce#32 (spF + 120#32) (pP + 80#32) (pQ + 80#32) c3
      hCal.2.2 ⟨hVCal.1, hVCal.2⟩ (hVSl 30 10 (by decide) (by decide))
      (hVP' 20 (by decide)) (hVQ' 20 (by decide)) (by decide) hAt8
      (by sep_perm) (fun i hi => Nat.lt_trans (hBPz i hi) (by decide)) hBQ2 rfl rfl rfl rfl
  obtain ⟨st10, cW8, s6Init, hAt10, hs6Eq⟩ :=
    stepMemcpyRun cb 6 0x6001_0ce0#32 (spF + 240#32) (spF + 120#32) c4 hCal.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 60 10 (by decide) (by decide)) (hVSl 30 10 (by decide) (by decide)) (by decide)
      hAt9 (by sep_perm) rfl rfl rfl
  obtain ⟨st11, zz2W, hAt11, hZZ2Val, hZZ2Bnd⟩ :=
    stepAdd10 1 0x6001_0ce2#32 .s1 .s0 .a0 .a1 .a2 (spF + 240#32) (spF + 120#32) (spF + 280#32) c4
      (by decide) hL2 hB2 (by decide) rfl (by decide)
      (hVSl 60 10 (by decide) (by decide)) (hVSl 30 10 (by decide) (by decide)) hAt10
      (by sep_perm) (fun i hi => by rw [hs6Eq i hi]; exact hZZBnd i hi) hZZBnd
      (by decide) rfl rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
  obtain ⟨st12, cW9, s7Init, hAt12, hs7Eq⟩ :=
    stepMemcpyRun cb 6 0x6001_0d04#32 (spF + 280#32) (0#32 + spF) c6 hCal.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 70 10 (by decide) (by decide)) (hVSl 0 10 (by decide) (by decide)) (by decide)
      hAt11 (by sep_perm) rfl (by simp) rfl
  obtain ⟨st13, cW10, xS, hAt13, hXMod, hXBnd⟩ :=
    stepSubRun cb 5 0x6001_0d12#32 (spF + 280#32) (spF + 40#32) c7 hCal.2.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 70 10 (by decide) (by decide)) (hVSl 10 10 (by decide) (by decide))
      (by decide) hAt12 (by sep_perm)
      (fun i hi => by rw [hs7Eq i hi]; exact Nat.lt_trans (hPPBnd i hi) (by decide))
      (fun i hi => Nat.lt_trans (hMMBnd i hi) (by decide)) rfl rfl rfl
  obtain ⟨st14, yS, hAt14, hYVal, hYBnd⟩ :=
    stepAdd10 1 0x6001_0d14#32 .s0 .s1 .a0 .a1 .a2 (0#32 + spF) (spF + 40#32) (spF + 40#32) c7
      (by decide) hL3 hB3 (by decide) rfl (by decide)
      (hVSl 0 10 (by decide) (by decide)) (hVSl 10 10 (by decide) (by decide)) hAt13
      (by sep_perm) hPPBnd hMMBnd (by decide) (by simp) rfl (by simp) rfl
  obtain ⟨st15, cW11, s8Init, hAt15, hs8Eq⟩ :=
    stepMemcpyRun cb 6 0x6001_0d36#32 (spF + 320#32) (spF + 240#32) c9 hCal.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 80 10 (by decide) (by decide)) (hVSl 60 10 (by decide) (by decide)) (by decide)
      hAt14 (by sep_perm) rfl rfl rfl
  obtain ⟨st16, zS, hAt16, hZVal, hZBnd⟩ :=
    stepAdd10 2 0x6001_0d3a#32 .s0 .a0 .a1 .a2 .a3 (spF + 320#32) (spF + 80#32) (spF + 360#32) c9
      (by decide) hL4 hB4 (by decide) rfl (by decide)
      (hVSl 80 10 (by decide) (by decide)) (hVSl 20 10 (by decide) (by decide)) hAt15
      (by sep_perm) (fun i hi => by rw [hs8Eq i hi]; exact hZZ2Bnd i hi) hTTBnd
      (by decide) rfl rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
  obtain ⟨st17, cW12, tS, hAt17, hTMod, hTBnd⟩ :=
    stepSubRun cb 4 0x6001_0d56#32 (spF + 240#32) (spF + 80#32) c10 hCal.2.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 60 10 (by decide) (by decide)) (hVSl 20 10 (by decide) (by decide))
      (by decide) hAt16 (by sep_perm) hZZ2Bnd
      (fun i hi => Nat.lt_trans (hTTBnd i hi) (by decide)) rfl rfl rfl
  obtain ⟨kF, stF, cW16, stkW', cxW, cyW, czW, ctW, hBF, hLF, hPcF, hSpOut, hCalF, hMemF,
          hCxEq, hCyEq, hCzEq, hCtEq⟩ :=
    niels_store4_exit env cb calWords hCal.1 st st17 frame
      0x6001_0d56#32 0x6001_0d66#32 0x6001_0d78#32 0x6001_0d8a#32 0x6001_0d9c#32 0x6001_0db6#32
      c10 spCal pOut pP pQ cW12 yS mmW ttW zzW ypxW ymxW tS xS zS svW
      o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 ra hRaAl hVCal hVStk hVOut
      (by decide) (by decide) (by decide) (by decide) hcRet
      hsv0 hsv1 hsv2 hsv3 hsv4 hsv5 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (hAt17.reframe (by dsimp only [spF]; sep_perm))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hPP : feVal ppW % p25519 = feMul (feAdd P.Y P.X) (extToProjNiels Q).YpX := by
    rw [hPPMod, hYpXVal]
    exact feMul_mod_congr (by unfold feAdd; rw [Nat.mod_mod]) (hQ0.trans (feAdd_mod_p _ _).symm)
  have hMM : feVal mmW % p25519 = feMul (feSub P.Y P.X) (extToProjNiels Q).YmX := by
    rw [hMMMod]; exact feMul_mod_congr (by rw [hYmXMod, feSub_mod_p])
      (hQ1.trans (feSub_mod_p _ _).symm)
  have hZZ : feVal zzW % p25519 = feMul P.Z (extToProjNiels Q).Z := by
    rw [hZZMod]; exact feMul_mod_congr rfl (hQ2.trans (Nat.mod_mod _ _).symm)
  have hTT : feVal ttW % p25519 = feMul P.T (extToProjNiels Q).T2d := by
    rw [hTTMod]; exact feMul_mod_congr rfl (hQ3.trans (feMul_mod_p _ _).symm)
  have hZZ2 : feVal zz2W % p25519 = feAdd (feMul P.Z (extToProjNiels Q).Z)
      (feMul P.Z (extToProjNiels Q).Z) := by
    rw [hZZ2Val, feVal_congr s6Init zzW hs6Eq]
    exact feAdd_mod_congr (hZZ.trans (feMul_mod_p _ _).symm) (hZZ.trans (feMul_mod_p _ _).symm)
  exact ⟨kF, stF, cW16, stkW', cxW, cyW, czW, ctW, hBF, hLF, hPcF, hSpOut, hCalF, hMemF,
    dalekAddNiels_asExt_eq P Q ⟨feVal cxW, feVal cyW, feVal czW, feVal ctW⟩
      (by rw [feVal_congr cxW xS hCxEq, hXMod, feVal_congr s7Init ppW hs7Eq]
          exact feSub_mod_congr (hPP.trans (feMul_mod_p _ _).symm)
            (hMM.trans (feMul_mod_p _ _).symm))
      (by rw [feVal_congr cyW yS hCyEq, hYVal]
          exact feAdd_mod_congr (hPP.trans (feMul_mod_p _ _).symm)
            (hMM.trans (feMul_mod_p _ _).symm))
      (by rw [feVal_congr czW zS hCzEq, hZVal, feVal_congr s8Init zz2W hs8Eq]
          exact feAdd_mod_congr (hZZ2.trans (feAdd_mod_p _ _).symm)
            (hTT.trans (feMul_mod_p _ _).symm))
      (by rw [feVal_congr ctW tS hCtEq, hTMod]
          exact feSub_mod_congr (hZZ2.trans (feAdd_mod_p _ _).symm)
            (hTT.trans (feMul_mod_p _ _).symm)),
    fun i hi => by rw [hCxEq i hi]; exact hXBnd i hi,
    fun i hi => by rw [hCyEq i hi]; exact hYBnd i hi,
    fun i hi => by rw [hCzEq i hi]; exact hZBnd i hi,
    fun i hi => by rw [hCtEq i hi]; exact hTBnd i hi⟩

private theorem chk_sub_all :
    boot0CheckTrace (add10Body 0x6001_1728#32 .s1 .a1 .a2 .a3) ∧
    boot0FetchDecode (0x6001_1728#32 + 12#32) = some (4, ⟨.BNE .s1 .a0 (.int64 (-12))⟩) ∧
    boot0CheckTrace (add10Body 0x6001_17ae#32 .s0 .s1 .a0 .a1) ∧
    boot0FetchDecode (0x6001_17ae#32 + 12#32) = some (4, ⟨.BNE .s0 .s3 (.int64 (-12))⟩) ∧
    boot0CheckTrace (add10Body 0x6001_17e0#32 .s1 .s0 .a1 .a2) ∧
    boot0FetchDecode (0x6001_17e0#32 + 12#32) = some (4, ⟨.BNE .s1 .a0 (.int64 (-12))⟩) ∧
    boot0CheckTrace (add10Body 0x6001_1810#32 .s1 .s0 .a0 .a1) ∧
    boot0FetchDecode (0x6001_1810#32 + 12#32) = some (4, ⟨.BNE .s1 .s3 (.int64 (-12))⟩) ∧
    boot0FetchDecode 0x6001_1880#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

public theorem bao1xBoot0_ed_sub_niels_correct (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (calWords : Nat)
    (hCal : cb.memcpyStack ≤ calWords ∧ cb.subStack ≤ calWords ∧ 224 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut pP pQ : BitVec 32) (calW stkW : Nat → BitVec 32)
    (o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32) (Q : ExtPoint) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_SUB_NIELS)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 96)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hA2 : st.mach.data.regs.get .a2 = pQ)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 96)
    (hVOut : ExtPointValid pOut) (hVP : ExtPointValid pP) (hVQ : ExtPointValid pQ)
    (hBPx : Fe2625Bnd (2 ^ 26) pxW) (hBPy : Fe2625Bnd (2 ^ 26) pyW)
    (hBPz : Fe2625Bnd (2 ^ 26) pzW) (hBPt : Fe2625Bnd (2 ^ 26) ptW)
    (hBQ0 : Fe2625Bnd (2 ^ 27) q0) (hBQ1 : Fe2625Bnd (2 ^ 27) q1)
    (hBQ2 : Fe2625Bnd (2 ^ 27) q2) (hBQ3 : Fe2625Bnd (2 ^ 27) q3)
    (hQ0 : feVal q0 % p25519 = (extToProjNiels Q).YpX)
    (hQ1 : feVal q1 % p25519 = (extToProjNiels Q).YmX)
    (hQ2 : feVal q2 % p25519 = (extToProjNiels Q).Z)
    (hQ3 : feVal q3 % p25519 = (extToProjNiels Q).T2d)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 96 stkW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 96)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 96 stkW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
        ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) ∧
      (CurveCompletedPoint.mk (feVal cxW) (feVal cyW) (feVal czW) (feVal ctW)).toExtended =
        edPointSub P Q ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (2 ^ 26) czW ∧ Fe2625Bnd (3 * 2 ^ 26) ctW := by
  intro P
  obtain ⟨hL1, hB1, hL2, hB2, hL3, hB3, hL4, hB4, hcRet⟩ := chk_sub_all
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hVSl : ∀ o m, 0 < m → o + m ≤ 96 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVP' : ∀ o, o + 10 ≤ 40 → WordNoWrap (pP + BitVec.ofNat 32 (4 * o)) 10 := fun o h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVP (by decide) h
  have hVQ' : ∀ o, o + 10 ≤ 40 → WordNoWrap (pQ + BitVec.ofNat 32 (4 * o)) 10 := fun o h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVQ (by decide) h
  obtain ⟨st5, cW3, ypxW, ymxW, svW, hAt5, hYpXVal, hYpXBnd, hYmXMod, hYmXBnd,
          hsv0, hsv1, hsv2, hsv3, hsv4, hsv5⟩ :=
    niels_enter_ypx_ymx env cb calWords ⟨hCal.1, hCal.2.1⟩ st frame
      PC_ED_SUB_NIELS 0x6001_1724#32 0x6001_1728#32 0x6001_1748#32 0x6001_1754#32
      spCal pOut pP pQ calW stkW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 ra
      hPc hSp hA0 hA1 hA2 hRa hVCal hVStk hVP hBPx hBPy
      (by decide) (by decide) (by decide) hL1 hB1 (by decide) hMem
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  dsimp only at hAt5
  let c2 : CurveCal12 :=
    { cal12OfRf st.mach.data.regs with
      s0 := pP, s1 := spF + BitVec.ofNat 32 (4 * 40) + 40#32,
      s2 := pOut, s3 := pP + 40#32, s4 := pQ }
  let c3 : CurveCal12 := { c2 with s1 := spF + 120#32 }
  let c4 : CurveCal12 := { c3 with s0 := spF + 240#32 }
  let c5 : CurveCal12 := { c4 with s3 := spF + 280#32 }
  let c6 : CurveCal12 := { c5 with
    s0 := spF + BitVec.ofNat 32 (4 * 60) + 40#32, s1 := spF + BitVec.ofNat 32 (4 * 30) + 40#32 }
  let c7 : CurveCal12 := { c6 with s1 := 0#32 + spF }
  let c8 : CurveCal12 := { c7 with s0 := spF + 40#32 }
  let c9 : CurveCal12 := { c8 with
    s0 := spF + BitVec.ofNat 32 (4 * 10) + 40#32, s1 := spF + BitVec.ofNat 32 (4 * 0) + 40#32 }
  let c10 : CurveCal12 := { c9 with s1 := spF + 240#32 }
  let c11 : CurveCal12 := { c10 with s0 := spF + 80#32 }
  let c12 : CurveCal12 := { c11 with
    s0 := spF + BitVec.ofNat 32 (4 * 20) + 40#32, s1 := spF + BitVec.ofNat 32 (4 * 60) + 40#32 }
  obtain ⟨st6, cW4, pmW, hAt6, hPMMod, hPMBnd⟩ :=
    stepMulRun 5 0x6001_1764#32 (0#32 + spF) (spF + 160#32) (pQ + 40#32) c2
      hCal.2.2 ⟨hVCal.1, hVCal.2⟩ (hVSl 0 10 (by decide) (by decide))
      (hVSl 40 10 (by decide) (by decide)) (hVQ' 10 (by decide)) (by decide) hAt5
      (by sep_perm) hYpXBnd hBQ1 (by simp) rfl rfl rfl
  obtain ⟨st7, cW5, mpW, hAt7, hMPMod, hMPBnd⟩ :=
    stepMulRun 5 0x6001_1772#32 (spF + 40#32) (spF + 200#32) (0#32 + pQ) c2
      hCal.2.2 ⟨hVCal.1, hVCal.2⟩ (hVSl 10 10 (by decide) (by decide))
      (hVSl 50 10 (by decide) (by decide)) (hVQ' 0 (by decide)) (by decide) hAt6
      (by sep_perm) (fun i hi => Nat.lt_trans (hYmXBnd i hi) (by decide)) hBQ0
      rfl rfl (by simp) rfl
  obtain ⟨st8, cW6, ttW, hAt8, hTTMod, hTTBnd⟩ :=
    stepMulRun 5 0x6001_1784#32 (spF + 80#32) (pP + 120#32) (pQ + 120#32) c2
      hCal.2.2 ⟨hVCal.1, hVCal.2⟩ (hVSl 20 10 (by decide) (by decide))
      (hVP' 30 (by decide)) (hVQ' 30 (by decide)) (by decide) hAt7
      (by sep_perm) (fun i hi => Nat.lt_trans (hBPt i hi) (by decide)) hBQ3 rfl rfl rfl rfl
  obtain ⟨st9, cW7, zzW, hAt9, hZZMod, hZZBnd⟩ :=
    stepMulRun 6 0x6001_1798#32 (spF + 120#32) (pP + 80#32) (pQ + 80#32) c3
      hCal.2.2 ⟨hVCal.1, hVCal.2⟩ (hVSl 30 10 (by decide) (by decide))
      (hVP' 20 (by decide)) (hVQ' 20 (by decide)) (by decide) hAt8
      (by sep_perm) (fun i hi => Nat.lt_trans (hBPz i hi) (by decide)) hBQ2 rfl rfl rfl rfl
  obtain ⟨st10, cW8, s6Init, hAt10, hs6Eq⟩ :=
    stepMemcpyRun cb 6 0x6001_17aa#32 (spF + 240#32) (spF + 120#32) c4 hCal.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 60 10 (by decide) (by decide)) (hVSl 30 10 (by decide) (by decide)) (by decide)
      hAt9 (by sep_perm) rfl rfl rfl
  obtain ⟨st11, zz2W, hAt11, hZZ2Val, hZZ2Bnd⟩ :=
    stepAdd10 1 0x6001_17ae#32 .s0 .s1 .s3 .a0 .a1 (spF + 240#32) (spF + 120#32) (spF + 280#32) c5
      (by decide) hL2 hB2 (by decide) rfl (by decide)
      (hVSl 60 10 (by decide) (by decide)) (hVSl 30 10 (by decide) (by decide)) hAt10
      (by sep_perm) (fun i hi => by rw [hs6Eq i hi]; exact hZZBnd i hi) hZZBnd
      (by decide) rfl rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
  obtain ⟨st12, cW9, s7Init, hAt12, hs7Eq⟩ :=
    stepMemcpyRun cb 6 0x6001_17d0#32 (spF + 280#32) (0#32 + spF) c7 hCal.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 70 10 (by decide) (by decide)) (hVSl 0 10 (by decide) (by decide)) (by decide)
      hAt11 (by sep_perm) rfl (by simp) rfl
  obtain ⟨st13, cW10, xS, hAt13, hXMod, hXBnd⟩ :=
    stepSubRun cb 5 0x6001_17de#32 (spF + 280#32) (spF + 40#32) c8 hCal.2.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 70 10 (by decide) (by decide)) (hVSl 10 10 (by decide) (by decide))
      (by decide) hAt12 (by sep_perm)
      (fun i hi => by rw [hs7Eq i hi]; exact Nat.lt_trans (hPMBnd i hi) (by decide))
      (fun i hi => Nat.lt_trans (hMPBnd i hi) (by decide)) rfl rfl rfl
  obtain ⟨st14, yS, hAt14, hYVal, hYBnd⟩ :=
    stepAdd10 1 0x6001_17e0#32 .s1 .s0 .a0 .a1 .a2 (0#32 + spF) (spF + 40#32) (spF + 40#32) c8
      (by decide) hL3 hB3 (by decide) rfl (by decide)
      (hVSl 0 10 (by decide) (by decide)) (hVSl 10 10 (by decide) (by decide)) hAt13
      (by sep_perm) hPMBnd hMPBnd (by decide) (by simp) rfl (by simp) rfl
  obtain ⟨st15, cW11, s8Init, hAt15, hs8Eq⟩ :=
    stepMemcpyRun cb 6 0x6001_1802#32 (spF + 320#32) (spF + 240#32) c10 hCal.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 80 10 (by decide) (by decide)) (hVSl 60 10 (by decide) (by decide)) (by decide)
      hAt14 (by sep_perm) rfl rfl rfl
  obtain ⟨st16, cW12, zS, hAt16, hZMod, hZBnd⟩ :=
    stepSubRun cb 5 0x6001_1810#32 (spF + 320#32) (spF + 80#32) c11 hCal.2.1 ⟨hVCal.1, hVCal.2⟩
      (hVSl 80 10 (by decide) (by decide)) (hVSl 20 10 (by decide) (by decide))
      (by decide) hAt15 (by sep_perm) (fun i hi => by rw [hs8Eq i hi]; exact hZZ2Bnd i hi)
      (fun i hi => Nat.lt_trans (hTTBnd i hi) (by decide)) rfl rfl rfl
  obtain ⟨st17, tS, hAt17, hTVal, hTBnd⟩ :=
    stepAdd10 0 0x6001_1810#32 .s1 .s0 .s3 .a0 .a1 (spF + 240#32) (spF + 80#32) (spF + 280#32) c11
      (by decide) hL4 hB4 (by decide) rfl (by decide)
      (hVSl 60 10 (by decide) (by decide)) (hVSl 20 10 (by decide) (by decide)) hAt16
      (by sep_perm) hZZ2Bnd hTTBnd (by decide) rfl rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
  obtain ⟨kF, stF, cW16, stkW', cxW, cyW, czW, ctW, hBF, hLF, hPcF, hSpOut, hCalF, hMemF,
          hCxEq, hCyEq, hCzEq, hCtEq⟩ :=
    niels_store4_exit env cb calWords hCal.1 st st17 frame
      (0x6001_1810#32 + 16#32) 0x6001_1830#32 0x6001_1842#32 0x6001_1854#32 0x6001_1866#32
      0x6001_1880#32 c12 spCal pOut pP pQ cW12 yS mpW ttW zzW ypxW ymxW tS xS zS svW
      o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 ra hRaAl hVCal hVStk hVOut
      (by decide) (by decide) (by decide) (by decide) hcRet
      hsv0 hsv1 hsv2 hsv3 hsv4 hsv5 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (hAt17.reframe (by dsimp only [spF]; sep_perm))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hPM : feVal pmW % p25519 = feMul (feAdd P.Y P.X) (extToProjNiels Q).YmX := by
    rw [hPMMod, hYpXVal]
    exact feMul_mod_congr (by unfold feAdd; rw [Nat.mod_mod]) (hQ1.trans (feSub_mod_p _ _).symm)
  have hMP : feVal mpW % p25519 = feMul (feSub P.Y P.X) (extToProjNiels Q).YpX := by
    rw [hMPMod]; exact feMul_mod_congr (by rw [hYmXMod, feSub_mod_p])
      (hQ0.trans (feAdd_mod_p _ _).symm)
  have hZZ : feVal zzW % p25519 = feMul P.Z (extToProjNiels Q).Z := by
    rw [hZZMod]; exact feMul_mod_congr rfl (hQ2.trans (Nat.mod_mod _ _).symm)
  have hTT : feVal ttW % p25519 = feMul P.T (extToProjNiels Q).T2d := by
    rw [hTTMod]; exact feMul_mod_congr rfl (hQ3.trans (feMul_mod_p _ _).symm)
  have hZZ2 : feVal zz2W % p25519 = feAdd (feMul P.Z (extToProjNiels Q).Z)
      (feMul P.Z (extToProjNiels Q).Z) := by
    rw [hZZ2Val, feVal_congr s6Init zzW hs6Eq]
    exact feAdd_mod_congr (hZZ.trans (feMul_mod_p _ _).symm) (hZZ.trans (feMul_mod_p _ _).symm)
  exact ⟨kF, stF, cW16, stkW', cxW, cyW, czW, ctW, hBF, hLF, hPcF, hSpOut, hCalF, hMemF,
    dalekSubNiels_asExt_eq P Q ⟨feVal cxW, feVal cyW, feVal czW, feVal ctW⟩
      (by rw [feVal_congr cxW xS hCxEq, hXMod, feVal_congr s7Init pmW hs7Eq]
          exact feSub_mod_congr (hPM.trans (feMul_mod_p _ _).symm)
            (hMP.trans (feMul_mod_p _ _).symm))
      (by rw [feVal_congr cyW yS hCyEq, hYVal]
          exact feAdd_mod_congr (hPM.trans (feMul_mod_p _ _).symm)
            (hMP.trans (feMul_mod_p _ _).symm))
      (by rw [feVal_congr czW zS hCzEq, hZMod, feVal_congr s8Init zz2W hs8Eq]
          exact feSub_mod_congr (hZZ2.trans (feAdd_mod_p _ _).symm)
            (hTT.trans (feMul_mod_p _ _).symm))
      (by rw [feVal_congr ctW tS hCtEq, hTVal]
          exact feAdd_mod_congr (hZZ2.trans (feAdd_mod_p _ _).symm)
            (hTT.trans (feMul_mod_p _ _).symm)),
    fun i hi => by rw [hCxEq i hi]; exact hXBnd i hi,
    fun i hi => by rw [hCyEq i hi]; exact hYBnd i hi,
    fun i hi => by rw [hCzEq i hi]; exact hZBnd i hi,
    fun i hi => by rw [hCtEq i hi]; exact hTBnd i hi⟩

/-! ## 7. Axiom Purity Guards (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_reduce63_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_reduce63_mod_p25519

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_as_projective_niels_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_as_projective_niels_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_proj_double_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_proj_double_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_is_small_order_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_is_small_order_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_add_niels_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_add_niels_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_sub_niels_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_sub_niels_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
