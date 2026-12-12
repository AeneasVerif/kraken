/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1PointsProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressHelpers

/-!
# Phase-2B Zero-Assumption Curve25519 Group Operations & `FieldElement2625::{sub_assign, neg}`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveClosed`)

Closes ALL Curve25519 field subtraction/negation and Edwards group operation machine-code proofs
with **ZERO unproved callees**, strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`):

1. `bao1xBoot0_fe2625_neg_v2_correct` (`0x6001_0fd0`, `40`-word stack, full return-to-`ra`):
   53 prep + `fe2625_reduce` (178 steps) + `memcpy(40)` + epilogue + `ret` at `0x6001_1076`.
2. `bao1xBoot0_fe2625_sub_assign_v2_correct` (`0x6000_f556`, `44`-word stack, full return-to-`ra`):
   74 prep + `fe2625_reduce` (178 steps) + `memcpy(40)` + epilogue + `ret` at `0x6000_f62e`.
3. Zero-assumption instantiations `curveBaseContracts_concrete` (`memcpyStack = 4`,
   `subStack = 44`) and `smallOrderContracts_concrete` (`memsetStack = 1`, `asProjStack = 228`,
   `asExtStack = 232`, `ctEqStack = 64`).
4. Five zero-assumption Curve25519 group headlines directly over `Boot0Steps`:
   - `bao1xBoot0_ed_as_projective_niels_zeroAssump` (`0x6001_1180`, `252`-word stack)
   - `bao1xBoot0_proj_double_zeroAssump` (`0x6001_0e04`, `156`-word stack)
   - `bao1xBoot0_ed_is_small_order_zeroAssump` (`0x6001_1ad8`, `408`-word stack,
     exact `a0 = 1#32 ↔ edIsSmallOrder P`)
   - `bao1xBoot0_ed_add_niels_zeroAssump` (`0x6001_0c24`, `320`-word stack)
   - `bao1xBoot0_ed_sub_niels_zeroAssump` (`0x6001_16ee`, `320`-word stack)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

local instance : Std.Associative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_assoc⟩

local instance : Std.Commutative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_comm⟩

/-! ## 1. Shared Helpers (`byteRegionV2_exists_word`, `16p` Algebra, Tight-Bound Bridge) -/

/-- General converse of `wordRegionV2_exists_byte`: any `4 * nWords`-byte region equals
a `nWords`-word region (packs every 4 consecutive LE bytes via `byteRegionV2_eq_wordRegionV2`). -/
theorem byteRegionV2_exists_word (base : BitVec 32) (nWords : Nat) (bs : Nat → UInt8) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.byte base (4 * nWords) bs).asSep =
      (CryptoRegionV2.word base nWords w).asSep :=
  ⟨bytesWord bs, byteRegionV2_eq_wordRegionV2 base nWords bs⟩

theorem fe2625TightBound_to_bnd26 {w : Nat → BitVec 32}
    (hT : Fe2625TightBound (fun i => w i.val)) : Fe2625Bnd (2 ^ 26) w := by
  intro i hi; have h := hT ⟨i, hi⟩; dsimp only at h
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he] at h; exact h
  · rw [ite_eq_right he] at h; omega

/-! ## 2. Full Return-to-`ra` V2 Proofs of `FieldElement2625::{neg, sub_assign}` -/

/-- **Full Framed Machine-Code Proof of `FieldElement2625::neg` (`0x6001_0fd0..0x6001_1076`):**
Executes 53 prep + `fe2625_reduce` (178 steps) + `memcpy(40)` + 3 epilogue + `ret` directly
over `Boot0Steps` on `bao1x-boot0.img`, returning to `ra` with restored `sp`, all 12 callee-saved
registers, `< 2^26` limbs, and `feVal outW % p25519 = feNeg (feVal aW)`. -/
theorem bao1xBoot0_fe2625_neg_v2_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA : BitVec 32) (stackW aW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_NEG)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pA)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 40) (hVA : WordNoWrap pA 10)
    (hBA : Fe2625Bnd (2 ^ 27) aW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 160#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 40 stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆ frame) ∧
      feVal outW % p25519 = feNeg (feVal aW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨k, st', stackW', outW, hB, hL, hPc', hSp', hCal, hMem', hMod, hTight⟩ :=
    fe2625_neg_v2 env st frame spBase pA ra stackW aW hPc hSp hA0 hRa hRaAl
      hVSp.toValid hVA.toValid hVA.2 hVSp.2 hBA hMem
  exact ⟨k, st', stackW', outW, hB, hL, hPc', hSp', hCal, hMem', hMod,
    fe2625TightBound_to_bnd26 hTight⟩

/-- **Full Framed Machine-Code Proof of `FieldElement2625::sub_assign`
(`0x6000_f556..0x6000_f62e`):**
Executes 74 prep + `fe2625_reduce` (178 steps) + `memcpy(40)` + 4 epilogue + `ret` directly
over `Boot0Steps` on `bao1x-boot0.img`, returning to `ra` with restored `sp`, all 12 callee-saved
registers, `< 2^26` limbs, and `feVal outW % p25519 = feSub (feVal aW) (feVal bW)`. -/
theorem bao1xBoot0_fe2625_sub_assign_v2_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA pB : BitVec 32) (stackW aW bW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_SUB_ASSIGN)
    (hSp : st.mach.data.regs.get .sp = spBase + 176#32)
    (hA0 : st.mach.data.regs.get .a0 = pA) (hA1 : st.mach.data.regs.get .a1 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 44) (hVA : WordNoWrap pA 10) (hVB : WordNoWrap pB 10)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 44 stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 176#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 44 stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      feVal outW % p25519 = feSub (feVal aW) (feVal bW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨k, st', stackW', outW, hB, hL, hPc', hSp', hCal, hMem', hMod, hTight⟩ :=
    fe2625_sub_assign_v2 env st frame spBase pA pB ra stackW aW bW hPc hSp hA0 hA1 hRa hRaAl
      hVSp.toValid hVA.toValid hVB.toValid hVA.2 hVSp.2 hBA hBB hMem
  exact ⟨k, st', stackW', outW, hB, hL, hPc', hSp', hCal, hMem', hMod,
    fe2625TightBound_to_bnd26 hTight⟩

/-! ## 4. Zero-Assumption Instantiation of `CurveBaseContracts` & `SmallOrderContracts` -/

/-- Zero-assumption instantiation of `CurveBaseContracts`: discharges BOTH `memcpy(40)`
(`bao1xBoot0_memcpy_aligned_correct`, `4`-word stack) and `FieldElement2625::sub_assign`
(`bao1xBoot0_fe2625_sub_assign_v2_correct`, `44`-word stack). -/
noncomputable def curveBaseContracts_concrete (env : MmioEnv 32) : CurveBaseContracts env where
  memcpyStack := 4
  hMemcpyPos := by decide
  subStack := 44
  hSubPos := by decide
  memcpy40 := fun st frame spBase pDst pSrc stackW dstInit srcW ra
      hPc hSp hA0 hA1 hA2 hRa hRaAl hVSp hVD hVS hMem => by
    obtain ⟨k, st', stackW', hB, hL, hPc', _, hSp', hCal, hM'⟩ :=
      bao1xBoot0_memcpy_aligned_correct env st frame spBase pDst pSrc ra 10 stackW dstInit srcW
        hPc hSp hA0 hA1 hA2 hRa hRaAl (by decide) hVSp.1 hVSp.2 hVD.1 hVD.2 hVS.1 hVS.2 hMem
    exact ⟨k, st', stackW', srcW, hB, hL, hPc', hSp', hCal, hM', fun _ _ => rfl⟩
  subAssign := fun st frame spBase pA pB stackW aW bW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVA hVB hBA hBB hMem =>
    bao1xBoot0_fe2625_sub_assign_v2_correct env st frame spBase pA pB stackW aW bW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVA hVB hBA hBB hMem

theorem curveBaseContracts_concrete_memcpyStack (env : MmioEnv 32) :
    (curveBaseContracts_concrete env).memcpyStack = 4 := by rfl

theorem curveBaseContracts_concrete_subStack (env : MmioEnv 32) :
    (curveBaseContracts_concrete env).subStack = 44 := by rfl

/-- Zero-assumption instantiation of `SmallOrderContracts`: discharges ALL 4 remaining callees
(`memset(0, 40)`, `CompletedPoint::as_projective`, `CompletedPoint::as_extended`,
`FieldElement2625::ct_eq`) directly from `Tier1MemProof` & `Tier1PointsProof`! -/
noncomputable def smallOrderContracts_concrete (env : MmioEnv 32) : SmallOrderContracts env where
  base := curveBaseContracts_concrete env
  memsetStack := 1
  hMemsetPos := by decide
  asProjStack := 228
  hAsProjPos := by decide
  asExtStack := 232
  hAsExtPos := by decide
  ctEqStack := 64
  hCtEqPos := by decide
  memsetZero40 := fun st frame spBase pDst stackW dstInit ra
      hPc hSp hA0 hA1 hA2 hRa hRaAl _ hVD hMem => by
    obtain ⟨k, st', hB, hL, hPc', _, hSp', hCal, hM'⟩ :=
      bao1xBoot0_memset_aligned_correct env st
        ((CryptoRegionV2.word spBase 1 stackW).asSep ⋆ frame) pDst 0#32 ra 10 dstInit
        hPc hA0 hA1 hA2 hRa hRaAl (by decide) hVD.1 hVD.2 (sep_ac (by ac_rfl) hMem)
    exact ⟨k, st', stackW, fun _ => 0#32, hB, hL, hPc', hSp'.trans hSp, hCal,
      sep_ac (by ac_rfl) hM', fun _ _ => rfl⟩
  completedAsProj := fun st frame spBase pOut pIn stackW o0 o1 o2 xW yW zW tW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVO hVI hBX hBY hBZ hBT hMem => by
    have hOX : WordNoWrap pOut 10 := ⟨hVO.1, by have := hVO.2; omega⟩
    have hOY : WordNoWrap (pOut + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVO (by decide) (by decide)
    have hOZ : WordNoWrap (pOut + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVO (by decide) (by decide)
    have hIX : WordNoWrap pIn 10 := ⟨hVI.1, by have := hVI.2; omega⟩
    have hIY : WordNoWrap (pIn + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVI (by decide) (by decide)
    have hIZ : WordNoWrap (pIn + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVI (by decide) (by decide)
    have hIT : WordNoWrap (pIn + 120#32) 10 :=
      wordNoWrap_offset (off := 30) (m := 10) hVI (by decide) (by decide)
    obtain ⟨k, st', stackW', pxW, pyW, pzW, hB, hL, hPc', hSp', hCal, hM', hx, hy, hz,
            htx, hty, htz⟩ :=
      bao1xBoot0_completedPoint_as_projective_bnd27 env st frame spBase pOut pIn ra stackW
        o0 o1 o2 xW yW zW tW hPc hSp hA0 hA1 hRa hRaAl hVSp.toValid
        hOX.toValid hOY.toValid hOZ.toValid hIX.toValid hIY.toValid hIZ.toValid hIT.toValid
        hBX hBY hBZ hBT (sep_ac (by unfold ProjPointRegion ExtPointRegion; ac_rfl) hMem)
    exact ⟨k, st', stackW', pxW, pyW, pzW, hB, hL, hPc', hSp', hCal,
      sep_ac (by unfold ProjPointRegion ExtPointRegion; ac_rfl) hM', hx, hy, hz,
      fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
      fe2625TightBound_to_bnd26 htz⟩
  completedAsExt := fun st frame spBase pOut pIn stackW o0 o1 o2 o3 xW yW zW tW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVO hVI hBX hBY hBZ hBT hMem => by
    have hOX : WordNoWrap pOut 10 := ⟨hVO.1, by have := hVO.2; omega⟩
    have hOY : WordNoWrap (pOut + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVO (by decide) (by decide)
    have hOZ : WordNoWrap (pOut + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVO (by decide) (by decide)
    have hOT : WordNoWrap (pOut + 120#32) 10 :=
      wordNoWrap_offset (off := 30) (m := 10) hVO (by decide) (by decide)
    have hIX : WordNoWrap pIn 10 := ⟨hVI.1, by have := hVI.2; omega⟩
    have hIY : WordNoWrap (pIn + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVI (by decide) (by decide)
    have hIZ : WordNoWrap (pIn + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVI (by decide) (by decide)
    have hIT : WordNoWrap (pIn + 120#32) 10 :=
      wordNoWrap_offset (off := 30) (m := 10) hVI (by decide) (by decide)
    obtain ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp', hCal, hM', hx, hy, hz, ht,
            htx, hty, htz, htt⟩ :=
      bao1xBoot0_completedPoint_as_extended_bnd27 env st frame spBase pOut pIn ra stackW
        o0 o1 o2 o3 xW yW zW tW hPc hSp hA0 hA1 hRa hRaAl hVSp.toValid
        hOX.toValid hOY.toValid hOZ.toValid hOT.toValid
        hIX.toValid hIY.toValid hIZ.toValid hIT.toValid
        hBX hBY hBZ hBT (sep_ac (by unfold ExtPointRegion; ac_rfl) hMem)
    exact ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp', hCal,
      sep_ac (by unfold ExtPointRegion; ac_rfl) hM', hx, hy, hz, ht,
      fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
      fe2625TightBound_to_bnd26 htz, fe2625TightBound_to_bnd26 htt⟩
  feCtEq := fun st frame spBase pA pB stackW aW bW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVA hVB _ _ hMem => by
    obtain ⟨st', stackB', hB, hL, hPc', hSp', hA0', hCal, hM'⟩ :=
      bao1xBoot0_fe2625_ct_eq_correct env st frame spBase pA pB ra stackW aW bW
        hPc hSp hA0 hA1 hRa hRaAl hVSp.toValid hVA.toValid hVB.toValid hMem
    obtain ⟨stackW', hBW⟩ := byteRegionV2_exists_word spBase 64 stackB'
    rw [hBW] at hM'
    refine ⟨1389, st', stackW', hB, hL, hPc', hSp', hCal, hM', ?_, ?_⟩
    · rw [hA0']; by_cases h : feVal aW % p25519 = feVal bW % p25519
      · right; exact ite_eq_left h
      · left; exact ite_eq_right h
    · rw [hA0']; unfold feVal; by_cases h : fe2625Val (fun i => aW i.val) % p25519 =
          fe2625Val (fun i => bW i.val) % p25519
      · simp [h]
      · simp [h]

/-! ## 5. Five Zero-Assumption Curve25519 Group Operation Headlines (`0` Unproved Callees!) -/

/-- **ZERO-ASSUMPTION Machine-Code Proof of `EdwardsPoint::as_projective_niels` (`0x6001_1180`):**
Computes `(Y+X, Y-X, Z, 2*d*T) mod p25519` directly over `Boot0Steps` with `252`-word stack
and ZERO unproved callees. -/
theorem bao1xBoot0_ed_as_projective_niels_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32)
    (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_AS_PROJ_NIELS)
    (hSp : st.mach.data.regs.get .sp = spBase + 1008#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 252) (hVOut : ExtPointValid pOut) (hVIn : ExtPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 252 stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    let N := extToProjNiels P
    ∃ (k : Nat) (st' : MmioState 32) (stackW' ypxW ymxW zOutW t2dW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1008#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 252 stackW').asSep ⋆
        ExtPointRegion pOut ypxW ymxW zOutW t2dW ⋆ ExtPointRegion pIn xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) ∧
      feVal ypxW % p25519 = N.YpX ∧ feVal ymxW % p25519 = N.YmX ∧
      feVal zOutW % p25519 = N.Z ∧ feVal t2dW % p25519 = N.T2d ∧
      Fe2625Bnd (2 ^ 27) ypxW ∧ Fe2625Bnd (2 ^ 26) ymxW ∧
      Fe2625Bnd (2 ^ 26) zOutW ∧ Fe2625Bnd (2 ^ 26) t2dW := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 28) (by decide : 28 ≤ 252) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', ypxW, ymxW, zOutW, t2dW, hB, hL, hPc', hSp', hCal, hM',
          h1, h2, h3, h4, hb1, hb2, hb3, hb4⟩ :=
    bao1xBoot0_ed_as_projective_niels_correct env (curveBaseContracts_concrete env) 224
      (by dsimp only [curveBaseContracts_concrete]; decide) st frame spBase pOut pIn stackW _
      o0 o1 o2 o3
      xW yW zW tW ra hPc hSp hA0 hA1 hRa hRaAl hVL hVT hVOut hVIn hBX hBY hBZ hBT
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 224 then calW' i else stkW' (i - 224),
    ypxW, ymxW, zOutW, t2dW, hB, hL, hPc', hSp', hCal, ?_, h1, h2, h3, h4, hb1, hb2, hb3, hb4⟩
  rw [← glue_top_stack (N := 252) (k := 28) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

/-- **ZERO-ASSUMPTION Machine-Code Proof of `ProjectivePoint::double` (`0x6001_0e04`):**
Directly over `Boot0Steps` with `156`-word stack and ZERO unproved callees. -/
theorem bao1xBoot0_proj_double_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 o3 xW yW zW : Nat → BitVec 32)
    (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_PROJ_DOUBLE)
    (hSp : st.mach.data.regs.get .sp = spBase + 624#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 156) (hVOut : ExtPointValid pOut) (hVIn : ProjPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 156 stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ProjPointRegion pIn xW yW zW ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, 0⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 624#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 156 stackW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ProjPointRegion pIn xW yW zW ⋆ frame) ∧
      let C : CurveCompletedPoint := ⟨feVal cxW, feVal cyW, feVal czW, feVal ctW⟩
      let D := edPointDouble P
      feMul C.X C.T = feMul (p25519 - 1) D.X ∧ feMul C.Y C.Z = feMul (p25519 - 1) D.Y ∧
      feMul C.Z C.T = feMul (p25519 - 1) D.Z ∧ feMul C.X C.Y = feMul (p25519 - 1) D.T ∧
      C.toExtended.Equiv D ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 88) (by decide : 88 ≤ 156) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, hM',
          h1, h2, h3, h4, hEqv, hb1, hb2, hb3, hb4⟩ :=
    bao1xBoot0_proj_double_correct env (curveBaseContracts_concrete env) 68
      (by dsimp only [curveBaseContracts_concrete]; decide) st frame spBase pOut pIn stackW _
      o0 o1 o2 o3
      xW yW zW ra hPc hSp hA0 hA1 hRa hRaAl hVL hVT hVOut hVIn hBX hBY hBZ
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 68 then calW' i else stkW' (i - 68),
    cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, ?_,
    h1, h2, h3, h4, hEqv, hb1, hb2, hb3, hb4⟩
  rw [← glue_top_stack (N := 156) (k := 88) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

/-- **ZERO-ASSUMPTION Machine-Code Proof of `EdwardsPoint::is_small_order` (`0x6001_1ad8`):**
Exact biconditional `a0 = 1#32 ↔ edIsSmallOrder P` directly over `Boot0Steps` on
`bao1x-boot0.img` with `408`-word stack and **ZERO unproved callees**! -/
theorem bao1xBoot0_ed_is_small_order_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pIn : BitVec 32) (stackW xW yW zW tW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_IS_SMALL_ORDER)
    (hSp : st.mach.data.regs.get .sp = spBase + 1632#32)
    (hA0 : st.mach.data.regs.get .a0 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 408) (hVIn : ExtPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 408 stackW).asSep ⋆
      ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1632#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 408 stackW').asSep ⋆
        ExtPointRegion pIn xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) ∧
      (st'.mach.data.regs.get .a0 = 0#32 ∨ st'.mach.data.regs.get .a0 = 1#32) ∧
      (st'.mach.data.regs.get .a0 = 1#32 ↔ edIsSmallOrder P) := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 176) (by decide : 176 ≤ 408) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', hB, hL, hPc', hSp', hCal, hM', hBool, hIff⟩ :=
    bao1xBoot0_ed_is_small_order_correct env (smallOrderContracts_concrete env) 232
      (by dsimp only [smallOrderContracts_concrete, curveBaseContracts_concrete]; decide)
      st frame spBase pIn stackW _ xW yW zW tW ra hPc hSp hA0 hRa hRaAl hVL hVT hVIn
      hBX hBY hBZ (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 232 then calW' i else stkW' (i - 232),
    hB, hL, hPc', hSp', hCal, ?_, hBool, hIff⟩
  rw [← glue_top_stack (N := 408) (k := 176) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

/-- **ZERO-ASSUMPTION Machine-Code Proof of `EdwardsPoint + ProjectiveNielsPoint` (`0x6001_0c24`):**
Directly over `Boot0Steps` with `320`-word stack and ZERO unproved callees. -/
theorem bao1xBoot0_ed_add_niels_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pP pQ : BitVec 32)
    (stackW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32)
    (Q : ExtPoint) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_ADD_NIELS)
    (hSp : st.mach.data.regs.get .sp = spBase + 1280#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hA2 : st.mach.data.regs.get .a2 = pQ)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 320)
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
      (CryptoRegionV2.word spBase 320 stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1280#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 320 stackW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
        ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) ∧
      (CurveCompletedPoint.mk (feVal cxW) (feVal cyW) (feVal czW) (feVal ctW)).toExtended =
        edPointAdd P Q ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (3 * 2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 96) (by decide : 96 ≤ 320) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, hM',
          hAdd, hb1, hb2, hb3, hb4⟩ :=
    bao1xBoot0_ed_add_niels_correct env (curveBaseContracts_concrete env) 224
      (by dsimp only [curveBaseContracts_concrete]; decide) st frame spBase pOut pP pQ stackW _
      o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 Q ra hPc hSp hA0 hA1 hA2 hRa hRaAl
      hVL hVT hVOut hVP hVQ hBPx hBPy hBPz hBPt hBQ0 hBQ1 hBQ2 hBQ3 hQ0 hQ1 hQ2 hQ3
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 224 then calW' i else stkW' (i - 224),
    cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, ?_, hAdd, hb1, hb2, hb3, hb4⟩
  rw [← glue_top_stack (N := 320) (k := 96) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

/-- **ZERO-ASSUMPTION Machine-Code Proof of `EdwardsPoint - ProjectiveNielsPoint` (`0x6001_16ee`):**
Directly over `Boot0Steps` with `320`-word stack and ZERO unproved callees. -/
theorem bao1xBoot0_ed_sub_niels_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pP pQ : BitVec 32)
    (stackW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32)
    (Q : ExtPoint) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_SUB_NIELS)
    (hSp : st.mach.data.regs.get .sp = spBase + 1280#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hA2 : st.mach.data.regs.get .a2 = pQ)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 320)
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
      (CryptoRegionV2.word spBase 320 stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1280#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 320 stackW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
        ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) ∧
      (CurveCompletedPoint.mk (feVal cxW) (feVal cyW) (feVal czW) (feVal ctW)).toExtended =
        edPointSub P Q ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (2 ^ 26) czW ∧ Fe2625Bnd (3 * 2 ^ 26) ctW := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 96) (by decide : 96 ≤ 320) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, hM',
          hSub, hb1, hb2, hb3, hb4⟩ :=
    bao1xBoot0_ed_sub_niels_correct env (curveBaseContracts_concrete env) 224
      (by dsimp only [curveBaseContracts_concrete]; decide) st frame spBase pOut pP pQ stackW _
      o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 Q ra hPc hSp hA0 hA1 hA2 hRa hRaAl
      hVL hVT hVOut hVP hVQ hBPx hBPy hBPz hBPt hBQ0 hBQ1 hBQ2 hBQ3 hQ0 hQ1 hQ2 hQ3
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 224 then calW' i else stkW' (i - 224),
    cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, ?_, hSub, hb1, hb2, hb3, hb4⟩
  rw [← glue_top_stack (N := 320) (k := 96) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

end

/-! ## 6. Axiom Purity Guards (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_neg_v2_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_neg_v2_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_sub_assign_v2_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_sub_assign_v2_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_as_projective_niels_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_as_projective_niels_zeroAssump

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_proj_double_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_proj_double_zeroAssump

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_is_small_order_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_is_small_order_zeroAssump

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_add_niels_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_add_niels_zeroAssump

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_sub_niels_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_sub_niels_zeroAssump

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
