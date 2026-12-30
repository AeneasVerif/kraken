/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3PreStages14

/-!
# Core 3 Precomputation Drivers — Stages 5–6 (`Ecdh4Bio.Core3PreDriver`)

Proves `c3_stages5to6_exec` (`0x00d2..0x0156`: 7× Stage 5 backward norm + Stage 6 Win64 init +
`S_WIN = 63`), re-exporting Stages 1–4 from `Core3PreStages14`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 4. Stage 5 (7× Backward Norm) & Stage 6 (Win64 Init, `0x00d2..0x0156`) -/

private theorem c3_bwd_part1_exec (b : Fin 3) (bs : Ecdh4BwdStep)
    (hinv2Lt : bs.invZ2 < 2 ^ 256) (hinv3Lt : bs.invZ3 < 2 ^ 256)
    (hinv2Eq : bs.invZ2 = ecdh4Sqr bs.invZIn) (hinv3Eq : bs.invZ3 = ecdh4Mul bs.invZ2 bs.invZIn)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00d2#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = bs.invZIn) :
    CoreObsIoExec 3
      ([(0x00d2#32, none, .pure), (0x00d4#32, none, .pure), (0x00d6#32, none, .pure)] ++
       feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x00da#32 ++
       [(0x00da#32, none, .pure), (0x00dc#32, none, .pure)] ++
       push8Trace 0x0380 1 c3Zsq (w8OfNat bs.invZ2) ++
       [(0x00de#32, none, .pure), (0x00e0#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
       [(0x00e2#32, none, .pure), (0x00e4#32, none, .pure),
        (0x00e6#32, none, .pure), (0x00e8#32, none, .pure)] ++
       c3Mul2Trace c3Y4 c3Zsq c3Z 0x00ec#32 bs.invZ2 bs.invZIn ++
       [(0x00ec#32, none, .pure), (0x00ee#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b) ++
       [(0x00f0#32, none, .pure), (0x00f4#32, none, .pure)] ++
       evWaitTrace 0x03e4 c3ShAddr (32#32 <<< bankSh b) ++
       [(0x00f6#32, none, .pure), (0x00f8#32, none, .pure)] ++
       push8Trace 0x036c 0 c3Y4 (w8OfNat bs.invZ3) ++
       [(0x00fa#32, none, .pure), (0x00fe#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (64#24 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0100#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) ∧
        (imemReadFe8 im' c3Z).val = bs.invZIn ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ (928 ≤ w ∧ w < 984)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x00d2#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him)
    (by simp [SLBlock4PreS, c3B_00d2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_00d2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc0.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (c3_call_feSqr c3_st21_lo.1 (by decide +kernel) (by decide +kernel) (outPtr :=
    c3Zsq) (xPtr := c3Z)
    him rfl rfl rfl rfl rfl rfl c3_stack_zsq (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hzsq2, hag2⟩ => ?_)
  rw [hz, ← hinv2Eq] at hzsq2
  have hzsq2W : imemReadWords im₂ c3Zsq 8 = w8OfNat bs.invZ2 := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hzsq2.trans (fe8OfNat_val _ hinv2Lt).symm),
      fe8OfNat_toList]
  have hsh2 : im₂.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag2 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans hsh
  have hz2 : (imemReadFe8 im₂ c3Z).val = bs.invZIn := by
    rw [c3_readFe8_of_two hag2 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
      (.inl (by decide +kernel)), hz]
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x00da#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c3Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2)
    (by simp [SLBlock4PreS, c3B_00da, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_00da, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc2.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (c3_call_push8 c3_push8_f1_cert c3_st21_lo.2.1 (by decide +kernel) (by decide +kernel)
    (ptr := c3Zsq)
    him2 rfl rfl rfl rfl rfl hzsq2W
    ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  subst him4Eq
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x00de#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hb4 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4)
    (by simp [SLBlock4PreS, c3B_00de, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_00de, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc4.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c3_call_evSet c3_st21_lo.2.2.1 (by decide +kernel) (by decide +kernel) 4#32 4#24 b
    (c3_evSet_mask24 4#32 4#24 b (.inl ⟨rfl, rfl⟩)) him4 rfl rfl rfl (by exact hsp4) rfl hsh2).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  subst him6Eq
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x00e2#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c3Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6)
    (by simp [SLBlock4PreS, c3B_00e2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_00e2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c3Sp + BitVec.setWidth 32 (288 : Int64).toBitVec = c3Y4 by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc6.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  refine (c3_call_feMul2 c3_st21_lo.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c3Y4) (aPtr := c3Zsq) (bPtr := c3Z) him6 rfl rfl rfl rfl rfl rfl rfl
    hzsq2 hz2 c3_stack_y4 (by decide +kernel) ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩
    ⟨c3_local_of_stack c3_stack_z.1,
      c3_stack_z.2⟩ (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hy4_8, hag8⟩ => ?_)
  rw [← hinv3Eq] at hy4_8
  have hy4W : imemReadWords im₈ c3Y4 8 = w8OfNat bs.invZ3 := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hy4_8.trans (fe8OfNat_val _ hinv3Lt).symm),
      fe8OfNat_toList]
  have hsh8 : im₈.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag8 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans hsh2
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x00ec#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hb8 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 3 him8)
    (by simp [SLBlock4PreS, c3B_00ec, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_00ec, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide +kernel] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc8.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  refine (c3_call_evSet c3_st21_lo.2.2.2.2.1 (by decide +kernel) (by decide +kernel) 8#32 8#24 b
    (c3_evSet_mask24 8#32 8#24 b (.inr (.inl ⟨rfl, rfl⟩))) him8 rfl rfl rfl (by exact hsp8) rfl
    hsh8).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, him10, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  subst him10Eq
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x00f0#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hb10 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 3 him10)
    (by simp [SLBlock4PreS, c3B_00f0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_00f0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [show 0#32 + BitVec.setWidth 32 (32 : Int64).toBitVec = 32#32 by decide +kernel] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc10.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  refine (c3_call_evWait c3_st21_lo.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel) 32#32 b
    (c3_ev_nz 32#32 b (.inr (.inr (.inr (.inl rfl))))) him10 rfl rfl rfl (by exact hsp10) rfl
    hsh8).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12Eq, him12, hnt12, hnp12, hpc12, hsp12⟩ => ?_)
  subst him12Eq
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x00f6#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c3Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.1 r12 im12 []
    (coreImemLoaded_of_imemMatchesImage 3 him12)
    (by simp [SLBlock4PreS, c3B_00f6, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_00f6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c3Sp + BitVec.setWidth 32 (288 : Int64).toBitVec =
    c3Y4 by decide +kernel] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc12.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13 him13
  refine (c3_call_push8 c3_push8_f0_cert c3_st21_lo.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (ptr := c3Y4) him12 rfl rfl rfl rfl rfl hy4W
    ⟨c3_local_of_stack c3_stack_y4.1, c3_stack_y4.2⟩).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14Eq, him14, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  subst him14Eq
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x00fa#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hb14 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.1 r14 im14 []
    (coreImemLoaded_of_imemMatchesImage 3 him14)
    (by simp [SLBlock4PreS, c3B_00fa, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_00fa, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [show 0#32 + BitVec.setWidth 32 (64 : Int64).toBitVec = 64#32 by decide +kernel] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc14.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15 him15
  refine (c3_call_evSet c3_st21_lo.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) 64#32 64#24 b
    (c3_evSet_mask24 64#32 64#24 b (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    him14 rfl rfl rfl (by exact hsp14) rfl hsh8).conseq (fun _ _ h => h)
    fun c' im' ⟨himEq', him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq'
  have hY4 : c3Y4.toNat / 4 = 992 := by decide +kernel
  have hZsq : c3Zsq.toNat / 4 = 984 := by decide +kernel
  have hagAll : ∀ w : Nat, w < 1024 → (w = 921 ∨ (928 ≤ w ∧ w < 984)) →
      im'.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag8 w hw (by omega) (by omega)).trans (hag2 w hw (by omega) (by omega))
  refine ⟨him', hnt', hnp', hpc', hsp', hsh8, ?_, hagAll⟩
  rw [c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel)
    (fun t ht => hagAll (976 + t) (by omega) (.inr (by omega))), hz]

private theorem c3_bv32_neg1_add_neg1 :
    (0xffffffff#32 : BitVec 32) + 0xffffffff#32 = 0xfffffffe#32 := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem c3_bv32_neg1_toInt : (0xffffffff#32 : BitVec 32).toInt = -1 := by
  simp [BitVec.toInt_eq_toNat_cond]

private theorem c3_bv32_neg2_sge_neg1 : evalBrCond 3 0xfffffffe#32 0xffffffff#32 = false := by
  simp [evalBrCond, BitVec.slt, BitVec.toInt_eq_toNat_cond]

private theorem c3_bv32_neg1_sge_neg1 : evalBrCond 3 0xffffffff#32 0xffffffff#32 = true := by
  simp [evalBrCond, BitVec.slt, BitVec.toInt_eq_toNat_cond]

private theorem c3_bwd_tail_step_arith (step : Nat) (hstep : step < 7) :
    let itW : BitVec 32 := if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32
    let newIt := itW + 0xffffffff#32
    (step = 6 → evalBrCond 3 newIt 0xffffffff#32 = false) ∧
    (step < 6 →
      newIt = (if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32) ∧
      evalBrCond 3 newIt 0xffffffff#32 = true) := by
  dsimp only
  refine ⟨fun hs6 => ?_, fun hlt6 => ?_⟩
  · subst hs6
    simp only [show ¬(6 < 6) by omega, ↓reduceIte, c3_bv32_neg1_add_neg1, c3_bv32_neg2_sge_neg1]
  · have hnew : (if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32) + 0xffffffff#32 =
        if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32 := by
      simp only [hlt6, ↓reduceIte]
      by_cases h5 : step = 5
      · subst h5; simp only [show ¬(5 + 1 < 6) by omega, ↓reduceIte]; exact BitVec.zero_add _
      · have hlt5 : step + 1 < 6 := by omega
        simp only [hlt5, ↓reduceIte]
        have hsub : 5 - step - 1 = 5 - (step + 1) := by omega
        rw [← hsub]
        exact c3_bv32_bwd_dec (5 - step) (by omega) (by omega)
    refine ⟨hnew, ?_⟩
    rw [hnew]
    by_cases h5 : step + 1 < 6
    · simp only [h5, ↓reduceIte, evalBrCond, BitVec.slt,
        bv32_toInt_ofNat_lt_c3 (5 - (step + 1)) (by omega), c3_bv32_neg1_toInt,
        Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    · simp only [h5, ↓reduceIte]; exact c3_bv32_neg1_sge_neg1

private theorem c3_bwd_tail_dec_gen (imm1 imm2 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hi2 : BitVec.setWidth 32 imm2.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 3 0x011e 4 = some
      [(0x011e, .lw .a0 .sp 4, 2), (0x0120, .imm .addi .a0 .a0 imm1, 2),
       (0x0122, .sw .a0 .sp 4, 2), (0x0124, .imm .addi .a1 .x0 imm2, 2)])
    (itW : BitVec 32) {c₄ : BioCoreState} {im₄ : Imem}
    (him4 : ImemMatchesImage im₄ (imgOfCore 3)) (hnt4 : c₄.trapped = false)
    (hnp4 : c₄.pendingWb = none) (hpc4 : c₄.pc = 0x011e#32) (hsp4 : c₄.regs.get .sp = c3Sp)
    (hit4 : im₄.readWord (BitVec.ofNat 10 921) = itW) :
    let newIt := itW + 0xffffffff#32
    CoreObsIoExec 3
      [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
       (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure)]
      (fun c im => c = c₄ ∧ im = im₄)
      (fun c' im' =>
        ∃ r₅ : SRegs, c' = r₅.toCore 0x0126#32 ∧ r₅.sp = c3Sp ∧ r₅.a0 = newIt ∧
          r₅.a1 = 0xffffffff#32 ∧ im' = im₄.writeWord (BitVec.ofNat 10 921) newIt) := by
  dsimp only
  obtain ⟨r₄, hr₄⟩ : ∃ r, r = SRegs.ofCore c₄ := ⟨_, rfl⟩
  have hc4 : r₄.toCore 0x011e#32 = c₄ := by
    rw [hr₄, ← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := by rw [hr₄]; exact hsp4
  have hloc4 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hstk4 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre : SLBlock4PreS 3
      [(0x011e, .lw .a0 .sp 4, 2), (0x0120, .imm .addi .a0 .a0 imm1, 2),
       (0x0122, .sw .a0 .sp 4, 2), (0x0124, .imm .addi .a1 .x0 imm2, 2)] r₄ im₄ [] := by
    simp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp4']
    exact ⟨hloc4, trivial, hstk4, trivial, trivial⟩
  have hb4 := (coreObsIoExec_of_slBlock4S hblk r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel,
    hit4, hi1, hi2, BitVec.zero_add] at hb4
  refine hb4.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc4.symm, hi'⟩) fun c' im' ⟨hc', hi'⟩ => ?_
  exact ⟨_, hc', rfl, rfl, rfl, hi'⟩

private theorem c3_bwd_tail_dec_exec (itW : BitVec 32)
    {c₄ : BioCoreState} {im₄ : Imem}
    (him4 : ImemMatchesImage im₄ (imgOfCore 3)) (hnt4 : c₄.trapped = false)
    (hnp4 : c₄.pendingWb = none) (hpc4 : c₄.pc = 0x011e#32) (hsp4 : c₄.regs.get .sp = c3Sp)
    (hit4 : im₄.readWord (BitVec.ofNat 10 921) = itW) :
    let newIt := itW + 0xffffffff#32
    CoreObsIoExec 3
      [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
       (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure)]
      (fun c im => c = c₄ ∧ im = im₄)
      (fun c' im' =>
        ∃ r₅ : SRegs, c' = r₅.toCore 0x0126#32 ∧ r₅.sp = c3Sp ∧ r₅.a0 = newIt ∧
          r₅.a1 = 0xffffffff#32 ∧ im' = im₄.writeWord (BitVec.ofNat 10 921) newIt) :=
  c3_bwd_tail_dec_gen (-1) (-1) bv32_c3_neg1 bv32_c3_neg1 c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.1
    itW him4 hnt4 hnp4 hpc4 hsp4 hit4

private theorem c3_bwd_tail_dec_br_exec (b : Fin 3) (step : Nat) (bs : Ecdh4BwdStep)
    (hstep : step < 7) {im₀ : Imem} {c₄ : BioCoreState} {im₄ : Imem}
    (him4 : ImemMatchesImage im₄ (imgOfCore 3)) (hnt4 : c₄.trapped = false)
    (hnp4 : c₄.pendingWb = none) (hpc4 : c₄.pc = 0x011e#32) (hsp4 : c₄.regs.get .sp = c3Sp)
    (hsh4 : im₄.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)))
    (hit4 : im₄.readWord (BitVec.ofNat 10 921) =
      if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32)
    (hz4 : step < 6 → (imemReadFe8 im₄ c3Z).val = bs.invZNext)
    (hpr4 : ∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
      im₄.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) :
    CoreObsIoExec 3
      [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
       (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
       (0x0126#32, none, .pure)]
      (fun c im => c = c₄ ∧ im = im₄)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if step = 6 then 0x012a#32 else 0x00d2#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (step < 6 →
          im'.readWord (BitVec.ofNat 10 921) =
            (if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32) ∧
          (imemReadFe8 im' c3Z).val = bs.invZNext) ∧
        (∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let itW : BitVec 32 := if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32
  let newIt := itW + 0xffffffff#32
  let im5 := im₄.writeWord (BitVec.ofNat 10 921) newIt
  have hag5 := c3_writeWord_agree im₄ 921 newIt (by decide +kernel)
  have him5 : ImemMatchesImage im5 (imgOfCore 3) := c3_imem_preserve him4 hag5 (by decide +kernel)
  have hsh5 : im5.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) :=
    (hag5 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh4
  have hpr5 : ∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
      im5.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag5 w hw (.inr (by omega))).trans (hpr4 w hw h)
  have harith := c3_bwd_tail_step_arith step hstep
  refine (c3_bwd_tail_dec_exec itW him4 hnt4 hnp4 hpc4 hsp4 hit4).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨r₅, hc5, hsp5, ha05, ha15, him5Eq⟩ => ?_)
  subst hc5 him5Eq
  by_cases hs6 : step = 6
  · have hbr := branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.1 r₅ im5
      (coreImemLoaded_of_imemMatchesImage 3 him5) (taken := false) (nextPc := 0x012a)
      (by dsimp only [SRegs.get]; rw [ha05, ha15]; exact harith.1 hs6) (by decide +kernel)
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    simp only [hs6, ↓reduceIte]
    exact ⟨him5, rfl, rfl, rfl, hsp5, hsh5, fun h => by omega, hpr5⟩
  · have hlt6 : step < 6 := by omega
    have hbr := branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.1 r₅ im5
      (coreImemLoaded_of_imemMatchesImage 3 him5) (taken := true) (nextPc := 0x00d2)
      (by dsimp only [SRegs.get]; rw [ha05, ha15]; exact (harith.2 hlt6).2) bv32_c3_neg84
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    simp only [hs6, ↓reduceIte]
    refine ⟨him5, rfl, rfl, rfl, hsp5, hsh5, fun _ => ⟨?_, ?_⟩, hpr5⟩
    · rw [← (harith.2 hlt6).1]; exact WordMem.readWord_writeWord_same ..
    · rw [c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hz4 hlt6]

private theorem c3_bwd_part2_tail_exec (b : Fin 3) (step : Nat) (bs : Ecdh4BwdStep)
    (hstep : step < 7) {im₀ : Imem} {c₁ : BioCoreState} {im₁ : Imem}
    (him1 : ImemMatchesImage im₁ (imgOfCore 3)) (hnt1 : c₁.trapped = false)
    (hnp1 : c₁.pendingWb = none) (hpc1 : c₁.pc = 0x0116#32) (hsp1 : c₁.regs.get .sp = c3Sp)
    (hsh1 : im₁.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hit1 : im₁.readWord (BitVec.ofNat 10 921) =
      if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32)
    (hz1 : step < 6 → (imemReadFe8 im₁ c3Z).val = bs.invZNext)
    (hpr1 : ∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
      im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) :
    CoreObsIoExec 3
      ([(0x0116#32, none, .pure), (0x011a#32, none, .pure)] ++
       evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b) ++
       [(0x011c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b) ++
       [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
        (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
        (0x0126#32, none, .pure)])
      (fun c im => c = c₁ ∧ im = im₁)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if step = 6 then 0x012a#32 else 0x00d2#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (step < 6 →
          im'.readWord (BitVec.ofNat 10 921) =
            (if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32) ∧
          (imemReadFe8 im' c3Z).val = bs.invZNext) ∧
        (∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₁ := SRegs.ofCore c₁
  have hc1 : r₁.toCore 0x0116#32 = c₁ := by rw [← hpc1]; exact SRegs.toCore_ofCore hnt1 hnp1
  have hb1 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.1 r₁ im₁ []
    (coreImemLoaded_of_imemMatchesImage 3 him1)
    (by simp [SLBlock4PreS, c3B_0116, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_0116, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb1
  rw [show 0#32 + BitVec.setWidth 32 (128 : Int64).toBitVec = 128#32 by decide +kernel] at hb1
  refine (hb1.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc1.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2 him2
  refine (c3_call_evWait c3_st21_lo.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    128#32 b (c3_ev_nz 128#32 b (.inr (.inr (.inr (.inr (.inr rfl)))))) him1 rfl rfl rfl
    (by exact hsp1) rfl hsh1).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3Eq, him3, hnt3, hnp3, hpc3, hsp3⟩ => ?_)
  subst him3Eq
  refine (c3_call_advSetA c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    b him3 hnt3 hnp3 hpc3 hsp3 hsh1).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hag4⟩ => ?_)
  exact c3_bwd_tail_dec_br_exec b step bs hstep him4 hnt4 hnp4 hpc4 hsp4 hsh4
    ((hag4 921 (by decide +kernel) (.inr (by decide +kernel))).trans hit1)
    (fun hlt => by
      rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hz1 hlt])
    (fun w hw h => (hag4 w hw (.inr (by omega))).trans (hpr1 w hw h))

private theorem c3_bwd_part2_exec (b : Fin 3) (step : Nat) (bs : Ecdh4BwdStep) (h2v : Nat)
    (hstep : step < 7)
    (hnextEq : step < 6 → bs.invZNext = ecdh4Mul bs.invZIn h2v)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0100#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hit : im₀.readWord (BitVec.ofNat 10 921) =
      if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32)
    (hz : (imemReadFe8 im₀ c3Z).val = bs.invZIn)
    (hh2 : step < 6 → (imemReadFe8 im₀ (c3Htbl (5 - step))).val = h2v) :
    CoreObsIoExec 3
      ([(0x0100#32, some (false, c3IterAddr, 4), .pure), (0x0102#32, none, .pure)] ++
       (if decide (step = 6) then []
        else [(0x0106#32, none, .pure), (0x0108#32, none, .pure), (0x010a#32, none, .pure),
              (0x010e#32, none, .pure), (0x0110#32, none, .pure), (0x0112#32, none, .pure)] ++
             c3Mul2Trace c3Z c3Z (c3Htbl (5 - step)) 0x0116#32 bs.invZIn h2v) ++
       [(0x0116#32, none, .pure), (0x011a#32, none, .pure)] ++
       evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b) ++
       [(0x011c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b) ++
       [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
        (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
        (0x0126#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if step = 6 then 0x012a#32 else 0x00d2#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (step < 6 →
          im'.readWord (BitVec.ofNat 10 921) =
            (if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32) ∧
          (imemReadFe8 im' c3Z).val = bs.invZNext) ∧
        (∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0100#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      simp only [SLBlock4PreS, c3B_0100, Mini4PreS, SRegs.get, hsp0, isLocalWordAddr]
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c3B_0100, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel, hit] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc0.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  by_cases hs6 : step = 6
  · subst hs6
    simp only [decide_true, ↓reduceIte, List.nil_append]
    have htk : evalBrCond 2 0xffffffff#32 0#32 = true := by decide +kernel
    have hbr := branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := 0xffffffff#32 } im₁
      (coreImemLoaded_of_imemMatchesImage 3 him) (taken := true) (nextPc := 0x0116)
      htk (by decide +kernel)
    refine hbr.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
    subst him2
    have htail' := c3_bwd_part2_tail_exec b 6 bs (by decide +kernel) (im₀ := im₂)
      (c₁ := c₂) (im₁ := im₂) him (by rw [hc2]; rfl) (by rw [hc2]; rfl) (by rw [hc2]; rfl)
      (by rw [hc2]; rfl) hsh hit (fun h => by omega) (fun _ _ _ => rfl)
    simp only [List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte] at htail'
    exact htail'
  · have hlt6 : step < 6 := by omega
    simp only [hs6, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    have hntk : evalBrCond 2 (BitVec.ofNat 32 (5 - step)) 0#32 = false := by
      simp only [evalBrCond, BitVec.slt, bv32_toInt_ofNat_lt_c3 (5 - step) (by omega),
        bv32_toInt_ofNat_lt_c3 0 (by decide +kernel), decide_eq_false_iff_not]
      omega
    have hbr := branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := BitVec.ofNat 32 (5 - step) } im₁
      (coreImemLoaded_of_imemMatchesImage 3 him) (taken := false) (nextPc := 0x0106)
      hntk (by decide +kernel)
    refine (hbr.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans (by simp [hlt6]), hi'⟩)
      fun _ _ h => h).trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
    subst hc2 him2
    have hptr := c3_htbl_ptr_calc (idx := 5 - step) (by omega)
    have hstkH := c3_stack_htbl (i := 5 - step) (by omega)
    have hht := c3_htbl_toNat (i := 5 - step) (by omega)
    have hZ : c3Z.toNat / 4 = 976 := by decide +kernel
    have hb2 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := BitVec.ofNat 32 (5 - step) } im₂ []
      (coreImemLoaded_of_imemMatchesImage 3 him)
      (by simp [SLBlock4PreS, c3B_0106, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c3B_0106, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at hb2
    rw [hptr, show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel] at hb2
    refine hb2.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
    subst hc3 him3
    refine (c3_call_feMul2 c3_st21_lo.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (outPtr := c3Z) (aPtr := c3Z) (bPtr := c3Htbl (5 - step)) him rfl rfl rfl rfl rfl rfl rfl
      hz (hh2 hlt6) c3_stack_z (by decide +kernel) ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩
      ⟨c3_local_of_stack hstkH.1, hstkH.2⟩ (.inr (by decide +kernel)) (.inr (by omega))).trans
      (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hz4, hag4⟩ => ?_)
    rw [← hnextEq hlt6] at hz4
    have hsh4 : im₄.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
      (hag4 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans hsh
    have hit4 : im₄.readWord (BitVec.ofNat 10 921) =
        if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32 :=
      (hag4 921 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans hit
    have hpr4 : ∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
        im₄.readWord (BitVec.ofNat 10 w) = im₃.readWord (BitVec.ofNat 10 w) := fun w hw h =>
      hag4 w hw (.inr (by omega)) (.inl (by omega))
    have htail' := c3_bwd_part2_tail_exec b step bs hstep (im₀ := im₃) (c₁ := c₄) (im₁ := im₄)
      him4 hnt4 hnp4 hpc4 hsp4 hsh4 hit4 (fun _ => hz4) hpr4
    simp only [hs6, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc] at htail'
    exact htail'

private noncomputable def c3BwdLoopTrace (fwd6 : Ecdh4FwdState) (invZ8 : Nat) :
    Nat → Fin 3 → List CoreStepSpec
  | 0, _ => []
  | rem + 1, b =>
    let step := 6 - rem
    c3BwdIterTrace b (if step < 6 then 5 - step else 0)
      (ecdh4BwdStepAt fwd6 invZ8 step) (if step < 6 then fwd6.h2s (5 - step) else 0)
      (decide (step = 6)) ++
    c3BwdLoopTrace fwd6 invZ8 rem (nextBank3 b)

private theorem c3_bwd_loop_exec (fwd6 : Ecdh4FwdState) (invZ8 : Nat) :
    ∀ (rem : Nat) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      rem ≤ 7 →
      ImemMatchesImage im₀ (imgOfCore 3) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = (if rem = 0 then 0x012a#32 else 0x00d2#32) → c₀.regs.get .sp = c3Sp →
      im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) →
      (rem > 0 →
        im₀.readWord (BitVec.ofNat 10 921) =
          (if 7 - rem < 6 then BitVec.ofNat 32 (5 - (7 - rem)) else 0xffffffff#32) ∧
        (imemReadFe8 im₀ c3Z).val = (ecdh4BwdRun fwd6 invZ8 (7 - rem)).invZ) →
      (∀ j < 6, (imemReadFe8 im₀ (c3Htbl j)).val = fwd6.h2s j) →
      CoreObsIoExec 3 (c3BwdLoopTrace fwd6 invZ8 rem b)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x012a#32 ∧ c'.regs.get .sp = c3Sp ∧
          im'.readWord (BitVec.ofNat 10 920) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)))
  | 0, b, c₀, im₀, _, him, hnt, hnp, hpc, hsp, hsh, _, _ =>
    .nil fun c im ⟨hc, himEq⟩ => by
      subst hc himEq; exact ⟨him, hnt, hnp, by simpa using hpc, hsp, hsh⟩
  | rem + 1, b, c₀, im₀, hle, him, hnt, hnp, hpc, hsp, hsh, hinv, htbl => by
    have hstep : 7 - (rem + 1) = 6 - rem := by omega
    have hpc' : c₀.pc = 0x00d2#32 := by simpa using hpc
    rcases hinv (by omega) with ⟨hit, hz⟩
    rw [hstep] at hit hz
    let step := 6 - rem
    let bs := ecdh4BwdStepAt fwd6 invZ8 step
    dsimp only [c3BwdLoopTrace]
    have htrIter :
        c3BwdIterTrace b (if step < 6 then 5 - step else 0) bs
          (if step < 6 then fwd6.h2s (5 - step) else 0) (decide (step = 6)) =
        ([(0x00d2#32, none, .pure), (0x00d4#32, none, .pure), (0x00d6#32, none, .pure)] ++
         feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x00da#32 ++
         [(0x00da#32, none, .pure), (0x00dc#32, none, .pure)] ++
         push8Trace 0x0380 1 c3Zsq (w8OfNat bs.invZ2) ++
         [(0x00de#32, none, .pure), (0x00e0#32, none, .pure)] ++
         evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
         [(0x00e2#32, none, .pure), (0x00e4#32, none, .pure),
          (0x00e6#32, none, .pure), (0x00e8#32, none, .pure)] ++
         c3Mul2Trace c3Y4 c3Zsq c3Z 0x00ec#32 bs.invZ2 bs.invZIn ++
         [(0x00ec#32, none, .pure), (0x00ee#32, none, .pure)] ++
         evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b) ++
         [(0x00f0#32, none, .pure), (0x00f4#32, none, .pure)] ++
         evWaitTrace 0x03e4 c3ShAddr (32#32 <<< bankSh b) ++
         [(0x00f6#32, none, .pure), (0x00f8#32, none, .pure)] ++
         push8Trace 0x036c 0 c3Y4 (w8OfNat bs.invZ3) ++
         [(0x00fa#32, none, .pure), (0x00fe#32, none, .pure)] ++
         evSetTrace 0x03f0 c3ShAddr (64#24 <<< bankSh b)) ++
        ([(0x0100#32, some (false, c3IterAddr, 4), .pure), (0x0102#32, none, .pure)] ++
         (if decide (step = 6) then []
          else [(0x0106#32, none, .pure), (0x0108#32, none, .pure), (0x010a#32, none, .pure),
                (0x010e#32, none, .pure), (0x0110#32, none, .pure), (0x0112#32, none, .pure)] ++
               c3Mul2Trace c3Z c3Z (c3Htbl (5 - step)) 0x0116#32 bs.invZIn
                 (if step < 6 then fwd6.h2s (5 - step) else 0)) ++
         [(0x0116#32, none, .pure), (0x011a#32, none, .pure)] ++
         evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b) ++
         [(0x011c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b) ++
         [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
          (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
          (0x0126#32, none, .pure)]) := by
      unfold c3BwdIterTrace
      by_cases hs6 : step = 6
      · simp [hs6]
      · have hlt6 : step < 6 := by omega
        simp [hs6, hlt6]
    rw [htrIter, List.append_assoc]
    refine (c3_bwd_part1_exec b bs (ecdh4Sqr_lt _) (ecdh4Mul_lt _ _) rfl rfl
      him hnt hnp hpc' hsp hsh hz).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hz1, hpr1⟩ => ?_)
    have hit1 : im₁.readWord (BitVec.ofNat 10 921) =
        if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32 :=
      (hpr1 921 (by decide +kernel) (.inl rfl)).trans hit
    have hh2_1 : step < 6 → (imemReadFe8 im₁ (c3Htbl (5 - step))).val =
        (if step < 6 then fwd6.h2s (5 - step) else 0) := fun hlt6 => by
      simp only [hlt6, ↓reduceIte]
      have hhj := c3_htbl_toNat (i := 5 - step) (by omega)
      have hstkJ := c3_stack_htbl (i := 5 - step) (by omega)
      rw [c3_readFe8_of_range hstkJ.1.2.2 hstkJ.2
        (fun t ht => hpr1 ((c3Htbl (5 - step)).toNat / 4 + t) (by omega) (.inr (by omega))),
        htbl (5 - step) (by omega)]
    have hnxtEq : step < 6 → bs.invZNext =
        ecdh4Mul bs.invZIn (if step < 6 then fwd6.h2s (5 - step) else 0) := fun hlt6 => by
      simp only [hlt6, ↓reduceIte, bs, ecdh4BwdStepAt]
      have hge2 : 7 - step ≥ 2 := by omega
      have hsub : 7 - step - 2 = 5 - step := by omega
      simp [hge2, hsub]
    refine (c3_bwd_part2_exec b step bs (if step < 6 then fwd6.h2s (5 - step) else 0) (by omega)
      hnxtEq him1 hnt1 hnp1 hpc1 hsp1 hsh1 hit1 hz1 hh2_1).trans
      (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hnxt2, hpr2⟩ => ?_)
    have hpc2' : c₂.pc = (if rem = 0 then 0x012a#32 else 0x00d2#32) := by
      by_cases hr0 : rem = 0
      · simp [hr0, step] at hpc2 ⊢; exact hpc2
      · have hne6 : 6 - rem ≠ 6 := by omega
        simp [hr0, step, hne6] at hpc2 ⊢; exact hpc2
    have hinv2 : rem > 0 →
        im₂.readWord (BitVec.ofNat 10 921) =
          (if 7 - rem < 6 then BitVec.ofNat 32 (5 - (7 - rem)) else 0xffffffff#32) ∧
        (imemReadFe8 im₂ c3Z).val = (ecdh4BwdRun fwd6 invZ8 (7 - rem)).invZ := fun hpos => by
      have hlt6 : step < 6 := by omega
      have h7eq : 7 - rem = step + 1 := by omega
      rw [h7eq]
      exact hnxt2 hlt6
    have htbl2 : ∀ j < 6, (imemReadFe8 im₂ (c3Htbl j)).val = fwd6.h2s j := fun j hj => by
      have hhj := c3_htbl_toNat hj
      have hstkJ := c3_stack_htbl hj
      rw [c3_readFe8_of_range hstkJ.1.2.2 hstkJ.2 (fun t ht =>
        (hpr2 ((c3Htbl j).toNat / 4 + t) (by omega) (by omega)).trans
          (hpr1 ((c3Htbl j).toNat / 4 + t) (by omega) (.inr (by omega)))), htbl j hj]
    refine (c3_bwd_loop_exec fwd6 invZ8 rem (nextBank3 b) (by omega)
      him2 hnt2 hnp2 hpc2' hsp2 hsh2 hinv2 htbl2).conseq (fun _ _ h => h)
      fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh'⟩ =>
        ⟨him', hnt', hnp', hpc', hsp', by rw [c3_nat_iterate_succ] at hsh'; exact hsh'⟩

private theorem c3_win64_loop_exec (mask : BitVec 32)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32) :
    ∀ (rem j : Nat) {c₀ : BioCoreState} {im₀ : Imem},
      j + rem = 8 → rem > 0 →
      ImemMatchesImage im₀ (imgOfCore 3) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = 0x013a#32 → c₀.regs.get .sp = c3Sp →
      c₀.regs.get .a0 = c3RodataR + BitVec.ofNat 32 (4 * j) →
      c₀.regs.get .a1 = c3Z + BitVec.ofNat 32 (4 * j) →
      c₀.regs.get .a2 = c3Zsq + BitVec.ofNat 32 (4 * j) →
      c₀.regs.get .t0 = BitVec.ofNat 32 rem →
      c₀.regs.get .a3 = mask →
      (∀ t < j,
        im₀.readWord (BitVec.ofNat 10 (976 + t)) =
          im₀.readWord (BitVec.ofNat 10 (857 + t)) &&& mask ∧
        im₀.readWord (BitVec.ofNat 10 (984 + t)) =
          im₀.readWord (BitVec.ofNat 10 (857 + t)) &&& mask) →
      CoreObsIoExec 3 (c3Win64LoopTrace rem)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x014e#32 ∧ c'.regs.get .sp = c3Sp ∧
          (imemReadFe8 im' c3Z).val = (if mask = 0#32 then 0 else ecdh4R) ∧
          (imemReadFe8 im' c3Zsq).val = (if mask = 0#32 then 0 else ecdh4R) ∧
          imemAgreeOutside im₀ im' 976 992)
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, j, c₀, im₀, hsum, _, him, hnt, hnp, hpc, hsp, ha0, ha1, ha2, ht0, ha3, hprev => by
    have hjEq : 7 - rem = j := by omega
    unfold c3Win64LoopTrace
    simp only [hjEq, List.cons_append, List.nil_append]
    let r₀ := SRegs.ofCore c₀
    have hc0 : r₀.toCore 0x013a#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
    have hsp0 : r₀.sp = c3Sp := hsp
    have ha00 : r₀.a0 = c3RodataR + BitVec.ofNat 32 (4 * j) := ha0
    have ha10 : r₀.a1 = c3Z + BitVec.ofNat 32 (4 * j) := ha1
    have ha20 : r₀.a2 = c3Zsq + BitVec.ofNat 32 (4 * j) := ha2
    have ht00 : r₀.t0 = BitVec.ofNat 32 (rem + 1) := ht0
    have ha30 : r₀.a3 = mask := ha3
    have h0i : BitVec.setWidth 32 (0 : Int64).toBitVec = 0#32 := by decide +kernel
    have h4i : BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 := by decide +kernel
    have hsrcNat : (c3RodataR + BitVec.ofNat 32 (4 * j)).toNat = 0x0d64 + 4 * j := by
      unfold c3RodataR; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 0x0d64 + 4 * j < 2 ^ 32)]
    have hzNat : (c3Z + BitVec.ofNat 32 (4 * j)).toNat = 0x0f40 + 4 * j := by
      unfold c3Z; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 0x0f40 + 4 * j < 2 ^ 32)]
    have hzsqNat : (c3Zsq + BitVec.ofNat 32 (4 * j)).toNat = 0x0f60 + 4 * j := by
      unfold c3Zsq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 0x0f60 + 4 * j < 2 ^ 32)]
    have hsrcEx : BitVec.extractLsb' 2 10 (c3RodataR + BitVec.ofNat 32 (4 * j)) =
        BitVec.ofNat 10 (857 + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hsrcNat, Nat.shiftRight_eq_div_pow]; omega
    have hzEx : BitVec.extractLsb' 2 10 (c3Z + BitVec.ofNat 32 (4 * j)) =
        BitVec.ofNat 10 (976 + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hzNat, Nat.shiftRight_eq_div_pow]; omega
    have hzsqEx : BitVec.extractLsb' 2 10 (c3Zsq + BitVec.ofNat 32 (4 * j)) =
        BitVec.ofNat 10 (984 + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hzsqNat, Nat.shiftRight_eq_div_pow]; omega
    have hAdd4 (base : BitVec 32) :
        (base + BitVec.ofNat 32 (4 * j)) + 4#32 = base + BitVec.ofNat 32 (4 * (j + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ht0Next : BitVec.ofNat 32 (rem + 1) + 0xffffffff#32 = BitVec.ofNat 32 rem := by
      have hr : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 := by
        omega
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hb0 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
      (coreImemLoaded_of_imemMatchesImage 3 him) (by
        simp only [SLBlock4PreS, c3B_013a, Mini4PreS, execMini4S,
          SRegs.get, SRegs.set, ha00, ha10, ha20, h0i, BitVec.add_zero, isLocalWordAddr,
          isCoreStackAddr, coreStackBase, and_true, true_and]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega⟩⟩)).1
    dsimp only [evalSLBlock4S, c3B_013a, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at hb0
    rw [ha00, ha10, ha20, ht00, ha30, h0i, h4i, bv32_c3_neg1] at hb0
    simp only [BitVec.add_zero] at hb0
    rw [hsrcEx, hzEx, hzsqEx, hAdd4 c3RodataR, hAdd4 c3Z, hAdd4 c3Zsq, ht0Next] at hb0
    let wv := im₀.readWord (BitVec.ofNat 10 (857 + j)) &&& mask
    let im1 := (im₀.writeWord (BitVec.ofNat 10 (976 + j)) wv).writeWord
      (BitVec.ofNat 10 (984 + j)) wv
    have hag1 : imemAgreeOutside im₀ im1 976 992 := fun w hw hout =>
      ((c3_writeWord_agree _ (984 + j) wv (by omega)) w hw (by omega)).trans
        ((c3_writeWord_agree im₀ (976 + j) wv (by omega)) w hw (by omega))
    have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide +kernel)
    refine (hb0.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc0.symm, hi'⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
    subst hc1 him1Eq
    have hprev1 : ∀ t < j + 1,
        im1.readWord (BitVec.ofNat 10 (976 + t)) =
          im1.readWord (BitVec.ofNat 10 (857 + t)) &&& mask ∧
        im1.readWord (BitVec.ofNat 10 (984 + t)) =
          im1.readWord (BitVec.ofNat 10 (857 + t)) &&& mask := by
      intro t ht
      rw [hag1 (857 + t) (by omega) (.inl (by omega))]
      by_cases heq : t = j
      · subst heq
        refine ⟨?_, WordMem.readWord_writeWord_same ..⟩
        rw [(c3_writeWord_agree _ (984 + t) wv (by omega)) (976 + t) (by omega) (.inl (by omega))]
        exact WordMem.readWord_writeWord_same ..
      · refine ⟨?_, ?_⟩
        · rw [((c3_writeWord_agree _ (984 + j) wv (by omega)) (976 + t) (by omega)
            (.inl (by omega))).trans
            ((c3_writeWord_agree im₀ (976 + j) wv (by omega)) (976 + t) (by omega) (by omega))]
          exact (hprev t (by omega)).1
        · rw [((c3_writeWord_agree _ (984 + j) wv (by omega)) (984 + t) (by omega)
            (by omega)).trans
            ((c3_writeWord_agree im₀ (976 + j) wv (by omega)) (984 + t) (by omega)
              (.inr (by omega)))]
          exact (hprev t (by omega)).2
    cases rem with
    | zero =>
      have hj7 : j = 7 := by omega
      subst hj7
      let r1 : SRegs :=
        { r₀ with
          a0 := c3RodataR + BitVec.ofNat 32 (4 * (7 + 1)),
          a1 := c3Z + BitVec.ofNat 32 (4 * (7 + 1)),
          a2 := c3Zsq + BitVec.ofNat 32 (4 * (7 + 1)),
          a3 := mask, t0 := BitVec.ofNat 32 0, a4 := wv }
      have hbr := branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r1 im1
        (coreImemLoaded_of_imemMatchesImage 3 him1) (taken := false) (nextPc := 0x014e)
        (by dsimp only [SRegs.get, r1]; decide +kernel) (by decide +kernel)
      refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
      subst hc' him'
      have hReadEq (dst : BitVec 32) (baseW : Nat)
          (hw : ∀ t < 8, im1.readWord (BitVec.ofNat 10 (baseW + t)) =
            im1.readWord (BitVec.ofNat 10 (857 + t)) &&& mask)
          (hdst : ∀ t < 8, BitVec.ofNat 10 ((dst + BitVec.ofNat 32 (4 * t)).toNat / 4) =
            BitVec.ofNat 10 (baseW + t)) :
          (imemReadFe8 im1 dst).val = if mask = 0#32 then 0 else ecdh4R := by
        have hrod : ∀ t < 8, BitVec.ofNat 10 ((c3RodataR + BitVec.ofNat 32 (4 * t)).toNat / 4) =
            BitVec.ofNat 10 (857 + t) := fun t ht => by
          congr 1; unfold c3RodataR
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rcases hmask with rfl | rfl
        · simp only [↓reduceIte]
          have hfe : imemReadFe8 im1 dst =
              ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ := by
            unfold imemReadFe8
            have h0 := hdst 0 (by decide +kernel); simp only [Nat.mul_zero, BitVec.add_zero] at h0
            rw [h0, hdst 1 (by decide +kernel), hdst 2 (by decide +kernel),
              hdst 3 (by decide +kernel), hdst 4 (by decide +kernel), hdst 5 (by decide +kernel),
              hdst 6 (by decide +kernel), hdst 7 (by decide +kernel)]
            simp only [hw 0 (by decide +kernel), hw 1 (by decide +kernel), hw 2 (by decide +kernel),
              hw 3 (by decide +kernel), hw 4 (by decide +kernel), hw 5 (by decide +kernel),
              hw 6 (by decide +kernel), hw 7 (by decide +kernel), BitVec.and_zero]
          rw [hfe]; rfl
        · simp only [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide +kernel, ↓reduceIte]
          have hfe : imemReadFe8 im1 dst = imemReadFe8 im1 c3RodataR := by
            unfold imemReadFe8
            have h0 := hdst 0 (by decide +kernel); simp only [Nat.mul_zero, BitVec.add_zero] at h0
            have r0 := hrod 0 (by decide +kernel); simp only [Nat.mul_zero, BitVec.add_zero] at r0
            rw [h0, hdst 1 (by decide +kernel), hdst 2 (by decide +kernel),
              hdst 3 (by decide +kernel), hdst 4 (by decide +kernel), hdst 5 (by decide +kernel),
              hdst 6 (by decide +kernel), hdst 7 (by decide +kernel),
              r0, hrod 1 (by decide +kernel), hrod 2 (by decide +kernel),
              hrod 3 (by decide +kernel), hrod 4 (by decide +kernel), hrod 5 (by decide +kernel),
              hrod 6 (by decide +kernel), hrod 7 (by decide +kernel)]
            have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide +kernel
            simp only [hw 0 (by decide +kernel), hw 1 (by decide +kernel), hw 2 (by decide +kernel),
              hw 3 (by decide +kernel), hw 4 (by decide +kernel), hw 5 (by decide +kernel),
              hw 6 (by decide +kernel), hw 7 (by decide +kernel), hall, BitVec.and_allOnes]
          rw [hfe]; exact c3_rodata_r him1
      refine ⟨him1, rfl, rfl, rfl, hsp0,
        hReadEq c3Z 976 (fun t ht => (hprev1 t ht).1) (fun t ht => by
          congr 1; unfold c3Z; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        hReadEq c3Zsq 984 (fun t ht => (hprev1 t ht).2) (fun t ht => by
          congr 1; unfold c3Zsq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        hag1⟩
    | succ rem' =>
      have htk : evalBrCond 1 (BitVec.ofNat 32 (rem' + 1)) 0#32 = true := by
        simp only [evalBrCond, bne_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      let r1 : SRegs :=
        { r₀ with
          a0 := c3RodataR + BitVec.ofNat 32 (4 * (j + 1)),
          a1 := c3Z + BitVec.ofNat 32 (4 * (j + 1)),
          a2 := c3Zsq + BitVec.ofNat 32 (4 * (j + 1)),
          a3 := mask, t0 := BitVec.ofNat 32 (rem' + 1), a4 := wv }
      have hbr := branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r1 im1
        (coreImemLoaded_of_imemMatchesImage 3 him1) (taken := true) (nextPc := 0x013a)
        htk bv32_c3_neg16
      refine hbr.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
      subst hc2 him2
      refine (c3_win64_loop_exec mask hmask (rem' + 1) (j + 1) (c₀ := r1.toCore 0x013a#32)
        (im₀ := im1) (by omega) (by omega) him1 rfl rfl rfl hsp0 rfl rfl rfl rfl rfl hprev1).conseq
        (fun _ _ h => h)
        fun c' im' ⟨him', hnt', hnp', hpc', hsp', hz', hzsq', hag'⟩ =>
          ⟨him', hnt', hnp', hpc', hsp', hz', hzsq',
            fun w hw hout => (hag' w hw hout).trans (hag1 w hw hout)⟩

private theorem c3_win64_z_eq (p : Prop) [Decidable p] (tx ty v : Nat) :
    (if (if p then (0xffffffff#32 : BitVec 32) else 0#32) = 0#32 then 0 else v) =
      (if p then ({ x := tx, y := ty, z := v, zsq := v } : Ecdh4Acc)
       else { x := 0, y := 0, z := 0, zsq := 0 }).z := by
  by_cases h : p
  · simp only [h, ↓reduceIte, show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide +kernel]
  · simp only [h, ↓reduceIte]

private theorem c3_win64_zsq_eq (p : Prop) [Decidable p] (tx ty v : Nat) :
    (if (if p then (0xffffffff#32 : BitVec 32) else 0#32) = 0#32 then 0 else v) =
      (if p then ({ x := tx, y := ty, z := v, zsq := v } : Ecdh4Acc)
       else { x := 0, y := 0, z := 0, zsq := 0 }).zsq := by
  by_cases h : p
  · simp only [h, ↓reduceIte, show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide +kernel]
  · simp only [h, ↓reduceIte]

private theorem c3_bwd_loop_7_eq (fwd6 : Ecdh4FwdState) (invZ8 : Nat) :
    c3BwdLoopTrace fwd6 invZ8 7 0 =
      c3BwdIterTrace 0 5 (ecdh4BwdStepAt fwd6 invZ8 0) (fwd6.h2s 5) false ++
      (c3BwdIterTrace 1 4 (ecdh4BwdStepAt fwd6 invZ8 1) (fwd6.h2s 4) false ++
      (c3BwdIterTrace 2 3 (ecdh4BwdStepAt fwd6 invZ8 2) (fwd6.h2s 3) false ++
      (c3BwdIterTrace 0 2 (ecdh4BwdStepAt fwd6 invZ8 3) (fwd6.h2s 2) false ++
      (c3BwdIterTrace 1 1 (ecdh4BwdStepAt fwd6 invZ8 4) (fwd6.h2s 1) false ++
      (c3BwdIterTrace 2 0 (ecdh4BwdStepAt fwd6 invZ8 5) (fwd6.h2s 0) false ++
      c3BwdIterTrace 0 0 (ecdh4BwdStepAt fwd6 invZ8 6) 0 true))))) := by
  simp only [c3BwdLoopTrace, List.append_nil]
  have hb1 : nextBank3 0 = 1 := rfl
  have hb2 : nextBank3 1 = 2 := rfl
  have hb3 : nextBank3 2 = 0 := rfl
  simp only [hb1, hb2, hb3,
    show (6 - 6 : Nat) = 0 from rfl, show (6 - 5 : Nat) = 1 from rfl,
    show (6 - 4 : Nat) = 2 from rfl, show (6 - 3 : Nat) = 3 from rfl,
    show (6 - 2 : Nat) = 4 from rfl, show (6 - 1 : Nat) = 5 from rfl,
    show (6 - 0 : Nat) = 6 from rfl,
    show (0 : Nat) < 6 by decide +kernel, show (1 : Nat) < 6 by decide +kernel,
    show (2 : Nat) < 6 by decide +kernel, show (3 : Nat) < 6 by decide +kernel,
    show (4 : Nat) < 6 by decide +kernel, show (5 : Nat) < 6 by decide +kernel,
    show ¬((6 : Nat) < 6) by decide +kernel,
    show decide ((0 : Nat) = 6) = false from rfl, show decide ((1 : Nat) = 6) = false from rfl,
    show decide ((2 : Nat) = 6) = false from rfl, show decide ((3 : Nat) = 6) = false from rfl,
    show decide ((4 : Nat) = 6) = false from rfl, show decide ((5 : Nat) = 6) = false from rfl,
    decide_true, ↓reduceIte]

private theorem c3_stage6_setup_gen (imm968 : Int64)
    (hi968 : 0x012c#32 + 0x1000#32 + BitVec.setWidth 32 imm968.toBitVec = c3RodataR)
    (hblk : decodeSLBlock4 3 0x012a 6 = some
      [(0x012a, .fifoPop .a3 2, 2), (0x012c, .imm .auipc .a0 .x0 1, 4),
       (0x0130, .imm .addi .a0 .a0 imm968, 4), (0x0134, .imm .addi .a1 .sp 224, 2),
       (0x0136, .imm .addi .a2 .sp 256, 2), (0x0138, .imm .addi .t0 .x0 8, 2)])
    (topM : BitVec 32) {c₁ : BioCoreState} {im₁ : Imem}
    (him1 : ImemMatchesImage im₁ (imgOfCore 3)) (hnt1 : c₁.trapped = false)
    (hnp1 : c₁.pendingWb = none) (hpc1 : c₁.pc = 0x012a#32) (hsp1 : c₁.regs.get .sp = c3Sp) :
    CoreObsIoExec 3
      [(0x012a#32, none, .fifoPop 2 topM),
       (0x012c#32, none, .pure), (0x0130#32, none, .pure),
       (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)]
      (fun c im => c = c₁ ∧ im = im₁)
      (fun c₂ im₂ =>
        im₂ = im₁ ∧ c₂.trapped = false ∧ c₂.pendingWb = none ∧ c₂.pc = 0x013a#32 ∧
        c₂.regs.get .sp = c3Sp ∧ c₂.regs.get .a0 = c3RodataR ∧ c₂.regs.get .a1 = c3Z ∧
        c₂.regs.get .a2 = c3Zsq ∧ c₂.regs.get .t0 = 8#32 ∧ c₂.regs.get .a3 = topM) := by
  obtain ⟨r₁, hr₁⟩ : ∃ r, r = SRegs.ofCore c₁ := ⟨_, rfl⟩
  have hc1 : r₁.toCore 0x012a#32 = c₁ := by
    rw [hr₁, ← hpc1]; exact SRegs.toCore_ofCore hnt1 hnp1
  have hsp1' : r₁.sp = c3Sp := by rw [hr₁]; exact hsp1
  have hpre : SLBlock4PreS 3
      [(0x012a, .fifoPop .a3 2, 2), (0x012c, .imm .auipc .a0 .x0 1, 4),
       (0x0130, .imm .addi .a0 .a0 imm968, 4), (0x0134, .imm .addi .a1 .sp 224, 2),
       (0x0136, .imm .addi .a2 .sp 256, 2), (0x0138, .imm .addi .t0 .x0 8, 2)] r₁ im₁ [topM] := by
    simp [SLBlock4PreS, Mini4PreS]
  have hb1 := (coreObsIoExec_of_slBlock4S hblk r₁ im₁ [topM]
    (coreImemLoaded_of_imemMatchesImage 3 him1) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb1
  rw [hsp1', show (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 by decide +kernel, hi968,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel,
    show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide +kernel] at hb1
  refine hb1.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc1.symm, hi'⟩) fun c₂ im₂ ⟨hc2, him2⟩ => ?_
  subst hc2 him2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3_stage6_setup_exec (topM : BitVec 32)
    {c₁ : BioCoreState} {im₁ : Imem}
    (him1 : ImemMatchesImage im₁ (imgOfCore 3)) (hnt1 : c₁.trapped = false)
    (hnp1 : c₁.pendingWb = none) (hpc1 : c₁.pc = 0x012a#32) (hsp1 : c₁.regs.get .sp = c3Sp) :
    CoreObsIoExec 3
      [(0x012a#32, none, .fifoPop 2 topM),
       (0x012c#32, none, .pure), (0x0130#32, none, .pure),
       (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)]
      (fun c im => c = c₁ ∧ im = im₁)
      (fun c₂ im₂ =>
        im₂ = im₁ ∧ c₂.trapped = false ∧ c₂.pendingWb = none ∧ c₂.pc = 0x013a#32 ∧
        c₂.regs.get .sp = c3Sp ∧ c₂.regs.get .a0 = c3RodataR ∧ c₂.regs.get .a1 = c3Z ∧
        c₂.regs.get .a2 = c3Zsq ∧ c₂.regs.get .t0 = 8#32 ∧ c₂.regs.get .a3 = topM) :=
  c3_stage6_setup_gen (-968) bv32_c3_neg968 c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    topM him1 hnt1 hnp1 hpc1 hsp1

private theorem c3_stage6_init_exec (topM : BitVec 32) (hmask : topM = 0#32 ∨ topM = 0xffffffff#32)
    {c₁ : BioCoreState} {im₁ : Imem}
    (him1 : ImemMatchesImage im₁ (imgOfCore 3)) (hnt1 : c₁.trapped = false)
    (hnp1 : c₁.pendingWb = none) (hpc1 : c₁.pc = 0x012a#32) (hsp1 : c₁.regs.get .sp = c3Sp)
    (hsh1 : im₁.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 1)) :
    CoreObsIoExec 3
      ([(0x012a#32, none, .fifoPop 2 topM),
        (0x012c#32, none, .pure), (0x0130#32, none, .pure),
        (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)] ++
       c3Win64LoopTrace 8)
      (fun c im => c = c₁ ∧ im = im₁)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x014e#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 1) ∧
        (imemReadFe8 im' c3Z).val = (if topM = 0#32 then 0 else ecdh4R) ∧
        (imemReadFe8 im' c3Zsq).val = (if topM = 0#32 then 0 else ecdh4R)) := by
  refine (c3_stage6_setup_exec topM him1 hnt1 hnp1 hpc1 hsp1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, ha02, ha12, ha22, ht02,
      ha32⟩ => ?_)
  subst him2
  refine (c3_win64_loop_exec topM hmask 8 0 (by decide +kernel) (by decide +kernel) him1 hnt2 hnp2
    hpc2 hsp2 (by rw [ha02]; simp) (by rw [ha12]; simp) (by rw [ha22]; simp) ht02 ha32
    (fun _ ht => by omega)).conseq (fun _ _ h => h)
    fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hz3, hzsq3, hag3⟩ =>
      ⟨him3, hnt3, hnp3, hpc3, hsp3,
       (hag3 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh1, hz3, hzsq3⟩

private theorem c3_stage6_fin_exec (vZ vZsq : Nat) {c₃ : BioCoreState} {im₃ : Imem}
    (him3 : ImemMatchesImage im₃ (imgOfCore 3)) (hnt3 : c₃.trapped = false)
    (hnp3 : c₃.pendingWb = none) (hpc3 : c₃.pc = 0x014e#32) (hsp3 : c₃.regs.get .sp = c3Sp)
    (hsh3 : im₃.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 1))
    (hz3 : (imemReadFe8 im₃ c3Z).val = vZ) (hzsq3 : (imemReadFe8 im₃ c3Zsq).val = vZsq) :
    CoreObsIoExec 3
      ((0x014e#32, none, .pure) ::
       (syncAllC3Trace c3Sp 7 ++
        [(0x0150#32, none, .pure), (0x0154#32, some (true, c3IterAddr, 4), .pure)]))
      (fun c im => c = c₃ ∧ im = im₃)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0156#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 2) ∧
        im'.readWord (BitVec.ofNat 10 921) = 63#32 ∧
        (imemReadFe8 im' c3Z).val = vZ ∧ (imemReadFe8 im' c3Zsq).val = vZsq) := by
  refine (c3_call_syncAll c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel)
    (by decide +kernel) 1 him3 hnt3 hnp3 hpc3 hsp3 hsh3).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hag4⟩ => ?_)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0150#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hsp4
  have hstk4 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hb4 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) (by
      simp only [SLBlock4PreS, c3B_0150, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp4']
      exact ⟨trivial, hstk4, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_0150, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show 0#32 + BitVec.setWidth 32 (63 : Int64).toBitVec = 63#32 by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel] at hb4
  let im5 := im₄.writeWord (BitVec.ofNat 10 921) 63#32
  have hag5 := c3_writeWord_agree im₄ 921 63#32 (by decide +kernel)
  have him5 : ImemMatchesImage im5 (imgOfCore 3) := c3_imem_preserve him4 hag5 (by decide +kernel)
  refine (hb4.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc4.symm, hi'⟩) fun _ _ h => h).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  refine ⟨him5, rfl, rfl, rfl, rfl,
    (hag5 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh4,
    WordMem.readWord_writeWord_same .., ?_, ?_⟩
  · rw [c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel)
        (fun t ht => hag4 (976 + t) (by omega) (by omega) (by omega)), hz3]
  · rw [c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_range (p := c3Zsq) (by decide +kernel) (by decide +kernel)
        (fun t ht => hag4 (984 + t) (by omega) (by omega) (by omega)), hzsq3]

private theorem c3_stage6_exec (topM : BitVec 32) (hmask : topM = 0#32 ∨ topM = 0xffffffff#32)
    {c₁ : BioCoreState} {im₁ : Imem}
    (him1 : ImemMatchesImage im₁ (imgOfCore 3)) (hnt1 : c₁.trapped = false)
    (hnp1 : c₁.pendingWb = none) (hpc1 : c₁.pc = 0x012a#32) (hsp1 : c₁.regs.get .sp = c3Sp)
    (hsh1 : im₁.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 1)) :
    CoreObsIoExec 3
      ([(0x012a#32, none, .fifoPop 2 topM),
        (0x012c#32, none, .pure), (0x0130#32, none, .pure),
        (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)] ++
       c3Win64LoopTrace 8 ++
       ((0x014e#32, none, .pure) ::
        (syncAllC3Trace c3Sp 7 ++
         [(0x0150#32, none, .pure), (0x0154#32, some (true, c3IterAddr, 4), .pure)])))
      (fun c im => c = c₁ ∧ im = im₁)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0156#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 2) ∧
        im'.readWord (BitVec.ofNat 10 921) = 63#32 ∧
        (imemReadFe8 im' c3Z).val = (if topM = 0#32 then 0 else ecdh4R) ∧
        (imemReadFe8 im' c3Zsq).val = (if topM = 0#32 then 0 else ecdh4R)) :=
  (c3_stage6_init_exec topM hmask him1 hnt1 hnp1 hpc1 hsp1 hsh1).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hz3, hzsq3⟩ =>
      c3_stage6_fin_exec _ _ him3 hnt3 hnp3 hpc3 hsp3 hsh3 hz3 hzsq3)

theorem c3_stages5to6_exec (k : Nat) (M : Ecdh4Model)
    (hw64 : M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00d2#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 0))
    (hit : im₀.readWord (BitVec.ofNat 10 921) = 5#32)
    (hz : (imemReadFe8 im₀ c3Z).val = M.sg1.dOut)
    (htbl : ∀ j < 6, (imemReadFe8 im₀ (c3Htbl j)).val = M.fwd6.h2s j) :
    CoreObsIoExec 3 (c3Stages5to6Trace k M)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0156#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 2) ∧
        im'.readWord (BitVec.ofNat 10 921) = 63#32 ∧
        (imemReadFe8 im' c3Z).val = M.win64.z ∧ (imemReadFe8 im' c3Zsq).val = M.win64.zsq) := by
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  have htr : c3Stages5to6Trace k M =
      c3BwdLoopTrace M.fwd6 M.sg1.dOut 7 0 ++
      ([(0x012a#32, none, .fifoPop 2 topM),
        (0x012c#32, none, .pure), (0x0130#32, none, .pure),
        (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)] ++
       c3Win64LoopTrace 8 ++
       ((0x014e#32, none, .pure) ::
        (syncAllC3Trace c3Sp 7 ++
         [(0x0150#32, none, .pure), (0x0154#32, some (true, c3IterAddr, 4), .pure)]))) := by
    rw [c3_bwd_loop_7_eq]
    unfold c3Stages5to6Trace
    dsimp only [topM]
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.append_nil, List.append_assoc]
  have hmask : topM = 0#32 ∨ topM = 0xffffffff#32 := by
    dsimp only [topM]
    by_cases h : (k / 2 ^ 255) % 2 = 1
    · simp only [h, ↓reduceIte, or_true]
    · simp only [h, ↓reduceIte, true_or]
  have hw64Z : (if topM = 0#32 then 0 else ecdh4R) = M.win64.z := by
    rw [hw64]; unfold mkWin64Acc
    exact c3_win64_z_eq ((k / 2 ^ 255) % 2 = 1) (M.bwd7.tblX 0) (M.bwd7.tblY 0) ecdh4R
  have hw64Zsq : (if topM = 0#32 then 0 else ecdh4R) = M.win64.zsq := by
    rw [hw64]; unfold mkWin64Acc
    exact c3_win64_zsq_eq ((k / 2 ^ 255) % 2 = 1) (M.bwd7.tblX 0) (M.bwd7.tblY 0) ecdh4R
  rw [htr]
  refine (c3_bwd_loop_exec M.fwd6 M.sg1.dOut 7 0 (Nat.le_refl 7) him hnt hnp
    (by simpa using hpc) hsp hsh (fun _ => ⟨hit, hz⟩) htbl).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1⟩ => ?_)
  have hb7 : Nat.iterate nextBank3 7 0 = 1 := rfl
  rw [hb7] at hsh1
  refine (c3_stage6_exec topM hmask him1 hnt1 hnp1 hpc1 hsp1 hsh1).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hit', hz', hzsq'⟩ =>
      ⟨him', hnt', hnp', hpc', hsp', hsh', hit', hz'.trans hw64Z, hzsq'.trans hw64Zsq⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
