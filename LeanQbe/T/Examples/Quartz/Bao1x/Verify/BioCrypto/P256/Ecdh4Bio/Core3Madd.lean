/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3CallKit

/-!
# Core 3 `do_madd_2y_c3` (`Ecdh4Bio.Core3Madd`)

Proves `c3_do_madd_exec` (`0x0294..0x036a`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096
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

/-! ## 1. Decode Cert Extractors & Closed `Int64` Helpers -/

private theorem c3_madd0_parts :
    decodeSLBlock4 3 0x0294 3 = some c3B_0294 ∧
    decodeSLBlock4 3 0x029c 2 = some c3B_029c ∧
    decodeSLBlock4 3 0x02a2 2 = some c3B_02a2 ∧
    decodeSLBlock4 3 0x02a8 1 = some c3B_02a8 ∧
    decodeSLBlock4 3 0x02ae 5 = some c3B_02ae ∧
    decodeSLBlock4 3 0x02ba 3 = some c3B_02ba ∧
    decodeSLBlock4 3 0x02c4 1 = some c3B_02c4 ∧
    decodeSLBlock4 3 0x02c8 1 = some c3B_02c8 ∧
    decodeSLBlock4 3 0x02cc 1 = some c3B_02cc ∧
    decodeSLBlock4 3 0x02d0 1 = some c3B_02d0 ∧
    decodeSLBlock4 3 0x02d4 3 = some c3B_02d4 ∧
    decodeSLBlock4 3 0x02de 1 = some c3B_02de ∧
    decodeSLBlock4 3 0x02e2 1 = some c3B_02e2 ∧
    decodeSLBlock4 3 0x02e8 1 = some c3B_02e8 ∧
    decodeSLBlock4 3 0x02ec 1 = some c3B_02ec ∧
    decodeSLBlock4 3 0x02f0 3 = some c3B_02f0 ∧
    decodeSLBlock4 3 0x02fa 1 = some c3B_02fa ∧
    decodeSLBlock4 3 0x02fe 1 = some c3B_02fe ∧
    decodeSLBlock4 3 0x0302 1 = some c3B_0302 ∧
    decodeSLBlock4 3 0x0306 1 = some c3B_0306 ∧
    decodeSLBlock4 3 0x030a 1 = some c3B_030a ∧
    decodeSLBlock4 3 0x030e 3 = some c3B_030e ∧
    decodeSLBlock4 3 0x0318 1 = some c3B_0318 ∧
    decodeSLBlock4 3 0x031c 1 = some c3B_031c ∧
    decodeSLBlock4 3 0x0322 1 = some c3B_0322 := by
  have h := c3_cert_madd0
  simp only [c3Chk_madd0, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c3_madd1_parts :
    decodeSLBlock4 3 0x032a 2 = some c3B_032a ∧
    decodeSLBlock4 3 0x0330 8 = some c3B_0330 ∧
    decodeSLBlock4 3 0x034a 4 = some c3B_034a ∧
    decodeSLBlock4 3 0x0358 3 = some c3B_0358 ∧
    decodeSLBlock4 3 0x0360 3 = some c3B_0360 ∧
    decodeSLBlock4 3 0x0368 1 = some c3B_0368 ∧
    checkJalAt 3 0x029a .ra 422 2 = true ∧
    checkJalAt 3 0x02a0 .ra 416 2 = true ∧
    checkJalAt 3 0x02a6 .ra 994 2 = true ∧
    checkJalAt 3 0x02aa .ra 2722 4 = true ∧
    checkJalAt 3 0x02b8 .ra 200 2 = true ∧
    checkJalAt 3 0x02c0 .ra 2240 4 = true ∧
    checkJalAt 3 0x02c6 .ra 226 2 = true ∧
    checkJalAt 3 0x02ca .ra 294 2 = true ∧
    checkJalAt 3 0x02ce .ra 258 2 = true ∧
    checkJalAt 3 0x02d2 .ra 286 2 = true ∧
    checkJalAt 3 0x02da .ra 2214 4 = true ∧
    checkJalAt 3 0x02e0 .ra 200 2 = true ∧
    checkJalAt 3 0x02e4 .ra 236 2 = true ∧
    checkJalAt 3 0x02e6 .ra 278 2 = true ∧
    checkJalAt 3 0x02ea .ra 230 2 = true ∧
    checkJalAt 3 0x02ee .ra 226 2 = true ∧
    checkJalAt 3 0x02f6 .ra 2186 4 = true ∧
    checkJalAt 3 0x02fc .ra 172 2 = true ∧
    checkJalAt 3 0x0300 .ra 240 2 = true := by
  have h := c3_cert_madd1
  simp only [c3Chk_madd1, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c3_madd2_parts :
    checkJalAt 3 0x0304 .ra 204 2 = true ∧
    checkJalAt 3 0x0308 .ra 200 2 = true ∧
    checkJalAt 3 0x030c .ra 228 2 = true ∧
    checkJalAt 3 0x0314 .ra 2156 4 = true ∧
    checkJalAt 3 0x031a .ra 122 2 = true ∧
    checkJalAt 3 0x0320 .ra 208 2 = true ∧
    checkJalAt 3 0x0326 .ra 190 2 = true ∧
    checkJalAt 3 0x0328 .ra 212 2 = true ∧
    checkJalAt 3 0x032e .ra 274 2 = true ∧
    checkJalAt 3 0x0348 .ra 254 2 = true ∧
    checkJalAt 3 0x0356 .ra 240 2 = true ∧
    checkJalAt 3 0x035e .ra 232 2 = true ∧
    checkJalAt 3 0x0366 .ra 224 2 = true ∧
    checkRetAt 3 0x036a 2 = true := by
  have h := c3_cert_madd2
  simp only [c3Chk_madd2, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private theorem bv32_neg1_i64 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel
private theorem bv32_neg1500_i64 :
    0x0340#32 + 0x1000#32 + BitVec.setWidth 32 (-1500 : Int64).toBitVec = c3RodataR := by
  decide +kernel
private theorem bv32_neg1514_i64 :
    0x034e#32 + 0x1000#32 + BitVec.setWidth 32 (-1514 : Int64).toBitVec = c3RodataR := by
  decide +kernel

/-! ## 5. `do_madd_2y_c3` (`0x0294..0x036a`) -/

private theorem c3_madd_part1_exec (m : Ecdh4Madd) (ra : BitVec 32)
    (hzsqLt : m.accIn.zsq < 2 ^ 256)
    (hzpEq : m.zeroP = decide (ecdh4Freeze m.accIn.z = 0))
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0294#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (hz : (imemReadFe8 im₀ c3Z).val = m.accIn.z) (hzsq : (imemReadFe8 im₀ c3Zsq).val =
      m.accIn.zsq) :
    let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
    let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
    CoreObsIoExec 3
      ([(0x0294#32, some (true, c3RaAddr, 4), .pure),
        (0x0296#32, none, .pure), (0x0298#32, none, .pure), (0x029a#32, none, .pure)] ++
       copy8Trace 0x0440 0x0d24 c3Z c3ZOrig ++
       [(0x029c#32, none, .pure), (0x029e#32, none, .pure), (0x02a0#32, none, .pure)] ++
       copy8Trace 0x0440 0x0d24 c3Zsq c3ZsqOrig ++
       [(0x02a2#32, none, .pure), (0x02a4#32, none, .pure), (0x02a6#32, none, .pure)] ++
       feFreezeTrace 0x0688#32 0x044c#32 c3T1 c3Z 0x02a8#32 ++
       [(0x02a8#32, none, .pure), (0x02aa#32, none, .pure)] ++
       isZeroMaskTrace 0x0d4c#32 c3T1 0x02ae#32 ++
       [(0x02ae#32, some (true, c3ZeroPAddr, 4), .pure),
        (0x02b0#32, none, .fifoPop 2 zqW),
        (0x02b2#32, some (true, c3ZeroQAddr, 4), .pure),
        (0x02b4#32, none, .fifoPush 1 zpW),
        (0x02b6#32, none, .pure), (0x02b8#32, none, .pure)] ++
       push8Trace 0x0380 1 c3Zsq (w8OfNat m.accIn.zsq))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02ba#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 923) = ra ∧
        im'.readWord (BitVec.ofNat 10 925) = zqW ∧
        im'.readWord (BitVec.ofNat 10 926) = zpW ∧
        (imemReadFe8 im' c3ZOrig).val = m.accIn.z ∧
        (imemReadFe8 im' c3ZsqOrig).val = m.accIn.zsq ∧
        (imemReadFe8 im' c3Z).val = m.accIn.z ∧
        (imemReadFe8 im' c3Zsq).val = m.accIn.zsq ∧
        (∀ w : Nat, w < 1024 → (w = 920 ∨ w = 921) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0294#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hra0 : r₀.ra = ra := hra
  have hb0 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      simp only [SLBlock4PreS, c3B_0294, Mini4PreS, SRegs.get, hsp0, isCoreStackAddr, coreStackBase]
      decide)).1
  dsimp only [evalSLBlock4S, c3B_0294, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, hra0,
    show c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c3RaAddr by decide,
    show BitVec.extractLsb' 2 10 c3RaAddr = BitVec.ofNat 10 923 by decide,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide,
    show c3Sp + BitVec.setWidth 32 (32 : Int64).toBitVec = c3ZOrig by decide] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 923) ra
  have hag1 := c3_writeWord_agree im₀ 923 ra (by decide)
  have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide)
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1
  rw [him1Eq]
  refine (c3_call_copy8 c3_madd1_parts.2.2.2.2.2.2.1 (by decide) (by decide)
    (src := c3Z) (dst := c3ZOrig) him1 rfl rfl rfl rfl rfl rfl
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩ c3_stack_zOrig (by decide)
    (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hzo2, hag2⟩ => ?_)
  have hz1 : (imemReadFe8 im1 c3Z).val = m.accIn.z := by
    rw [c3_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hz]
  rw [hz1] at hzo2
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x029c#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c3Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) (by simp [SLBlock4PreS, c3B_029c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_029c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide,
    show c3Sp + BitVec.setWidth 32 (64 : Int64).toBitVec = c3ZsqOrig by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3
  rw [him3]
  refine (c3_call_copy8 c3_madd1_parts.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (src := c3Zsq) (dst := c3ZsqOrig) him2 rfl rfl rfl rfl rfl rfl
    ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩ c3_stack_zsqOrig (by decide)
    (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hzsqo4, hag4⟩ => ?_)
  have hzsq2 : (imemReadFe8 im₂ c3Zsq).val = m.accIn.zsq := by
    rw [c3_readFe8_of_agree hag2 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hzsq]
  rw [hzsq2] at hzsqo4
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x02a2#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) (by simp [SLBlock4PreS, c3B_02a2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02a2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5]
  refine (c3_call_feFreeze c3_madd1_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3T1) (xPtr := c3Z) him4 rfl rfl rfl rfl rfl rfl c3_stack_t1 (by decide)
    c3_stack_z).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hfr6, hag6⟩ => ?_)
  have hz4 : (imemReadFe8 im₄ c3Z).val = m.accIn.z := by
    rw [c3_readFe8_of_agree hag4 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag2 (by decide) (by decide) (.inr (by decide)), hz1]
  rw [hz4] at hfr6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x02a8#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c3Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6) (by simp [SLBlock4PreS, c3B_02a8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02a8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7
  rw [him7]
  refine (c3_call_isZeroMask c3_madd1_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c3T1) him6 rfl rfl rfl rfl rfl c3_stack_t1).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, ha0_8, hag8⟩ => ?_)
  have hzpW : c₈.regs.get .a0 = (if m.zeroP then 0xffffffff#32 else 0#32) := by
    rw [ha0_8, hfr6, hzpEq]
    by_cases h0 : ecdh4Freeze m.accIn.z = 0 <;> simp [h0]
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x02ae#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c3Sp := hsp8
  have ha08' : r₈.a0 = zpW := hzpW
  have hb8 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.1 r₈ im₈ [zqW]
    (coreImemLoaded_of_imemMatchesImage 3 him8) (by
      simp only [SLBlock4PreS, c3B_02ae, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp8',
        isCoreStackAddr, coreStackBase]
      exact ⟨by decide, by simp, by decide, trivial, trivial, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_02ae, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', ha08',
    show c3Sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c3ZeroPAddr by decide,
    show c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c3ZeroQAddr by decide,
    show BitVec.extractLsb' 2 10 c3ZeroPAddr = BitVec.ofNat 10 926 by decide,
    show BitVec.extractLsb' 2 10 c3ZeroQAddr = BitVec.ofNat 10 925 by decide,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide] at hb8
  let im9 := (im₈.writeWord (BitVec.ofNat 10 926) zpW).writeWord (BitVec.ofNat 10 925) zqW
  have hag9 : imemAgreeOutside im₆ im9 925 927 := fun w hw hout =>
    ((c3_writeWord_agree _ 925 zqW (by decide)) w hw (by omega)).trans
      (((c3_writeWord_agree im₈ 926 zpW (by decide)) w hw (by omega)).trans
        (hag8 w hw (.inr (Nat.zero_le _))))
  have him9 : ImemMatchesImage im9 (imgOfCore 3) := c3_imem_preserve him6 hag9 (by decide)
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9Eq⟩ => ?_)
  subst hc9
  rw [him9Eq]
  have hzsq9 : (imemReadFe8 im9 c3Zsq).val = m.accIn.zsq := by
    rw [c3_readFe8_of_agree hag9 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag4 (by decide) (by decide) (.inr (by decide)), hzsq2]
  have hzsqW : imemReadWords im9 c3Zsq 8 = w8OfNat m.accIn.zsq := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hzsq9.trans (fe8OfNat_val m.accIn.zsq hzsqLt).symm),
      fe8OfNat_toList]
  refine (c3_call_push8 c3_push8_f1_cert c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c3Zsq) him9 rfl rfl rfl rfl rfl hzsqW
    ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩).conseq (fun _ _ h => h)
    fun c' im' ⟨himEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq
  have hra1 : im1.readWord (BitVec.ofNat 10 923) = ra := WordMem.readWord_writeWord_same ..
  have hzq9 : im9.readWord (BitVec.ofNat 10 925) = zqW := WordMem.readWord_writeWord_same ..
  have hzp9 : im9.readWord (BitVec.ofNat 10 926) = zpW := by
    rw [(c3_writeWord_agree _ 925 zqW (by decide)) 926 (by decide) (.inr (by decide))]
    exact WordMem.readWord_writeWord_same ..
  refine ⟨him', hnt', hnp', hpc', hsp', ?_, hzq9, hzp9, ?_, ?_, ?_, hzsq9, fun w hw h => ?_⟩
  · rw [hag9 923 (by decide) (.inl (by decide)), hag6 923 (by decide) (.inl (by decide)),
      hag4 923 (by decide) (.inl (by decide)), hag2 923 (by decide) (.inl (by decide)), hra1]
  · rw [c3_readFe8_of_agree hag9 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)), hzo2]
  · rw [c3_readFe8_of_agree hag9 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)), hzsqo4]
  · rw [c3_readFe8_of_agree hag9 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)), hz4]
  · exact (hag9 w hw (by omega)).trans ((hag6 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      ((hag4 w hw (by change w < 936 ∨ 944 ≤ w; omega)).trans
      ((hag2 w hw (by change w < 928 ∨ 936 ≤ w; omega)).trans (hag1 w hw (by omega)))))

private theorem c3_madd_part2_exec (b : Fin 3) (m : Ecdh4Madd)
    (hz13Lt : m.z1_3 < 2 ^ 256) (hh2Lt : m.h2 < 2 ^ 256)
    (hz3Lt : m.z3 < 2 ^ 256) (hzsqOutLt : m.zsqOut < 2 ^ 256)
    (hz13Eq : m.z1_3 = ecdh4Mul m.accIn.z m.accIn.zsq) (hz3Eq : m.z3 = ecdh4Mul m.h2 m.accIn.z)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02ba#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = m.accIn.z) (hzsq : (imemReadFe8 im₀ c3Zsq).val =
      m.accIn.zsq) :
    CoreObsIoExec 3
      ([(0x02ba#32, none, .pure), (0x02bc#32, none, .pure),
        (0x02be#32, none, .pure), (0x02c0#32, none, .pure)] ++
       c3Mul2Trace c3Y4 c3Z c3Zsq 0x02c4#32 m.accIn.z m.accIn.zsq ++
       [(0x02c4#32, none, .pure), (0x02c6#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3Y4 (w8OfNat m.z1_3) ++
       [(0x02c8#32, none, .pure), (0x02ca#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
       [(0x02cc#32, none, .pure), (0x02ce#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat m.h2) ++
       [(0x02d0#32, none, .pure), (0x02d2#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b) ++
       [(0x02d4#32, none, .pure), (0x02d6#32, none, .pure),
        (0x02d8#32, none, .pure), (0x02da#32, none, .pure)] ++
       c3Mul2Trace c3Z3 c3T1 c3Z 0x02de#32 m.h2 m.accIn.z ++
       [(0x02de#32, none, .pure), (0x02e0#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3Z3 (w8OfNat m.z3) ++
       [(0x02e2#32, none, .pure), (0x02e4#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3Zsq (w8OfNat m.zsqOut) ++
       [(0x02e6#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02e8#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (imemReadFe8 im' c3Z3).val = m.z3 ∧ (imemReadFe8 im' c3Zsq).val = m.zsqOut ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ w = 923 ∨ w = 925 ∨ w = 926 ∨ (928 ≤ w ∧ w < 944)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  generalize htrM1 : c3Mul2Trace c3Y4 c3Z c3Zsq 0x02c4#32 m.accIn.z m.accIn.zsq = trM1
  generalize htrM2 : c3Mul2Trace c3Z3 c3T1 c3Z 0x02de#32 m.h2 m.accIn.z = trM2
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x02ba#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by simp [SLBlock4PreS, c3B_02ba, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02ba, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (288 : Int64).toBitVec = c3Y4 by decide,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1, ← htrM1]
  refine (c3_call_feMul2 c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3Y4) (aPtr := c3Z) (bPtr := c3Zsq) him rfl rfl rfl rfl rfl rfl rfl hz hzsq
    c3_stack_y4 (by decide) ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩
    ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩ (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hz13_2, hag2⟩ => ?_)
  rw [← hz13Eq] at hz13_2
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x02c4#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c3Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) (by simp [SLBlock4PreS, c3B_02c4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02c4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c3Sp + BitVec.setWidth 32 (288 : Int64).toBitVec = c3Y4 by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3
  rw [him3]
  have hz13W : imemReadWords im₂ c3Y4 8 = w8OfNat m.z1_3 := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hz13_2.trans (fe8OfNat_val m.z1_3 hz13Lt).symm),
      fe8OfNat_toList]
  refine (c3_call_push8 c3_push8_f3_cert c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c3Y4) him2 rfl rfl rfl rfl rfl hz13W
    ⟨c3_local_of_stack c3_stack_y4.1, c3_stack_y4.2⟩).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, _, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  rw [him4Eq]
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x02c8#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hb4 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.2.2.2.1 r₄ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) (by simp [SLBlock4PreS, c3B_02c8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02c8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5]
  have hsh2 : im₂.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag2 920 (by decide) (.inr (by decide)) (.inl (by decide))).trans hsh
  refine (c3_call_evSet c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    4#32 4#24 b (c3_evSet_mask24 4#32 4#24 b (.inl ⟨rfl, rfl⟩))
    him2 rfl rfl rfl (by exact hsp4) rfl hsh2).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, _, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  rw [him6Eq]
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x02cc#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c3Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.2.2.2.2.1 r₆ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) (by simp [SLBlock4PreS, c3B_02cc, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02cc, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7
  rw [him7]
  refine (c3_call_pop8 c3_pop8_f2_cert c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c3T1) (ws := w8OfNat m.h2) him2 rfl rfl rfl rfl rfl
    (w8_len m.h2) c3_stack_t1 (by decide)).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hh2W, hag8⟩ => ?_)
  have hh2_8 : (imemReadFe8 im₈ c3T1).val = m.h2 := c3_readFe8_of_words hh2W hh2Lt
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x02d0#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hb8 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 3 him8) (by simp [SLBlock4PreS, c3B_02d0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02d0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9
  rw [him9]
  have hsh8 : im₈.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag8 920 (by decide) (.inl (by decide))).trans hsh2
  refine (c3_call_evSet c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    8#32 8#24 b (c3_evSet_mask24 8#32 8#24 b (.inr (.inl ⟨rfl, rfl⟩)))
    him8 rfl rfl rfl (by exact hsp8) rfl hsh8).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, _, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  rw [him10Eq]
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x02d4#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c3Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.1 r10 im₈ []
    (coreImemLoaded_of_imemMatchesImage 3 him8) (by simp [SLBlock4PreS, c3B_02d4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02d4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c3Sp + BitVec.setWidth 32 (96 : Int64).toBitVec = c3Z3 by decide,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11
  rw [him11, ← htrM2]
  have hz8 : (imemReadFe8 im₈ c3Z).val = m.accIn.z := by
    rw [c3_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_two hag2 (by decide) (by decide) (.inr (by decide)) (.inl (by decide)), hz]
  refine (c3_call_feMul2 c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3Z3) (aPtr := c3T1) (bPtr := c3Z) him8 rfl rfl rfl rfl rfl rfl rfl hh2_8 hz8
    c3_stack_z3 (by decide) ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩ (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hz3_12, hag12⟩ => ?_)
  rw [← hz3Eq] at hz3_12
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x02de#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c3Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.1 r12 im12 []
    (coreImemLoaded_of_imemMatchesImage 3 him12) (by simp [SLBlock4PreS, c3B_02de, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02de, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c3Sp + BitVec.setWidth 32 (96 : Int64).toBitVec = c3Z3 by decide] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13
  rw [him13]
  have hz3W : imemReadWords im12 c3Z3 8 = w8OfNat m.z3 := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hz3_12.trans (fe8OfNat_val m.z3 hz3Lt).symm),
      fe8OfNat_toList]
  refine (c3_call_push8 c3_push8_f3_cert c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c3Z3) him12 rfl rfl rfl rfl rfl hz3W
    ⟨c3_local_of_stack c3_stack_z3.1, c3_stack_z3.2⟩).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14Eq, _, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  rw [him14Eq]
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x02e2#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hsp14' : r14.sp = c3Sp := hsp14
  have hb14 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r14 im12 []
    (coreImemLoaded_of_imemMatchesImage 3 him12) (by simp [SLBlock4PreS, c3B_02e2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02e2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [hsp14', show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15
  rw [him15]
  refine (c3_call_pop8 c3_pop8_f2_cert c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c3Zsq) (ws := w8OfNat m.zsqOut) him12 rfl rfl rfl rfl rfl
    (w8_len m.zsqOut) c3_stack_zsq (by decide)).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16, hnt16, hnp16, hpc16, hsp16, hzsqW, hag16⟩ => ?_)
  have hzsq16 : (imemReadFe8 im16 c3Zsq).val = m.zsqOut := c3_readFe8_of_words hzsqW hzsqOutLt
  have hsh16 : im16.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag16 920 (by decide) (.inl (by decide)),
      hag12 920 (by decide) (.inr (by decide)) (.inl (by decide)), hsh8]
  refine (c3_call_advSetA c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) b him16 hnt16 hnp16 hpc16 hsp16 hsh16).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, ?_, fun w hw h => ?_⟩
  · rw [c3_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag16 (by decide) (by decide) (.inl (by decide)), hz3_12]
  · rw [c3_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)), hzsq16]
  · exact (hag' w hw (by omega)).trans
      ((hag16 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
      ((hag12 w hw (by omega) (by change w < 944 ∨ 952 ≤ w; omega)).trans
      ((hag8 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      (hag2 w hw (by omega) (by change w < 992 ∨ 1000 ≤ w; omega)))))

private theorem c3_madd_part3_exec (b : Fin 3) (m : Ecdh4Madd)
    (hxLt : m.accIn.x < 2 ^ 256) (hiLt : m.iVal < 2 ^ 256) (hvLt : m.vVal < 2 ^ 256)
    (hjLt : m.jVal < 2 ^ 256) (hyLt : m.accIn.y < 2 ^ 256) (hp2Lt : m.p2 < 2 ^ 256)
    (hvEq : m.vVal = ecdh4Mul m.accIn.x m.iVal) (hp2Eq : m.p2 = ecdh4Mul m.jVal m.accIn.y)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02e8#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ([(0x02e8#32, none, .pure), (0x02ea#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat m.accIn.x) ++
       [(0x02ec#32, none, .pure), (0x02ee#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T2 (w8OfNat m.iVal) ++
       [(0x02f0#32, none, .pure), (0x02f2#32, none, .pure),
        (0x02f4#32, none, .pure), (0x02f6#32, none, .pure)] ++
       c3Mul2Trace c3A c3T1 c3T2 0x02fa#32 m.accIn.x m.iVal ++
       [(0x02fa#32, none, .pure), (0x02fc#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3A (w8OfNat m.vVal) ++
       [(0x02fe#32, none, .pure), (0x0300#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
       [(0x0302#32, none, .pure), (0x0304#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat m.jVal) ++
       [(0x0306#32, none, .pure), (0x0308#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T2 (w8OfNat m.accIn.y) ++
       [(0x030a#32, none, .pure), (0x030c#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b) ++
       [(0x030e#32, none, .pure), (0x0310#32, none, .pure),
        (0x0312#32, none, .pure), (0x0314#32, none, .pure)] ++
       c3Mul2Trace c3A c3T1 c3T2 0x0318#32 m.jVal m.accIn.y ++
       [(0x0318#32, none, .pure), (0x031a#32, none, .pure)] ++
       push8Trace 0x0394 2 c3A (w8OfNat m.p2) ++
       [(0x031c#32, none, .pure), (0x0320#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (32#24 <<< bankSh b) ++
       [(0x0322#32, none, .pure), (0x0326#32, none, .pure)] ++
       evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b) ++
       [(0x0328#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x032a#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ w = 923 ∨ (925 ≤ w ∧ w < 992)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  generalize htrM1 : c3Mul2Trace c3A c3T1 c3T2 0x02fa#32 m.accIn.x m.iVal = trM1
  generalize htrM2 : c3Mul2Trace c3A c3T1 c3T2 0x0318#32 m.jVal m.accIn.y = trM2
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x02e8#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by simp [SLBlock4PreS, c3B_02e8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02e8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  refine (c3_call_pop8 c3_pop8_f2_cert
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c3T1) (ws := w8OfNat m.accIn.x) him rfl rfl rfl rfl rfl
    (w8_len m.accIn.x) c3_stack_t1 (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hxW, hag2⟩ => ?_)
  have hx2 : (imemReadFe8 im₂ c3T1).val = m.accIn.x := c3_readFe8_of_words hxW hxLt
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x02ec#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c3Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) (by simp [SLBlock4PreS, c3B_02ec, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02ec, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c3Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c3T2 by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3
  rw [him3]
  refine (c3_call_pop8 c3_pop8_f2_cert
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c3T2) (ws := w8OfNat m.iVal) him2 rfl rfl rfl rfl rfl
    (w8_len m.iVal) c3_stack_t2 (by decide)).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hiW, hag4⟩ => ?_)
  have hi4 : (imemReadFe8 im₄ c3T2).val = m.iVal := c3_readFe8_of_words hiW hiLt
  have hx4 : (imemReadFe8 im₄ c3T1).val = m.accIn.x := by
    rw [c3_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)), hx2]
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x02f0#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) (by simp [SLBlock4PreS, c3B_02f0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02f0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c3Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c3A by decide,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide,
    show c3Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c3T2 by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5, ← htrM1]
  refine (c3_call_feMul2 c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (outPtr := c3A) (aPtr := c3T1) (bPtr := c3T2)
    him4 rfl rfl rfl rfl rfl rfl rfl hx4 hi4 c3_stack_a (by decide)
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩
    ⟨c3_local_of_stack c3_stack_t2.1, c3_stack_t2.2⟩
    (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hv6, hag6⟩ => ?_)
  rw [← hvEq] at hv6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x02fa#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c3Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6) (by simp [SLBlock4PreS, c3B_02fa, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02fa, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c3Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c3A by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7
  rw [him7]
  have hvW : imemReadWords im₆ c3A 8 = w8OfNat m.vVal := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hv6.trans (fe8OfNat_val m.vVal hvLt).symm),
      fe8OfNat_toList]
  refine (c3_call_push8 c3_push8_f3_cert
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c3A) him6 rfl rfl rfl rfl rfl hvW
    ⟨c3_local_of_stack c3_stack_a.1, c3_stack_a.2⟩).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, _, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  rw [him8Eq]
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x02fe#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hb8 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₈ im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6) (by simp [SLBlock4PreS, c3B_02fe, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_02fe, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9
  rw [him9]
  have hsh6 : im₆.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag6 920 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag4 920 (by decide) (.inl (by decide)), hag2 920 (by decide) (.inl (by decide)), hsh]
  refine (c3_call_evSet c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by decide) (by decide) 4#32 4#24 b (c3_evSet_mask24 4#32 4#24 b (.inl ⟨rfl, rfl⟩))
    him6 rfl rfl rfl (by exact hsp8) rfl hsh6).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, _, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  rw [him10Eq]
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0302#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c3Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r10 im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6) (by simp [SLBlock4PreS, c3B_0302, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_0302, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11
  rw [him11]
  refine (c3_call_pop8 c3_pop8_f2_cert c3_madd2_parts.1 (by decide) (by decide)
    (ptr := c3T1) (ws := w8OfNat m.jVal) him6 rfl rfl rfl rfl rfl
    (w8_len m.jVal) c3_stack_t1 (by decide)).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hjW, hag12⟩ => ?_)
  have hj12 : (imemReadFe8 im12 c3T1).val = m.jVal := c3_readFe8_of_words hjW hjLt
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x0306#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c3Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r12 im12 []
    (coreImemLoaded_of_imemMatchesImage 3 him12) (by simp [SLBlock4PreS, c3B_0306, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_0306, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c3Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c3T2 by decide] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13
  rw [him13]
  refine (c3_call_pop8 c3_pop8_f2_cert c3_madd2_parts.2.1 (by decide) (by decide)
    (ptr := c3T2) (ws := w8OfNat m.accIn.y) him12 rfl rfl rfl rfl rfl
    (w8_len m.accIn.y) c3_stack_t2 (by decide)).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14, hnt14, hnp14, hpc14, hsp14, hyW, hag14⟩ => ?_)
  have hy14 : (imemReadFe8 im14 c3T2).val = m.accIn.y := c3_readFe8_of_words hyW hyLt
  have hj14 : (imemReadFe8 im14 c3T1).val = m.jVal := by
    rw [c3_readFe8_of_agree hag14 (by decide) (by decide) (.inl (by decide)), hj12]
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x030a#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hb14 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r14 im14 []
    (coreImemLoaded_of_imemMatchesImage 3 him14) (by simp [SLBlock4PreS, c3B_030a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_030a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15
  rw [him15]
  have hsh14 : im14.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag14 920 (by decide) (.inl (by decide)), hag12 920 (by decide) (.inl (by decide)), hsh6]
  refine (c3_call_evSet c3_madd2_parts.2.2.1 (by decide) (by decide)
    8#32 8#24 b (c3_evSet_mask24 8#32 8#24 b (.inr (.inl ⟨rfl, rfl⟩)))
    him14 rfl rfl rfl (by exact hsp14) rfl hsh14).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16Eq, _, hnt16, hnp16, hpc16, hsp16⟩ => ?_)
  rw [him16Eq]
  let r16 := SRegs.ofCore c16
  have hc16 : r16.toCore 0x030e#32 = c16 := by rw [← hpc16]; exact SRegs.toCore_ofCore hnt16 hnp16
  have hsp16' : r16.sp = c3Sp := hsp16
  have hb16 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r16 im14 []
    (coreImemLoaded_of_imemMatchesImage 3 him14) (by simp [SLBlock4PreS, c3B_030e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_030e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb16
  rw [hsp16', show c3Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c3A by decide,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide,
    show c3Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c3T2 by decide] at hb16
  refine (hb16.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc16.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c17 im17 ⟨hc17, him17⟩ => ?_)
  subst hc17
  rw [him17, ← htrM2]
  refine (c3_call_feMul2 c3_madd2_parts.2.2.2.1 (by decide) (by decide)
    (outPtr := c3A) (aPtr := c3T1) (bPtr := c3T2) him14 rfl rfl rfl rfl rfl rfl rfl hj14 hy14
    c3_stack_a (by decide) ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩
    ⟨c3_local_of_stack c3_stack_t2.1, c3_stack_t2.2⟩ (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c18 im18 ⟨him18, hnt18, hnp18, hpc18, hsp18, hp2_18, hag18⟩ => ?_)
  rw [← hp2Eq] at hp2_18
  let r18 := SRegs.ofCore c18
  have hc18 : r18.toCore 0x0318#32 = c18 := by rw [← hpc18]; exact SRegs.toCore_ofCore hnt18 hnp18
  have hsp18' : r18.sp = c3Sp := hsp18
  have hb18 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r18 im18 []
    (coreImemLoaded_of_imemMatchesImage 3 him18) (by simp [SLBlock4PreS, c3B_0318, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_0318, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb18
  rw [hsp18', show c3Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c3A by decide] at hb18
  refine (hb18.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc18.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c19 im19 ⟨hc19, him19⟩ => ?_)
  subst hc19
  rw [him19]
  have hp2W : imemReadWords im18 c3A 8 = w8OfNat m.p2 := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hp2_18.trans (fe8OfNat_val m.p2 hp2Lt).symm),
      fe8OfNat_toList]
  refine (c3_call_push8 c3_push8_f2_cert c3_madd2_parts.2.2.2.2.1 (by decide) (by decide)
    (ptr := c3A) him18 rfl rfl rfl rfl rfl hp2W
    ⟨c3_local_of_stack c3_stack_a.1, c3_stack_a.2⟩).trans
    (coreObsIoExec_pointwise fun c20 im20 ⟨him20Eq, _, hnt20, hnp20, hpc20, hsp20⟩ => ?_)
  rw [him20Eq]
  let r20 := SRegs.ofCore c20
  have hc20 : r20.toCore 0x031c#32 = c20 := by rw [← hpc20]; exact SRegs.toCore_ofCore hnt20 hnp20
  have hb20 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r20 im18 []
    (coreImemLoaded_of_imemMatchesImage 3 him18) (by simp [SLBlock4PreS, c3B_031c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_031c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb20
  rw [show 0#32 + BitVec.setWidth 32 (32 : Int64).toBitVec = 32#32 by decide] at hb20
  refine (hb20.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc20.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c21 im21 ⟨hc21, him21⟩ => ?_)
  subst hc21
  rw [him21]
  have hsh18 : im18.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag18 920 (by decide) (.inr (by decide)) (.inl (by decide))).trans hsh14
  refine (c3_call_evSet c3_madd2_parts.2.2.2.2.2.1 (by decide) (by decide)
    32#32 32#24 b (c3_evSet_mask24 32#32 32#24 b (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    him18 rfl rfl rfl (by exact hsp20) rfl hsh18).trans
    (coreObsIoExec_pointwise fun c22 im22 ⟨him22Eq, _, hnt22, hnp22, hpc22, hsp22⟩ => ?_)
  rw [him22Eq]
  let r22 := SRegs.ofCore c22
  have hc22 : r22.toCore 0x0322#32 = c22 := by rw [← hpc22]; exact SRegs.toCore_ofCore hnt22 hnp22
  have hb22 := (coreObsIoExec_of_slBlock4S
    c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r22 im18 []
    (coreImemLoaded_of_imemMatchesImage 3 him18) (by simp [SLBlock4PreS, c3B_0322, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_0322, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb22
  rw [show 0#32 + BitVec.setWidth 32 (128 : Int64).toBitVec = 128#32 by decide] at hb22
  refine (hb22.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc22.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c23 im23 ⟨hc23, him23⟩ => ?_)
  subst hc23
  rw [him23]
  refine (c3_call_evWait c3_madd2_parts.2.2.2.2.2.2.1 (by decide) (by decide)
    128#32 b (c3_ev_nz 128#32 b (.inr (.inr (.inr (.inr (.inr rfl))))))
    him18 rfl rfl rfl (by exact hsp22) rfl hsh18).trans
    (coreObsIoExec_pointwise fun c24 im24 ⟨him24Eq, _, hnt24, hnp24, hpc24, hsp24⟩ => ?_)
  rw [him24Eq]
  refine (c3_call_advSetA c3_madd2_parts.2.2.2.2.2.2.2.1 (by decide) (by decide) b
    him18 hnt24 hnp24 hpc24 hsp24 hsh18).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ =>
    ⟨him', hnt', hnp', hpc', hsp', hsh', fun w hw h =>
      (hag' w hw (by omega)).trans
      ((hag18 w hw (by omega) (by change w < 1000 ∨ 1008 ≤ w; omega)).trans
      ((hag14 w hw (by change w < 1016 ∨ 1024 ≤ w; omega)).trans
      ((hag12 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      ((hag6 w hw (by omega) (by change w < 1000 ∨ 1008 ≤ w; omega)).trans
      ((hag4 w hw (by change w < 1016 ∨ 1024 ≤ w; omega)).trans
      (hag2 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)))))))⟩

private theorem c3_madd_part4_exec (m : Ecdh4Madd) (ra : BitVec 32)
    (hzOutEq : m.accOut.z =
      if m.zeroQ then m.accIn.z else if m.zeroP && !m.zeroQ then ecdh4R else m.z3)
    (hzsqOutEq : m.accOut.zsq =
      if m.zeroQ then m.accIn.zsq else if m.zeroP && !m.zeroQ then ecdh4R else m.zsqOut)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x032a#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hraW : im₀.readWord (BitVec.ofNat 10 923) = ra)
    (hzqW : im₀.readWord (BitVec.ofNat 10 925) = if m.zeroQ then 0xffffffff#32 else 0#32)
    (hzpW : im₀.readWord (BitVec.ofNat 10 926) = if m.zeroP then 0xffffffff#32 else 0#32)
    (hzo : (imemReadFe8 im₀ c3ZOrig).val = m.accIn.z)
    (hzsqo : (imemReadFe8 im₀ c3ZsqOrig).val = m.accIn.zsq)
    (hz3 : (imemReadFe8 im₀ c3Z3).val = m.z3)
    (hzsq : (imemReadFe8 im₀ c3Zsq).val = m.zsqOut) :
    CoreObsIoExec 3
      ([(0x032a#32, none, .pure), (0x032c#32, none, .pure), (0x032e#32, none, .pure)] ++
       copy8Trace 0x0440 0x0d24 c3Z3 c3Z ++
       [(0x0330#32, some (false, c3ZeroPAddr, 4), .pure),
        (0x0332#32, some (false, c3ZeroQAddr, 4), .pure),
        (0x0334#32, none, .pure), (0x0338#32, none, .pure),
        (0x033c#32, some (true, c3TmpAddr, 4), .pure),
        (0x033e#32, none, .pure), (0x0340#32, none, .pure),
        (0x0344#32, none, .pure), (0x0348#32, none, .pure)] ++
       cmov8Trace 0x0446 0x0d34 c3Z c3RodataR ++
       [(0x034a#32, some (false, c3TmpAddr, 4), .pure),
        (0x034c#32, none, .pure), (0x034e#32, none, .pure),
        (0x0352#32, none, .pure), (0x0356#32, none, .pure)] ++
       cmov8Trace 0x0446 0x0d34 c3Zsq c3RodataR ++
       [(0x0358#32, some (false, c3ZeroQAddr, 4), .pure),
        (0x035a#32, none, .pure), (0x035c#32, none, .pure), (0x035e#32, none, .pure)] ++
       cmov8Trace 0x0446 0x0d34 c3Z c3ZOrig ++
       [(0x0360#32, some (false, c3ZeroQAddr, 4), .pure),
        (0x0362#32, none, .pure), (0x0364#32, none, .pure), (0x0366#32, none, .pure)] ++
       cmov8Trace 0x0446 0x0d34 c3Zsq c3ZsqOrig ++
       [(0x0368#32, some (false, c3RaAddr, 4), .pure), (0x036a#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' c3Z).val = m.accOut.z ∧ (imemReadFe8 im' c3Zsq).val = m.accOut.zsq ∧
        (∀ w : Nat, w < 1024 → (w = 920 ∨ w = 921 ∨ w = 925 ∨ w = 926 ∨ (928 ≤ w ∧ w < 952)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x032a#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by simp [SLBlock4PreS, c3B_032a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c3B_032a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (96 : Int64).toBitVec = c3Z3 by decide,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  refine (c3_call_copy8 c3_madd2_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (src := c3Z3) (dst := c3Z) him rfl rfl rfl rfl rfl rfl
    ⟨c3_local_of_stack c3_stack_z3.1, c3_stack_z3.2⟩ c3_stack_z (by decide)
    (.inl (by decide))).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hz2, hag2⟩ => ?_)
  rw [hz3] at hz2
  have hzp2 : im₂.readWord (BitVec.ofNat 10 926) = if m.zeroP then 0xffffffff#32 else 0#32 :=
    (hag2 926 (by decide) (.inl (by decide))).trans hzpW
  have hzq2 : im₂.readWord (BitVec.ofNat 10 925) = if m.zeroQ then 0xffffffff#32 else 0#32 :=
    (hag2 925 (by decide) (.inl (by decide))).trans hzqW
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  let tmpW : BitVec 32 := if m.zeroP && !m.zeroQ then 0xffffffff#32 else 0#32
  have htmpEq : zpW &&& (zqW ^^^ 0xffffffff#32) = tmpW := by
    have h : ∀ p q : Bool,
        (if p = true then 0xffffffff#32 else 0#32) &&&
          ((if q = true then 0xffffffff#32 else 0#32) ^^^ 0xffffffff#32) =
        (if (p && !q) = true then 0xffffffff#32 else 0#32) := by
      intro p q; cases p <;> cases q <;> decide
    exact h m.zeroP m.zeroQ
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x0330#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c3Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) (by
      simp only [SLBlock4PreS, c3B_0330, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp2',
        isLocalWordAddr, isCoreStackAddr, coreStackBase]
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c3B_0330, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2',
    show c3Sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c3ZeroPAddr by decide,
    show c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c3ZeroQAddr by decide,
    show c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c3TmpAddr by decide,
    show BitVec.extractLsb' 2 10 c3ZeroPAddr = BitVec.ofNat 10 926 by decide,
    show BitVec.extractLsb' 2 10 c3ZeroQAddr = BitVec.ofNat 10 925 by decide,
    show BitVec.extractLsb' 2 10 c3TmpAddr = BitVec.ofNat 10 927 by decide,
    hzp2, hzq2, bv32_neg1_i64, htmpEq,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide,
    show BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 = 0x1000#32 by decide,
    bv32_neg1500_i64] at hb2
  let im3 := im₂.writeWord (BitVec.ofNat 10 927) tmpW
  have hag3 := c3_writeWord_agree im₂ 927 tmpW (by decide)
  have him3 : ImemMatchesImage im3 (imgOfCore 3) := c3_imem_preserve him2 hag3 (by decide)
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3Eq⟩ => ?_)
  subst hc3
  rw [him3Eq]
  refine (c3_call_cmov8 c3_madd2_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (dst := c3Z) (src := c3RodataR) (mask := tmpW) him3 rfl rfl rfl rfl rfl rfl rfl
    (by dsimp only [tmpW]; cases m.zeroP && !m.zeroQ <;> simp)
    c3_stack_z (by decide) (by unfold c3RodataR isLocalWordAddr; decide)
    (.inr (by unfold c3RodataR c3Z; decide))).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hz4, hag4⟩ => ?_)
  have hz3' : (imemReadFe8 im3 c3Z).val = m.z3 := by
    rw [c3_readFe8_of_agree hag3 (by decide) (by decide) (.inr (by decide)), hz2]
  have hr3 : (imemReadFe8 im3 c3RodataR).val = ecdh4R := c3_rodata_r him3
  rw [hz3', hr3] at hz4
  have htmp4 : im₄.readWord (BitVec.ofNat 10 927) = tmpW :=
    (hag4 927 (by decide) (.inl (by decide))).trans (WordMem.readWord_writeWord_same ..)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x034a#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) (by
      simp only [SLBlock4PreS, c3B_034a, Mini4PreS, SRegs.get, hsp4', isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c3B_034a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c3TmpAddr by decide,
    show BitVec.extractLsb' 2 10 c3TmpAddr = BitVec.ofNat 10 927 by decide, htmp4,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide,
    show BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 = 0x1000#32 by decide,
    bv32_neg1514_i64] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5]
  refine (c3_call_cmov8 c3_madd2_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (dst := c3Zsq) (src := c3RodataR) (mask := tmpW) him4 rfl rfl rfl rfl rfl rfl rfl
    (by dsimp only [tmpW]; cases m.zeroP && !m.zeroQ <;> simp)
    c3_stack_zsq (by decide) (by unfold c3RodataR isLocalWordAddr; decide)
    (.inr (by unfold c3RodataR c3Zsq; decide))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hzsq6, hag6⟩ => ?_)
  have hzsq4 : (imemReadFe8 im₄ c3Zsq).val = m.zsqOut := by
    rw [c3_readFe8_of_agree hag4 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag3 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag2 (by decide) (by decide) (.inr (by decide)), hzsq]
  have hr4 : (imemReadFe8 im₄ c3RodataR).val = ecdh4R := c3_rodata_r him4
  rw [hzsq4, hr4] at hzsq6
  have hzq6 : im₆.readWord (BitVec.ofNat 10 925) = zqW := by
    rw [hag6 925 (by decide) (.inl (by decide)), hag4 925 (by decide) (.inl (by decide)),
      hag3 925 (by decide) (.inl (by decide)), hzq2]
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0358#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c3Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6) (by
      simp only [SLBlock4PreS, c3B_0358, Mini4PreS, SRegs.get, hsp6', isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c3B_0358, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c3ZeroQAddr by decide,
    show BitVec.extractLsb' 2 10 c3ZeroQAddr = BitVec.ofNat 10 925 by decide, hzq6,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide,
    show c3Sp + BitVec.setWidth 32 (32 : Int64).toBitVec = c3ZOrig by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7
  rw [him7]
  refine (c3_call_cmov8 c3_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (dst := c3Z) (src := c3ZOrig) (mask := zqW) him6 rfl rfl rfl rfl rfl rfl rfl
    (by dsimp only [zqW]; cases m.zeroQ <;> simp)
    c3_stack_z (by decide) ⟨c3_local_of_stack c3_stack_zOrig.1, c3_stack_zOrig.2⟩
    (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hz8, hag8⟩ => ?_)
  have hz6 : (imemReadFe8 im₆ c3Z).val = if tmpW = 0#32 then m.z3 else ecdh4R := by
    rw [c3_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)), hz4]
  have hzo6 : (imemReadFe8 im₆ c3ZOrig).val = m.accIn.z := by
    rw [c3_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag3 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag2 (by decide) (by decide) (.inl (by decide)), hzo]
  rw [hz6, hzo6] at hz8
  have hz8' : (imemReadFe8 im₈ c3Z).val = m.accOut.z := by
    rw [hz8, hzOutEq]
    have h : ∀ (q p : Bool) (a b c : Nat),
        (if (if q = true then 0xffffffff#32 else 0#32) = 0#32 then
          (if (if (p && !q) = true then 0xffffffff#32 else 0#32) = 0#32 then c else b) else a) =
        (if q = true then a else if (p && !q) = true then b else c) := by
      intro q p _ _ _; cases q <;> cases p <;> rfl
    exact h m.zeroQ m.zeroP m.accIn.z ecdh4R m.z3
  have hzq8 : im₈.readWord (BitVec.ofNat 10 925) = zqW :=
    (hag8 925 (by decide) (.inl (by decide))).trans hzq6
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x0360#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c3Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 3 him8) (by
      simp only [SLBlock4PreS, c3B_0360, Mini4PreS, SRegs.get, hsp8', isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c3B_0360, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c3ZeroQAddr by decide,
    show BitVec.extractLsb' 2 10 c3ZeroQAddr = BitVec.ofNat 10 925 by decide, hzq8,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide,
    show c3Sp + BitVec.setWidth 32 (64 : Int64).toBitVec = c3ZsqOrig by decide] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9
  rw [him9]
  refine (c3_call_cmov8 c3_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (dst := c3Zsq) (src := c3ZsqOrig) (mask := zqW) him8 rfl rfl rfl rfl rfl rfl rfl
    (by dsimp only [zqW]; cases m.zeroQ <;> simp)
    c3_stack_zsq (by decide) ⟨c3_local_of_stack c3_stack_zsqOrig.1, c3_stack_zsqOrig.2⟩
    (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hzsq10, hag10⟩ => ?_)
  have hzsq8 : (imemReadFe8 im₈ c3Zsq).val = if tmpW = 0#32 then m.zsqOut else ecdh4R := by
    rw [c3_readFe8_of_agree hag8 (by decide) (by decide) (.inr (by decide)), hzsq6]
  have hzsqo8 : (imemReadFe8 im₈ c3ZsqOrig).val = m.accIn.zsq := by
    rw [c3_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag3 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag2 (by decide) (by decide) (.inl (by decide)), hzsqo]
  rw [hzsq8, hzsqo8] at hzsq10
  have hzsq10' : (imemReadFe8 im10 c3Zsq).val = m.accOut.zsq := by
    rw [hzsq10, hzsqOutEq]
    have h : ∀ (q p : Bool) (a b c : Nat),
        (if (if q = true then 0xffffffff#32 else 0#32) = 0#32 then
          (if (if (p && !q) = true then 0xffffffff#32 else 0#32) = 0#32 then c else b) else a) =
        (if q = true then a else if (p && !q) = true then b else c) := by
      intro q p _ _ _; cases q <;> cases p <;> rfl
    exact h m.zeroQ m.zeroP m.accIn.zsq ecdh4R m.zsqOut
  have hz10' : (imemReadFe8 im10 c3Z).val = m.accOut.z := by
    rw [c3_readFe8_of_agree hag10 (by decide) (by decide) (.inl (by decide)), hz8']
  have hpres : ∀ w : Nat, w < 1024 →
      (w = 920 ∨ w = 921 ∨ w = 923 ∨ w = 925 ∨ w = 926 ∨ (928 ≤ w ∧ w < 952)) →
      im10.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag10 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
    ((hag8 w hw (by change w < 976 ∨ 984 ≤ w; omega)).trans
    ((hag6 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
    ((hag4 w hw (by change w < 976 ∨ 984 ≤ w; omega)).trans
    ((hag3 w hw (by omega)).trans (hag2 w hw (by change w < 976 ∨ 984 ≤ w; omega))))))
  have hra10 : im10.readWord (BitVec.ofNat 10 923) = ra :=
    (hpres 923 (by decide) (by decide)).trans hraW
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0368#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c3Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.2.2.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 3 him10) (by
      simp only [SLBlock4PreS, c3B_0368, Mini4PreS, SRegs.get, hsp10', isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c3B_0368, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c3RaAddr by decide,
    show BitVec.extractLsb' 2 10 c3RaAddr = BitVec.ofNat 10 923 by decide, hra10] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11
  rw [him11]
  refine (retS_exec c3_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.2.2
    { r10 with sp := c3Sp, ra := ra } im10 (coreImemLoaded_of_imemMatchesImage 3 him10)).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨him10, rfl, rfl, rfl, rfl, hz10', hzsq10', fun w hw h => hpres w hw (by omega)⟩

/-- **Core 3 `do_madd_2y_c3` (`0x0294..0x036a`)**: full mixed addition with constant-time `cmov8`
branching, updating `c3Z`, `c3Zsq`, `c3ZOrig`, `c3ZsqOrig`, `c3Z3`, `c3ZeroQAddr`, `c3ZeroPAddr`
and preserving `c3IterAddr` (`921`). -/
theorem c3_do_madd_exec (b : Fin 3) (acc : Ecdh4Acc) (qx qy : Nat) (zeroQ : Bool) (ra : BitVec 32)
    (hxLt : acc.x < 2 ^ 256) (hyLt : acc.y < 2 ^ 256) (hzsqLt : acc.zsq < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0294#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = acc.z) (hzsq : (imemReadFe8 im₀ c3Zsq).val = acc.zsq) :
    let m := mkMadd acc qx qy zeroQ
    CoreObsIoExec 3 (c3MaddTrace b m)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 921) = im₀.readWord (BitVec.ofNat 10 921) ∧
        im'.readWord (BitVec.ofNat 10 925) = (if m.zeroQ then 0xffffffff#32 else 0#32) ∧
        im'.readWord (BitVec.ofNat 10 926) = (if m.zeroP then 0xffffffff#32 else 0#32) ∧
        (imemReadFe8 im' c3ZOrig).val = acc.z ∧ (imemReadFe8 im' c3ZsqOrig).val = acc.zsq ∧
        (imemReadFe8 im' c3Z3).val = m.z3 ∧
        (imemReadFe8 im' c3Z).val = m.accOut.z ∧ (imemReadFe8 im' c3Zsq).val = m.accOut.zsq) := by
  dsimp only
  let m := mkMadd acc qx qy zeroQ
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  have htr : c3MaddTrace b m =
      ([(0x0294#32, some (true, c3RaAddr, 4), .pure),
        (0x0296#32, none, .pure), (0x0298#32, none, .pure), (0x029a#32, none, .pure)] ++
       copy8Trace 0x0440 0x0d24 c3Z c3ZOrig ++
       [(0x029c#32, none, .pure), (0x029e#32, none, .pure), (0x02a0#32, none, .pure)] ++
       copy8Trace 0x0440 0x0d24 c3Zsq c3ZsqOrig ++
       [(0x02a2#32, none, .pure), (0x02a4#32, none, .pure), (0x02a6#32, none, .pure)] ++
       feFreezeTrace 0x0688#32 0x044c#32 c3T1 c3Z 0x02a8#32 ++
       [(0x02a8#32, none, .pure), (0x02aa#32, none, .pure)] ++
       isZeroMaskTrace 0x0d4c#32 c3T1 0x02ae#32 ++
       [(0x02ae#32, some (true, c3ZeroPAddr, 4), .pure),
        (0x02b0#32, none, .fifoPop 2 zqW),
        (0x02b2#32, some (true, c3ZeroQAddr, 4), .pure),
        (0x02b4#32, none, .fifoPush 1 zpW),
        (0x02b6#32, none, .pure), (0x02b8#32, none, .pure)] ++
       push8Trace 0x0380 1 c3Zsq (w8OfNat m.accIn.zsq)) ++
      (([(0x02ba#32, none, .pure), (0x02bc#32, none, .pure),
         (0x02be#32, none, .pure), (0x02c0#32, none, .pure)] ++
        c3Mul2Trace c3Y4 c3Z c3Zsq 0x02c4#32 m.accIn.z m.accIn.zsq ++
        [(0x02c4#32, none, .pure), (0x02c6#32, none, .pure)] ++
        push8Trace 0x03a8 3 c3Y4 (w8OfNat m.z1_3) ++
        [(0x02c8#32, none, .pure), (0x02ca#32, none, .pure)] ++
        evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
        [(0x02cc#32, none, .pure), (0x02ce#32, none, .pure)] ++
        pop8Trace 0x03d0 2 c3T1 (w8OfNat m.h2) ++
        [(0x02d0#32, none, .pure), (0x02d2#32, none, .pure)] ++
        evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b) ++
        [(0x02d4#32, none, .pure), (0x02d6#32, none, .pure),
         (0x02d8#32, none, .pure), (0x02da#32, none, .pure)] ++
        c3Mul2Trace c3Z3 c3T1 c3Z 0x02de#32 m.h2 m.accIn.z ++
        [(0x02de#32, none, .pure), (0x02e0#32, none, .pure)] ++
        push8Trace 0x03a8 3 c3Z3 (w8OfNat m.z3) ++
        [(0x02e2#32, none, .pure), (0x02e4#32, none, .pure)] ++
        pop8Trace 0x03d0 2 c3Zsq (w8OfNat m.zsqOut) ++
        [(0x02e6#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b)) ++
       (([(0x02e8#32, none, .pure), (0x02ea#32, none, .pure)] ++
         pop8Trace 0x03d0 2 c3T1 (w8OfNat m.accIn.x) ++
         [(0x02ec#32, none, .pure), (0x02ee#32, none, .pure)] ++
         pop8Trace 0x03d0 2 c3T2 (w8OfNat m.iVal) ++
         [(0x02f0#32, none, .pure), (0x02f2#32, none, .pure),
          (0x02f4#32, none, .pure), (0x02f6#32, none, .pure)] ++
         c3Mul2Trace c3A c3T1 c3T2 0x02fa#32 m.accIn.x m.iVal ++
         [(0x02fa#32, none, .pure), (0x02fc#32, none, .pure)] ++
         push8Trace 0x03a8 3 c3A (w8OfNat m.vVal) ++
         [(0x02fe#32, none, .pure), (0x0300#32, none, .pure)] ++
         evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh (nextBank3 b)) ++
         [(0x0302#32, none, .pure), (0x0304#32, none, .pure)] ++
         pop8Trace 0x03d0 2 c3T1 (w8OfNat m.jVal) ++
         [(0x0306#32, none, .pure), (0x0308#32, none, .pure)] ++
         pop8Trace 0x03d0 2 c3T2 (w8OfNat m.accIn.y) ++
         [(0x030a#32, none, .pure), (0x030c#32, none, .pure)] ++
         evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh (nextBank3 b)) ++
         [(0x030e#32, none, .pure), (0x0310#32, none, .pure),
          (0x0312#32, none, .pure), (0x0314#32, none, .pure)] ++
         c3Mul2Trace c3A c3T1 c3T2 0x0318#32 m.jVal m.accIn.y ++
         [(0x0318#32, none, .pure), (0x031a#32, none, .pure)] ++
         push8Trace 0x0394 2 c3A (w8OfNat m.p2) ++
         [(0x031c#32, none, .pure), (0x0320#32, none, .pure)] ++
         evSetTrace 0x03f0 c3ShAddr (32#24 <<< bankSh (nextBank3 b)) ++
         [(0x0322#32, none, .pure), (0x0326#32, none, .pure)] ++
         evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh (nextBank3 b)) ++
         [(0x0328#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh (nextBank3 b))) ++
        ([(0x032a#32, none, .pure), (0x032c#32, none, .pure), (0x032e#32, none, .pure)] ++
         copy8Trace 0x0440 0x0d24 c3Z3 c3Z ++
         [(0x0330#32, some (false, c3ZeroPAddr, 4), .pure),
          (0x0332#32, some (false, c3ZeroQAddr, 4), .pure),
          (0x0334#32, none, .pure), (0x0338#32, none, .pure),
          (0x033c#32, some (true, c3TmpAddr, 4), .pure),
          (0x033e#32, none, .pure), (0x0340#32, none, .pure),
          (0x0344#32, none, .pure), (0x0348#32, none, .pure)] ++
         cmov8Trace 0x0446 0x0d34 c3Z c3RodataR ++
         [(0x034a#32, some (false, c3TmpAddr, 4), .pure),
          (0x034c#32, none, .pure), (0x034e#32, none, .pure),
          (0x0352#32, none, .pure), (0x0356#32, none, .pure)] ++
         cmov8Trace 0x0446 0x0d34 c3Zsq c3RodataR ++
         [(0x0358#32, some (false, c3ZeroQAddr, 4), .pure),
          (0x035a#32, none, .pure), (0x035c#32, none, .pure), (0x035e#32, none, .pure)] ++
         cmov8Trace 0x0446 0x0d34 c3Z c3ZOrig ++
         [(0x0360#32, some (false, c3ZeroQAddr, 4), .pure),
          (0x0362#32, none, .pure), (0x0364#32, none, .pure), (0x0366#32, none, .pure)] ++
         cmov8Trace 0x0446 0x0d34 c3Zsq c3ZsqOrig ++
         [(0x0368#32, some (false, c3RaAddr, 4), .pure), (0x036a#32, none, .pure)]))) := by
    unfold c3MaddTrace
    dsimp only [zqW, zpW]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c3_madd_part1_exec m ra hzsqLt rfl him hnt hnp hpc hsp hra hz hzsq).trans
    (coreObsIoExec_pointwise fun c₁ im₁
      ⟨him1, hnt1, hnp1, hpc1, hsp1, hra1, hzq1, hzp1, hzo1, hzsqo1, hz1, hzsq1, hpr1⟩ => ?_)
  have hsh1 : im₁.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hpr1 920 (by decide) (.inl rfl)).trans hsh
  refine (c3_madd_part2_exec b m (ecdh4Mul_lt _ _) (ecdh4Dbl_lt _)
    (ecdh4Mul_lt _ _) (ecdh4Sqr_lt _) rfl rfl
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hz1 hzsq1).trans
    (coreObsIoExec_pointwise fun c₂ im₂
      ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hz3_2, hzsq2, hpr2⟩ => ?_)
  refine (c3_madd_part3_exec (nextBank3 b) m hxLt (ecdh4Sqr_lt _) (ecdh4Mul_lt _ _)
    (ecdh4Mul_lt _ _) hyLt (ecdh4Mul_lt _ _) rfl rfl
    him2 hnt2 hnp2 hpc2 hsp2 hsh2).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hpr3⟩ => ?_)
  have hra3 : im₃.readWord (BitVec.ofNat 10 923) = ra :=
    (hpr3 923 (by decide) (by decide)).trans ((hpr2 923 (by decide) (by decide)).trans hra1)
  have hzq3 : im₃.readWord (BitVec.ofNat 10 925) = zqW :=
    (hpr3 925 (by decide) (by decide)).trans ((hpr2 925 (by decide) (by decide)).trans hzq1)
  have hzp3 : im₃.readWord (BitVec.ofNat 10 926) = zpW :=
    (hpr3 926 (by decide) (by decide)).trans ((hpr2 926 (by decide) (by decide)).trans hzp1)
  have hzo3 : (imemReadFe8 im₃ c3ZOrig).val = m.accIn.z := by
    rw [c3_readFe8_of_range (p := c3ZOrig) (by decide +kernel) (by decide +kernel) (fun j hj =>
      (hpr3 (c3ZOrig.toNat / 4 + j) (by change 928 + j < 1024; omega)
        (by change _ ∨ _ ∨ (925 ≤ 928 + j ∧ 928 + j < 992); omega)).trans
      (hpr2 (c3ZOrig.toNat / 4 + j) (by change 928 + j < 1024; omega)
        (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 928 + j ∧ 928 + j < 944); omega))), hzo1]
  have hzsqo3 : (imemReadFe8 im₃ c3ZsqOrig).val = m.accIn.zsq := by
    rw [c3_readFe8_of_range (p := c3ZsqOrig) (by decide +kernel) (by decide +kernel) (fun j hj =>
      (hpr3 (c3ZsqOrig.toNat / 4 + j) (by change 936 + j < 1024; omega)
        (by change _ ∨ _ ∨ (925 ≤ 936 + j ∧ 936 + j < 992); omega)).trans
      (hpr2 (c3ZsqOrig.toNat / 4 + j) (by change 936 + j < 1024; omega)
        (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 936 + j ∧ 936 + j < 944); omega))), hzsqo1]
  have hz3_3 : (imemReadFe8 im₃ c3Z3).val = m.z3 := by
    rw [c3_readFe8_of_range (p := c3Z3) (by decide +kernel) (by decide +kernel) (fun j hj =>
      hpr3 (c3Z3.toNat / 4 + j) (by change 944 + j < 1024; omega)
        (by change _ ∨ _ ∨ (925 ≤ 944 + j ∧ 944 + j < 992); omega)), hz3_2]
  have hzsq3 : (imemReadFe8 im₃ c3Zsq).val = m.zsqOut := by
    rw [c3_readFe8_of_range (p := c3Zsq) (by decide +kernel) (by decide +kernel) (fun j hj =>
      hpr3 (c3Zsq.toNat / 4 + j) (by change 984 + j < 1024; omega)
        (by change _ ∨ _ ∨ (925 ≤ 984 + j ∧ 984 + j < 992); omega)), hzsq2]
  have hzOutEq : m.accOut.z =
      if m.zeroQ then m.accIn.z else if m.zeroP && !m.zeroQ then ecdh4R else m.z3 := by
    have hq : ∀ (z1 z2 : Bool) (a b c : Ecdh4Acc),
        (if z1 then a else if z2 && !z1 then b else c).z =
          if z1 then a.z else if z2 && !z1 then b.z else c.z := by
      intro z1 z2 _ _ _; cases z1 <;> cases z2 <;> rfl
    exact hq zeroQ (decide (ecdh4Freeze acc.z = 0)) acc _ _
  have hzsqOutEq : m.accOut.zsq =
      if m.zeroQ then m.accIn.zsq else if m.zeroP && !m.zeroQ then ecdh4R else m.zsqOut := by
    have hq : ∀ (z1 z2 : Bool) (a b c : Ecdh4Acc),
        (if z1 then a else if z2 && !z1 then b else c).zsq =
          if z1 then a.zsq else if z2 && !z1 then b.zsq else c.zsq := by
      intro z1 z2 _ _ _; cases z1 <;> cases z2 <;> rfl
    exact hq zeroQ (decide (ecdh4Freeze acc.z = 0)) acc _ _
  have hnb2 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  rw [hnb2] at hsh3
  refine (c3_madd_part4_exec m ra hzOutEq hzsqOutEq him3 hnt3 hnp3 hpc3 hsp3 hra3 hzq3 hzp3
    hzo3 hzsqo3 hz3_3 hzsq3).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hz', hzsq', hpr4⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp',
    (hpr4 920 (by decide) (by decide)).trans hsh3,
    (hpr4 921 (by decide) (by decide)).trans
      ((hpr3 921 (by decide) (by decide)).trans
      ((hpr2 921 (by decide) (by decide)).trans (hpr1 921 (by decide) (by decide)))),
    (hpr4 925 (by decide) (by decide)).trans hzq3,
    (hpr4 926 (by decide) (by decide)).trans hzp3, ?_, ?_, ?_, hz', hzsq'⟩
  · rw [c3_readFe8_of_range (p := c3ZOrig) (by decide +kernel) (by decide +kernel) (fun j hj =>
      hpr4 (c3ZOrig.toNat / 4 + j) (by change 928 + j < 1024; omega)
        (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 928 + j ∧ 928 + j < 952); omega)), hzo3]
    rfl
  · rw [c3_readFe8_of_range (p := c3ZsqOrig) (by decide +kernel) (by decide +kernel) (fun j hj =>
      hpr4 (c3ZsqOrig.toNat / 4 + j) (by change 936 + j < 1024; omega)
        (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 936 + j ∧ 936 + j < 952); omega)), hzsqo3]
    rfl
  · rw [c3_readFe8_of_range (p := c3Z3) (by decide +kernel) (by decide +kernel) (fun j hj =>
      hpr4 (c3Z3.toNat / 4 + j) (by change 944 + j < 1024; omega)
        (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 944 + j ∧ 944 + j < 952); omega)), hz3_3]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
