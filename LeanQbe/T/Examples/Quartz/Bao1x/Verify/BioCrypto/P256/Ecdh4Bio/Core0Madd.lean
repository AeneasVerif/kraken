/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0Dbl

/-!
# Core 0 `do_madd_2y_c0` Driver (`Ecdh4Bio.Core0Madd`)

Proves `c0_do_madd_exec` (`0x0318..0x03de`).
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

/-! ## 1. Decode & Branch Cert Extractors -/

private theorem c0_madd0_parts :
    decodeSLBlock4 0 0x0318 3 = some c0B_0318 ∧
    decodeSLBlock4 0 0x0320 6 = some c0B_0320 ∧
    decodeSLBlock4 0 0x032e 3 = some c0B_032e ∧
    decodeSLBlock4 0 0x0338 3 = some c0B_0338 ∧
    decodeSLBlock4 0 0x0340 2 = some c0B_0340 ∧
    decodeSLBlock4 0 0x0346 1 = some c0B_0346 ∧
    decodeSLBlock4 0 0x034a 1 = some c0B_034a ∧
    decodeSLBlock4 0 0x034e 1 = some c0B_034e ∧
    decodeSLBlock4 0 0x0352 1 = some c0B_0352 ∧
    decodeSLBlock4 0 0x0356 3 = some c0B_0356 ∧
    decodeSLBlock4 0 0x035e 1 = some c0B_035e ∧
    decodeSLBlock4 0 0x0362 2 = some c0B_0362 ∧
    decodeSLBlock4 0 0x036a 1 = some c0B_036a ∧
    decodeSLBlock4 0 0x036e 1 = some c0B_036e ∧
    decodeSLBlock4 0 0x0372 3 = some c0B_0372 ∧
    decodeSLBlock4 0 0x037a 1 = some c0B_037a ∧
    decodeSLBlock4 0 0x037e 1 = some c0B_037e ∧
    decodeSLBlock4 0 0x0382 1 = some c0B_0382 ∧
    decodeSLBlock4 0 0x0386 2 = some c0B_0386 ∧
    decodeSLBlock4 0 0x038c 3 = some c0B_038c ∧
    decodeSLBlock4 0 0x0394 3 = some c0B_0394 ∧
    decodeSLBlock4 0 0x039c 3 = some c0B_039c ∧
    decodeSLBlock4 0 0x03a4 1 = some c0B_03a4 ∧
    decodeSLBlock4 0 0x03a8 1 = some c0B_03a8 ∧
    decodeSLBlock4 0 0x03ac 1 = some c0B_03ac := by
  have h := c0_cert_madd0
  simp only [c0Chk_madd0, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c0_madd1_parts :
    decodeSLBlock4 0 0x03b0 1 = some c0B_03b0 ∧
    decodeSLBlock4 0 0x03b4 3 = some c0B_03b4 ∧
    decodeSLBlock4 0 0x03bc 1 = some c0B_03bc ∧
    decodeSLBlock4 0 0x03c2 6 = some c0B_03c2 ∧
    decodeSLBlock4 0 0x03d4 3 = some c0B_03d4 ∧
    decodeSLBlock4 0 0x03dc 1 = some c0B_03dc ∧
    checkJalAt 0 0x031e .ra 354 2 = true ∧
    checkJalAt 0 0x032c .ra 240 2 = true ∧
    checkJalAt 0 0x0334 .ra 2084 4 = true ∧
    checkJalAt 0 0x033e .ra 518 2 = true ∧
    checkJalAt 0 0x0344 .ra 704 2 = true ∧
    checkJalAt 0 0x0348 .ra 272 2 = true ∧
    checkJalAt 0 0x034c .ra 248 2 = true ∧
    checkJalAt 0 0x0350 .ra 164 2 = true ∧
    checkJalAt 0 0x0354 .ra 200 2 = true ∧
    checkJalAt 0 0x035c .ra 2044 2 = true ∧
    checkJalAt 0 0x0360 .ra 128 2 = true ∧
    checkJalAt 0 0x0366 .ra 1410 2 = true ∧
    checkJalAt 0 0x0368 .ra 252 2 = true ∧
    checkJalAt 0 0x036c .ra 136 2 = true ∧
    checkJalAt 0 0x0370 .ra 132 2 = true ∧
    checkJalAt 0 0x0378 .ra 2016 2 = true ∧
    checkJalAt 0 0x037c .ra 220 2 = true ∧
    checkJalAt 0 0x0380 .ra 196 2 = true ∧
    checkJalAt 0 0x0384 .ra 152 2 = true := by
  have h := c0_cert_madd1
  simp only [c0Chk_madd1, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c0_madd2_parts :
    checkJalAt 0 0x038a .ra 634 2 = true ∧
    checkJalAt 0 0x0392 .ra 434 2 = true ∧
    checkJalAt 0 0x039a .ra 426 2 = true ∧
    checkJalAt 0 0x03a2 .ra 418 2 = true ∧
    checkJalAt 0 0x03a6 .ra 118 2 = true ∧
    checkJalAt 0 0x03aa .ra 114 2 = true ∧
    checkJalAt 0 0x03ae .ra 70 2 = true ∧
    checkJalAt 0 0x03b2 .ra 66 2 = true ∧
    checkJalAt 0 0x03ba .ra 1950 2 = true ∧
    checkJalAt 0 0x03be .ra 34 2 = true ∧
    checkJalAt 0 0x03c0 .ra 164 2 = true ∧
    checkJalAt 0 0x03d2 .ra 180 2 = true ∧
    checkJalAt 0 0x03da .ra 172 2 = true ∧
    checkRetAt 0 0x03de 2 = true := by
  have h := c0_cert_madd2
  simp only [c0Chk_madd2, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩


private theorem bv32_neg1_i64 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel

/-! ## 5. `do_madd_2y_c0` (`0x0318..0x03de`) -/

private def c0MaddPres (im₀ im₁ : Imem) : Prop :=
  ∀ w : Nat, w < 1024 → (w = 889 ∨ w = 890 ∨ (896 ≤ w ∧ w < 968)) →
    im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)

private theorem c0_madd_part1_exec (b : Fin 3) (m : Ecdh4Madd) (ra : BitVec 32)
    (hzsqLt : m.accIn.zsq < 2 ^ 256)
    (hu2Eq : m.u2 = ecdh4Mul m.qx m.accIn.zsq)
    (hhEq : m.h = ecdh4Sub m.u2 m.accIn.x) (hh2Eq : m.h2 = ecdh4Dbl m.h)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0318#32) (hsp : c₀.regs.get .sp = c0Sp) (hra : c₀.regs.get .ra = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hzq : im₀.readWord (BitVec.ofNat 10 891) = if m.zeroQ then 0xffffffff#32 else 0#32)
    (hx : (imemReadFe8 im₀ c0CurX).val = m.accIn.x)
    (hqx : (imemReadFe8 im₀ c0Qx).val = m.qx) :
    let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
    let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
    CoreObsIoExec 0
      ([(0x0318#32, some (true, c0RaAddr, 4), .pure),
        (0x031a#32, none, .pure), (0x031c#32, none, .pure), (0x031e#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0CurX c0SavedX ++
       [(0x0320#32, some (false, c0ZeroQAddr, 4), .pure),
        (0x0322#32, none, .fifoPush 2 zqW),
        (0x0324#32, none, .fifoPop 1 zpW),
        (0x0326#32, some (true, c0ZeroPAddr, 4), .pure),
        (0x0328#32, none, .fifoPush 0 zpW),
        (0x032a#32, none, .pure), (0x032c#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T0 (w8OfNat m.accIn.zsq) ++
       [(0x032e#32, none, .pure), (0x0330#32, none, .pure), (0x0332#32, none, .pure),
        (0x0334#32, none, .pure)] ++
       c0Mul2Trace c0T1 c0Qx c0T0 0x0338#32 m.qx m.accIn.zsq ++
       [(0x0338#32, none, .pure), (0x033a#32, none, .pure), (0x033c#32, none, .pure),
        (0x033e#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T1 c0T1 c0CurX 0x0340#32 ++
       [(0x0340#32, none, .pure), (0x0342#32, none, .pure), (0x0344#32, none, .pure)] ++
       feDblTrace 0x0604 c0T2 c0T1 ++
       [(0x0346#32, none, .pure), (0x0348#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (4#32 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x034a#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) ∧
        im'.readWord (BitVec.ofNat 10 891) = zqW ∧
        im'.readWord (BitVec.ofNat 10 892) = zpW ∧
        im'.readWord (BitVec.ofNat 10 893) = ra ∧
        (imemReadFe8 im' c0CurX).val = m.accIn.x ∧
        (imemReadFe8 im' c0SavedX).val = m.accIn.x ∧
        (imemReadFe8 im' c0Qx).val = m.qx ∧
        (imemReadFe8 im' c0T1).val = m.h ∧ (imemReadFe8 im' c0T2).val = m.h2 ∧
        c0MaddPres im₀ im') := by
  dsimp only
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0318#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hra0 : r₀.ra = ra := hra
  have hb0 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_0318, Mini4PreS, SRegs.get, hsp0,
        isCoreStackAddr, coreStackBase]
      decide)).1
  let im1 := im₀.writeWord (BitVec.ofNat 10 893) ra
  dsimp only [evalSLBlock4S, c0B_0318, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, hra0,
    show c0Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c0RaAddr by decide,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide,
    show c0Sp + BitVec.setWidth 32 (512 : Int64).toBitVec = c0SavedX by decide,
    show BitVec.extractLsb' 2 10 c0RaAddr = BitVec.ofNat 10 893 by decide] at hb0
  have hag1 := c0_writeWord_agree im₀ 893 ra (by decide)
  have him1 : ImemMatchesImage im1 (imgOfCore 0) := c0_imem_preserve him hag1 (by decide)
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1 him1Eq
  refine (c0_call_copy8 c0_madd1_parts.2.2.2.2.2.2.1 (by decide) (by decide)
    (src := c0CurX) (dst := c0SavedX) him1 rfl rfl rfl rfl rfl rfl
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩ c0_stack_savedX (by decide)
    (.inl (by decide))).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsav2, hag2⟩ => ?_)
  have hx1 : (imemReadFe8 im1 c0CurX).val = m.accIn.x := by
    rw [c0_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hx]
  rw [hx1] at hsav2
  have hzq2 : im₂.readWord (BitVec.ofNat 10 891) = zqW := by
    rw [hag2 891 (by decide) (.inl (by decide)), hag1 891 (by decide) (.inl (by decide)), hzq]
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x0320#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.1 r₂ im₂ [zpW]
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by
      simp only [SLBlock4PreS, c0B_0320, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp2',
        isLocalWordAddr, isCoreStackAddr, coreStackBase]
      exact ⟨by decide, trivial, by simp, by decide, trivial, trivial, trivial⟩)).1
  let im3 := im₂.writeWord (BitVec.ofNat 10 892) zpW
  dsimp only [evalSLBlock4S, c0B_0320, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c0ZeroQAddr by decide,
    show c0Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c0ZeroPAddr by decide,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide,
    show BitVec.extractLsb' 2 10 c0ZeroQAddr = BitVec.ofNat 10 891 by decide,
    show BitVec.extractLsb' 2 10 c0ZeroPAddr = BitVec.ofNat 10 892 by decide, hzq2] at hb2
  have hag3 := c0_writeWord_agree im₂ 892 zpW (by decide)
  have him3 : ImemMatchesImage im3 (imgOfCore 0) := c0_imem_preserve him2 hag3 (by decide)
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3Eq⟩ => ?_)
  subst hc3 him3Eq
  refine (c0_call_pop8 c0_pop8_f1_cert c0_madd1_parts.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0T0) (ws := w8OfNat m.accIn.zsq) him3 rfl rfl rfl rfl rfl (w8_len m.accIn.zsq)
    c0_stack_t0 (by decide)).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hzsqW, hag4⟩ => ?_)
  have hzsq4 : (imemReadFe8 im₄ c0T0).val = m.accIn.zsq := c0_readFe8_of_words hzsqW hzsqLt
  have hqx4 : (imemReadFe8 im₄ c0Qx).val = m.qx := by
    rw [c0_readFe8_of_agree hag4 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag3 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag2 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hqx]
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x032e#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_032e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_032e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide,
    show c0Sp + BitVec.setWidth 32 (480 : Int64).toBitVec = c0Qx by decide,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_feMul2 c0_madd1_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T1) (aPtr := c0Qx) (bPtr := c0T0) him4 rfl rfl rfl rfl rfl rfl rfl hqx4 hzsq4
    c0_stack_t1 (by decide)
    ⟨c0_local_of_stack c0_stack_qx.1, c0_stack_qx.2⟩
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩
    (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hu2_6, hag6⟩ => ?_)
  rw [← hu2Eq] at hu2_6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0338#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_0338, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0338, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (c0_call_feSub c0_madd1_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T1) (xPtr := c0T1) (yPtr := c0CurX) him6 rfl rfl rfl rfl rfl rfl rfl c0_stack_t1
    (by decide) c0_stack_t1 c0_stack_curX).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hh8, hag8⟩ => ?_)
  have hx6 : (imemReadFe8 im₆ c0CurX).val = m.accIn.x := by
    rw [c0_readFe8_of_two hag6 (by decide) (by decide) (.inr (by decide)) (.inl (by decide)),
      c0_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag3 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag2 (by decide) (by decide) (.inl (by decide)), hx1]
  rw [hu2_6, hx6, ← hhEq] at hh8
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x0340#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_0340, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0340, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9; rw [him9]
  refine (c0_call_feDbl c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T2) (xPtr := c0T1) him8 rfl rfl rfl rfl rfl rfl c0_stack_t2 (by decide)
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩ (.inr (.inr (by decide)))).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hh2_10, hag10⟩ => ?_)
  rw [hh8, ← hh2Eq] at hh2_10
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0346#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 0 him10) (by simp [SLBlock4PreS, c0B_0346, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0346, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11; rw [him11]
  have hsh10 : im10.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag10 888 (by decide) (.inl (by decide)), hag8 888 (by decide) (.inl (by decide)),
      hag6 888 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag4 888 (by decide) (.inl (by decide)), hag3 888 (by decide) (.inl (by decide)),
      hag2 888 (by decide) (.inl (by decide)), hag1 888 (by decide) (.inl (by decide)), hsh]
  refine (c0_call_evWait c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    4#32 b (c0_ev_nz 4#32 b (.inl rfl)) him10 rfl rfl rfl (by exact hsp10) rfl hsh10).conseq
    (fun _ _ h => h) fun c' im' ⟨himEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq
  refine ⟨him', hnt', hnp', hpc', hsp', hsh10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hh2_10, ?_⟩
  · rw [hag10 891 (by decide) (.inl (by decide)), hag8 891 (by decide) (.inl (by decide)),
      hag6 891 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag4 891 (by decide) (.inl (by decide)), hag3 891 (by decide) (.inl (by decide)), hzq2]
  · rw [hag10 892 (by decide) (.inl (by decide)), hag8 892 (by decide) (.inl (by decide)),
      hag6 892 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag4 892 (by decide) (.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  · rw [hag10 893 (by decide) (.inl (by decide)), hag8 893 (by decide) (.inl (by decide)),
      hag6 893 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag4 893 (by decide) (.inl (by decide)), hag3 893 (by decide) (.inr (by decide)),
      hag2 893 (by decide) (.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  · rw [c0_readFe8_of_agree hag10 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)), hx6]
  · rw [c0_readFe8_of_agree hag10 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag8 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_two hag6 (by decide) (by decide) (.inr (by decide)) (.inr (by decide)),
      c0_readFe8_of_agree hag4 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag3 (by decide) (by decide) (.inr (by decide)), hsav2]
  · rw [c0_readFe8_of_agree hag10 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag8 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_two hag6 (by decide) (by decide) (.inr (by decide)) (.inr (by decide)), hqx4]
  · rw [c0_readFe8_of_agree hag10 (by decide) (by decide) (.inl (by decide)), hh8]
  · intro w hw h
    exact (hag10 w hw (by change w < 1000 ∨ 1008 ≤ w; omega)).trans
      ((hag8 w hw (by change w < 992 ∨ 1000 ≤ w; omega)).trans
      ((hag6 w hw (by omega) (by change w < 992 ∨ 1000 ≤ w; omega)).trans
      ((hag4 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
      ((hag3 w hw (by omega)).trans
      ((hag2 w hw (by change w < 1016 ∨ 1024 ≤ w; omega)).trans (hag1 w hw (by omega)))))))

private theorem c0_madd_part2_exec (b : Fin 3) (m : Ecdh4Madd)
    (hz13Lt : m.z1_3 < 2 ^ 256) (hh2Lt : m.h2 < 2 ^ 256) (hqyLt : m.qy < 2 ^ 256)
    (hs2pLt : m.s2p < 2 ^ 256)
    (hs2pEq : m.s2p = ecdh4Mul m.qy m.z1_3) (hiEq : m.iVal = ecdh4Sqr m.h2)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x034a#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hh2 : (imemReadFe8 im₀ c0T2).val = m.h2) :
    CoreObsIoExec 0
      ([(0x034a#32, none, .pure), (0x034c#32, none, .pure)] ++
       pop8Trace 0x0444 3 c0T0 (w8OfNat m.z1_3) ++
       [(0x034e#32, none, .pure), (0x0350#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T2 (w8OfNat m.h2) ++
       [(0x0352#32, none, .pure), (0x0354#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0A (w8OfNat m.qy) ++
       [(0x0356#32, none, .pure), (0x0358#32, none, .pure), (0x035a#32, none, .pure),
        (0x035c#32, none, .pure)] ++
       c0Mul2Trace c0A c0A c0T0 0x035e#32 m.qy m.z1_3 ++
       [(0x035e#32, none, .pure), (0x0360#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0A (w8OfNat m.s2p) ++
       [(0x0362#32, none, .pure), (0x0364#32, none, .pure), (0x0366#32, none, .pure)] ++
       feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 c0T2 0x0368#32 ++
       [(0x0368#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x036a#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (imemReadFe8 im' c0T0).val = m.iVal ∧
        (∀ w : Nat, w < 1024 → ((889 ≤ w ∧ w < 976) ∨ 992 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x034a#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_034a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_034a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (c0_call_pop8 c0_pop8_f3_cert c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0T0) (ws := w8OfNat m.z1_3) him rfl rfl rfl rfl rfl
    (w8_len m.z1_3) c0_stack_t0 (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hz13W, hag2⟩ => ?_)
  have hz13_2 : (imemReadFe8 im₂ c0T0).val = m.z1_3 := c0_readFe8_of_words hz13W hz13Lt
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x034e#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_034e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_034e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3; rw [him3]
  have hh2_2 : (imemReadFe8 im₂ c0T2).val = m.h2 := by
    rw [c0_readFe8_of_agree hag2 (by decide) (by decide) (.inr (by decide)), hh2]
  have hh2W : imemReadWords im₂ c0T2 8 = w8OfNat m.h2 := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hh2_2.trans (fe8OfNat_val m.h2 hh2Lt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0T2) him2 rfl rfl rfl rfl rfl hh2W
    ⟨c0_local_of_stack c0_stack_t2.1, c0_stack_t2.2⟩).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  subst him4Eq
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0352#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_0352, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0352, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_pop8 c0_pop8_f1_cert c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0A) (ws := w8OfNat m.qy) him4 rfl rfl rfl rfl rfl
    (w8_len m.qy) c0_stack_a (by decide)).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hqyW, hag6⟩ => ?_)
  have hqy6 : (imemReadFe8 im₆ c0A).val = m.qy := c0_readFe8_of_words hqyW hqyLt
  have hz13_6 : (imemReadFe8 im₆ c0T0).val = m.z1_3 := by
    rw [c0_readFe8_of_agree hag6 (by decide) (by decide) (.inr (by decide)), hz13_2]
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0356#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_0356, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0356, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (c0_call_feMul2 c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0A) (aPtr := c0A) (bPtr := c0T0) him6 rfl rfl rfl rfl rfl rfl rfl hqy6 hz13_6
    c0_stack_a (by decide)
    ⟨c0_local_of_stack c0_stack_a.1, c0_stack_a.2⟩
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩
    (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hs2p8, hag8⟩ => ?_)
  rw [← hs2pEq] at hs2p8
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x035e#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_035e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_035e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9; rw [him9]
  have hs2pW : imemReadWords im₈ c0A 8 = w8OfNat m.s2p := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hs2p8.trans (fe8OfNat_val m.s2p hs2pLt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f0_cert c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0A) him8 rfl rfl rfl rfl rfl hs2pW
    ⟨c0_local_of_stack c0_stack_a.1, c0_stack_a.2⟩).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, him10, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  subst him10Eq
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0362#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c0Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 0 him10) (by simp [SLBlock4PreS, c0B_0362, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0362, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11; rw [him11]
  refine (c0_call_feSqr c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T0) (xPtr := c0T2) him10 rfl rfl rfl rfl rfl rfl c0_stack_t0 (by decide)
    ⟨c0_local_of_stack c0_stack_t2.1, c0_stack_t2.2⟩).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hi12, hag12⟩ => ?_)
  have hh2_10 : (imemReadFe8 im10 c0T2).val = m.h2 := by
    rw [c0_readFe8_of_two hag8 (by decide) (by decide) (.inr (by decide)) (.inr (by decide)),
      c0_readFe8_of_agree hag6 (by decide) (by decide) (.inr (by decide)), hh2_2]
  rw [hh2_10, ← hiEq] at hi12
  have hsh12 : im12.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag12 888 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag8 888 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag6 888 (by decide) (.inl (by decide)), hag2 888 (by decide) (.inl (by decide)), hsh]
  refine (c0_call_evAdv c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) b him12 hnt12 hnp12 hpc12 hsp12 hsh12).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, fun w hw h => ?_⟩
  · rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)), hi12]
  · exact (hag' w hw (by omega)).trans ((hag12 w hw (by omega)
      (by change w < 984 ∨ 992 ≤ w; omega)).trans ((hag8 w hw (by omega)
      (by change w < 976 ∨ 984 ≤ w; omega)).trans ((hag6 w hw
      (by change w < 976 ∨ 984 ≤ w; omega)).trans (hag2 w hw
      (by change w < 984 ∨ 992 ≤ w; omega)))))

private theorem c0_madd_part3_exec (b1 : Fin 3) (m : Ecdh4Madd)
    (hxLt : m.accIn.x < 2 ^ 256) (hiLt : m.iVal < 2 ^ 256)
    (hvLt : m.vVal < 2 ^ 256) (hr2Lt : m.r2 < 2 ^ 256)
    (hjEq : m.jVal = ecdh4Mul m.h m.iVal)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x036a#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b1))
    (hx : (imemReadFe8 im₀ c0CurX).val = m.accIn.x)
    (hh : (imemReadFe8 im₀ c0T1).val = m.h) (hiV : (imemReadFe8 im₀ c0T0).val = m.iVal) :
    CoreObsIoExec 0
      ([(0x036a#32, none, .pure), (0x036c#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat m.accIn.x) ++
       [(0x036e#32, none, .pure), (0x0370#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T0 (w8OfNat m.iVal) ++
       [(0x0372#32, none, .pure), (0x0374#32, none, .pure), (0x0376#32, none, .pure),
        (0x0378#32, none, .pure)] ++
       c0Mul2Trace c0A c0T1 c0T0 0x037a#32 m.h m.iVal ++
       [(0x037a#32, none, .pure), (0x037c#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (4#32 <<< bankSh b1) ++
       [(0x037e#32, none, .pure), (0x0380#32, none, .pure)] ++
       pop8Trace 0x0444 3 c0T1 (w8OfNat m.vVal) ++
       [(0x0382#32, none, .pure), (0x0384#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T0 (w8OfNat m.r2) ++
       [(0x0386#32, none, .pure), (0x0388#32, none, .pure), (0x038a#32, none, .pure)] ++
       feDblTrace 0x0604 c0T2 c0T1 ++
       [(0x038c#32, none, .pure), (0x038e#32, none, .pure), (0x0390#32, none, .pure),
        (0x0392#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T0 c0A 0x0394#32)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0394#32 ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' c0A).val = m.jVal ∧ (imemReadFe8 im' c0T1).val = m.vVal ∧
        (imemReadFe8 im' c0T2).val = ecdh4Dbl m.vVal ∧
        (imemReadFe8 im' c0CurX).val = ecdh4Sub m.r2 m.jVal ∧
        (∀ w : Nat, w < 1024 → ((888 ≤ w ∧ w < 968) ∨ 1008 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x036a#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_036a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_036a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  have hxW : imemReadWords im₀ c0CurX 8 = w8OfNat m.accIn.x := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hx.trans (fe8OfNat_val m.accIn.x hxLt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0CurX) him rfl rfl rfl rfl rfl hxW
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2Eq, him2, hnt2, hnp2, hpc2, hsp2⟩ => ?_)
  subst him2Eq
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x036e#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_036e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_036e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3; rw [him3]
  have hiW : imemReadWords im₂ c0T0 8 = w8OfNat m.iVal := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hiV.trans (fe8OfNat_val m.iVal hiLt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0T0) him2 rfl rfl rfl rfl rfl hiW
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  subst him4Eq
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0372#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_0372, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0372, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_feMul2 c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (outPtr := c0A) (aPtr := c0T1) (bPtr := c0T0)
    him4 rfl rfl rfl rfl rfl rfl rfl hh hiV c0_stack_a (by decide)
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩
    (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hj6, hag6⟩ => ?_)
  rw [← hjEq] at hj6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x037a#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_037a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_037a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  have hsh6 : im₆.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b1) :=
    (hag6 888 (by decide) (.inr (by decide)) (.inl (by decide))).trans hsh
  refine (c0_call_evWait c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) 4#32 b1 (c0_ev_nz 4#32 b1 (.inl rfl))
    him6 rfl rfl rfl (by exact hsp6) rfl hsh6).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  subst him8Eq
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x037e#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₈ im₈ [] (coreImemLoaded_of_imemMatchesImage 0 him8)
    (by simp [SLBlock4PreS, c0B_037e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_037e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9; rw [him9]
  refine (c0_call_pop8 c0_pop8_f3_cert
    c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c0T1) (ws := w8OfNat m.vVal) him8 rfl rfl rfl rfl rfl
    (w8_len m.vVal) c0_stack_t1 (by decide)).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hvW, hag10⟩ => ?_)
  have hv10 : (imemReadFe8 im10 c0T1).val = m.vVal := c0_readFe8_of_words hvW hvLt
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0382#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c0Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r10 im10 [] (coreImemLoaded_of_imemMatchesImage 0 him10)
    (by simp [SLBlock4PreS, c0B_0382, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0382, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11; rw [him11]
  refine (c0_call_pop8 c0_pop8_f1_cert
    c0_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by decide) (by decide) (ptr := c0T0) (ws := w8OfNat m.r2) him10 rfl rfl rfl rfl rfl
    (w8_len m.r2) c0_stack_t0 (by decide)).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hr2W, hag12⟩ => ?_)
  have hr2_12 : (imemReadFe8 im12 c0T0).val = m.r2 := c0_readFe8_of_words hr2W hr2Lt
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x0386#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c0Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r12 im12 [] (coreImemLoaded_of_imemMatchesImage 0 him12)
    (by simp [SLBlock4PreS, c0B_0386, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0386, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13; rw [him13]
  refine (c0_call_feDbl c0_madd2_parts.1 (by decide) (by decide)
    (outPtr := c0T2) (xPtr := c0T1) him12 rfl rfl rfl rfl rfl rfl c0_stack_t2 (by decide)
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩ (.inr (.inr (by decide)))).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14, hnt14, hnp14, hpc14, hsp14, h2v14, hag14⟩ => ?_)
  have hv12 : (imemReadFe8 im12 c0T1).val = m.vVal := by
    rw [c0_readFe8_of_agree hag12 (by decide) (by decide) (.inr (by decide)), hv10]
  rw [hv12] at h2v14
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x038c#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hsp14' : r14.sp = c0Sp := hsp14
  have hb14 := (coreObsIoExec_of_slBlock4S c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r14 im14 [] (coreImemLoaded_of_imemMatchesImage 0 him14)
    (by simp [SLBlock4PreS, c0B_038c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_038c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [hsp14', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide,
    show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15; rw [him15]
  refine (c0_call_feSub c0_madd2_parts.2.1 (by decide) (by decide)
    (outPtr := c0CurX) (xPtr := c0T0) (yPtr := c0A) him14 rfl rfl rfl rfl rfl rfl rfl c0_stack_curX
    (by decide) c0_stack_t0 c0_stack_a).conseq
    (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hx', hag'⟩ => ?_
  have hr2_14 : (imemReadFe8 im14 c0T0).val = m.r2 := by
    rw [c0_readFe8_of_agree hag14 (by decide) (by decide) (.inl (by decide)), hr2_12]
  have hj14 : (imemReadFe8 im14 c0A).val = m.jVal := by
    rw [c0_readFe8_of_agree hag14 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag12 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag10 (by decide) (by decide) (.inl (by decide)), hj6]
  rw [hr2_14, hj14] at hx'
  refine ⟨him', hnt', hnp', hpc', hsp', ?_, ?_, ?_, hx', fun w hw h => ?_⟩
  · rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)), hj14]
  · rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag14 (by decide) (by decide) (.inl (by decide)), hv12]
  · rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)), h2v14]
  · exact (hag' w hw (by change w < 968 ∨ 976 ≤ w; omega)).trans
      ((hag14 w hw (by change w < 1000 ∨ 1008 ≤ w; omega)).trans
      ((hag12 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
      ((hag10 w hw (by change w < 992 ∨ 1000 ≤ w; omega)).trans
      (hag6 w hw (by omega) (by change w < 976 ∨ 984 ≤ w; omega)))))

private theorem c0_madd_part4_exec (b1 : Fin 3) (m : Ecdh4Madd)
    (hrLt : m.rVal < 2 ^ 256)
    (hjLt : m.jVal < 2 ^ 256) (hp1Lt : m.p1 < 2 ^ 256)
    (hx3Eq : m.x3 = ecdh4Sub (ecdh4Sub m.r2 m.jVal) (ecdh4Dbl m.vVal))
    (hdvEq : m.dV = ecdh4Sub m.vVal m.x3) (hp1Eq : m.p1 = ecdh4Mul m.rVal m.dV)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0394#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b1))
    (hj : (imemReadFe8 im₀ c0A).val = m.jVal) (hv : (imemReadFe8 im₀ c0T1).val = m.vVal)
    (h2v : (imemReadFe8 im₀ c0T2).val = ecdh4Dbl m.vVal)
    (hx : (imemReadFe8 im₀ c0CurX).val = ecdh4Sub m.r2 m.jVal) :
    CoreObsIoExec 0
      ([(0x0394#32, none, .pure), (0x0396#32, none, .pure), (0x0398#32, none, .pure),
        (0x039a#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0CurX c0T2 0x039c#32 ++
       [(0x039c#32, none, .pure), (0x039e#32, none, .pure), (0x03a0#32, none, .pure),
        (0x03a2#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x03a4#32 ++
       [(0x03a4#32, none, .pure), (0x03a6#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T0 (w8OfNat m.rVal) ++
       [(0x03a8#32, none, .pure), (0x03aa#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T1 (w8OfNat m.accIn.y) ++
       [(0x03ac#32, none, .pure), (0x03ae#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0A (w8OfNat m.jVal) ++
       [(0x03b0#32, none, .pure), (0x03b2#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T1 (w8OfNat m.accIn.y) ++
       [(0x03b4#32, none, .pure), (0x03b6#32, none, .pure), (0x03b8#32, none, .pure),
        (0x03ba#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0T0 c0T2 0x03bc#32 m.rVal m.dV ++
       [(0x03bc#32, none, .pure), (0x03be#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T0 (w8OfNat m.p1) ++
       [(0x03c0#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b1))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x03c2#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b1)) ∧
        (imemReadFe8 im' c0CurX).val = m.x3 ∧
        (∀ w : Nat, w < 1024 → ((889 ≤ w ∧ w < 968) ∨ 1008 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0394#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S
    c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_0394, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0394, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (c0_call_feSub c0_madd2_parts.2.2.1 (by decide) (by decide)
    (outPtr := c0CurX) (xPtr := c0CurX) (yPtr := c0T2) him rfl rfl rfl rfl rfl rfl rfl c0_stack_curX
    (by decide) c0_stack_curX c0_stack_t2).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hx3_2, hag2⟩ => ?_)
  rw [hx, h2v, ← hx3Eq] at hx3_2
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x039c#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S
    c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_039c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_039c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3; rw [him3]
  refine (c0_call_feSub c0_madd2_parts.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T2) (xPtr := c0T1) (yPtr := c0CurX) him2 rfl rfl rfl rfl rfl rfl rfl c0_stack_t2
    (by decide) c0_stack_t1 c0_stack_curX).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hdv4, hag4⟩ => ?_)
  have hv2 : (imemReadFe8 im₂ c0T1).val = m.vVal := by
    rw [c0_readFe8_of_agree hag2 (by decide) (by decide) (.inr (by decide)), hv]
  rw [hv2, hx3_2, ← hdvEq] at hdv4
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x03a4#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S
    c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_03a4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_03a4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_pop8 c0_pop8_f1_cert c0_madd2_parts.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0T0) (ws := w8OfNat m.rVal) him4 rfl rfl rfl rfl rfl (w8_len m.rVal) c0_stack_t0
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hrW, hag6⟩ => ?_)
  have hr6 : (imemReadFe8 im₆ c0T0).val = m.rVal := c0_readFe8_of_words hrW hrLt
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x03a8#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S
    c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_03a8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_03a8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (c0_call_pop8 c0_pop8_f1_cert c0_madd2_parts.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0T1) (ws := w8OfNat m.accIn.y) him6 rfl rfl rfl rfl rfl (w8_len m.accIn.y)
    c0_stack_t1 (by decide)).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hy1W, hag8⟩ => ?_)
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x03ac#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S
    c0_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_03ac, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_03ac, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9; rw [him9]
  have hj8 : (imemReadFe8 im₈ c0A).val = m.jVal := by
    rw [c0_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag2 (by decide) (by decide) (.inr (by decide)), hj]
  have hjW : imemReadWords im₈ c0A 8 = w8OfNat m.jVal := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hj8.trans (fe8OfNat_val m.jVal hjLt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_madd2_parts.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0A) him8 rfl rfl rfl rfl rfl hjW ⟨c0_local_of_stack c0_stack_a.1, c0_stack_a.2⟩).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, him10, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  subst him10Eq
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x03b0#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c0Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_madd1_parts.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 0 him10) (by simp [SLBlock4PreS, c0B_03b0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_03b0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11; rw [him11]
  refine (c0_call_push8 c0_push8_f2_cert c0_madd2_parts.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0T1) him10 rfl rfl rfl rfl rfl hy1W
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12Eq, him12, hnt12, hnp12, hpc12, hsp12⟩ => ?_)
  subst him12Eq
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x03b4#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c0Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c0_madd1_parts.2.1 r12 im12 []
    (coreImemLoaded_of_imemMatchesImage 0 him12) (by simp [SLBlock4PreS, c0B_03b4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_03b4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13; rw [him13]
  have hr12 : (imemReadFe8 im12 c0T0).val = m.rVal := by
    rw [c0_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)), hr6]
  have hdv12 : (imemReadFe8 im12 c0T2).val = m.dV := by
    rw [c0_readFe8_of_agree hag8 (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_agree hag6 (by decide) (by decide) (.inr (by decide)), hdv4]
  refine (c0_call_feMul2 c0_madd2_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c0T0) (aPtr := c0T0) (bPtr := c0T2) him12 rfl rfl rfl rfl rfl rfl rfl hr12 hdv12
    c0_stack_t0 (by decide)
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩
    ⟨c0_local_of_stack c0_stack_t2.1, c0_stack_t2.2⟩
    (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14, hnt14, hnp14, hpc14, hsp14, hp1_14, hag14⟩ => ?_)
  rw [← hp1Eq] at hp1_14
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x03bc#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hsp14' : r14.sp = c0Sp := hsp14
  have hb14 := (coreObsIoExec_of_slBlock4S c0_madd1_parts.2.2.1 r14 im14 []
    (coreImemLoaded_of_imemMatchesImage 0 him14) (by simp [SLBlock4PreS, c0B_03bc, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_03bc, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [hsp14', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15; rw [him15]
  have hp1W : imemReadWords im14 c0T0 8 = w8OfNat m.p1 := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hp1_14.trans (fe8OfNat_val m.p1 hp1Lt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f0_cert c0_madd2_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c0T0) him14 rfl rfl rfl rfl rfl hp1W
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16Eq, him16, hnt16, hnp16, hpc16, hsp16⟩ => ?_)
  subst him16Eq
  have hsh16 : im16.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b1) := by
    rw [hag14 888 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag8 888 (by decide) (.inl (by decide)), hag6 888 (by decide) (.inl (by decide)),
      hag4 888 (by decide) (.inl (by decide)), hag2 888 (by decide) (.inl (by decide)), hsh]
  refine (c0_call_evAdv c0_madd2_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) b1
    him16 hnt16 hnp16 hpc16 hsp16 hsh16).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, fun w hw h => ?_⟩
  · rw [c0_readFe8_of_agree hag' (by decide) (by decide) (.inr (by decide)),
      c0_readFe8_of_two hag14 (by decide) (by decide) (.inr (by decide)) (.inl (by decide)),
      c0_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag6 (by decide) (by decide) (.inl (by decide)),
      c0_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)), hx3_2]
  · exact (hag' w hw (by omega)).trans
      ((hag14 w hw (by omega) (by change w < 984 ∨ 992 ≤ w; omega)).trans
      ((hag8 w hw (by change w < 992 ∨ 1000 ≤ w; omega)).trans
      ((hag6 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
      ((hag4 w hw (by change w < 1000 ∨ 1008 ≤ w; omega)).trans
      (hag2 w hw (by change w < 968 ∨ 976 ≤ w; omega))))))

private theorem c0_madd_part5_exec (m : Ecdh4Madd) (ra : BitVec 32)
    (hxOut : m.accOut.x = if m.zeroQ then m.accIn.x else if m.zeroP && !m.zeroQ then m.qx else m.x3)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x03c2#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hzq : im₀.readWord (BitVec.ofNat 10 891) = if m.zeroQ then 0xffffffff#32 else 0#32)
    (hzp : im₀.readWord (BitVec.ofNat 10 892) = if m.zeroP then 0xffffffff#32 else 0#32)
    (hraW : im₀.readWord (BitVec.ofNat 10 893) = ra)
    (hx3 : (imemReadFe8 im₀ c0CurX).val = m.x3)
    (hqx : (imemReadFe8 im₀ c0Qx).val = m.qx)
    (hsav : (imemReadFe8 im₀ c0SavedX).val = m.accIn.x) :
    CoreObsIoExec 0
      ([(0x03c2#32, some (false, c0ZeroPAddr, 4), .pure),
        (0x03c4#32, some (false, c0ZeroQAddr, 4), .pure),
        (0x03c6#32, none, .pure), (0x03ca#32, none, .pure),
        (0x03ce#32, none, .pure), (0x03d0#32, none, .pure), (0x03d2#32, none, .pure)] ++
       cmov8Trace 0x0486 0x0d0c c0CurX c0Qx ++
       [(0x03d4#32, some (false, c0ZeroQAddr, 4), .pure),
        (0x03d6#32, none, .pure), (0x03d8#32, none, .pure), (0x03da#32, none, .pure)] ++
       cmov8Trace 0x0486 0x0d0c c0CurX c0SavedX ++
       [(0x03dc#32, some (false, c0RaAddr, 4), .pure), (0x03de#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' c0CurX).val = m.accOut.x ∧
        (imemReadFe8 im' c0SavedX).val = m.accIn.x ∧
        imemAgreeOutside im₀ im' 968 976) := by
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  let sel1 : BitVec 32 := if m.zeroP && !m.zeroQ then 0xffffffff#32 else 0#32
  have hsel1 : zpW &&& (zqW ^^^ 0xffffffff#32) = sel1 := by
    cases hzp0 : m.zeroP <;> cases hzq0 : m.zeroQ <;> simp [zpW, zqW, sel1, hzp0, hzq0]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x03c2#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_madd1_parts.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_03c2, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp0,
        isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c0B_03c2, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c0ZeroPAddr by decide,
    show c0Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c0ZeroQAddr by decide,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide,
    show c0Sp + BitVec.setWidth 32 (480 : Int64).toBitVec = c0Qx by decide,
    show BitVec.extractLsb' 2 10 c0ZeroPAddr = BitVec.ofNat 10 892 by decide,
    show BitVec.extractLsb' 2 10 c0ZeroQAddr = BitVec.ofNat 10 891 by decide,
    hzp, hzq, bv32_neg1_i64, hsel1] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (c0_call_cmov8 c0_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (dst := c0CurX) (src := c0Qx) (mask := sel1) him rfl rfl rfl rfl rfl rfl rfl
    (by cases h1 : m.zeroP <;> cases h2 : m.zeroQ <;> simp [sel1, h1, h2])
    c0_stack_curX (by decide) ⟨c0_local_of_stack c0_stack_qx.1, c0_stack_qx.2⟩
    (.inl (by decide))).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, _, hx2, hag2⟩ => ?_)
  rw [hx3, hqx] at hx2
  have hzq2 : im₂.readWord (BitVec.ofNat 10 891) = zqW :=
    (hag2 891 (by decide) (.inl (by decide))).trans hzq
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x03d4#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_madd1_parts.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by
      simp only [SLBlock4PreS, c0B_03d4, Mini4PreS, SRegs.get, hsp2', isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c0B_03d4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c0ZeroQAddr by decide,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide,
    show c0Sp + BitVec.setWidth 32 (512 : Int64).toBitVec = c0SavedX by decide,
    show BitVec.extractLsb' 2 10 c0ZeroQAddr = BitVec.ofNat 10 891 by decide, hzq2] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3; rw [him3]
  refine (c0_call_cmov8 c0_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (dst := c0CurX) (src := c0SavedX) (mask := zqW) him2 rfl rfl rfl rfl rfl rfl rfl
    (by cases h1 : m.zeroQ <;> simp [zqW, h1])
    c0_stack_curX (by decide) ⟨c0_local_of_stack c0_stack_savedX.1, c0_stack_savedX.2⟩
    (.inl (by decide))).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, _, hx4, hag4⟩ => ?_)
  have hsav2 : (imemReadFe8 im₂ c0SavedX).val = m.accIn.x := by
    rw [c0_readFe8_of_agree hag2 (by decide) (by decide) (.inr (by decide)), hsav]
  have hsav4 : (imemReadFe8 im₄ c0SavedX).val = m.accIn.x := by
    rw [c0_readFe8_of_agree hag4 (by decide) (by decide) (.inr (by decide)), hsav2]
  have hxFin : (imemReadFe8 im₄ c0CurX).val = m.accOut.x := by
    rw [hx4, hx2, hsav2, hxOut]
    cases h1 : m.zeroQ <;> cases h2 : m.zeroP <;> simp [zqW, sel1, h1, h2]
  have hra4 : im₄.readWord (BitVec.ofNat 10 893) = ra :=
    (hag4 893 (by decide) (.inl (by decide))).trans
      ((hag2 893 (by decide) (.inl (by decide))).trans hraW)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x03dc#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_madd1_parts.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by
      simp only [SLBlock4PreS, c0B_03dc, Mini4PreS, SRegs.get, hsp4', isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, c0B_03dc, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c0RaAddr by decide,
    show BitVec.extractLsb' 2 10 c0RaAddr = BitVec.ofNat 10 893 by decide, hra4] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (retS_exec c0_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.2.2 { r₄ with sp := c0Sp, ra := ra } im₅
    (coreImemLoaded_of_imemMatchesImage 0 him4)).conseq (fun _ _ h => h)
    fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨him4, rfl, rfl, rfl, rfl, hxFin, hsav4, fun w hw hout =>
    (hag4 w hw hout).trans (hag2 w hw hout)⟩

/-- **Core 0 `do_madd_2y_c0` (`0x0318..0x03de`)**: executes mixed addition
`m = mkMadd acc qx qy zeroQ` starting at bank `b`, leaving `c0CurX = m.accOut.x`,
`c0SavedX = acc.x`, bank `next2Bank3 b`, and preserving `c0TstartAddr` (`889`),
`c0IterAddr` (`890`), `c0TblX` (`896..959`), `c0K` (`960..967`). -/
theorem c0_do_madd_exec (b : Fin 3) (acc : Ecdh4Acc) (qx qy : Nat) (zeroQ : Bool)
    (hacc : AccLt acc) (hqyLt : qy < 2 ^ 256) (ra : BitVec 32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0318#32) (hsp : c₀.regs.get .sp = c0Sp) (hra : c₀.regs.get .ra = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hzq : im₀.readWord (BitVec.ofNat 10 891) = if zeroQ then 0xffffffff#32 else 0#32)
    (hx : (imemReadFe8 im₀ c0CurX).val = acc.x)
    (hqx : (imemReadFe8 im₀ c0Qx).val = qx) :
    let m := mkMadd acc qx qy zeroQ
    CoreObsIoExec 0 (c0MaddTrace b m)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        (imemReadFe8 im' c0CurX).val = m.accOut.x ∧
        (imemReadFe8 im' c0SavedX).val = acc.x ∧
        (∀ w : Nat, w < 1024 → (w = 889 ∨ w = 890 ∨ (896 ≤ w ∧ w < 968)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let m := mkMadd acc qx qy zeroQ
  have hnb : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have htr : c0MaddTrace b m =
      ([(0x0318#32, some (true, c0RaAddr, 4), .pure),
        (0x031a#32, none, .pure), (0x031c#32, none, .pure), (0x031e#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0CurX c0SavedX ++
       [(0x0320#32, some (false, c0ZeroQAddr, 4), .pure),
        (0x0322#32, none, .fifoPush 2 (if m.zeroQ then 0xffffffff#32 else 0#32)),
        (0x0324#32, none, .fifoPop 1 (if m.zeroP then 0xffffffff#32 else 0#32)),
        (0x0326#32, some (true, c0ZeroPAddr, 4), .pure),
        (0x0328#32, none, .fifoPush 0 (if m.zeroP then 0xffffffff#32 else 0#32)),
        (0x032a#32, none, .pure), (0x032c#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T0 (w8OfNat m.accIn.zsq) ++
       [(0x032e#32, none, .pure), (0x0330#32, none, .pure), (0x0332#32, none, .pure),
        (0x0334#32, none, .pure)] ++
       c0Mul2Trace c0T1 c0Qx c0T0 0x0338#32 m.qx m.accIn.zsq ++
       [(0x0338#32, none, .pure), (0x033a#32, none, .pure), (0x033c#32, none, .pure),
        (0x033e#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T1 c0T1 c0CurX 0x0340#32 ++
       [(0x0340#32, none, .pure), (0x0342#32, none, .pure), (0x0344#32, none, .pure)] ++
       feDblTrace 0x0604 c0T2 c0T1 ++
       [(0x0346#32, none, .pure), (0x0348#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (4#32 <<< bankSh b)) ++
      (([(0x034a#32, none, .pure), (0x034c#32, none, .pure)] ++
        pop8Trace 0x0444 3 c0T0 (w8OfNat m.z1_3) ++
        [(0x034e#32, none, .pure), (0x0350#32, none, .pure)] ++
        push8Trace 0x03f4 2 c0T2 (w8OfNat m.h2) ++
        [(0x0352#32, none, .pure), (0x0354#32, none, .pure)] ++
        pop8Trace 0x041c 1 c0A (w8OfNat m.qy) ++
        [(0x0356#32, none, .pure), (0x0358#32, none, .pure), (0x035a#32, none, .pure),
         (0x035c#32, none, .pure)] ++
        c0Mul2Trace c0A c0A c0T0 0x035e#32 m.qy m.z1_3 ++
        [(0x035e#32, none, .pure), (0x0360#32, none, .pure)] ++
        push8Trace 0x03e0 0 c0A (w8OfNat m.s2p) ++
        [(0x0362#32, none, .pure), (0x0364#32, none, .pure), (0x0366#32, none, .pure)] ++
        feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 c0T2 0x0368#32 ++
        [(0x0368#32, none, .pure)] ++
        evAdvWaitATrace 0x0464 c0ShAddr (bankSh b)) ++
       (([(0x036a#32, none, .pure), (0x036c#32, none, .pure)] ++
         push8Trace 0x03f4 2 c0CurX (w8OfNat m.accIn.x) ++
         [(0x036e#32, none, .pure), (0x0370#32, none, .pure)] ++
         push8Trace 0x03f4 2 c0T0 (w8OfNat m.iVal) ++
         [(0x0372#32, none, .pure), (0x0374#32, none, .pure), (0x0376#32, none, .pure),
          (0x0378#32, none, .pure)] ++
         c0Mul2Trace c0A c0T1 c0T0 0x037a#32 m.h m.iVal ++
         [(0x037a#32, none, .pure), (0x037c#32, none, .pure)] ++
         evWaitTrace 0x0458 c0ShAddr (4#32 <<< bankSh (nextBank3 b)) ++
         [(0x037e#32, none, .pure), (0x0380#32, none, .pure)] ++
         pop8Trace 0x0444 3 c0T1 (w8OfNat m.vVal) ++
         [(0x0382#32, none, .pure), (0x0384#32, none, .pure)] ++
         pop8Trace 0x041c 1 c0T0 (w8OfNat m.r2) ++
         [(0x0386#32, none, .pure), (0x0388#32, none, .pure), (0x038a#32, none, .pure)] ++
         feDblTrace 0x0604 c0T2 c0T1 ++
         [(0x038c#32, none, .pure), (0x038e#32, none, .pure), (0x0390#32, none, .pure),
          (0x0392#32, none, .pure)] ++
         feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T0 c0A 0x0394#32) ++
        (([(0x0394#32, none, .pure), (0x0396#32, none, .pure), (0x0398#32, none, .pure),
           (0x039a#32, none, .pure)] ++
          feSubTrace 0x0544#32 0x04e8#32 c0CurX c0CurX c0T2 0x039c#32 ++
          [(0x039c#32, none, .pure), (0x039e#32, none, .pure), (0x03a0#32, none, .pure),
           (0x03a2#32, none, .pure)] ++
          feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x03a4#32 ++
          [(0x03a4#32, none, .pure), (0x03a6#32, none, .pure)] ++
          pop8Trace 0x041c 1 c0T0 (w8OfNat m.rVal) ++
          [(0x03a8#32, none, .pure), (0x03aa#32, none, .pure)] ++
          pop8Trace 0x041c 1 c0T1 (w8OfNat m.accIn.y) ++
          [(0x03ac#32, none, .pure), (0x03ae#32, none, .pure)] ++
          push8Trace 0x03f4 2 c0A (w8OfNat m.jVal) ++
          [(0x03b0#32, none, .pure), (0x03b2#32, none, .pure)] ++
          push8Trace 0x03f4 2 c0T1 (w8OfNat m.accIn.y) ++
          [(0x03b4#32, none, .pure), (0x03b6#32, none, .pure), (0x03b8#32, none, .pure),
           (0x03ba#32, none, .pure)] ++
          c0Mul2Trace c0T0 c0T0 c0T2 0x03bc#32 m.rVal m.dV ++
          [(0x03bc#32, none, .pure), (0x03be#32, none, .pure)] ++
          push8Trace 0x03e0 0 c0T0 (w8OfNat m.p1) ++
          [(0x03c0#32, none, .pure)] ++
          evAdvWaitATrace 0x0464 c0ShAddr (bankSh (nextBank3 b))) ++
         ([(0x03c2#32, some (false, c0ZeroPAddr, 4), .pure),
           (0x03c4#32, some (false, c0ZeroQAddr, 4), .pure),
           (0x03c6#32, none, .pure), (0x03ca#32, none, .pure),
           (0x03ce#32, none, .pure), (0x03d0#32, none, .pure), (0x03d2#32, none, .pure)] ++
          cmov8Trace 0x0486 0x0d0c c0CurX c0Qx ++
          [(0x03d4#32, some (false, c0ZeroQAddr, 4), .pure),
           (0x03d6#32, none, .pure), (0x03d8#32, none, .pure), (0x03da#32, none, .pure)] ++
          cmov8Trace 0x0486 0x0d0c c0CurX c0SavedX ++
          [(0x03dc#32, some (false, c0RaAddr, 4), .pure), (0x03de#32, none, .pure)])))) := by
    unfold c0MaddTrace
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c0_madd_part1_exec b m ra hacc.2.2.2 rfl rfl rfl
    him hnt hnp hpc hsp hra hsh hzq hx hqx).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hzq1, hzp1, hra1,
      hx1, hsav1, hqx1, hh1, hh2_1, hpr1⟩ => ?_)
  refine (c0_madd_part2_exec b m (ecdh4Mul_lt _ _) (ecdh4Dbl_lt _) hqyLt (ecdh4Mul_lt _ _) rfl rfl
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hh2_1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hi2, hag2⟩ => ?_)
  have hx2 : (imemReadFe8 im₂ c0CurX).val = m.accIn.x := by
    rw [c0_readFe8_of_range (p := c0CurX) (by decide) (by decide)
      (fun j hj => hag2 (c0CurX.toNat / 4 + j) (by change 968 + j < 1024; omega)
        (by change (889 ≤ 968 + j ∧ 968 + j < 976) ∨ 992 ≤ 968 + j; omega)), hx1]
  have hh2' : (imemReadFe8 im₂ c0T1).val = m.h := by
    rw [c0_readFe8_of_range (p := c0T1) (by decide) (by decide)
      (fun j hj => hag2 (c0T1.toNat / 4 + j) (by change 992 + j < 1024; omega)
        (by change (889 ≤ 992 + j ∧ 992 + j < 976) ∨ 992 ≤ 992 + j; omega)), hh1]
  refine (c0_madd_part3_exec (nextBank3 b) m hacc.1 (ecdh4Sqr_lt _) (ecdh4Mul_lt _ _)
    (ecdh4Sqr_lt _) rfl him2 hnt2 hnp2 hpc2 hsp2 hsh2 hx2 hh2' hi2).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hj3, hv3, h2v3, hx3,
      hag3⟩ => ?_)
  have hsh3 : im₃.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) :=
    (hag3 888 (by decide) (by decide)).trans hsh2
  refine (c0_madd_part4_exec (nextBank3 b) m (ecdh4Sub_lt _ _) (ecdh4Mul_lt _ _)
    (ecdh4Mul_lt _ _) rfl rfl rfl him3 hnt3 hnp3 hpc3 hsp3 hsh3 hj3 hv3 h2v3 hx3).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hx4, hag4⟩ => ?_)
  rw [hnb] at hsh4
  have h24 : ∀ w : Nat, w < 1024 → ((889 ≤ w ∧ w < 968) ∨ 1008 ≤ w) →
      im₄.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag4 w hw h).trans ((hag3 w hw (by omega)).trans (hag2 w hw (by omega)))
  have hzq4 : im₄.readWord (BitVec.ofNat 10 891) = if m.zeroQ then 0xffffffff#32 else 0#32 :=
    (h24 891 (by decide) (by decide)).trans hzq1
  have hzp4 : im₄.readWord (BitVec.ofNat 10 892) = if m.zeroP then 0xffffffff#32 else 0#32 :=
    (h24 892 (by decide) (by decide)).trans hzp1
  have hra4 : im₄.readWord (BitVec.ofNat 10 893) = ra :=
    (h24 893 (by decide) (by decide)).trans hra1
  have hqx4 : (imemReadFe8 im₄ c0Qx).val = m.qx := by
    rw [c0_readFe8_of_range (p := c0Qx) (by decide) (by decide)
      (fun j hj => h24 (c0Qx.toNat / 4 + j) (by change 1008 + j < 1024; omega)
        (by change (889 ≤ 1008 + j ∧ 1008 + j < 968) ∨ 1008 ≤ 1008 + j; omega)), hqx1]
  have hsav4 : (imemReadFe8 im₄ c0SavedX).val = m.accIn.x := by
    rw [c0_readFe8_of_range (p := c0SavedX) (by decide) (by decide)
      (fun j hj => h24 (c0SavedX.toNat / 4 + j) (by change 1016 + j < 1024; omega)
        (by change (889 ≤ 1016 + j ∧ 1016 + j < 968) ∨ 1008 ≤ 1016 + j; omega)), hsav1]
  have hxOutEq : m.accOut.x =
      if m.zeroQ then m.accIn.x else if m.zeroP && !m.zeroQ then m.qx else m.x3 := by
    have hq : ∀ (z1 z2 : Bool) (a b c : Ecdh4Acc),
        (if z1 then a else if z2 && !z1 then b else c).x =
          if z1 then a.x else if z2 && !z1 then b.x else c.x := by
      intro z1 z2 _ _ _; cases z1 <;> cases z2 <;> rfl
    exact hq zeroQ (decide (ecdh4Freeze acc.z = 0)) acc _ _
  refine (c0_madd_part5_exec m ra hxOutEq him4 hnt4 hnp4 hpc4 hsp4 hzq4 hzp4 hra4 hx4 hqx4
    hsav4).conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hx', hsav', hag'⟩ => ?_
  exact ⟨him', hnt', hnp', hpc', hsp', (hag' 888 (by decide) (.inl (by decide))).trans hsh4,
    hx', hsav', fun w hw h =>
      (hag' w hw (by omega)).trans ((h24 w hw (by omega)).trans (hpr1 w hw h))⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
