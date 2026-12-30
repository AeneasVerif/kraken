/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0Dbl

/-!
# Core 0 Precomputation Drivers — Stages 1–2 (`Ecdh4Bio.Core0PreStages12`)

Proves `c0_stages1to2_exec`: `0x0000..0x00ae` (Stage 1 + Stage 2 DBLU, reading `x31` cycle start).
- `c0_stages5to6_exec`: `0x0148..0x01ae` (7× Stage 5 backward affine norm + Stage 6 Window 64 init)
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

theorem c0_st10_parts :
    decodeSLBlock4 0 0x0000 2 = some c0B_0000 ∧
    decodeSLBlock4 0 0x000a 3 = some c0B_000a ∧
    decodeSLBlock4 0 0x0012 1 = some c0B_0012 ∧
    decodeSLBlock4 0 0x0016 1 = some c0B_0016 ∧
    decodeSLBlock4 0 0x001a 3 = some c0B_001a ∧
    decodeSLBlock4 0 0x0022 4 = some c0B_0022 ∧
    decodeSLBlock4 0 0x0034 2 = some c0B_0034 ∧
    decodeSLBlock4 0 0x003c 4 = some c0B_003c ∧
    decodeSLBlock4 0 0x004a 2 = some c0B_004a ∧
    decodeSLBlock4 0 0x0052 3 = some c0B_0052 ∧
    decodeSLBlock4 0 0x005a 2 = some c0B_005a ∧
    decodeSLBlock4 0 0x0060 3 = some c0B_0060 ∧
    decodeSLBlock4 0 0x0068 2 = some c0B_0068 ∧
    decodeSLBlock4 0 0x0070 1 = some c0B_0070 ∧
    decodeSLBlock4 0 0x0074 1 = some c0B_0074 ∧
    decodeSLBlock4 0 0x0078 3 = some c0B_0078 ∧
    decodeSLBlock4 0 0x0082 2 = some c0B_0082 ∧
    decodeSLBlock4 0 0x0088 3 = some c0B_0088 ∧
    decodeSLBlock4 0 0x0090 3 = some c0B_0090 ∧
    decodeSLBlock4 0 0x0098 3 = some c0B_0098 ∧
    decodeSLBlock4 0 0x00a2 1 = some c0B_00a2 ∧
    decodeSLBlock4 0 0x00a6 2 = some c0B_00a6 ∧
    decodeSLBlock4 0 0x00ae 2 = some c0B_00ae ∧
    decodeSLBlock4 0 0x00b2 3 = some c0B_00b2 ∧
    decodeSLBlock4 0 0x00ba 2 = some c0B_00ba := by
  have h := c0_cert_st10
  simp only [c0Chk_st10, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

theorem c0_st11_parts :
    decodeSLBlock4 0 0x00c0 1 = some c0B_00c0 ∧
    decodeSLBlock4 0 0x00c4 1 = some c0B_00c4 ∧
    decodeSLBlock4 0 0x00c8 2 = some c0B_00c8 ∧
    decodeSLBlock4 0 0x00d0 1 = some c0B_00d0 ∧
    decodeSLBlock4 0 0x00d4 1 = some c0B_00d4 ∧
    decodeSLBlock4 0 0x00d8 3 = some c0B_00d8 ∧
    decodeSLBlock4 0 0x00e2 1 = some c0B_00e2 ∧
    decodeSLBlock4 0 0x00e6 1 = some c0B_00e6 ∧
    decodeSLBlock4 0 0x00ea 3 = some c0B_00ea ∧
    decodeSLBlock4 0 0x00f2 1 = some c0B_00f2 ∧
    decodeSLBlock4 0 0x00f6 1 = some c0B_00f6 ∧
    decodeSLBlock4 0 0x00fa 3 = some c0B_00fa ∧
    decodeSLBlock4 0 0x0102 3 = some c0B_0102 ∧
    decodeSLBlock4 0 0x010a 3 = some c0B_010a ∧
    decodeSLBlock4 0 0x0112 1 = some c0B_0112 ∧
    decodeSLBlock4 0 0x0116 3 = some c0B_0116 ∧
    decodeSLBlock4 0 0x0120 1 = some c0B_0120 ∧
    decodeSLBlock4 0 0x0124 2 = some c0B_0124 ∧
    decodeSLBlock4 0 0x012a 5 = some c0B_012a ∧
    decodeSLBlock4 0 0x013a 4 = some c0B_013a ∧
    checkReadClkAt 0 0x0008 .a0 2 = true ∧
    checkJalAt 0 0x0010 .ra 1016 2 = true ∧
    checkJalAt 0 0x0014 .ra 1032 2 = true ∧
    checkJalAt 0 0x0018 .ra 1048 2 = true ∧
    checkJalAt 0 0x0020 .ra 980 2 = true := by
  have h := c0_cert_st11
  simp only [c0Chk_st11, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

theorem c0_st12_parts :
    checkJalAt 0 0x002e .ra 2858 4 = true ∧
    checkJalAt 0 0x0032 .ra 1074 2 = true ∧
    checkJalAt 0 0x0038 .ra 2224 4 = true ∧
    checkJalAt 0 0x0048 .ra 1276 2 = true ∧
    checkJalAt 0 0x004e .ra 3286 4 = true ∧
    checkJalAt 0 0x0058 .ra 1260 2 = true ∧
    checkJalAt 0 0x005e .ra 1446 2 = true ∧
    checkJalAt 0 0x0066 .ra 1246 2 = true ∧
    checkJalAt 0 0x006c .ra 2172 4 = true ∧
    checkJalAt 0 0x0072 .ra 998 2 = true ∧
    checkJalAt 0 0x0076 .ra 954 2 = true ∧
    checkJalAt 0 0x007e .ra 2778 4 = true ∧
    checkJalAt 0 0x0086 .ra 1406 2 = true ∧
    checkJalAt 0 0x008e .ra 1206 2 = true ∧
    checkJalAt 0 0x0096 .ra 1198 2 = true ∧
    checkJalAt 0 0x009e .ra 2746 4 = true ∧
    checkJalAt 0 0x00a4 .ra 828 2 = true ∧
    checkJalAt 0 0x00aa .ra 982 2 = true ∧
    checkJalAt 0 0x00ac .ra 952 2 = true ∧
    checkJalAt 0 0x00b8 .ra 1164 2 = true ∧
    checkJalAt 0 0x00be .ra 1350 2 = true ∧
    checkJalAt 0 0x00c2 .ra 818 2 = true ∧
    checkJalAt 0 0x00c6 .ra 814 2 = true ∧
    checkJalAt 0 0x00cc .ra 2076 4 = true ∧
    checkJalAt 0 0x00d2 .ra 902 2 = true := by
  have h := c0_cert_st12
  simp only [c0Chk_st12, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩


/-! ## 2. Closed Negative-`Int64` Helper Lemmas -/

private theorem bv32_neg544_i64 :
    0x1000#32 + BitVec.setWidth 32 (-544 : Int64).toBitVec = c0Sp := by decide +kernel
private theorem bv32_neg726_i64 :
    0x0026#32 + 0x1000#32 + BitVec.setWidth 32 (-726 : Int64).toBitVec = c0RodataR2 := by
  decide +kernel
private theorem bv32_neg784_i64 :
    0x0040#32 + 0x1000#32 + BitVec.setWidth 32 (-784 : Int64).toBitVec = c0RodataR := by
  decide +kernel

/-! ## 3. Stage 1 (`0x0000..0x0034`) & Stage 2 (`0x0034..0x00ae`) -/

private theorem c0_stage1_exec (k px py : Nat)
    (hk : k < 2 ^ 256) (hpx : px < 2 ^ 256) (_hpy : py < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem} (him : ImemMatchesImage im₀ (imgOfCore 0))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0000#32) :
    let s1 := mkStage1 px py
    CoreObsIoExec 0
      ([(0x0000#32, none, .pure), (0x0004#32, none, .pure),
        (0x0008#32, none, .readClk),
        (0x000a#32, some (true, c0TstartAddr, 4), .pure),
        (0x000c#32, some (true, c0ShAddr, 4), .pure),
        (0x000e#32, none, .pure), (0x0010#32, none, .pure)] ++
       pop8Trace 0x0408 0 c0K (w8OfNat k) ++
       [(0x0012#32, none, .pure), (0x0014#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T0 (w8OfNat px) ++
       [(0x0016#32, none, .pure), (0x0018#32, none, .pure)] ++
       pop8Trace 0x0430 2 c0T1 (w8OfNat py) ++
       [(0x001a#32, none, .pure), (0x001c#32, none, .evSet 1#24),
        (0x001e#32, none, .pure), (0x0020#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T1 (w8OfNat py) ++
       [(0x0022#32, none, .pure), (0x0024#32, none, .pure), (0x0026#32, none, .pure),
        (0x002a#32, none, .pure), (0x002e#32, none, .pure)] ++
       c0Mul2Trace (c0TblX 0) c0T0 c0RodataR2 0x0032#32 px ecdh4R2 ++
       [(0x0032#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 0)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0034#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1) ∧
        (imemReadFe8 im' c0K).val = k ∧ (imemReadFe8 im' (c0TblX 0)).val = s1.pxM) := by
  dsimp only
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0000#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_st10_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_0000, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0000, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [show BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 = 0x1000#32 by decide +kernel,
    bv32_neg544_i64] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hclk : CoreObsIoExec 0 [(0x0008#32, none, .readClk)]
      (fun c im => c = { r₀ with sp := c0Sp }.toCore 0x0008#32 ∧ im = im₁)
      (fun c im => ∃ tS : BitVec 32,
        c = { r₀ with sp := c0Sp, a0 := tS }.toCore 0x000a#32 ∧ im = im₁) := by
    refine coreObsIoExec_readClk c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    intro c im ⟨hc, himEq⟩
    subst hc himEq
    refine ⟨coreImemLoaded_of_imemMatchesImage 0 him, rfl, rfl, rfl, fun v => ⟨v, ?_, rfl⟩⟩
    have hpc' : (0x0008#32 + 2#32) &&& ~~~1#32 = 0x000a#32 := by decide +kernel
    rw [hpc']; rfl
  refine hclk.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨tS, hc2, him2⟩ => ?_)
  subst hc2 him2
  have hstk4 : isCoreStackAddr 0 (c0Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c0Sp; decide +kernel
  have hstk0 : isCoreStackAddr 0 (c0Sp + BitVec.setWidth 32 (0 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c0Sp; decide +kernel
  have hb2 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.1 { r₀ with sp := c0Sp, a0 := tS } im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_000a, Mini4PreS, execMini4S, SRegs.get]
      exact ⟨hstk4, hstk0, trivial, trivial⟩)).1
  let im3 := (im₂.writeWord (BitVec.ofNat 10 889) tS).writeWord (BitVec.ofNat 10 888) 0#32
  dsimp only [evalSLBlock4S, c0B_000a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [show c0Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c0TstartAddr by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (0 : Int64).toBitVec = c0ShAddr by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (288 : Int64).toBitVec = c0K by decide +kernel,
    show BitVec.extractLsb' 2 10 c0TstartAddr = BitVec.ofNat 10 889 by decide +kernel,
    show BitVec.extractLsb' 2 10 c0ShAddr = BitVec.ofNat 10 888 by decide +kernel] at hb2
  have hag3 : imemAgreeOutside im₂ im3 888 890 := fun w hw hout =>
    ((c0_writeWord_agree _ 888 0#32 (by decide +kernel)) w hw (by omega)).trans
      ((c0_writeWord_agree im₂ 889 tS (by decide +kernel)) w hw (by omega))
  have him3 : ImemMatchesImage im3 (imgOfCore 0) := c0_imem_preserve him hag3 (by decide +kernel)
  refine hb2.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3Eq⟩ => ?_)
  subst hc3 him3Eq
  refine (c0_call_pop8 c0_pop8_f0_cert c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0K) (ws := w8OfNat k)
    him3 rfl rfl rfl rfl rfl (w8_len k) c0_stack_k (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hkW, hag4⟩ => ?_)
  have hk4 : (imemReadFe8 im₄ c0K).val = k := c0_readFe8_of_words hkW hk
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0012#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_0012, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0012, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_pop8 c0_pop8_f1_cert c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0T0) (ws := w8OfNat px)
    him4 rfl rfl rfl rfl rfl (w8_len px) c0_stack_t0 (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hpxW, hag6⟩ => ?_)
  have hpx6 : (imemReadFe8 im₆ c0T0).val = px := c0_readFe8_of_words hpxW hpx
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0016#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_0016, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0016, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  refine (c0_call_pop8 c0_pop8_f2_cert c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0T1) (ws := w8OfNat py)
    him6 rfl rfl rfl rfl rfl (w8_len py) c0_stack_t1 (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hpyW, hag8⟩ => ?_)
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x001a#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_001a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_001a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show 0#32 + BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 by decide +kernel,
    show BitVec.setWidth 24 1#32 = 1#24 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  refine (c0_call_push8 c0_push8_f2_cert
    c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel)
      (by decide +kernel)
    (ptr := c0T1) him8 rfl rfl rfl rfl rfl hpyW
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, him10, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  subst him10Eq
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0022#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c0Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 0 him10) (by simp [SLBlock4PreS, c0B_0022, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0022, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (32 : Int64).toBitVec = c0TblX 0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 = 0x1000#32 by decide +kernel,
    bv32_neg726_i64] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  have hpx10 : (imemReadFe8 im11 c0T0).val = px := by
    rw [c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      hpx6]
  have hr2_10 : (imemReadFe8 im11 c0RodataR2).val = ecdh4R2 := c0_rodata_r2 him10
  refine (c0_call_feMul2 c0_st12_parts.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0TblX 0) (aPtr := c0T0) (bPtr := c0RodataR2)
    him10 rfl rfl rfl rfl rfl rfl rfl hpx10 hr2_10 (c0_stack_tblX (by decide +kernel))
      (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_t0.1,
      c0_stack_t0.2⟩ (by unfold c0RodataR2 isLocalWordAddr; decide +kernel)
    (.inr (by decide +kernel)) (.inl (by unfold c0RodataR2; decide +kernel))).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hpxm12, hag12⟩ => ?_)
  have hsh12 : im12.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 0) := by
    rw [hag12 888 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel)),
      hag8 888 (by decide +kernel) (.inl (by decide +kernel)),
        hag6 888 (by decide +kernel) (.inl (by decide +kernel)),
      hag4 888 (by decide +kernel) (.inl (by decide +kernel))]
    exact WordMem.readWord_writeWord_same ..
  refine (c0_call_evAdv c0_st12_parts.2.1 (by decide +kernel) (by decide +kernel) 0
    him12 hnt12 hnp12 hpc12 hsp12 hsh12).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, ?_⟩
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_two hag12 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hk4]
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hpxm12]; rfl

private theorem c0_stage2_part1_exec (s1 : Ecdh4Stage1)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0034#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1))
    (hpxm : (imemReadFe8 im₀ (c0TblX 0)).val = s1.pxM) :
    let s2 := mkStage2 s1
    CoreObsIoExec 0
      ([(0x0034#32, none, .pure), (0x0036#32, none, .pure), (0x0038#32, none, .pure)] ++
       feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 (c0TblX 0) 0x003c#32 ++
       [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
        (0x0044#32, none, .pure), (0x0048#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32 ++
       [(0x004a#32, none, .pure), (0x004c#32, none, .pure), (0x004e#32, none, .pure)] ++
       zeroWTrace 0x0d24#32 c0T2 0x0052#32 8 ++
       [(0x0052#32, none, .pure), (0x0054#32, none, .pure), (0x0056#32, none, .pure),
        (0x0058#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T2 c0T0 0x005a#32 ++
       [(0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x005e#32, none, .pure)] ++
       feDblTrace 0x0604 c0T1 c0T0 ++
       [(0x0060#32, none, .pure), (0x0062#32, none, .pure), (0x0064#32, none, .pure),
        (0x0066#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T1 c0T2 0x0068#32 ++
       [(0x0068#32, none, .pure), (0x006a#32, none, .pure), (0x006c#32, none, .pure)] ++
       feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x0070#32 ++
       [(0x0070#32, none, .pure), (0x0072#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0074#32 ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' c0T0).val = s2.mm ∧ (imemReadFe8 im' c0T2).val = s2.mm2 ∧
        (∀ w : Nat, w < 1024 → (888 ≤ w ∧ w < 984) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0034#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_0034, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0034, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (32 : Int64).toBitVec = c0TblX 0 by decide +kernel] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (c0_call_feSqr c0_st12_parts.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T0) (xPtr := c0TblX 0) him rfl rfl rfl rfl rfl rfl c0_stack_t0 (by decide +kernel)
    ⟨c0_local_of_stack (c0_stack_tblX (by decide +kernel)).1,
      (c0_stack_tblX (by decide +kernel)).2⟩).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hx2_2, hag2⟩ => ?_)
  rw [hpxm] at hx2_2
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x003c#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_003c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_003c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 = 0x1000#32 by decide +kernel,
    bv32_neg784_i64] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  have hjSub1 := jalRaS_exec c0_st12_parts.2.2.2.1
    { r₂ with sp := c0Sp, a0 := c0T0, a1 := c0T0, a2 := c0RodataR } im₃
    (coreImemLoaded_of_imemMatchesImage 0 him2) (tgtPc :=
      0x0544) (by decide +kernel) (by decide +kernel)
  have hSub1 : CoreObsIoExec 0
      ((0x0048#32, none, .pure) :: feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32)
      (fun c im => c =
        { r₂ with
          sp := c0Sp, a0 := c0T0, a1 := c0T0,
          a2 := c0RodataR }.toCore 0x0048#32 ∧
        im = im₃)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x004a#32 ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' c0T0).val = ecdh4Sub (ecdh4Sqr s1.pxM) ecdh4R ∧
        imemAgreeOutside im₃ im' 984 992) := by
    refine hjSub1.trans (coreObsIoExec_pointwise fun c₃' im₃' ⟨hc3', him3'⟩ => ?_)
    subst hc3' him3'
    refine (feSub_c0_rodata_exec (outPtr := c0T0) (xPtr := c0T0) (yPtr := c0RodataR) (ra :=
      0x004a#32)
      (coreImemLoaded_of_imemMatchesImage 0 him2) rfl rfl rfl rfl rfl rfl rfl c0_stack_t0
        c0_stack_t0
      (by unfold c0RodataR isLocalWordAddr; decide +kernel)).conseq
      (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', _, hsp', _, hval', _, hag'⟩ => ?_
    rw [show (0x004a#32 : BitVec 32) &&& ~~~1#32 = 0x004a#32 by decide +kernel] at hpc'
    rw [hx2_2, show (imemReadFe8 im₃' c0RodataR).val = ecdh4R from c0_rodata_r him2] at hval'
    have hT0 : c0T0.toNat / 4 = 984 := by decide +kernel
    rw [hT0] at hag'
    exact ⟨c0_imem_preserve him2 hag' (by decide +kernel), hnt', hnp', hpc', hsp', hval', hag'⟩
  refine hSub1.trans (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hs4,
    hag4⟩ => ?_)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x004a#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_004a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_004a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel,
    show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_zeroW c0_st12_parts.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (dstPtr := c0T2) him4 rfl rfl rfl rfl rfl rfl c0_stack_t2 (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hz6, hag6⟩ => ?_)
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0052#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_0052, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0052, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  refine (c0_call_feSub c0_st12_parts.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T2) (xPtr := c0T2) (yPtr := c0T0) him6 rfl rfl rfl rfl rfl rfl rfl c0_stack_t2
    (by decide +kernel) c0_stack_t2 c0_stack_t0).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hnegS8, hag8⟩ => ?_)
  have hs6 : (imemReadFe8 im₇ c0T0).val = ecdh4Sub (ecdh4Sqr s1.pxM) ecdh4R := by
    rw [c0_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      hs4]
  rw [hz6, hs6] at hnegS8
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x005a#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_005a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_005a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  refine (c0_call_feDbl c0_st12_parts.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T1) (xPtr := c0T0) him8 rfl rfl rfl rfl rfl rfl c0_stack_t1 (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩ (.inr (.inr (by decide +kernel)))).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, h2s10, hag10⟩ => ?_)
  have hs8 : (imemReadFe8 im₉ c0T0).val = ecdh4Sub (ecdh4Sqr s1.pxM) ecdh4R := by
    rw [c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      hs6]
  rw [hs8] at h2s10
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0060#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c0Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 0 him10) (by simp [SLBlock4PreS, c0B_0060, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0060, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  refine (c0_call_feSub c0_st12_parts.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T0) (xPtr := c0T1) (yPtr := c0T2) him10 rfl rfl rfl rfl rfl rfl rfl c0_stack_t0
    (by decide +kernel) c0_stack_t1 c0_stack_t2).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hmm12, hag12⟩ => ?_)
  have hnegS10 : (imemReadFe8 im11 c0T2).val =
      ecdh4Sub 0 (ecdh4Sub (ecdh4Sqr s1.pxM) ecdh4R) := by
    rw [c0_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hnegS8]
  rw [h2s10, hnegS10] at hmm12
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x0068#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c0Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r12 im12 []
    (coreImemLoaded_of_imemMatchesImage 0 him12) (by simp [SLBlock4PreS, c0B_0068, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0068, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13 him13
  refine (c0_call_feSqr c0_st12_parts.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T2) (xPtr := c0T0) him12 rfl rfl rfl rfl rfl rfl c0_stack_t2 (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14, hnt14, hnp14, hpc14, hsp14, hmm2_14, hag14⟩ => ?_)
  rw [hmm12] at hmm2_14
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x0070#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hb14 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r14 im14 []
    (coreImemLoaded_of_imemMatchesImage 0 him14) (by simp [SLBlock4PreS, c0B_0070, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0070, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide +kernel] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15 him15
  have hT0 : c0T0.toNat / 4 = 984 := by decide +kernel
  have hT1 : c0T1.toNat / 4 = 992 := by decide +kernel
  have hT2 : c0T2.toNat / 4 = 1000 := by decide +kernel
  have hagAll : ∀ w : Nat, w < 1024 → (888 ≤ w ∧ w < 984) →
      im15.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag14 w hw (by omega) (by omega)).trans ((hag12 w hw (by omega)).trans
      ((hag10 w hw (by omega)).trans ((hag8 w hw (by omega)).trans ((hag6 w hw (by omega)).trans
      ((hag4 w hw (by omega)).trans (hag2 w hw (by omega) (by omega)))))))
  have hsh14 : im15.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1) :=
    (hagAll 888 (by decide +kernel) (by decide +kernel)).trans hsh
  refine (c0_call_evWait c0_st12_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    4#32 1 (c0_ev_nz 4#32 1 (.inl rfl)) him14 rfl rfl rfl (by exact hsp14) rfl hsh14).conseq
    (fun _ _ h => h) fun c' im' ⟨himEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq
  refine ⟨him', hnt', hnp', hpc', hsp', ?_, hmm2_14, hagAll⟩
  rw [c0_readFe8_of_two hag14 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
    (.inl (by decide +kernel)), hmm12]; rfl

private theorem c0_stage2_part2_exec (s1 : Ecdh4Stage1)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0074#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1))
    (hpxm : (imemReadFe8 im₀ (c0TblX 0)).val = s1.pxM)
    (hmm : (imemReadFe8 im₀ c0T0).val = (mkStage2 s1).mm)
    (hmm2 : (imemReadFe8 im₀ c0T2).val = (mkStage2 s1).mm2) :
    let s2 := mkStage2 s1
    CoreObsIoExec 0
      ([(0x0074#32, none, .pure), (0x0076#32, none, .pure)] ++
       pop8Trace 0x0430 2 c0T1 (w8OfNat s2.dVal) ++
       [(0x0078#32, none, .pure), (0x007a#32, none, .pure), (0x007c#32, none, .pure),
        (0x007e#32, none, .pure)] ++
       c0Mul2Trace c0A (c0TblX 0) c0T1 0x0082#32 s1.pxM s2.dVal ++
       [(0x0082#32, none, .pure), (0x0084#32, none, .pure), (0x0086#32, none, .pure)] ++
       feDblTrace 0x0604 c0T1 c0A ++
       [(0x0088#32, none, .pure), (0x008a#32, none, .pure), (0x008c#32, none, .pure),
        (0x008e#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T2 c0T1 0x0090#32 ++
       [(0x0090#32, none, .pure), (0x0092#32, none, .pure), (0x0094#32, none, .pure),
        (0x0096#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T1 c0A c0CurX 0x0098#32 ++
       [(0x0098#32, none, .pure), (0x009a#32, none, .pure), (0x009c#32, none, .pure),
        (0x009e#32, none, .pure)] ++
       c0Mul2Trace c0T1 c0T0 c0T1 0x00a2#32 s2.mm s2.dX ++
       [(0x00a2#32, none, .pure), (0x00a4#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T1 (w8OfNat s2.pVal) ++
       [(0x00a6#32, none, .pure), (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0CurX (c0TblX 1) ++
       [(0x00ac#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 7)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x00ae#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 2) ∧
        (imemReadFe8 im' c0CurX).val = s2.x2Out ∧ (imemReadFe8 im' c0A).val = s2.x1p ∧
        (imemReadFe8 im' (c0TblX 0)).val = s1.pxM ∧ (imemReadFe8 im' (c0TblX 1)).val = s2.x2Out ∧
        (∀ w : Nat, w < 1024 → (960 ≤ w ∧ w < 968) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let s2 := mkStage2 s1
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0074#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_0074, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0074, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (c0_call_pop8 c0_pop8_f2_cert c0_st12_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (ptr := c0T1) (ws := w8OfNat s2.dVal) him rfl rfl rfl rfl rfl (w8_len s2.dVal) c0_stack_t1
    (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hdW, hag2⟩ => ?_)
  have hd2 : (imemReadFe8 im₂ c0T1).val = s2.dVal := c0_readFe8_of_words hdW (ecdh4Sqr_lt _)
  have hpxm2 : (imemReadFe8 im₂ (c0TblX 0)).val = s1.pxM := by
    rw [c0_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      hpxm]
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x0078#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_0078, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0078, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (32 : Int64).toBitVec = c0TblX 0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (c0_call_feMul2 c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (outPtr := c0A) (aPtr := c0TblX 0) (bPtr := c0T1) him2 rfl rfl rfl rfl rfl rfl rfl hpxm2 hd2
    c0_stack_a (by decide +kernel)
    ⟨c0_local_of_stack (c0_stack_tblX (by decide +kernel)).1, (c0_stack_tblX (by decide +kernel)).2⟩
    ⟨c0_local_of_stack c0_stack_t1.1,
      c0_stack_t1.2⟩ (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hx1p4, hag4⟩ => ?_)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0082#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_0082, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0082, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_feDbl c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (outPtr := c0T1) (xPtr := c0A) him4 rfl rfl rfl rfl rfl rfl c0_stack_t1 (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_a.1, c0_stack_a.2⟩ (.inr (.inr (by decide +kernel)))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, h2x6, hag6⟩ => ?_)
  rw [hx1p4] at h2x6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0088#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₆ im₆ [] (coreImemLoaded_of_imemMatchesImage 0 him6)
    (by simp [SLBlock4PreS, c0B_0088, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0088, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  refine (c0_call_feSub c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (outPtr := c0CurX) (xPtr := c0T2) (yPtr := c0T1) him6 rfl rfl rfl rfl rfl rfl rfl c0_stack_curX
    (by decide +kernel) c0_stack_t2 c0_stack_t1).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hx2o8, hag8⟩ => ?_)
  have hmm2_6 : (imemReadFe8 im₇ c0T2).val = s2.mm2 := by
    rw [c0_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_two hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
        hmm2]
  rw [hmm2_6, h2x6] at hx2o8
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x0090#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₈ im₈ [] (coreImemLoaded_of_imemMatchesImage 0 him8)
    (by simp [SLBlock4PreS, c0B_0090, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0090, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  refine (c0_call_feSub c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (outPtr := c0T1) (xPtr := c0A) (yPtr := c0CurX) him8 rfl rfl rfl rfl rfl rfl rfl c0_stack_t1
    (by decide +kernel) c0_stack_a c0_stack_curX).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hdx10, hag10⟩ => ?_)
  have hx1p8 : (imemReadFe8 im₉ c0A).val = s2.x1p := by
    rw [c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hx1p4]; rfl
  rw [hx1p8, hx2o8] at hdx10
  have hmm10 : (imemReadFe8 im10 c0T0).val = s2.mm := by
    rw [c0_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_two hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hmm]
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0098#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c0Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r10 im10 [] (coreImemLoaded_of_imemMatchesImage 0 him10)
    (by simp [SLBlock4PreS, c0B_0098, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0098, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  refine (c0_call_feMul2 c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (outPtr := c0T1) (aPtr := c0T0) (bPtr := c0T1) him10 rfl rfl rfl rfl rfl rfl rfl hmm10 hdx10
    c0_stack_t1 (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩
    ⟨c0_local_of_stack c0_stack_t1.1,
      c0_stack_t1.2⟩ (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hp12, hag12⟩ => ?_)
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x00a2#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c0Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r12 im12 [] (coreImemLoaded_of_imemMatchesImage 0 him12)
    (by simp [SLBlock4PreS, c0B_00a2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00a2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec =
    c0T1 by decide +kernel] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13 him13
  have hpW : imemReadWords im13 c0T1 8 = w8OfNat s2.pVal := by
    rw [← imemReadFe8_toList,
      fe8_eq_of_val_eq (hp12.trans (fe8OfNat_val s2.pVal (ecdh4Mul_lt _ _)).symm), fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f0_cert c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0T1) him12 rfl rfl rfl rfl rfl hpW
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14Eq, him14, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  subst him14Eq
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x00a6#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hsp14' : r14.sp = c0Sp := hsp14
  have hb14 := (coreObsIoExec_of_slBlock4S
    c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r14 im14 []
    (coreImemLoaded_of_imemMatchesImage 0 him14) (by simp [SLBlock4PreS, c0B_00a6, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00a6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [hsp14', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (64 : Int64).toBitVec = c0TblX 1 by decide +kernel] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15 him15
  refine (c0_call_copy8 c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (src := c0CurX) (dst := c0TblX 1) him14 rfl rfl rfl rfl rfl rfl
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩
    (c0_stack_tblX (by decide +kernel)) (by decide +kernel) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16, hnt16, hnp16, hpc16, hsp16, htx1_16, hag16⟩ => ?_)
  have hx14 : (imemReadFe8 im15 c0CurX).val = s2.x2Out := by
    rw [c0_readFe8_of_two hag12 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
      (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hx2o8]; rfl
  rw [hx14] at htx1_16
  have hsh16 : im16.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1) := by
    rw [hag16 888 (by decide +kernel) (.inl (by decide +kernel)),
      hag12 888 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel)),
      hag10 888 (by decide +kernel) (.inl (by decide +kernel)),
        hag8 888 (by decide +kernel) (.inl (by decide +kernel)),
      hag6 888 (by decide +kernel) (.inl (by decide +kernel)),
      hag4 888 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel)),
      hag2 888 (by decide +kernel) (.inl (by decide +kernel)), hsh]
  refine (c0_call_evAdv c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    1 him16 hnt16 hnp16 hpc16 hsp16 hsh16).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, ?_, ?_, ?_, fun w hw h => ?_⟩
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag16 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
        hx14]
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag16 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_two hag12 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hx1p8]
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag16 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_two hag12 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_two hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inl (by decide +kernel)), hpxm2]
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      htx1_16]
  · have hTbl1 : (c0TblX 1).toNat / 4 = 904 := by decide +kernel
    have hT1 : c0T1.toNat / 4 = 992 := by decide +kernel
    have hCurX : c0CurX.toNat / 4 = 968 := by decide +kernel
    have hA : c0A.toNat / 4 = 976 := by decide +kernel
    exact (hag' w hw (by omega)).trans ((hag16 w hw (by omega)).trans
      ((hag12 w hw (by omega) (by omega)).trans ((hag10 w hw (by omega)).trans
      ((hag8 w hw (by omega)).trans ((hag6 w hw (by omega)).trans
      ((hag4 w hw (by omega) (by omega)).trans (hag2 w hw (by omega))))))))

/-- **Core 0 Stages 1–2 (`0x0000..0x00ae`)**: starts from `initCoreState`, reads inputs & `x31`,
computes `1P` and `2P` in Montgomery form, and exits at `0x00ae` in bank `2`. -/
theorem c0_stages1to2_exec (k px py : Nat)
    (hk : k < 2 ^ 256) (hpx : px < 2 ^ 256) (hpy : py < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem} (him : ImemMatchesImage im₀ (imgOfCore 0))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0000#32) :
    let s1 := mkStage1 px py
    let s2 := mkStage2 s1
    CoreObsIoExec 0
      ([ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
          (0x0008#32, none, .readClk),
          (0x000a#32, some (true, c0TstartAddr, 4), .pure),
          (0x000c#32, some (true, c0ShAddr, 4), .pure),
          (0x000e#32, none, .pure), (0x0010#32, none, .pure)],
         pop8Trace 0x0408 0 c0K (w8OfNat k),
         [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
         pop8Trace 0x041c 1 c0T0 (w8OfNat px),
         [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
         pop8Trace 0x0430 2 c0T1 (w8OfNat py),
         [(0x001a#32, none, .pure), (0x001c#32, none, .evSet 1#24),
          (0x001e#32, none, .pure), (0x0020#32, none, .pure)],
         push8Trace 0x03f4 2 c0T1 (w8OfNat py),
         [(0x0022#32, none, .pure), (0x0024#32, none, .pure), (0x0026#32, none, .pure),
          (0x002a#32, none, .pure), (0x002e#32, none, .pure)],
         c0Mul2Trace (c0TblX 0) c0T0 c0RodataR2 0x0032#32 px ecdh4R2,
         [(0x0032#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
         [(0x0034#32, none, .pure), (0x0036#32, none, .pure), (0x0038#32, none, .pure)],
         feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 (c0TblX 0) 0x003c#32,
         [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
          (0x0044#32, none, .pure), (0x0048#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32,
         [(0x004a#32, none, .pure), (0x004c#32, none, .pure), (0x004e#32, none, .pure)],
         zeroWTrace 0x0d24#32 c0T2 0x0052#32 8,
         [(0x0052#32, none, .pure), (0x0054#32, none, .pure), (0x0056#32, none, .pure),
          (0x0058#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T2 c0T0 0x005a#32,
         [(0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x005e#32, none, .pure)],
         feDblTrace 0x0604 c0T1 c0T0,
         [(0x0060#32, none, .pure), (0x0062#32, none, .pure), (0x0064#32, none, .pure),
          (0x0066#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T1 c0T2 0x0068#32,
         [(0x0068#32, none, .pure), (0x006a#32, none, .pure), (0x006c#32, none, .pure)],
         feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x0070#32,
         [(0x0070#32, none, .pure), (0x0072#32, none, .pure)],
         evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
         [(0x0074#32, none, .pure), (0x0076#32, none, .pure)],
         pop8Trace 0x0430 2 c0T1 (w8OfNat s2.dVal),
         [(0x0078#32, none, .pure), (0x007a#32, none, .pure), (0x007c#32, none, .pure),
          (0x007e#32, none, .pure)],
         c0Mul2Trace c0A (c0TblX 0) c0T1 0x0082#32 s1.pxM s2.dVal,
         [(0x0082#32, none, .pure), (0x0084#32, none, .pure), (0x0086#32, none, .pure)],
         feDblTrace 0x0604 c0T1 c0A,
         [(0x0088#32, none, .pure), (0x008a#32, none, .pure), (0x008c#32, none, .pure),
          (0x008e#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T2 c0T1 0x0090#32,
         [(0x0090#32, none, .pure), (0x0092#32, none, .pure), (0x0094#32, none, .pure),
          (0x0096#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T1 c0A c0CurX 0x0098#32,
         [(0x0098#32, none, .pure), (0x009a#32, none, .pure), (0x009c#32, none, .pure),
          (0x009e#32, none, .pure)],
         c0Mul2Trace c0T1 c0T0 c0T1 0x00a2#32 s2.mm s2.dX,
         [(0x00a2#32, none, .pure), (0x00a4#32, none, .pure)],
         push8Trace 0x03e0 0 c0T1 (w8OfNat s2.pVal),
         [(0x00a6#32, none, .pure), (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)],
         copy8Trace 0x0480 0x0cfc c0CurX (c0TblX 1),
         [(0x00ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7 ].flatten)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x00ae#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 2) ∧
        (imemReadFe8 im' c0K).val = k ∧
        (imemReadFe8 im' c0CurX).val = s2.x2Out ∧ (imemReadFe8 im' c0A).val = s2.x1p ∧
        (imemReadFe8 im' (c0TblX 0)).val = s1.pxM ∧ (imemReadFe8 im' (c0TblX 1)).val =
          s2.x2Out) := by
  dsimp only
  let s1 := mkStage1 px py
  let s2 := mkStage2 s1
  have htr :
      ([ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
          (0x0008#32, none, .readClk),
          (0x000a#32, some (true, c0TstartAddr, 4), .pure),
          (0x000c#32, some (true, c0ShAddr, 4), .pure),
          (0x000e#32, none, .pure), (0x0010#32, none, .pure)],
         pop8Trace 0x0408 0 c0K (w8OfNat k),
         [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
         pop8Trace 0x041c 1 c0T0 (w8OfNat px),
         [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
         pop8Trace 0x0430 2 c0T1 (w8OfNat py),
         [(0x001a#32, none, .pure), (0x001c#32, none, .evSet 1#24),
          (0x001e#32, none, .pure), (0x0020#32, none, .pure)],
         push8Trace 0x03f4 2 c0T1 (w8OfNat py),
         [(0x0022#32, none, .pure), (0x0024#32, none, .pure), (0x0026#32, none, .pure),
          (0x002a#32, none, .pure), (0x002e#32, none, .pure)],
         c0Mul2Trace (c0TblX 0) c0T0 c0RodataR2 0x0032#32 px ecdh4R2,
         [(0x0032#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
         [(0x0034#32, none, .pure), (0x0036#32, none, .pure), (0x0038#32, none, .pure)],
         feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 (c0TblX 0) 0x003c#32,
         [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
          (0x0044#32, none, .pure), (0x0048#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32,
         [(0x004a#32, none, .pure), (0x004c#32, none, .pure), (0x004e#32, none, .pure)],
         zeroWTrace 0x0d24#32 c0T2 0x0052#32 8,
         [(0x0052#32, none, .pure), (0x0054#32, none, .pure), (0x0056#32, none, .pure),
          (0x0058#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T2 c0T0 0x005a#32,
         [(0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x005e#32, none, .pure)],
         feDblTrace 0x0604 c0T1 c0T0,
         [(0x0060#32, none, .pure), (0x0062#32, none, .pure), (0x0064#32, none, .pure),
          (0x0066#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T1 c0T2 0x0068#32,
         [(0x0068#32, none, .pure), (0x006a#32, none, .pure), (0x006c#32, none, .pure)],
         feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x0070#32,
         [(0x0070#32, none, .pure), (0x0072#32, none, .pure)],
         evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
         [(0x0074#32, none, .pure), (0x0076#32, none, .pure)],
         pop8Trace 0x0430 2 c0T1 (w8OfNat s2.dVal),
         [(0x0078#32, none, .pure), (0x007a#32, none, .pure), (0x007c#32, none, .pure),
          (0x007e#32, none, .pure)],
         c0Mul2Trace c0A (c0TblX 0) c0T1 0x0082#32 s1.pxM s2.dVal,
         [(0x0082#32, none, .pure), (0x0084#32, none, .pure), (0x0086#32, none, .pure)],
         feDblTrace 0x0604 c0T1 c0A,
         [(0x0088#32, none, .pure), (0x008a#32, none, .pure), (0x008c#32, none, .pure),
          (0x008e#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T2 c0T1 0x0090#32,
         [(0x0090#32, none, .pure), (0x0092#32, none, .pure), (0x0094#32, none, .pure),
          (0x0096#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T1 c0A c0CurX 0x0098#32,
         [(0x0098#32, none, .pure), (0x009a#32, none, .pure), (0x009c#32, none, .pure),
          (0x009e#32, none, .pure)],
         c0Mul2Trace c0T1 c0T0 c0T1 0x00a2#32 s2.mm s2.dX,
         [(0x00a2#32, none, .pure), (0x00a4#32, none, .pure)],
         push8Trace 0x03e0 0 c0T1 (w8OfNat s2.pVal),
         [(0x00a6#32, none, .pure), (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)],
         copy8Trace 0x0480 0x0cfc c0CurX (c0TblX 1),
         [(0x00ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7 ].flatten) =
      ([(0x0000#32, none, .pure), (0x0004#32, none, .pure),
        (0x0008#32, none, .readClk),
        (0x000a#32, some (true, c0TstartAddr, 4), .pure),
        (0x000c#32, some (true, c0ShAddr, 4), .pure),
        (0x000e#32, none, .pure), (0x0010#32, none, .pure)] ++
       pop8Trace 0x0408 0 c0K (w8OfNat k) ++
       [(0x0012#32, none, .pure), (0x0014#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T0 (w8OfNat px) ++
       [(0x0016#32, none, .pure), (0x0018#32, none, .pure)] ++
       pop8Trace 0x0430 2 c0T1 (w8OfNat py) ++
       [(0x001a#32, none, .pure), (0x001c#32, none, .evSet 1#24),
        (0x001e#32, none, .pure), (0x0020#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T1 (w8OfNat py) ++
       [(0x0022#32, none, .pure), (0x0024#32, none, .pure), (0x0026#32, none, .pure),
        (0x002a#32, none, .pure), (0x002e#32, none, .pure)] ++
       c0Mul2Trace (c0TblX 0) c0T0 c0RodataR2 0x0032#32 px ecdh4R2 ++
       [(0x0032#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 0) ++
      (([(0x0034#32, none, .pure), (0x0036#32, none, .pure), (0x0038#32, none, .pure)] ++
        feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 (c0TblX 0) 0x003c#32 ++
        [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
         (0x0044#32, none, .pure), (0x0048#32, none, .pure)] ++
        feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32 ++
        [(0x004a#32, none, .pure), (0x004c#32, none, .pure), (0x004e#32, none, .pure)] ++
        zeroWTrace 0x0d24#32 c0T2 0x0052#32 8 ++
        [(0x0052#32, none, .pure), (0x0054#32, none, .pure), (0x0056#32, none, .pure),
         (0x0058#32, none, .pure)] ++
        feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T2 c0T0 0x005a#32 ++
        [(0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x005e#32, none, .pure)] ++
        feDblTrace 0x0604 c0T1 c0T0 ++
        [(0x0060#32, none, .pure), (0x0062#32, none, .pure), (0x0064#32, none, .pure),
         (0x0066#32, none, .pure)] ++
        feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T1 c0T2 0x0068#32 ++
        [(0x0068#32, none, .pure), (0x006a#32, none, .pure), (0x006c#32, none, .pure)] ++
        feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x0070#32 ++
        [(0x0070#32, none, .pure), (0x0072#32, none, .pure)] ++
        evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7)) ++
       ([(0x0074#32, none, .pure), (0x0076#32, none, .pure)] ++
        pop8Trace 0x0430 2 c0T1 (w8OfNat s2.dVal) ++
        [(0x0078#32, none, .pure), (0x007a#32, none, .pure), (0x007c#32, none, .pure),
         (0x007e#32, none, .pure)] ++
        c0Mul2Trace c0A (c0TblX 0) c0T1 0x0082#32 s1.pxM s2.dVal ++
        [(0x0082#32, none, .pure), (0x0084#32, none, .pure), (0x0086#32, none, .pure)] ++
        feDblTrace 0x0604 c0T1 c0A ++
        [(0x0088#32, none, .pure), (0x008a#32, none, .pure), (0x008c#32, none, .pure),
         (0x008e#32, none, .pure)] ++
        feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T2 c0T1 0x0090#32 ++
        [(0x0090#32, none, .pure), (0x0092#32, none, .pure), (0x0094#32, none, .pure),
         (0x0096#32, none, .pure)] ++
        feSubTrace 0x0544#32 0x04e8#32 c0T1 c0A c0CurX 0x0098#32 ++
        [(0x0098#32, none, .pure), (0x009a#32, none, .pure), (0x009c#32, none, .pure),
         (0x009e#32, none, .pure)] ++
        c0Mul2Trace c0T1 c0T0 c0T1 0x00a2#32 s2.mm s2.dX ++
        [(0x00a2#32, none, .pure), (0x00a4#32, none, .pure)] ++
        push8Trace 0x03e0 0 c0T1 (w8OfNat s2.pVal) ++
        [(0x00a6#32, none, .pure), (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)] ++
        copy8Trace 0x0480 0x0cfc c0CurX (c0TblX 1) ++
        [(0x00ac#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 7)) := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c0_stage1_exec k px py hk hpx hpy him hnt hnp hpc).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hk1, hpxm1⟩ => ?_)
  refine (c0_stage2_part1_exec s1 him1 hnt1 hnp1 hpc1 hsp1 hsh1 hpxm1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hmm2, hmm2_2, hag2⟩ => ?_)
  have hsh2 : im₂.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1) :=
    (hag2 888 (by decide +kernel) (by decide +kernel)).trans hsh1
  have hpxm2 : (imemReadFe8 im₂ (c0TblX 0)).val = s1.pxM := by
    rw [c0_readFe8_of_range (p := c0TblX 0) (by decide +kernel) (by decide +kernel)
      (fun j hj => hag2 ((c0TblX 0).toNat / 4 + j) (by change 896 + j < 1024; omega)
        (by change 888 ≤ 896 + j ∧ 896 + j < 984; omega)), hpxm1]
  refine (c0_stage2_part2_exec s1 him2 hnt2 hnp2 hpc2 hsp2 hsh2 hpxm2 hmm2 hmm2_2).conseq
    (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hx', ha', htx0', htx1',
      hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, hx', ha', htx0', htx1'⟩
  rw [c0_readFe8_of_range (p := c0K) (by decide +kernel) (by decide +kernel) (fun j hj =>
    (hag' (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
      (by change 960 ≤ 960 + j ∧ 960 + j < 968; omega)).trans
    (hag2 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
      (by change 888 ≤ 960 + j ∧ 960 + j < 984; omega))), hk1]


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
