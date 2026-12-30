/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0PreStages12

/-!
# Core 0 Precomputation Drivers — Stages 3–6 (`Ecdh4Bio.Core0PreDriver`)

Proves:
- `c0_stages3to4_exec`: `0x00ae..0x0148` (6× Stage 3 ZADDU + Stage 4 bank advance)
- `c0_stages5to6_exec`: `0x0148..0x01ae` (7× Stage 5 backward affine norm + Stage 6 Window 64 init)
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

private theorem c0_st13_parts :
    checkJalAt 0 0x00d6 .ra 798 2 = true ∧
    checkJalAt 0 0x00de .ra 2682 4 = true ∧
    checkJalAt 0 0x00e4 .ra 884 2 = true ∧
    checkJalAt 0 0x00e8 .ra 860 2 = true ∧
    checkJalAt 0 0x00f0 .ra 1108 2 = true ∧
    checkJalAt 0 0x00f4 .ra 768 2 = true ∧
    checkJalAt 0 0x00f8 .ra 804 2 = true ∧
    checkJalAt 0 0x0100 .ra 1092 2 = true ∧
    checkJalAt 0 0x0108 .ra 1084 2 = true ∧
    checkJalAt 0 0x0110 .ra 1076 2 = true ∧
    checkJalAt 0 0x0114 .ra 776 2 = true ∧
    checkJalAt 0 0x011c .ra 2620 4 = true ∧
    checkJalAt 0 0x0122 .ra 702 2 = true ∧
    checkJalAt 0 0x0128 .ra 856 2 = true ∧
    checkJalAt 0 0x0136 .ra 842 2 = true ∧
    checkJalAt 0 0x0138 .ra 812 2 = true ∧
    checkBranchAt 0 0x0142 2 .a0 .a1 (-144) 4 = true := by
  have h := c0_cert_st13
  simp only [c0Chk_st13, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

private theorem c0_st20_parts :
    decodeSLBlock4 0 0x0148 2 = some c0B_0148 ∧
    decodeSLBlock4 0 0x014c 1 = some c0B_014c ∧
    decodeSLBlock4 0 0x0150 1 = some c0B_0150 ∧
    decodeSLBlock4 0 0x0154 6 = some c0B_0154 ∧
    decodeSLBlock4 0 0x0166 1 = some c0B_0166 ∧
    decodeSLBlock4 0 0x016c 1 = some c0B_016c ∧
    decodeSLBlock4 0 0x0170 1 = some c0B_0170 ∧
    decodeSLBlock4 0 0x0174 3 = some c0B_0174 ∧
    decodeSLBlock4 0 0x017e 1 = some c0B_017e ∧
    decodeSLBlock4 0 0x0184 3 = some c0B_0184 ∧
    decodeSLBlock4 0 0x018e 7 = some c0B_018e ∧
    decodeSLBlock4 0 0x019e 6 = some c0B_019e := by
  have h := c0_cert_st20
  simp only [c0Chk_st20, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private theorem c0_st21_parts :
    checkJalAt 0 0x0146 .ra 798 2 = true ∧
    checkJalAt 0 0x014e .ra 778 2 = true ∧
    checkJalAt 0 0x0152 .ra 714 2 = true ∧
    checkJalAt 0 0x0162 .ra 2550 4 = true ∧
    checkJalAt 0 0x016a .ra 750 2 = true ∧
    checkJalAt 0 0x016e .ra 686 2 = true ∧
    checkJalAt 0 0x0172 .ra 682 2 = true ∧
    checkJalAt 0 0x017a .ra 2526 4 = true ∧
    checkJalAt 0 0x0180 .ra 608 2 = true ∧
    checkJalAt 0 0x0182 .ra 738 2 = true ∧
    checkBranchAt 0 0x018a 2 .x0 .a0 (-62) 4 = true ∧
    checkBranchAt 0 0x01aa 1 .a2 .x0 (-12) 2 = true ∧
    checkJalAt 0 0x01ac .ra 696 2 = true := by
  have h := c0_cert_st21
  simp only [c0Chk_st21, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-! ## 2. Closed Negative-`Int64` Helper Lemmas -/


/-! ## 2. Closed Negative-`Int64` Helper Lemmas -/

private theorem bv32_neg144_i64 :
    (0x0142#32 + BitVec.setWidth 32 (-144 : Int64).toBitVec) &&& ~~~1#32 = 0x00b2#32 := by
  decide +kernel
private theorem bv32_neg62_i64 :
    (0x018a#32 + BitVec.setWidth 32 (-62 : Int64).toBitVec) &&& ~~~1#32 = 0x014c#32 := by
  decide +kernel
private theorem bv32_neg12_i64 :
    (0x01aa#32 + BitVec.setWidth 32 (-12 : Int64).toBitVec) &&& ~~~1#32 = 0x019e#32 := by
  decide +kernel
private theorem bv32_neg1_i64 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel


/-! ## 4. Stage 3 (`ZADDU` × 6) & Stage 4 (`0x00ae..0x0148`) -/

private theorem c0_zaddu_part1_exec (b : Fin 3) (xIn aIn yIn qyIn zIn : Nat)
    (hxLt : xIn < 2 ^ 256) (haLt : aIn < 2 ^ 256) (hyLt : yIn < 2 ^ 256)
    (hqLt : qyIn < 2 ^ 256) (hzLt : zIn < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00b2#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hx : (imemReadFe8 im₀ c0CurX).val = xIn) (ha : (imemReadFe8 im₀ c0A).val = aIn) :
    let zs := mkZadduStep xIn aIn yIn qyIn zIn
    CoreObsIoExec 0
      ([(0x00b2#32, none, .pure), (0x00b4#32, none, .pure), (0x00b6#32, none, .pure),
        (0x00b8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T0 c0CurX c0A 0x00ba#32 ++
       [(0x00ba#32, none, .pure), (0x00bc#32, none, .pure), (0x00be#32, none, .pure)] ++
       feDblTrace 0x0604 c0T0 c0T0 ++
       [(0x00c0#32, none, .pure), (0x00c2#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T0 (w8OfNat zs.h2) ++
       [(0x00c4#32, none, .pure), (0x00c6#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0A (w8OfNat zs.aIn) ++
       [(0x00c8#32, none, .pure), (0x00ca#32, none, .pure), (0x00cc#32, none, .pure)] ++
       feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x00d0#32 ++
       [(0x00d0#32, none, .pure), (0x00d2#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (4#32 <<< bankSh b) ++
       [(0x00d4#32, none, .pure), (0x00d6#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T2 (w8OfNat zs.cVal) ++
       [(0x00d8#32, none, .pure), (0x00da#32, none, .pure), (0x00dc#32, none, .pure),
        (0x00de#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0CurX c0T2 0x00e2#32 zs.xIn zs.cVal ++
       [(0x00e2#32, none, .pure), (0x00e4#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (8#32 <<< bankSh b) ++
       [(0x00e6#32, none, .pure), (0x00e8#32, none, .pure)] ++
       pop8Trace 0x0444 3 c0T1 (w8OfNat zs.w2) ++
       [(0x00ea#32, none, .pure), (0x00ec#32, none, .pure), (0x00ee#32, none, .pure),
        (0x00f0#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T0 c0T1 0x00f2#32 ++
       [(0x00f2#32, none, .pure), (0x00f4#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T2 (w8OfNat zs.dVal))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x00f6#32 ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' c0T0).val = zs.w1 ∧ (imemReadFe8 im' c0T1).val = zs.w2 ∧
        (∀ w : Nat, w < 1024 → (888 ≤ w ∧ w < 984) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let zs := mkZadduStep xIn aIn yIn qyIn zIn
  have hzs := mkZadduStep_lt xIn aIn yIn qyIn zIn hxLt haLt hyLt hqLt hzLt
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x00b2#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S
    c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_00b2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00b2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide +kernel] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (c0_call_feSub c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (outPtr := c0T0) (xPtr := c0CurX) (yPtr := c0A) him rfl rfl rfl rfl rfl rfl rfl c0_stack_t0
    (by decide +kernel) c0_stack_curX c0_stack_a).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hh2, hag2⟩ => ?_)
  rw [hx, ha] at hh2
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x00ba#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S
    c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_00ba, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00ba, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (c0_call_feDbl c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (outPtr := c0T0) (xPtr :=
      c0T0) him2 rfl rfl rfl rfl rfl rfl c0_stack_t0
    (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩ (.inl rfl)).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hh2_4, hag4⟩ => ?_)
  rw [hh2] at hh2_4
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x00c0#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_st11_parts.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_00c0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00c0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  have hh2W : imemReadWords im₅ c0T0 8 = w8OfNat zs.h2 := by
    rw [← imemReadFe8_toList,
      fe8_eq_of_val_eq (hh2_4.trans (fe8OfNat_val zs.h2 hzs.2.2.2.2.2.1).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0T0) him4 rfl rfl rfl rfl rfl hh2W
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  subst him6Eq
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x00c4#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_00c4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00c4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide +kernel] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  have ha6 : (imemReadFe8 im₇ c0A).val = aIn := by
    rw [c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        ha]
  have haW : imemReadWords im₇ c0A 8 = w8OfNat zs.aIn := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (ha6.trans (fe8OfNat_val zs.aIn haLt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0A) him6 rfl rfl rfl rfl rfl haW
    ⟨c0_local_of_stack c0_stack_a.1, c0_stack_a.2⟩).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  subst him8Eq
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x00c8#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_00c8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00c8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  refine (c0_call_feSqr c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (outPtr := c0T2) (xPtr :=
      c0T0) him8 rfl rfl rfl rfl rfl rfl c0_stack_t2
    (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hc10, hag10⟩ => ?_)
  rw [hh2_4] at hc10
  let r10 := SRegs.ofCore c10
  have hc10' : r10.toCore 0x00d0#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 0 him10) (by simp [SLBlock4PreS, c0B_00d0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00d0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide +kernel] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10'.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  have hsh10 : im11.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag10 888 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel)),
      hag4 888 (by decide +kernel) (.inl (by decide +kernel)),
        hag2 888 (by decide +kernel) (.inl (by decide +kernel)), hsh]
  refine (c0_call_evWait c0_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) 4#32 b (c0_ev_nz 4#32 b (.inl rfl))
    him10 rfl rfl rfl (by exact hsp10) rfl hsh10).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12Eq, him12, hnt12, hnp12, hpc12, hsp12⟩ => ?_)
  subst him12Eq
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x00d4#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c0Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.1 r12 im12 []
    (coreImemLoaded_of_imemMatchesImage 0 him12) (by simp [SLBlock4PreS, c0B_00d4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00d4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec =
    c0T2 by decide +kernel] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13 him13
  have hcW : imemReadWords im13 c0T2 8 = w8OfNat zs.cVal := by
    rw [← imemReadFe8_toList,
      fe8_eq_of_val_eq (hc10.trans (fe8OfNat_val zs.cVal hzs.2.2.2.2.2.2.1).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_st13_parts.1 (by decide +kernel) (by decide +kernel)
    (ptr := c0T2) him12 rfl rfl rfl rfl rfl hcW
    ⟨c0_local_of_stack c0_stack_t2.1, c0_stack_t2.2⟩).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14Eq, him14, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  subst him14Eq
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x00d8#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hsp14' : r14.sp = c0Sp := hsp14
  have hb14 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.1 r14 im14 []
    (coreImemLoaded_of_imemMatchesImage 0 him14) (by simp [SLBlock4PreS, c0B_00d8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00d8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [hsp14', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15 him15
  have hx14 : (imemReadFe8 im15 c0CurX).val = xIn := by
    rw [c0_readFe8_of_two hag10 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
      (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hx]
  refine (c0_call_feMul2 c0_st13_parts.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T0) (aPtr := c0CurX) (bPtr := c0T2) him14 rfl rfl rfl rfl rfl rfl rfl hx14 hc10
    c0_stack_t0 (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩
    ⟨c0_local_of_stack c0_stack_t2.1,
      c0_stack_t2.2⟩ (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16, hnt16, hnp16, hpc16, hsp16, hw1_16, hag16⟩ => ?_)
  let r16 := SRegs.ofCore c16
  have hc16 : r16.toCore 0x00e2#32 = c16 := by rw [← hpc16]; exact SRegs.toCore_ofCore hnt16 hnp16
  have hb16 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.1 r16 im16 []
    (coreImemLoaded_of_imemMatchesImage 0 him16) (by simp [SLBlock4PreS, c0B_00e2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00e2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb16
  rw [show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide +kernel] at hb16
  refine (hb16.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc16.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c17 im17 ⟨hc17, him17⟩ => ?_)
  subst hc17 him17
  have hsh16 : im17.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) :=
    (hag16 888 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
      hsh10
  refine (c0_call_evWait c0_st13_parts.2.2.1 (by decide +kernel) (by decide +kernel)
    8#32 b (c0_ev_nz 8#32 b (.inr (.inl rfl))) him16 rfl rfl rfl (by exact hsp16) rfl hsh16).trans
    (coreObsIoExec_pointwise fun c18 im18 ⟨him18Eq, him18, hnt18, hnp18, hpc18, hsp18⟩ => ?_)
  subst him18Eq
  let r18 := SRegs.ofCore c18
  have hc18 : r18.toCore 0x00e6#32 = c18 := by rw [← hpc18]; exact SRegs.toCore_ofCore hnt18 hnp18
  have hsp18' : r18.sp = c0Sp := hsp18
  have hb18 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.1 r18 im18 []
    (coreImemLoaded_of_imemMatchesImage 0 him18) (by simp [SLBlock4PreS, c0B_00e6, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00e6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb18
  rw [hsp18', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec =
    c0T1 by decide +kernel] at hb18
  refine (hb18.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc18.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c19 im19 ⟨hc19, him19⟩ => ?_)
  subst hc19 him19
  refine (c0_call_pop8 c0_pop8_f3_cert c0_st13_parts.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (ptr := c0T1) (ws := w8OfNat zs.w2) him18 rfl rfl rfl rfl rfl (w8_len zs.w2) c0_stack_t1
    (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c20 im20 ⟨him20, hnt20, hnp20, hpc20, hsp20, hw2W, hag20⟩ => ?_)
  have hw2_20 : (imemReadFe8 im20 c0T1).val = zs.w2 :=
    c0_readFe8_of_words hw2W hzs.2.2.2.2.2.2.2.2.1
  have hw1_20 : (imemReadFe8 im20 c0T0).val = zs.w1 := by
    rw [c0_readFe8_of_agree hag20 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hw1_16]; rfl
  let r20 := SRegs.ofCore c20
  have hc20 : r20.toCore 0x00ea#32 = c20 := by rw [← hpc20]; exact SRegs.toCore_ofCore hnt20 hnp20
  have hsp20' : r20.sp = c0Sp := hsp20
  have hb20 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.1 r20 im20 []
    (coreImemLoaded_of_imemMatchesImage 0 him20) (by simp [SLBlock4PreS, c0B_00ea, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00ea, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb20
  rw [hsp20', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel] at hb20
  refine (hb20.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc20.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c21 im21 ⟨hc21, him21⟩ => ?_)
  subst hc21 him21
  refine (c0_call_feSub c0_st13_parts.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T2) (xPtr := c0T0) (yPtr := c0T1) him20 rfl rfl rfl rfl rfl rfl rfl c0_stack_t2
    (by decide +kernel) c0_stack_t0 c0_stack_t1).trans
    (coreObsIoExec_pointwise fun c22 im22 ⟨him22, hnt22, hnp22, hpc22, hsp22, hd22, hag22⟩ => ?_)
  rw [hw1_20, hw2_20] at hd22
  let r22 := SRegs.ofCore c22
  have hc22 : r22.toCore 0x00f2#32 = c22 := by rw [← hpc22]; exact SRegs.toCore_ofCore hnt22 hnp22
  have hsp22' : r22.sp = c0Sp := hsp22
  have hb22 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.1 r22 im22 []
    (coreImemLoaded_of_imemMatchesImage 0 him22) (by simp [SLBlock4PreS, c0B_00f2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00f2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb22
  rw [hsp22', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec =
    c0T2 by decide +kernel] at hb22
  refine (hb22.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc22.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c23 im23 ⟨hc23, him23⟩ => ?_)
  subst hc23 him23
  have hdW : imemReadWords im23 c0T2 8 = w8OfNat zs.dVal := by
    rw [← imemReadFe8_toList,
      fe8_eq_of_val_eq (hd22.trans (fe8OfNat_val zs.dVal hzs.2.2.2.2.2.2.2.2.2.1).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_st13_parts.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (ptr := c0T2) him22 rfl rfl rfl rfl rfl hdW
    ⟨c0_local_of_stack c0_stack_t2.1, c0_stack_t2.2⟩).conseq
    (fun _ _ h => h) fun c' im' ⟨himEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq
  refine ⟨him', hnt', hnp', hpc', hsp', ?_, ?_, fun w hw h => ?_⟩
  · rw [c0_readFe8_of_agree hag22 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hw1_20]
  · rw [c0_readFe8_of_agree hag22 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hw2_20]
  · have hT0 : c0T0.toNat / 4 = 984 := by decide +kernel
    have hT1 : c0T1.toNat / 4 = 992 := by decide +kernel
    have hT2 : c0T2.toNat / 4 = 1000 := by decide +kernel
    exact (hag22 w hw (by omega)).trans ((hag20 w hw (by omega)).trans
      ((hag16 w hw (by omega) (by omega)).trans ((hag10 w hw (by omega) (by omega)).trans
      ((hag4 w hw (by omega)).trans (hag2 w hw (by omega))))))

private theorem c0_zaddu_part2_exec (b : Fin 3) (idx : Nat) (hidx : 2 ≤ idx ∧ idx < 8)
    (xIn aIn yIn qyIn zIn : Nat)
    (hxLt : xIn < 2 ^ 256) (haLt : aIn < 2 ^ 256) (hyLt : yIn < 2 ^ 256)
    (hqLt : qyIn < 2 ^ 256) (hzLt : zIn < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00f6#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hiter : im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx)
    (hw1 : (imemReadFe8 im₀ c0T0).val = (mkZadduStep xIn aIn yIn qyIn zIn).w1)
    (hw2 : (imemReadFe8 im₀ c0T1).val = (mkZadduStep xIn aIn yIn qyIn zIn).w2) :
    let zs := mkZadduStep xIn aIn yIn qyIn zIn
    CoreObsIoExec 0
      ([(0x00f6#32, none, .pure), (0x00f8#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0Qx (w8OfNat zs.rp2) ++
       [(0x00fa#32, none, .pure), (0x00fc#32, none, .pure), (0x00fe#32, none, .pure),
        (0x0100#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0Qx c0T1 0x0102#32 ++
       [(0x0102#32, none, .pure), (0x0104#32, none, .pure), (0x0106#32, none, .pure),
        (0x0108#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0CurX c0T0 0x010a#32 ++
       [(0x010a#32, none, .pure), (0x010c#32, none, .pure), (0x010e#32, none, .pure),
        (0x0110#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x0112#32 ++
       [(0x0112#32, none, .pure), (0x0114#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0SavedX (w8OfNat zs.rp) ++
       [(0x0116#32, none, .pure), (0x0118#32, none, .pure), (0x011a#32, none, .pure),
        (0x011c#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0SavedX c0T2 0x0120#32 zs.rp zs.dW ++
       [(0x0120#32, none, .pure), (0x0122#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T0 (w8OfNat zs.uVal) ++
       [(0x0124#32, none, .pure), (0x0126#32, none, .pure), (0x0128#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0T1 c0A ++
       [(0x012a#32, some (false, c0IterAddr, 4), .pure), (0x012c#32, none, .pure),
        (0x012e#32, none, .pure), (0x0130#32, none, .pure),
        (0x0134#32, none, .pure), (0x0136#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0CurX (c0TblX idx) ++
       [(0x0138#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b) ++
       [(0x013a#32, some (false, c0IterAddr, 4), .pure), (0x013c#32, none, .pure),
        (0x013e#32, some (true, c0IterAddr, 4), .pure), (0x0140#32, none, .pure),
        (0x0142#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if idx + 1 < 8 then 0x00b2#32 else 0x0146#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (idx + 1) ∧
        (imemReadFe8 im' c0CurX).val = zs.x3 ∧ (imemReadFe8 im' c0A).val = zs.w2 ∧
        (imemReadFe8 im' (c0TblX idx)).val = zs.x3 ∧
        (∀ i < 8, i ≠ idx → (imemReadFe8 im' (c0TblX i)).val = (imemReadFe8 im₀ (c0TblX i)).val) ∧
        (imemReadFe8 im' c0K).val = (imemReadFe8 im₀ c0K).val) := by
  dsimp only
  let zs := mkZadduStep xIn aIn yIn qyIn zIn
  have hzs := mkZadduStep_lt xIn aIn yIn qyIn zIn hxLt haLt hyLt hqLt hzLt
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x00f6#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_00f6, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00f6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (480 : Int64).toBitVec = c0Qx by decide +kernel] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (c0_call_pop8 c0_pop8_f1_cert c0_st13_parts.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (ptr := c0Qx) (ws := w8OfNat zs.rp2) him rfl rfl rfl rfl rfl (w8_len zs.rp2) c0_stack_qx
    (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hrp2W, hag2⟩ => ?_)
  have hrp2_2 : (imemReadFe8 im₂ c0Qx).val = zs.rp2 :=
    c0_readFe8_of_words hrp2W hzs.2.2.2.2.2.2.2.2.2.2.2.1
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x00fa#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_00fa, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_00fa, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (480 : Int64).toBitVec = c0Qx by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (c0_call_feSub c0_st13_parts.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0CurX) (xPtr := c0Qx) (yPtr := c0T1) him2 rfl rfl rfl rfl rfl rfl rfl c0_stack_curX
    (by decide +kernel) c0_stack_qx c0_stack_t1).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hx4, hag4⟩ => ?_)
  have hw2_2 : (imemReadFe8 im₃ c0T1).val = zs.w2 := by
    rw [c0_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      hw2]
  rw [hrp2_2, hw2_2] at hx4
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0102#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_0102, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0102, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_feSub c0_st13_parts.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0CurX) (xPtr := c0CurX) (yPtr := c0T0) him4 rfl rfl rfl rfl rfl rfl rfl
    c0_stack_curX (by decide +kernel) c0_stack_curX c0_stack_t0).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hx3_6, hag6⟩ => ?_)
  have hw1_4 : (imemReadFe8 im₅ c0T0).val = zs.w1 := by
    rw [c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hw1]
  rw [hx4, hw1_4] at hx3_6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x010a#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_010a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_010a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  refine (c0_call_feSub c0_st13_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T2) (xPtr := c0T1) (yPtr := c0CurX) him6 rfl rfl rfl rfl rfl rfl rfl c0_stack_t2
    (by decide +kernel) c0_stack_t1 c0_stack_curX).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hdw8, hag8⟩ => ?_)
  have hw2_6 : (imemReadFe8 im₇ c0T1).val = zs.w2 := by
    rw [c0_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
        hw2_2]
  rw [hw2_6, hx3_6] at hdw8
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x0112#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_0112, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0112, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (512 : Int64).toBitVec =
    c0SavedX by decide +kernel] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  refine (c0_call_pop8 c0_pop8_f1_cert c0_st13_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (ptr := c0SavedX) (ws := w8OfNat zs.rp) him8 rfl rfl rfl rfl rfl (w8_len zs.rp)
    c0_stack_savedX (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hrpW, hag10⟩ => ?_)
  have hrp10 : (imemReadFe8 im10 c0SavedX).val = zs.rp :=
    c0_readFe8_of_words hrpW hzs.2.2.2.2.2.2.2.2.2.2.1
  have hdw10 : (imemReadFe8 im10 c0T2).val = zs.dW := by
    rw [c0_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hdw8]; rfl
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0116#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c0Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r10 im10 [] (coreImemLoaded_of_imemMatchesImage 0 him10)
    (by simp [SLBlock4PreS, c0B_0116, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0116, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (512 : Int64).toBitVec = c0SavedX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (448 : Int64).toBitVec = c0T2 by decide +kernel] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  refine (c0_call_feMul2 c0_st13_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (outPtr := c0T0) (aPtr := c0SavedX) (bPtr := c0T2) him10 rfl rfl rfl rfl rfl rfl rfl hrp10 hdw10
    c0_stack_t0 (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_savedX.1, c0_stack_savedX.2⟩
    ⟨c0_local_of_stack c0_stack_t2.1,
      c0_stack_t2.2⟩ (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hu12, hag12⟩ => ?_)
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x0120#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c0Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r12 im12 [] (coreImemLoaded_of_imemMatchesImage 0 him12)
    (by simp [SLBlock4PreS, c0B_0120, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0120, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec =
    c0T0 by decide +kernel] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13 him13
  have huW : imemReadWords im13 c0T0 8 = w8OfNat zs.uVal := by
    rw [← imemReadFe8_toList,
      fe8_eq_of_val_eq (hu12.trans (fe8OfNat_val zs.uVal hzs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f0_cert c0_st13_parts.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0T0) him12 rfl rfl rfl rfl rfl huW
    ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14Eq, him14, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  subst him14Eq
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x0124#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hsp14' : r14.sp = c0Sp := hsp14
  have hb14 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r14 im14 [] (coreImemLoaded_of_imemMatchesImage 0 him14)
    (by simp [SLBlock4PreS, c0B_0124, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0124, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [hsp14', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c0A by decide +kernel] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15 him15
  refine (c0_call_copy8 c0_st13_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (src := c0T1) (dst := c0A) him14 rfl rfl rfl rfl rfl rfl
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩
    c0_stack_a (by decide +kernel) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16, hnt16, hnp16, hpc16, hsp16, ha16, hag16⟩ => ?_)
  have hw2_14 : (imemReadFe8 im15 c0T1).val = zs.w2 := by
    rw [c0_readFe8_of_two hag12 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
      (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hw2_6]
  rw [hw2_14] at ha16
  have hA : c0A.toNat / 4 = 976 := by decide +kernel
  have hT0 : c0T0.toNat / 4 = 984 := by decide +kernel
  have hSavedX : c0SavedX.toNat / 4 = 1016 := by decide +kernel
  have hT2 : c0T2.toNat / 4 = 1000 := by decide +kernel
  have hCurX : c0CurX.toNat / 4 = 968 := by decide +kernel
  have hQx : c0Qx.toNat / 4 = 1008 := by decide +kernel
  have hag0_16 : ∀ w : Nat, w < 1024 → (888 ≤ w ∧ w < 968) →
      im16.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag16 w hw (by omega)).trans ((hag12 w hw (by omega) (by omega)).trans
      ((hag10 w hw (by omega)).trans ((hag8 w hw (by omega)).trans ((hag6 w hw (by omega)).trans
      ((hag4 w hw (by omega)).trans (hag2 w hw (by omega)))))))
  have hiter16 : im16.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx :=
    (hag0_16 890 (by decide +kernel) (by decide +kernel)).trans hiter
  let r16 := SRegs.ofCore c16
  have hc16 : r16.toCore 0x012a#32 = c16 := by rw [← hpc16]; exact SRegs.toCore_ofCore hnt16 hnp16
  have hsp16' : r16.sp = c0Sp := hsp16
  have hb16 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r16 im16 [] (coreImemLoaded_of_imemMatchesImage 0 him16) (by
      simp only [SLBlock4PreS, c0B_012a, Mini4PreS, SRegs.get, hsp16', isLocalWordAddr]
      decide +kernel)).1
  have hptr := c0_tblX_ptr_calc hidx.2
  dsimp only [evalSLBlock4S, c0B_012a, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb16
  rw [hsp16', show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel,
    hiter16, hptr,
      show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel] at hb16
  refine (hb16.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc16.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c17 im17 ⟨hc17, him17⟩ => ?_)
  subst hc17 him17
  have hstkI := c0_stack_tblX hidx.2
  have hloI : 868 ≤ (c0TblX idx).toNat / 4 := by have := c0_tblX_toNat hidx.2; omega
  refine (c0_call_copy8 c0_st13_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (src := c0CurX) (dst := c0TblX idx) him16 rfl rfl rfl rfl rfl rfl
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩
    hstkI hloI (.inr (by have := c0_tblX_toNat hidx.2; change _ ≤ 968; omega))).trans
    (coreObsIoExec_pointwise fun c18 im18 ⟨him18, hnt18, hnp18, hpc18, hsp18, htx18, hag18⟩ => ?_)
  have hx16 : (imemReadFe8 im17 c0CurX).val = zs.x3 := by
    rw [c0_readFe8_of_agree hag16 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)),
      c0_readFe8_of_two hag12 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hx3_6]; rfl
  rw [hx16] at htx18
  have hsh18 : im18.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag18 888 (by decide +kernel) (.inl (by have := c0_tblX_toNat hidx.2; omega)),
      hag0_16 888 (by decide +kernel) (by decide +kernel), hsh]
  refine (c0_call_evAdv c0_st13_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) b
    him18 hnt18 hnp18 hpc18 hsp18 hsh18).trans
    (coreObsIoExec_pointwise fun c19 im19 ⟨him19, hnt19, hnp19, hpc19, hsp19, hsh19, hag19⟩ => ?_)
  have hiter19 : im19.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx := by
    rw [hag19 890 (by decide +kernel) (.inr (by decide +kernel)),
      hag18 890 (by decide +kernel) (.inl (by have := c0_tblX_toNat hidx.2; omega)), hiter16]
  let r19 := SRegs.ofCore c19
  have hc19 : r19.toCore 0x013a#32 = c19 := by rw [← hpc19]; exact SRegs.toCore_ofCore hnt19 hnp19
  have hsp19' : r19.sp = c0Sp := hsp19
  have hinc : BitVec.ofNat 32 idx + BitVec.setWidth 32 (1 : Int64).toBitVec =
      BitVec.ofNat 32 (idx + 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.setWidth 32 (1 : Int64).toBitVec).toNat = 1 := by decide +kernel
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]; omega
  have hb19 := (coreObsIoExec_of_slBlock4S c0_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r19 im19 [] (coreImemLoaded_of_imemMatchesImage 0 him19) (by
      simp only [SLBlock4PreS, c0B_013a, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp19',
        isLocalWordAddr, isCoreStackAddr, coreStackBase]
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c0B_013a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb19
  rw [hsp19', show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel,
    hiter19, hinc,
      show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide +kernel] at hb19
  refine (hb19.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc19.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c20 im20 ⟨hc20, him20⟩ => ?_)
  subst hc20 him20
  let im20 := im19.writeWord (BitVec.ofNat 10 890) (BitVec.ofNat 32 (idx + 1))
  have hag20 := c0_writeWord_agree im19 890 (BitVec.ofNat 32 (idx + 1)) (by decide +kernel)
  have him20' : ImemMatchesImage im20 (imgOfCore 0) :=
    c0_imem_preserve him19 hag20 (by decide +kernel)
  have hpost :
      ImemMatchesImage im20 (imgOfCore 0) ∧
      im20.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
      im20.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (idx + 1) ∧
      (imemReadFe8 im20 c0CurX).val = zs.x3 ∧ (imemReadFe8 im20 c0A).val = zs.w2 ∧
      (imemReadFe8 im20 (c0TblX idx)).val = zs.x3 ∧
      (∀ i < 8, i ≠ idx → (imemReadFe8 im20 (c0TblX i)).val = (imemReadFe8 im₁ (c0TblX i)).val) ∧
      (imemReadFe8 im20 c0K).val = (imemReadFe8 im₁ c0K).val := by
    refine ⟨him20', (hag20 888 (by decide +kernel) (.inl (by decide +kernel))).trans hsh19,
      WordMem.readWord_writeWord_same .., ?_, ?_, ?_, ?_, ?_⟩
    · rw [c0_readFe8_of_agree hag20 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)),
        c0_readFe8_of_agree hag19 (by decide +kernel) (by decide +kernel)
          (.inr (by decide +kernel)),
        c0_readFe8_of_agree hag18 (by decide +kernel) (by decide +kernel)
          (.inr (by have := c0_tblX_toNat hidx.2; change _ ≤ 968; omega)), hx16]
    · rw [c0_readFe8_of_agree hag20 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)),
        c0_readFe8_of_agree hag19 (by decide +kernel) (by decide +kernel)
          (.inr (by decide +kernel)),
        c0_readFe8_of_agree hag18 (by decide +kernel) (by decide +kernel)
          (.inr (by have := c0_tblX_toNat hidx.2; change _ ≤ 976; omega)), ha16]
    · rw [c0_readFe8_of_agree hag20 hstkI.1.2.2 hstkI.2
          (.inr (by have := c0_tblX_toNat hidx.2; omega)),
        c0_readFe8_of_agree hag19 hstkI.1.2.2 hstkI.2
          (.inr (by have := c0_tblX_toNat hidx.2; omega)), htx18]
    · intro i hi hne
      have hiT := c0_tblX_toNat hi
      have hdisj := c0_tblX_ne_disj hi hidx.2 hne
      rw [c0_readFe8_of_agree hag20 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2 (.inr (by omega)),
        c0_readFe8_of_agree hag19 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2 (.inr (by omega)),
        c0_readFe8_of_agree hag18 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2 hdisj,
        c0_readFe8_of_range (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
          (fun j hj => hag0_16 ((c0TblX i).toNat / 4 + j) (by omega) (by omega))]
    · exact c0_readFe8_of_range (p := c0K) (by decide +kernel) (by decide +kernel) (fun j hj =>
        (hag20 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (.inr (by change 891 ≤ 960 + j; omega))).trans
        ((hag19 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (.inr (by change 889 ≤ 960 + j; omega))).trans
        ((hag18 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (.inr (by have := c0_tblX_toNat hidx.2; change _ ≤ 960 + j; omega))).trans
        (hag0_16 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (by change 888 ≤ 960 + j ∧ 960 + j < 968; omega)))))
  by_cases hlt : idx + 1 < 8
  · have htk : evalBrCond 2 (BitVec.ofNat 32 (idx + 1)) 8#32 = true := by
      have hcases : idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hbr := branchS_exec c0_st13_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      { r19 with sp := c0Sp, a0 := BitVec.ofNat 32 (idx + 1), a1 := 8#32 } im20
      (coreImemLoaded_of_imemMatchesImage 0 him20') (taken := true) (nextPc := 0x00b2)
      htk bv32_neg144_i64
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    simp only [hlt, ↓reduceIte]
    exact ⟨hpost.1, rfl, rfl, rfl, rfl, hpost.2⟩
  · have h7 : idx = 7 := by omega
    subst h7
    have hbr := branchS_exec c0_st13_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      { r19 with sp := c0Sp, a0 := BitVec.ofNat 32 8, a1 := 8#32 } im20
      (coreImemLoaded_of_imemMatchesImage 0 him20') (taken := false) (nextPc := 0x0146)
      (by dsimp only [SRegs.get]; decide +kernel) (by decide +kernel)
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨hpost.1, rfl, rfl, rfl, rfl, hpost.2⟩

private theorem c0_zaddu_iter_exec (b : Fin 3) (idx : Nat) (hidx : 2 ≤ idx ∧ idx < 8)
    (xIn aIn yIn qyIn zIn : Nat)
    (hxLt : xIn < 2 ^ 256) (haLt : aIn < 2 ^ 256) (hyLt : yIn < 2 ^ 256)
    (hqLt : qyIn < 2 ^ 256) (hzLt : zIn < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00b2#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hiter : im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx)
    (hx : (imemReadFe8 im₀ c0CurX).val = xIn) (ha : (imemReadFe8 im₀ c0A).val = aIn) :
    let zs := mkZadduStep xIn aIn yIn qyIn zIn
    CoreObsIoExec 0 (c0ZadduIterTrace b idx zs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if idx + 1 < 8 then 0x00b2#32 else 0x0146#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (idx + 1) ∧
        (imemReadFe8 im' c0CurX).val = zs.x3 ∧ (imemReadFe8 im' c0A).val = zs.w2 ∧
        (imemReadFe8 im' (c0TblX idx)).val = zs.x3 ∧
        (∀ i < 8, i ≠ idx → (imemReadFe8 im' (c0TblX i)).val = (imemReadFe8 im₀ (c0TblX i)).val) ∧
        (imemReadFe8 im' c0K).val = (imemReadFe8 im₀ c0K).val) := by
  dsimp only
  let zs := mkZadduStep xIn aIn yIn qyIn zIn
  have htr : c0ZadduIterTrace b idx zs =
      ([(0x00b2#32, none, .pure), (0x00b4#32, none, .pure), (0x00b6#32, none, .pure),
        (0x00b8#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T0 c0CurX c0A 0x00ba#32 ++
       [(0x00ba#32, none, .pure), (0x00bc#32, none, .pure), (0x00be#32, none, .pure)] ++
       feDblTrace 0x0604 c0T0 c0T0 ++
       [(0x00c0#32, none, .pure), (0x00c2#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T0 (w8OfNat zs.h2) ++
       [(0x00c4#32, none, .pure), (0x00c6#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0A (w8OfNat zs.aIn) ++
       [(0x00c8#32, none, .pure), (0x00ca#32, none, .pure), (0x00cc#32, none, .pure)] ++
       feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x00d0#32 ++
       [(0x00d0#32, none, .pure), (0x00d2#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (4#32 <<< bankSh b) ++
       [(0x00d4#32, none, .pure), (0x00d6#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T2 (w8OfNat zs.cVal) ++
       [(0x00d8#32, none, .pure), (0x00da#32, none, .pure), (0x00dc#32, none, .pure),
        (0x00de#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0CurX c0T2 0x00e2#32 zs.xIn zs.cVal ++
       [(0x00e2#32, none, .pure), (0x00e4#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (8#32 <<< bankSh b) ++
       [(0x00e6#32, none, .pure), (0x00e8#32, none, .pure)] ++
       pop8Trace 0x0444 3 c0T1 (w8OfNat zs.w2) ++
       [(0x00ea#32, none, .pure), (0x00ec#32, none, .pure), (0x00ee#32, none, .pure),
        (0x00f0#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T0 c0T1 0x00f2#32 ++
       [(0x00f2#32, none, .pure), (0x00f4#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0T2 (w8OfNat zs.dVal)) ++
      ([(0x00f6#32, none, .pure), (0x00f8#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0Qx (w8OfNat zs.rp2) ++
       [(0x00fa#32, none, .pure), (0x00fc#32, none, .pure), (0x00fe#32, none, .pure),
        (0x0100#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0Qx c0T1 0x0102#32 ++
       [(0x0102#32, none, .pure), (0x0104#32, none, .pure), (0x0106#32, none, .pure),
        (0x0108#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0CurX c0CurX c0T0 0x010a#32 ++
       [(0x010a#32, none, .pure), (0x010c#32, none, .pure), (0x010e#32, none, .pure),
        (0x0110#32, none, .pure)] ++
       feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x0112#32 ++
       [(0x0112#32, none, .pure), (0x0114#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0SavedX (w8OfNat zs.rp) ++
       [(0x0116#32, none, .pure), (0x0118#32, none, .pure), (0x011a#32, none, .pure),
        (0x011c#32, none, .pure)] ++
       c0Mul2Trace c0T0 c0SavedX c0T2 0x0120#32 zs.rp zs.dW ++
       [(0x0120#32, none, .pure), (0x0122#32, none, .pure)] ++
       push8Trace 0x03e0 0 c0T0 (w8OfNat zs.uVal) ++
       [(0x0124#32, none, .pure), (0x0126#32, none, .pure), (0x0128#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0T1 c0A ++
       [(0x012a#32, some (false, c0IterAddr, 4), .pure), (0x012c#32, none, .pure),
        (0x012e#32, none, .pure), (0x0130#32, none, .pure),
        (0x0134#32, none, .pure), (0x0136#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0CurX (c0TblX idx) ++
       [(0x0138#32, none, .pure)] ++
       evAdvWaitATrace 0x0464 c0ShAddr (bankSh b) ++
       [(0x013a#32, some (false, c0IterAddr, 4), .pure), (0x013c#32, none, .pure),
        (0x013e#32, some (true, c0IterAddr, 4), .pure), (0x0140#32, none, .pure),
        (0x0142#32, none, .pure)]) := by
    unfold c0ZadduIterTrace
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c0_zaddu_part1_exec b xIn aIn yIn qyIn zIn hxLt haLt hyLt hqLt hzLt
    him hnt hnp hpc hsp hsh hx ha).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hw1_1, hw2_1, hag1⟩ => ?_)
  have hsh1 : im₁.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 888 (by decide +kernel) (by decide +kernel)).trans hsh
  have hiter1 : im₁.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx :=
    (hag1 890 (by decide +kernel) (by decide +kernel)).trans hiter
  refine (c0_zaddu_part2_exec b idx hidx xIn aIn yIn qyIn zIn hxLt haLt hyLt hqLt hzLt
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hiter1 hw1_1 hw2_1).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hiter', hx', ha', htx', hoth', hk'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', hiter', hx', ha', htx', ?_, ?_⟩
  · intro i hi hne
    rw [hoth' i hi hne]
    exact c0_readFe8_of_range (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
      (fun j hj => hag1 ((c0TblX i).toNat / 4 + j) (by have := c0_tblX_toNat hi; omega)
        (by have := c0_tblX_toNat hi; omega))
  · rw [hk']
    exact c0_readFe8_of_range (p := c0K) (by decide +kernel) (by decide +kernel)
      (fun j hj => hag1 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
        (by change 888 ≤ 960 + j ∧ 960 + j < 984; omega))

private theorem c0_nat_iterate_succ (f : Fin 3 → Fin 3) (n : Nat) (b : Fin 3) :
    Nat.iterate f n (f b) = Nat.iterate f (n + 1) b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change f (Nat.iterate f k (f b)) = f (Nat.iterate f (k + 1) b)
    exact congrArg f ih

private noncomputable def c0ZadduLoopTrace (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) :
    Nat → Nat → Fin 3 → List CoreStepSpec
  | 0, _, _ => []
  | rem + 1, d, b =>
    c0ZadduIterTrace b (d + 2) (zadduStepAt s1 s2 d) ++
      c0ZadduLoopTrace s1 s2 rem (d + 1) (nextBank3 b)

private theorem c0_zaddu_loop_exec (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2)
    (hs1 : s1.pxM < 2 ^ 256 ∧ s1.pyM < 2 ^ 256 ∧ s1.y2M < 2 ^ 256 ∧ s1.tblY0 < 2 ^ 256)
    (hs2 : s2.x1p < 2 ^ 256 ∧ s2.y1p < 2 ^ 256 ∧ s2.x2Out < 2 ^ 256 ∧ s2.y2p < 2 ^ 256) :
    ∀ (rem d : Nat) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      d + rem = 6 →
      ImemMatchesImage im₀ (imgOfCore 0) →
      c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = (if rem = 0 then 0x0146#32 else 0x00b2#32) →
      c₀.regs.get .sp = c0Sp →
      im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (d + 2) →
      (imemReadFe8 im₀ c0CurX).val = (ecdh4FwdRun s1 s2 d).xCur →
      (imemReadFe8 im₀ c0A).val = (ecdh4FwdRun s1 s2 d).aCur →
      (∀ i < d + 2, (imemReadFe8 im₀ (c0TblX i)).val = (ecdh4FwdRun s1 s2 d).tblX i) →
      CoreObsIoExec 0 (c0ZadduLoopTrace s1 s2 rem d b)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x0146#32 ∧ c'.regs.get .sp = c0Sp ∧
          im'.readWord (BitVec.ofNat 10 888) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)) ∧
          (∀ i < 8, (imemReadFe8 im' (c0TblX i)).val = (ecdh4FwdRun s1 s2 6).tblX i) ∧
          (imemReadFe8 im' c0K).val = (imemReadFe8 im₀ c0K).val)
  | 0, d, b, c₀, im₀, hsum, him, hnt, hnp, hpc, hsp, hsh, _, _, _, htbl => by
    have hd6 : d = 6 := by omega
    subst hd6
    exact CoreObsIoExec.nil fun c' im' ⟨hc', him'⟩ => by
      subst hc' him'
      exact ⟨him, hnt, hnp, hpc, hsp, hsh, htbl, rfl⟩
  | rem + 1, d, b, c₀, im₀, hsum, him, hnt, hnp, hpc, hsp, hsh, hiter, hx, ha, htbl => by
    have hlt := ecdh4FwdRun_lt s1 s2 hs1 hs2 d
    let st := ecdh4FwdRun s1 s2 d
    dsimp only [c0ZadduLoopTrace]
    refine (c0_zaddu_iter_exec b (d + 2) (by omega) st.xCur st.aCur st.yCur st.qyCur st.zCur
      hlt.1 hlt.2.1 hlt.2.2.1 hlt.2.2.2.1 hlt.2.2.2.2.1
      him hnt hnp hpc hsp hsh hiter hx ha).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hiter1,
        hx1, ha1, htx1, hoth1, hk1⟩ => ?_)
    have hpc1' : c₁.pc = (if rem = 0 then 0x0146#32 else 0x00b2#32) := by
      rw [hpc1]
      by_cases hr : rem = 0 <;> simp [hr, show d + 2 + 1 < 8 ↔ rem ≠ 0 by omega]
    have htbl1 : ∀ i < d + 1 + 2,
        (imemReadFe8 im₁ (c0TblX i)).val = (ecdh4FwdRun s1 s2 (d + 1)).tblX i := by
      intro i hi
      change (imemReadFe8 im₁ (c0TblX i)).val =
        if i = d + 2 then (mkZadduStep st.xCur st.aCur st.yCur st.qyCur st.zCur).x3 else st.tblX i
      by_cases heq : i = d + 2
      · subst heq; simp [htx1]
      · simp only [heq, ↓reduceIte]
        rw [hoth1 i (by omega) heq, htbl i (by omega)]
    have hiter1' : im₁.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (d + 1 + 2) := by
      simpa [show d + 2 + 1 = d + 1 + 2 by omega] using hiter1
    refine (c0_zaddu_loop_exec s1 s2 hs1 hs2 rem (d + 1) (nextBank3 b) (by omega)
      him1 hnt1 hnp1 hpc1' hsp1 hsh1 hiter1' hx1 ha1 htbl1).conseq (fun _ _ h => h)
      fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', htbl', hk'⟩ => ?_
    have hiterN : Nat.iterate nextBank3 rem (nextBank3 b) =
        Nat.iterate nextBank3 (rem + 1) b := c0_nat_iterate_succ nextBank3 rem b
    rw [hiterN] at hsh'
    exact ⟨him', hnt', hnp', hpc', hsp', hsh', htbl', hk'.trans hk1⟩

/-- **Core 0 Stages 3–4 (`0x00ae..0x0148`)**: executes 6 `ZADDU` iterations (`2..7`) + Stage 4
bank advance (`evAdvWaitA` bank `2 -> 0`), exiting at `0x0148` with `c0TblX 0..7 = fwd6.tblX`. -/
theorem c0_stages3to4_exec (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) (k : Nat)
    (hs1 : s1.pxM < 2 ^ 256 ∧ s1.pyM < 2 ^ 256 ∧ s1.y2M < 2 ^ 256 ∧ s1.tblY0 < 2 ^ 256)
    (hs2 : s2.x1p < 2 ^ 256 ∧ s2.y1p < 2 ^ 256 ∧ s2.x2Out < 2 ^ 256 ∧ s2.y2p < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00ae#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 2))
    (hk : (imemReadFe8 im₀ c0K).val = k)
    (hx : (imemReadFe8 im₀ c0CurX).val = s2.x2Out) (ha : (imemReadFe8 im₀ c0A).val = s2.x1p)
    (htx0 : (imemReadFe8 im₀ (c0TblX 0)).val = s1.pxM)
    (htx1 : (imemReadFe8 im₀ (c0TblX 1)).val = s2.x2Out) :
    CoreObsIoExec 0
      ([(0x00ae#32, none, .pure), (0x00b0#32, some (true, c0IterAddr, 4), .pure)] ++
       c0ZadduIterTrace 2 2 (zadduStepAt s1 s2 0) ++
       c0ZadduIterTrace 0 3 (zadduStepAt s1 s2 1) ++
       c0ZadduIterTrace 1 4 (zadduStepAt s1 s2 2) ++
       c0ZadduIterTrace 2 5 (zadduStepAt s1 s2 3) ++
       c0ZadduIterTrace 0 6 (zadduStepAt s1 s2 4) ++
       c0ZadduIterTrace 1 7 (zadduStepAt s1 s2 5) ++
       [(0x0146#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 14)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0148#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 0) ∧
        (imemReadFe8 im' c0K).val = k ∧
        (∀ i < 8, (imemReadFe8 im' (c0TblX i)).val = (ecdh4FwdRun s1 s2 6).tblX i)) := by
  have htr :
      [(0x00ae#32, none, .pure), (0x00b0#32, some (true, c0IterAddr, 4), .pure)] ++
      c0ZadduIterTrace 2 2 (zadduStepAt s1 s2 0) ++
      c0ZadduIterTrace 0 3 (zadduStepAt s1 s2 1) ++
      c0ZadduIterTrace 1 4 (zadduStepAt s1 s2 2) ++
      c0ZadduIterTrace 2 5 (zadduStepAt s1 s2 3) ++
      c0ZadduIterTrace 0 6 (zadduStepAt s1 s2 4) ++
      c0ZadduIterTrace 1 7 (zadduStepAt s1 s2 5) ++
      [(0x0146#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 14 =
      [(0x00ae#32, none, .pure), (0x00b0#32, some (true, c0IterAddr, 4), .pure)] ++
      (c0ZadduLoopTrace s1 s2 6 0 2 ++
       ((0x0146#32, none, .pure) :: evAdvWaitATrace 0x0464 c0ShAddr 14)) := by
    have hloop : ∀ (t0 t1 t2 t3 t4 t5 : List CoreStepSpec),
        t0 ++ (t1 ++ (t2 ++ (t3 ++ (t4 ++ (t5 ++ []))))) =
        t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 := by
      intros; simp only [List.append_nil, List.append_assoc]
    change _ = [(0x00ae#32, none, .pure), (0x00b0#32, some (true, c0IterAddr, 4), .pure)] ++
      ((c0ZadduIterTrace 2 2 (zadduStepAt s1 s2 0) ++
        (c0ZadduIterTrace 0 3 (zadduStepAt s1 s2 1) ++
         (c0ZadduIterTrace 1 4 (zadduStepAt s1 s2 2) ++
          (c0ZadduIterTrace 2 5 (zadduStepAt s1 s2 3) ++
           (c0ZadduIterTrace 0 6 (zadduStepAt s1 s2 4) ++
            (c0ZadduIterTrace 1 7 (zadduStepAt s1 s2 5) ++ [])))))) ++
       ((0x0146#32, none, .pure) :: evAdvWaitATrace 0x0464 c0ShAddr 14))
    rw [hloop]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [htr]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x00ae#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S
    c0_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_00ae, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp0,
        isCoreStackAddr, coreStackBase]
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c0B_00ae, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show 0#32 + BitVec.setWidth 32 (2 : Int64).toBitVec = 2#32 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 890) 2#32
  have hag1 := c0_writeWord_agree im₀ 890 2#32 (by decide +kernel)
  have him1 : ImemMatchesImage im1 (imgOfCore 0) := c0_imem_preserve him hag1 (by decide +kernel)
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1 him1Eq
  have hsh1 : im1.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 2) :=
    (hag1 888 (by decide +kernel) (.inl (by decide +kernel))).trans hsh
  have hiter1 : im1.readWord (BitVec.ofNat 10 890) = 2#32 := WordMem.readWord_writeWord_same ..
  have hx1 : (imemReadFe8 im1 c0CurX).val = (ecdh4FwdRun s1 s2 0).xCur := by
    rw [c0_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hx]; rfl
  have ha1 : (imemReadFe8 im1 c0A).val = (ecdh4FwdRun s1 s2 0).aCur := by
    rw [c0_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      ha]; rfl
  have htbl1 : ∀ i < 2, (imemReadFe8 im1 (c0TblX i)).val = (ecdh4FwdRun s1 s2 0).tblX i := by
    intro i hi
    rw [c0_readFe8_of_agree hag1 (c0_stack_tblX (by omega)).1.2.2 (c0_stack_tblX (by omega)).2
      (.inr (by have := c0_tblX_toNat (by omega : i < 8); omega))]
    match i, hi with
    | 0, _ => exact htx0
    | 1, _ => exact htx1
  refine (c0_zaddu_loop_exec s1 s2 hs1 hs2 6 0 2 rfl him1 rfl rfl rfl rfl hsh1 hiter1
    hx1 ha1 htbl1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, htbl2, hk2⟩ => ?_)
  have hb6 : Nat.iterate nextBank3 6 2 = 2 := rfl
  rw [hb6] at hsh2
  refine (c0_call_evAdv c0_st21_parts.1 (by decide +kernel) (by decide +kernel) 2
    him2 hnt2 hnp2 hpc2 hsp2 hsh2).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, fun i hi => ?_⟩
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hk2,
      c0_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
        hk]
  · rw [c0_readFe8_of_agree hag' (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
      (.inr (by have := c0_tblX_toNat hi; omega)), htbl2 i hi]

/-! ## 5. Stage 5 (Backward Affine Norm × 7) & Stage 6 (Window 64 Init) (`0x0148..0x01ae`) -/

private theorem c0_blk_0184_gen (imm1 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 0 0x0184 3 = some
      [(0x0184, .lw .a0 .sp 8, 2), (0x0186, .imm .addi .a0 .a0 imm1, 2),
       (0x0188, .sw .a0 .sp 8, 2)])
    (idx : Nat) (hidx : 1 ≤ idx ∧ idx < 8) {c17 : BioCoreState} {im17 : Imem}
    (him17 : ImemMatchesImage im17 (imgOfCore 0)) (hnt17 : c17.trapped = false)
    (hnp17 : c17.pendingWb = none) (hpc17 : c17.pc = 0x0184#32) (hsp17 : c17.regs.get .sp = c0Sp)
    (hiter17 : im17.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx) :
    CoreObsIoExec 0
      [(0x0184#32, some (false, c0IterAddr, 4), .pure), (0x0186#32, none, .pure),
       (0x0188#32, some (true, c0IterAddr, 4), .pure)]
      (fun c im => c = c17 ∧ im = im17)
      (fun c' im' =>
        ∃ r18 : SRegs, c' = r18.toCore 0x018a#32 ∧ r18.sp = c0Sp ∧
          r18.a0 = BitVec.ofNat 32 (idx - 1) ∧
          im' = im17.writeWord (BitVec.ofNat 10 890) (BitVec.ofNat 32 (idx - 1))) := by
  obtain ⟨r17, hr17⟩ : ∃ r, r = SRegs.ofCore c17 := ⟨_, rfl⟩
  have hc17 : r17.toCore 0x0184#32 = c17 := by
    rw [hr17, ← hpc17]; exact SRegs.toCore_ofCore hnt17 hnp17
  have hsp17' : r17.sp = c0Sp := by rw [hr17]; exact hsp17
  have hdec : BitVec.ofNat 32 idx + 0xffffffff#32 = BitVec.ofNat 32 (idx - 1) := by
    have hcases : idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hloc8 : isLocalWordAddr (c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec) := by
    unfold isLocalWordAddr c0Sp; decide +kernel
  have hstk8 : isCoreStackAddr 0 (c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c0Sp; decide +kernel
  have hpre : SLBlock4PreS 0
      [(0x0184, .lw .a0 .sp 8, 2), (0x0186, .imm .addi .a0 .a0 imm1, 2),
       (0x0188, .sw .a0 .sp 8, 2)] r17 im17 [] := by
    simp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp17']
    exact ⟨hloc8, trivial, hstk8, trivial⟩
  have hb17 := (coreObsIoExec_of_slBlock4S hblk r17 im17 []
    (coreImemLoaded_of_imemMatchesImage 0 him17) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb17
  rw [hsp17', show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel,
    hiter17, hi1, hdec] at hb17
  exact hb17.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc17.symm, hi⟩) fun _ _ ⟨hc', hi'⟩ =>
    ⟨_, hc', rfl, rfl, hi'⟩

private theorem c0_bwd_iter_exec (b : Fin 3) (idx : Nat) (hidx : 1 ≤ idx ∧ idx < 8)
    (bs : Ecdh4BwdStep)
    (hiz2Lt : bs.invZ2 < 2 ^ 256) (hiz3Lt : bs.invZ3 < 2 ^ 256)
    (hyInLt : bs.yIn < 2 ^ 256) (hyRawLt : bs.yRaw < 2 ^ 256)
    (hxOutEq : bs.xOut = ecdh4Mul bs.xIn bs.invZ2)
    (hyRawEq : bs.yRaw = ecdh4Mul bs.yIn bs.invZ3)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x014c#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hiter : im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx)
    (htx : (imemReadFe8 im₀ (c0TblX idx)).val = bs.xIn) :
    CoreObsIoExec 0 (c0BwdIterTrace b idx bs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if idx = 1 then 0x018e#32 else 0x014c#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (idx - 1) ∧
        (imemReadFe8 im' (c0TblX idx)).val = bs.xOut ∧
        (∀ i < 8, i ≠ idx → (imemReadFe8 im' (c0TblX i)).val = (imemReadFe8 im₀ (c0TblX i)).val) ∧
        (imemReadFe8 im' c0K).val = (imemReadFe8 im₀ c0K).val) := by
  unfold c0BwdIterTrace
  simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
    List.append_nil]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x014c#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_014c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_014c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide +kernel] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (c0_call_evWait c0_st21_parts.2.1 (by decide +kernel) (by decide +kernel)
    4#32 b (c0_ev_nz 4#32 b (.inl rfl)) him rfl rfl rfl (by exact hsp) rfl hsh).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2Eq, him2, hnt2, hnp2, hpc2, hsp2⟩ => ?_)
  subst him2Eq
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x0150#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_0150, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0150, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (c0_call_pop8 c0_pop8_f1_cert c0_st21_parts.2.2.1 (by decide +kernel) (by decide +kernel)
    (ptr := c0T0) (ws := w8OfNat bs.invZ2) him2 rfl rfl rfl rfl rfl (w8_len bs.invZ2)
    c0_stack_t0 (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hiz2W, hag4⟩ => ?_)
  have hiz2_4 : (imemReadFe8 im₄ c0T0).val = bs.invZ2 := c0_readFe8_of_words hiz2W hiz2Lt
  have hiter4 : im₄.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx :=
    (hag4 890 (by decide +kernel) (.inl (by decide +kernel))).trans hiter
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0154#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by
      simp only [SLBlock4PreS, c0B_0154, Mini4PreS, SRegs.get, hsp4', isLocalWordAddr]
      decide +kernel)).1
  have hptr := c0_tblX_ptr_calc hidx.2
  dsimp only [evalSLBlock4S, c0B_0154, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel,
    hiter4, hptr, BitVec.zero_add,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  have hstkI := c0_stack_tblX hidx.2
  have hloI : 868 ≤ (c0TblX idx).toNat / 4 := by have := c0_tblX_toNat hidx.2; omega
  have hT0 : c0T0.toNat / 4 = 984 := by decide +kernel
  have htx4 : (imemReadFe8 im₅ (c0TblX idx)).val = bs.xIn := by
    rw [c0_readFe8_of_agree hag4 hstkI.1.2.2 hstkI.2
      (.inl (by have := c0_tblX_toNat hidx.2; omega)), htx]
  refine (c0_call_feMul2 c0_st21_parts.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0TblX idx) (aPtr := c0TblX idx) (bPtr := c0T0)
    him4 rfl rfl rfl rfl rfl rfl rfl htx4 hiz2_4 hstkI hloI
    ⟨c0_local_of_stack hstkI.1, hstkI.2⟩ ⟨c0_local_of_stack c0_stack_t0.1, c0_stack_t0.2⟩
    (.inr (by have := c0_tblX_toNat hidx.2; omega)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hxo6, hag6⟩ => ?_)
  rw [← hxOutEq] at hxo6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0166#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_0166, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0166, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [show 0#32 + BitVec.setWidth 32 (64 : Int64).toBitVec = 64#32 by decide +kernel] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  have hsh6 : im₇.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag6 888 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by
        have := c0_tblX_toNat hidx.2
        omega)),
      hag4 888 (by decide +kernel) (.inl (by decide +kernel)), hsh]
  refine (c0_call_evWait c0_st21_parts.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    64#32 b (c0_ev_nz 64#32 b (.inr (.inr (.inr rfl))))
    him6 rfl rfl rfl (by exact hsp6) rfl hsh6).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  subst him8Eq
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x016c#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_016c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_016c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  refine (c0_call_pop8 c0_pop8_f1_cert c0_st21_parts.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (ptr := c0T0) (ws := w8OfNat bs.invZ3) him8 rfl rfl rfl rfl rfl (w8_len bs.invZ3)
    c0_stack_t0 (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hiz3W, hag10⟩ => ?_)
  have hiz3_10 : (imemReadFe8 im10 c0T0).val = bs.invZ3 := c0_readFe8_of_words hiz3W hiz3Lt
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0170#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c0Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.2.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 0 him10) (by simp [SLBlock4PreS, c0B_0170, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0170, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec =
    c0T1 by decide +kernel] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  refine (c0_call_pop8 c0_pop8_f1_cert c0_st21_parts.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (ptr := c0T1) (ws := w8OfNat bs.yIn) him10 rfl rfl rfl rfl rfl (w8_len bs.yIn)
    c0_stack_t1 (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hyW, hag12⟩ => ?_)
  have hy12 : (imemReadFe8 im12 c0T1).val = bs.yIn := c0_readFe8_of_words hyW hyInLt
  have hiz3_12 : (imemReadFe8 im12 c0T0).val = bs.invZ3 := by
    rw [c0_readFe8_of_agree hag12 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hiz3_10]
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x0174#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c0Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.2.2.2.2.2.1 r12 im12 []
    (coreImemLoaded_of_imemMatchesImage 0 him12) (by simp [SLBlock4PreS, c0B_0174, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0174, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec = c0T1 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb12
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨hc13, him13⟩ => ?_)
  subst hc13 him13
  refine (c0_call_feMul2 c0_st21_parts.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c0T1) (aPtr := c0T1) (bPtr := c0T0) him12 rfl rfl rfl rfl rfl rfl rfl hy12 hiz3_12
    c0_stack_t1 (by decide +kernel) ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩
    ⟨c0_local_of_stack c0_stack_t0.1,
      c0_stack_t0.2⟩ (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14, hnt14, hnp14, hpc14, hsp14, hyr14, hag14⟩ => ?_)
  rw [← hyRawEq] at hyr14
  let r14 := SRegs.ofCore c14
  have hc14 : r14.toCore 0x017e#32 = c14 := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hsp14' : r14.sp = c0Sp := hsp14
  have hb14 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.2.2.2.2.2.2.1 r14 im14 []
    (coreImemLoaded_of_imemMatchesImage 0 him14) (by simp [SLBlock4PreS, c0B_017e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_017e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  rw [hsp14', show c0Sp + BitVec.setWidth 32 (416 : Int64).toBitVec =
    c0T1 by decide +kernel] at hb14
  refine (hb14.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc14.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c15 im15 ⟨hc15, him15⟩ => ?_)
  subst hc15 him15
  have hyrW : imemReadWords im15 c0T1 8 = w8OfNat bs.yRaw := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hyr14.trans (fe8OfNat_val bs.yRaw hyRawLt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f0_cert c0_st21_parts.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (ptr := c0T1) him14 rfl rfl rfl rfl rfl hyrW
    ⟨c0_local_of_stack c0_stack_t1.1, c0_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16Eq, him16, hnt16, hnp16, hpc16, hsp16⟩ => ?_)
  subst him16Eq
  have hT1 : c0T1.toNat / 4 = 992 := by decide +kernel
  have hag6_16 : ∀ w : Nat, w < 1024 → (888 ≤ w ∧ w < 968) →
      im16.readWord (BitVec.ofNat 10 w) = im₉.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag14 w hw (by omega) (by omega)).trans ((hag12 w hw (by omega)).trans (hag10 w hw (by omega)))
  have hsh16 : im16.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) :=
    (hag6_16 888 (by decide +kernel) (by decide +kernel)).trans hsh6
  refine (c0_call_evAdv c0_st21_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel) b
    him16 hnt16 hnp16 hpc16 hsp16 hsh16).trans
    (coreObsIoExec_pointwise fun c17 im17 ⟨him17, hnt17, hnp17, hpc17, hsp17, hsh17, hag17⟩ => ?_)
  have hiter17 : im17.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 idx := by
    rw [hag17 890 (by decide +kernel) (.inr (by decide +kernel)),
      hag6_16 890 (by decide +kernel) (by decide +kernel),
      hag6 890 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by
        have := c0_tblX_toNat hidx.2
        omega)),
      hiter4]
  refine (c0_blk_0184_gen (-1) bv32_neg1_i64 c0_st20_parts.2.2.2.2.2.2.2.2.2.1 idx hidx
    him17 hnt17 hnp17 hpc17 hsp17 hiter17).trans
    (coreObsIoExec_pointwise fun c18 im18 ⟨r18, hc18, hsp18, ha018, him18⟩ => ?_)
  subst hc18 him18
  let im18 := im17.writeWord (BitVec.ofNat 10 890) (BitVec.ofNat 32 (idx - 1))
  have hag18 := c0_writeWord_agree im17 890 (BitVec.ofNat 32 (idx - 1)) (by decide +kernel)
  have him18' : ImemMatchesImage im18 (imgOfCore 0) :=
    c0_imem_preserve him17 hag18 (by decide +kernel)
  have hpost :
      ImemMatchesImage im18 (imgOfCore 0) ∧
      im18.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
      im18.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (idx - 1) ∧
      (imemReadFe8 im18 (c0TblX idx)).val = bs.xOut ∧
      (∀ i < 8, i ≠ idx → (imemReadFe8 im18 (c0TblX i)).val = (imemReadFe8 im₃ (c0TblX i)).val) ∧
      (imemReadFe8 im18 c0K).val = (imemReadFe8 im₃ c0K).val := by
    refine ⟨him18', (hag18 888 (by decide +kernel) (.inl (by decide +kernel))).trans hsh17,
      WordMem.readWord_writeWord_same .., ?_, ?_, ?_⟩
    · rw [c0_readFe8_of_agree hag18 hstkI.1.2.2 hstkI.2
          (.inr (by have := c0_tblX_toNat hidx.2; omega)),
        c0_readFe8_of_agree hag17 hstkI.1.2.2 hstkI.2
          (.inr (by have := c0_tblX_toNat hidx.2; omega)),
        c0_readFe8_of_range hstkI.1.2.2 hstkI.2 (fun j hj =>
          hag6_16 ((c0TblX idx).toNat / 4 + j) (by have := c0_tblX_toNat hidx.2; omega)
            (by have := c0_tblX_toNat hidx.2; omega)), hxo6]
    · intro i hi hne
      have hiT := c0_tblX_toNat hi
      have hdisj := c0_tblX_ne_disj hi hidx.2 hne
      exact c0_readFe8_of_range (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2 (fun j hj =>
        (hag18 ((c0TblX i).toNat / 4 + j) (by omega) (.inr (by omega))).trans
        ((hag17 ((c0TblX i).toNat / 4 + j) (by omega) (.inr (by omega))).trans
        ((hag6_16 ((c0TblX i).toNat / 4 + j) (by omega) (by omega)).trans
        ((hag6 ((c0TblX i).toNat / 4 + j) (by omega) (.inr (by omega)) (by omega)).trans
        (hag4 ((c0TblX i).toNat / 4 + j) (by omega) (.inl (by omega)))))))
    · exact c0_readFe8_of_range (p := c0K) (by decide +kernel) (by decide +kernel) (fun j hj =>
        (hag18 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (.inr (by change 891 ≤ 960 + j; omega))).trans
        ((hag17 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (.inr (by change 889 ≤ 960 + j; omega))).trans
        ((hag6_16 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (by change 888 ≤ 960 + j ∧ 960 + j < 968; omega)).trans
        ((hag6 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (.inr (by change 888 ≤ 960 + j; omega))
          (.inr (by have := c0_tblX_toNat hidx.2; change _ ≤ 960 + j; omega))).trans
        (hag4 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
          (.inl (by change 960 + j < 984; omega)))))))
  by_cases h1 : idx = 1
  · subst h1
    have hbr := branchS_exec c0_st21_parts.2.2.2.2.2.2.2.2.2.2.1 r18 im18
      (coreImemLoaded_of_imemMatchesImage 0 him18') (taken := false) (nextPc := 0x018e)
      (by dsimp only [SRegs.get]; rw [ha018]; decide +kernel) (by decide +kernel)
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨hpost.1, rfl, rfl, rfl, hsp18, hpost.2⟩
  · have htk : evalBrCond 2 0#32 (BitVec.ofNat 32 (idx - 1)) = true := by
      have hcases : idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hbr := branchS_exec c0_st21_parts.2.2.2.2.2.2.2.2.2.2.1 r18 im18
      (coreImemLoaded_of_imemMatchesImage 0 him18') (taken := true) (nextPc := 0x014c)
      (by dsimp only [SRegs.get]; rw [ha018]; exact htk) bv32_neg62_i64
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    simp only [h1, ↓reduceIte]
    exact ⟨hpost.1, rfl, rfl, rfl, hsp18, hpost.2⟩

private noncomputable def c0BwdLoopTrace (fwd6 : Ecdh4FwdState) (invZ8 : Nat) :
    Nat → Nat → Fin 3 → List CoreStepSpec
  | 0, _, _ => []
  | rem + 1, d, b =>
    c0BwdIterTrace b (7 - d) (ecdh4BwdStepAt fwd6 invZ8 d) ++
      c0BwdLoopTrace fwd6 invZ8 rem (d + 1) (nextBank3 b)

private theorem c0_bwd_loop_exec (fwd6 : Ecdh4FwdState) (invZ8 : Nat)
    (hinv : invZ8 < 2 ^ 256) (htX : ∀ i, fwd6.tblX i < 2 ^ 256)
    (htY : ∀ i, fwd6.tblY i < 2 ^ 256) :
    ∀ (rem d : Nat) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      d + rem = 7 →
      ImemMatchesImage im₀ (imgOfCore 0) →
      c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = (if rem = 0 then 0x018e#32 else 0x014c#32) →
      c₀.regs.get .sp = c0Sp →
      im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (7 - d) →
      (∀ i < 8, (imemReadFe8 im₀ (c0TblX i)).val = (ecdh4BwdRun fwd6 invZ8 d).tblX i) →
      CoreObsIoExec 0 (c0BwdLoopTrace fwd6 invZ8 rem d b)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x018e#32 ∧ c'.regs.get .sp = c0Sp ∧
          im'.readWord (BitVec.ofNat 10 888) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)) ∧
          (∀ i < 8, (imemReadFe8 im' (c0TblX i)).val = (ecdh4BwdRun fwd6 invZ8 7).tblX i) ∧
          (imemReadFe8 im' c0K).val = (imemReadFe8 im₀ c0K).val)
  | 0, d, b, c₀, im₀, hsum, him, hnt, hnp, hpc, hsp, hsh, _, htbl => by
    have hd7 : d = 7 := by omega
    subst hd7
    exact CoreObsIoExec.nil fun c' im' ⟨hc', him'⟩ => by
      subst hc' him'
      exact ⟨him, hnt, hnp, hpc, hsp, hsh, htbl, rfl⟩
  | rem + 1, d, b, c₀, im₀, hsum, him, hnt, hnp, hpc, hsp, hsh, hiter, htbl => by
    have hbs := ecdh4BwdStepAt_lt fwd6 invZ8 d hinv htX htY
    let bs := ecdh4BwdStepAt fwd6 invZ8 d
    dsimp only [c0BwdLoopTrace]
    refine (c0_bwd_iter_exec b (7 - d) (by omega) bs hbs.2.1 hbs.2.2.1 hbs.2.2.2.2.1
      hbs.2.2.2.2.2.2.1 rfl rfl him hnt hnp hpc hsp hsh hiter (htbl (7 - d) (by omega))).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hiter1,
        htx1, hoth1, hk1⟩ => ?_)
    have hpc1' : c₁.pc = (if rem = 0 then 0x018e#32 else 0x014c#32) := by
      rw [hpc1]
      by_cases hr : rem = 0 <;> simp [hr, show 7 - d = 1 ↔ rem = 0 by omega]
    have hiter1' : im₁.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (7 - (d + 1)) := by
      simpa [show 7 - d - 1 = 7 - (d + 1) by omega] using hiter1
    have htbl1 : ∀ i < 8,
        (imemReadFe8 im₁ (c0TblX i)).val = (ecdh4BwdRun fwd6 invZ8 (d + 1)).tblX i := by
      intro i hi
      change (imemReadFe8 im₁ (c0TblX i)).val =
        if i = 7 - d then bs.xOut else (ecdh4BwdRun fwd6 invZ8 d).tblX i
      by_cases heq : i = 7 - d
      · subst heq; simp [htx1]
      · simp only [heq, ↓reduceIte]
        rw [hoth1 i hi heq, htbl i hi]
    refine (c0_bwd_loop_exec fwd6 invZ8 hinv htX htY rem (d + 1) (nextBank3 b) (by omega)
      him1 hnt1 hnp1 hpc1' hsp1 hsh1 hiter1' htbl1).conseq (fun _ _ h => h)
      fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', htbl', hk'⟩ => ?_
    have hiterN : Nat.iterate nextBank3 rem (nextBank3 b) =
        Nat.iterate nextBank3 (rem + 1) b := c0_nat_iterate_succ nextBank3 rem b
    rw [hiterN] at hsh'
    exact ⟨him', hnt', hnp', hpc', hsp', hsh', htbl', hk'.trans hk1⟩

private theorem c0_win64_loop_exec (mask : BitVec 32) (x0 : Nat)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32) :
    ∀ (rem j : Nat) {c₀ : BioCoreState} {im₀ : Imem},
      j + rem = 8 → rem > 0 →
      ImemMatchesImage im₀ (imgOfCore 0) →
      c₀.trapped = false → c₀.pendingWb = none → c₀.pc = 0x019e#32 →
      c₀.regs.get .sp = c0Sp →
      c₀.regs.get .a0 = 0x0e00#32 + BitVec.ofNat 32 (4 * j) →
      c₀.regs.get .a1 = 0x0f20#32 + BitVec.ofNat 32 (4 * j) →
      c₀.regs.get .a2 = BitVec.ofNat 32 rem →
      c₀.regs.get .a3 = mask →
      (imemReadFe8 im₀ (c0TblX 0)).val = x0 →
      (∀ t < j, im₀.readWord (BitVec.ofNat 10 (968 + t)) =
        im₀.readWord (BitVec.ofNat 10 (896 + t)) &&& mask) →
      CoreObsIoExec 0 (c0Win64LoopTrace rem)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x01ac#32 ∧ c'.regs.get .sp = c0Sp ∧
          (imemReadFe8 im' c0CurX).val = (if mask = 0#32 then 0 else x0) ∧
          imemAgreeOutside im₀ im' 968 976)
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, j, c₀, im₀, hsum, _, him, hnt, hnp, hpc, hsp, ha0, ha1, ha2, ha3, hx0, hprev => by
    have hjEq : 7 - rem = j := by omega
    unfold c0Win64LoopTrace
    simp only [hjEq, List.cons_append, List.nil_append]
    let r₀ := SRegs.ofCore c₀
    have hc0 : r₀.toCore 0x019e#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
    have hsp0 : r₀.sp = c0Sp := hsp
    have ha00 : r₀.a0 = 0x0e00#32 + BitVec.ofNat 32 (4 * j) := ha0
    have ha10 : r₀.a1 = 0x0f20#32 + BitVec.ofNat 32 (4 * j) := ha1
    have ha20 : r₀.a2 = BitVec.ofNat 32 (rem + 1) := ha2
    have ha30 : r₀.a3 = mask := ha3
    have h0i : BitVec.setWidth 32 (0 : Int64).toBitVec = 0#32 := by decide +kernel
    have h4i : BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 := by decide +kernel
    have hsrcNat : (0x0e00#32 + BitVec.ofNat 32 (4 * j)).toNat = 0x0e00 + 4 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 0x0e00 + 4 * j < 2 ^ 32)]
    have hdstNat : (0x0f20#32 + BitVec.ofNat 32 (4 * j)).toNat = 0x0f20 + 4 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 0x0f20 + 4 * j < 2 ^ 32)]
    have hsrcEx : BitVec.extractLsb' 2 10 (0x0e00#32 + BitVec.ofNat 32 (4 * j)) =
        BitVec.ofNat 10 (896 + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hsrcNat, BitVec.toNat_ofNat]
      omega
    have hdstEx : BitVec.extractLsb' 2 10 (0x0f20#32 + BitVec.ofNat 32 (4 * j)) =
        BitVec.ofNat 10 (968 + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hdstNat, BitVec.toNat_ofNat]
      omega
    have ha0Next : (0x0e00#32 + BitVec.ofNat 32 (4 * j)) + 4#32 =
        0x0e00#32 + BitVec.ofNat 32 (4 * (j + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ha1Next : (0x0f20#32 + BitVec.ofNat 32 (4 * j)) + 4#32 =
        0x0f20#32 + BitVec.ofNat 32 (4 * (j + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ha2Next : BitVec.ofNat 32 (rem + 1) + 0xffffffff#32 = BitVec.ofNat 32 rem := by
      have hr : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 := by
        omega
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hsb0 : coreStackBase 0 = 0x0d90 := by decide +kernel
    have hb0 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.2.2.2.2.2.2.2.2.2 r₀ im₀ []
      (coreImemLoaded_of_imemMatchesImage 0 him) (by
        simp only [SLBlock4PreS, c0B_019e, Mini4PreS, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, ha00, ha10, h0i, BitVec.add_zero, isLocalWordAddr,
          isCoreStackAddr, hsb0, hsrcNat, hdstNat, and_true, true_and]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩)).1
    dsimp only [evalSLBlock4S, c0B_019e, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at hb0
    rw [ha00, ha10, ha20, ha30, h0i, h4i, bv32_neg1_i64] at hb0
    simp only [BitVec.add_zero] at hb0
    rw [hsrcEx, hdstEx, ha0Next, ha1Next, ha2Next] at hb0
    let wv := im₀.readWord (BitVec.ofNat 10 (896 + j)) &&& mask
    let im1 := im₀.writeWord (BitVec.ofNat 10 (968 + j)) wv
    have hag1 := c0_writeWord_agree im₀ (968 + j) wv (by omega)
    have him1 : ImemMatchesImage im1 (imgOfCore 0) := c0_imem_preserve him hag1 (by omega)
    have hag1' : imemAgreeOutside im₀ im1 968 976 := fun w hw hout => hag1 w hw (by omega)
    refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
    subst hc1 him1Eq
    have hprev1 : ∀ t < j + 1, im1.readWord (BitVec.ofNat 10 (968 + t)) =
        im1.readWord (BitVec.ofNat 10 (896 + t)) &&& mask := by
      intro t ht
      rw [hag1 (896 + t) (by omega) (.inl (by omega))]
      by_cases heq : t = j
      · subst heq; exact WordMem.readWord_writeWord_same ..
      · rw [hag1 (968 + t) (by omega) (.inl (by omega))]; exact hprev t (by omega)
    have hx0_1 : (imemReadFe8 im1 (c0TblX 0)).val = x0 := by
      rw [c0_readFe8_of_agree hag1' (by decide +kernel) (by decide +kernel)
        (.inl (by decide +kernel)), hx0]
    cases rem with
    | zero =>
      have hj7 : j = 7 := by omega
      subst hj7
      let r1 : SRegs :=
        { r₀ with
          a0 := 0x0e00#32 + BitVec.ofNat 32 (4 * (7 + 1)),
          a1 := 0x0f20#32 + BitVec.ofNat 32 (4 * (7 + 1)),
          a2 := BitVec.ofNat 32 0, a3 := mask, a4 := wv }
      have hbr := branchS_exec c0_st21_parts.2.2.2.2.2.2.2.2.2.2.2.1 r1 im1
        (coreImemLoaded_of_imemMatchesImage 0 him1) (taken := false) (nextPc := 0x01ac)
        (by dsimp only [SRegs.get, r1]; decide +kernel) (by decide +kernel)
      refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
      subst hc' him'
      refine ⟨him1, rfl, rfl, rfl, hsp0, ?_, hag1'⟩
      rcases hmask with rfl | rfl
      · simp only [↓reduceIte]
        have hzero : imemReadFe8 im1 c0CurX =
            ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ := by
          have hr : ∀ t < 8, im1.readWord (BitVec.ofNat 10 (968 + t)) = 0#32 := fun t ht => by
            simpa using hprev1 t ht
          unfold imemReadFe8 c0CurX
          have h0 := hr 0 (by decide +kernel); have h1 := hr 1 (by decide +kernel)
          have h2 := hr 2 (by decide +kernel); have h3 := hr 3 (by decide +kernel)
          have h4 := hr 4 (by decide +kernel); have h5 := hr 5 (by decide +kernel)
          have h6 := hr 6 (by decide +kernel); have h7 := hr 7 (by decide +kernel)
          change Fe8.mk (im1.readWord (BitVec.ofNat 10 968)) (im1.readWord (BitVec.ofNat 10 969))
            (im1.readWord (BitVec.ofNat 10 970)) (im1.readWord (BitVec.ofNat 10 971))
            (im1.readWord (BitVec.ofNat 10 972)) (im1.readWord (BitVec.ofNat 10 973))
            (im1.readWord (BitVec.ofNat 10 974)) (im1.readWord (BitVec.ofNat 10 975)) = _
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hzero]; rfl
      · simp only [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide +kernel, ↓reduceIte]
        have heqFe : imemReadFe8 im1 c0CurX = imemReadFe8 im1 (c0TblX 0) := by
          have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide +kernel
          have hr : ∀ t < 8, im1.readWord (BitVec.ofNat 10 (968 + t)) =
              im1.readWord (BitVec.ofNat 10 (896 + t)) := fun t ht => by
            have hp := hprev1 t ht
            rw [hall, BitVec.and_allOnes] at hp
            exact hp
          unfold imemReadFe8 c0CurX c0TblX
          have h0 := hr 0 (by decide +kernel); have h1 := hr 1 (by decide +kernel)
          have h2 := hr 2 (by decide +kernel); have h3 := hr 3 (by decide +kernel)
          have h4 := hr 4 (by decide +kernel); have h5 := hr 5 (by decide +kernel)
          have h6 := hr 6 (by decide +kernel); have h7 := hr 7 (by decide +kernel)
          change Fe8.mk (im1.readWord (BitVec.ofNat 10 968)) (im1.readWord (BitVec.ofNat 10 969))
            (im1.readWord (BitVec.ofNat 10 970)) (im1.readWord (BitVec.ofNat 10 971))
            (im1.readWord (BitVec.ofNat 10 972)) (im1.readWord (BitVec.ofNat 10 973))
            (im1.readWord (BitVec.ofNat 10 974)) (im1.readWord (BitVec.ofNat 10 975)) =
            Fe8.mk (im1.readWord (BitVec.ofNat 10 896)) (im1.readWord (BitVec.ofNat 10 897))
            (im1.readWord (BitVec.ofNat 10 898)) (im1.readWord (BitVec.ofNat 10 899))
            (im1.readWord (BitVec.ofNat 10 900)) (im1.readWord (BitVec.ofNat 10 901))
            (im1.readWord (BitVec.ofNat 10 902)) (im1.readWord (BitVec.ofNat 10 903))
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [heqFe, hx0_1]
    | succ rem' =>
      have htk : evalBrCond 1 (BitVec.ofNat 32 (rem' + 1)) 0#32 = true := by
        simp only [evalBrCond, bne_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      let r1 : SRegs :=
        { r₀ with
          a0 := 0x0e00#32 + BitVec.ofNat 32 (4 * (j + 1)),
          a1 := 0x0f20#32 + BitVec.ofNat 32 (4 * (j + 1)),
          a2 := BitVec.ofNat 32 (rem' + 1), a3 := mask, a4 := wv }
      have hbr := branchS_exec c0_st21_parts.2.2.2.2.2.2.2.2.2.2.2.1 r1 im1
        (coreImemLoaded_of_imemMatchesImage 0 him1) (taken := true) (nextPc := 0x019e)
        htk bv32_neg12_i64
      refine hbr.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
      subst hc2 him2
      refine (c0_win64_loop_exec mask x0 hmask (rem' + 1) (j + 1) (c₀ := r1.toCore 0x019e#32)
        (im₀ := im1) (by omega) (by omega) him1 rfl rfl rfl hsp0 rfl rfl rfl rfl hx0_1
        hprev1).conseq (fun _ _ h => h)
        fun c' im' ⟨him', hnt', hnp', hpc', hsp', hx', hag'⟩ =>
          ⟨him', hnt', hnp', hpc', hsp', hx', fun w hw hout =>
            (hag' w hw hout).trans (hag1' w hw hout)⟩

/-- **Core 0 Stages 5–6 (`0x0148..0x01ae`)**: executes 7 backward affine normalization iterations
(`7..1`), computes `topM = (k >> 255)` masked `win64`, and exits at `0x01ae` in bank `2`. -/
theorem c0_stages5to6_exec (fwd6 : Ecdh4FwdState) (invZ8 k : Nat)
    (hinv : invZ8 < 2 ^ 256) (htX : ∀ i, fwd6.tblX i < 2 ^ 256)
    (htY : ∀ i, fwd6.tblY i < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0148#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 0))
    (hk : (imemReadFe8 im₀ c0K).val = k)
    (htbl : ∀ i < 8, (imemReadFe8 im₀ (c0TblX i)).val = fwd6.tblX i) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    let bwd7 := ecdh4BwdRun fwd6 invZ8 7
    let win64 := mkWin64Acc k bwd7.tblX bwd7.tblY
    CoreObsIoExec 0
      ([(0x0148#32, none, .pure), (0x014a#32, some (true, c0IterAddr, 4), .pure)] ++
       c0BwdIterTrace 0 7 (ecdh4BwdStepAt fwd6 invZ8 0) ++
       c0BwdIterTrace 1 6 (ecdh4BwdStepAt fwd6 invZ8 1) ++
       c0BwdIterTrace 2 5 (ecdh4BwdStepAt fwd6 invZ8 2) ++
       c0BwdIterTrace 0 4 (ecdh4BwdStepAt fwd6 invZ8 3) ++
       c0BwdIterTrace 1 3 (ecdh4BwdStepAt fwd6 invZ8 4) ++
       c0BwdIterTrace 2 2 (ecdh4BwdStepAt fwd6 invZ8 5) ++
       c0BwdIterTrace 0 1 (ecdh4BwdStepAt fwd6 invZ8 6) ++
       [(0x018e#32, some (false, c0K + 28#32, 4), .pure),
        (0x0192#32, none, .pure),
        (0x0194#32, none, .fifoPush 0 topM),
        (0x0196#32, none, .fifoPush 2 topM),
        (0x0198#32, none, .pure), (0x019a#32, none, .pure), (0x019c#32, none, .pure)] ++
       c0Win64LoopTrace 8 ++
       [(0x01ac#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 7)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x01ae#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 2) ∧
        (imemReadFe8 im' c0K).val = k ∧ (imemReadFe8 im' c0CurX).val = win64.x ∧
        (∀ i < 8, (imemReadFe8 im' (c0TblX i)).val = bwd7.tblX i)) := by
  dsimp only
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  have htr :
      [(0x0148#32, none, .pure), (0x014a#32, some (true, c0IterAddr, 4), .pure)] ++
      c0BwdIterTrace 0 7 (ecdh4BwdStepAt fwd6 invZ8 0) ++
      c0BwdIterTrace 1 6 (ecdh4BwdStepAt fwd6 invZ8 1) ++
      c0BwdIterTrace 2 5 (ecdh4BwdStepAt fwd6 invZ8 2) ++
      c0BwdIterTrace 0 4 (ecdh4BwdStepAt fwd6 invZ8 3) ++
      c0BwdIterTrace 1 3 (ecdh4BwdStepAt fwd6 invZ8 4) ++
      c0BwdIterTrace 2 2 (ecdh4BwdStepAt fwd6 invZ8 5) ++
      c0BwdIterTrace 0 1 (ecdh4BwdStepAt fwd6 invZ8 6) ++
      [(0x018e#32, some (false, c0K + 28#32, 4), .pure),
       (0x0192#32, none, .pure),
       (0x0194#32, none, .fifoPush 0 topM),
       (0x0196#32, none, .fifoPush 2 topM),
       (0x0198#32, none, .pure), (0x019a#32, none, .pure), (0x019c#32, none, .pure)] ++
      c0Win64LoopTrace 8 ++
      [(0x01ac#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 7 =
      [(0x0148#32, none, .pure), (0x014a#32, some (true, c0IterAddr, 4), .pure)] ++
      (c0BwdLoopTrace fwd6 invZ8 7 0 0 ++
       ([(0x018e#32, some (false, c0K + 28#32, 4), .pure),
         (0x0192#32, none, .pure),
         (0x0194#32, none, .fifoPush 0 topM),
         (0x0196#32, none, .fifoPush 2 topM),
         (0x0198#32, none, .pure), (0x019a#32, none, .pure), (0x019c#32, none, .pure)] ++
        (c0Win64LoopTrace 8 ++
         ((0x01ac#32, none, .pure) :: evAdvWaitATrace 0x0464 c0ShAddr 7)))) := by
    have hloop : ∀ (t0 t1 t2 t3 t4 t5 t6 : List CoreStepSpec),
        t0 ++ (t1 ++ (t2 ++ (t3 ++ (t4 ++ (t5 ++ (t6 ++ [])))))) =
        t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 := by
      intros; simp only [List.append_nil, List.append_assoc]
    change _ = [(0x0148#32, none, .pure), (0x014a#32, some (true, c0IterAddr, 4), .pure)] ++
      ((c0BwdIterTrace 0 7 (ecdh4BwdStepAt fwd6 invZ8 0) ++
        (c0BwdIterTrace 1 6 (ecdh4BwdStepAt fwd6 invZ8 1) ++
         (c0BwdIterTrace 2 5 (ecdh4BwdStepAt fwd6 invZ8 2) ++
          (c0BwdIterTrace 0 4 (ecdh4BwdStepAt fwd6 invZ8 3) ++
           (c0BwdIterTrace 1 3 (ecdh4BwdStepAt fwd6 invZ8 4) ++
            (c0BwdIterTrace 2 2 (ecdh4BwdStepAt fwd6 invZ8 5) ++
             (c0BwdIterTrace 0 1 (ecdh4BwdStepAt fwd6 invZ8 6) ++ []))))))) ++ _)
    rw [hloop]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [htr]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0148#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_st20_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_0148, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp0,
        isCoreStackAddr, coreStackBase]
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c0B_0148, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show 0#32 + BitVec.setWidth 32 (7 : Int64).toBitVec = 7#32 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 890) 7#32
  have hag1 := c0_writeWord_agree im₀ 890 7#32 (by decide +kernel)
  have him1 : ImemMatchesImage im1 (imgOfCore 0) := c0_imem_preserve him hag1 (by decide +kernel)
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1 him1Eq
  have hsh1 : im1.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 0) :=
    (hag1 888 (by decide +kernel) (.inl (by decide +kernel))).trans hsh
  have hiter1 : im1.readWord (BitVec.ofNat 10 890) = 7#32 := WordMem.readWord_writeWord_same ..
  have htbl1 : ∀ i < 8, (imemReadFe8 im1 (c0TblX i)).val = (ecdh4BwdRun fwd6 invZ8 0).tblX i := by
    intro i hi
    rw [c0_readFe8_of_agree hag1 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
      (.inr (by have := c0_tblX_toNat hi; omega))]
    exact htbl i hi
  refine (c0_bwd_loop_exec fwd6 invZ8 hinv htX htY 7 0 0 rfl him1 rfl rfl rfl rfl hsh1 hiter1
    htbl1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, htbl2, hk2⟩ => ?_)
  have hb7 : Nat.iterate nextBank3 7 0 = 1 := rfl
  rw [hb7] at hsh2
  have hk2' : (imemReadFe8 im₂ c0K).val = k := by
    rw [hk2, c0_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hk]
  have hk7 : im₂.readWord (BitVec.ofNat 10 967) = limb32 k 7 := by
    have hkLt : k < 2 ^ 256 := hk2' ▸ (imemReadFe8 im₂ c0K).val_lt
    have hfe : imemReadFe8 im₂ c0K = fe8OfNat k :=
      fe8_eq_of_val_eq (hk2'.trans (fe8OfNat_val k hkLt).symm)
    exact congrArg Fe8.l7 hfe
  have hsra : BitVec.sshiftRight (limb32 k 7) 31 = topM := by
    have hmsb : (limb32 k 7).msb = decide ((k / 2 ^ 255) % 2 = 1) := by
      unfold limb32
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
      simp only [show (31 : Nat) < 32 by decide +kernel, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 32 * 7 + 31 = 255 by decide +kernel]
      by_cases h1 : (k / 2 ^ 255) % 2 = 1 <;> simp [h1] <;> omega
    have hfn : ∀ w : BitVec 32,
        BitVec.sshiftRight w 31 = if w.msb then 0xffffffff#32 else 0#32 := by
      intro w
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h31 : 31 + i ≥ 32 ∨ i = 0 := by omega
      rw [BitVec.getLsbD_sshiftRight]
      cases hm : w.msb
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
        rcases h31 with hge | rfl
        · simp only [show ¬(31 + i < 32) by omega, ↓reduceIte, Bool.and_false]
        · simp only [show 31 + 0 < 32 by decide +kernel, ↓reduceIte, Nat.add_zero]
          rw [BitVec.msb_eq_getLsbD_last] at hm; exact hm
      · have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide +kernel
        simp only [↓reduceIte, hall, BitVec.getLsbD_allOnes, hi, decide_true]
        rcases h31 with hge | rfl
        · simp only [show ¬(31 + i < 32) by omega, show ¬(32 ≤ i) by omega, ↓reduceIte,
            decide_false, Bool.not_false, Bool.and_true]
        · simp only [show 31 + 0 < 32 by decide +kernel, ↓reduceIte, Nat.add_zero]
          rw [BitVec.msb_eq_getLsbD_last] at hm; exact hm
    rw [hfn, hmsb]
    by_cases h1 : (k / 2 ^ 255) % 2 = 1 <;> simp [topM, h1]
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x018e#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_st20_parts.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by
      simp only [SLBlock4PreS, c0B_018e, Mini4PreS, SRegs.get, hsp2', isLocalWordAddr]
      decide +kernel)).1
  have h31s : (31 : Int64).toBitVec.toNat = 31 := by decide +kernel
  dsimp only [evalSLBlock4S, c0B_018e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (316 : Int64).toBitVec = c0K + 28#32 by decide +kernel,
    show BitVec.extractLsb' 2 10 (c0K + 28#32) = BitVec.ofNat 10 967 by decide +kernel,
    hk7, h31s, hsra,
    show c0Sp + BitVec.setWidth 32 (32 : Int64).toBitVec = 0x0e00#32 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = 0x0f20#32 by decide +kernel,
    show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  have htopOr : topM = 0#32 ∨ topM = 0xffffffff#32 := by
    by_cases h1 : (k / 2 ^ 255) % 2 = 1 <;> simp [topM, h1]
  refine (c0_win64_loop_exec topM ((ecdh4BwdRun fwd6 invZ8 7).tblX 0) htopOr 8 0 rfl
    (by decide +kernel)
    him2 rfl rfl rfl rfl rfl rfl rfl rfl (htbl2 0 (by decide +kernel)) (fun _ h => by omega)).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hx4, hag4⟩ => ?_)
  have hsh4 : im₄.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1) :=
    (hag4 888 (by decide +kernel) (.inl (by decide +kernel))).trans hsh2
  refine (c0_call_evAdv c0_st21_parts.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel)
    (by decide +kernel) 1
    him4 hnt4 hnp4 hpc4 hsp4 hsh4).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, ?_, fun i hi => ?_⟩
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
        hk2']
  · rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hx4]
    unfold mkWin64Acc
    by_cases h1 : (k / 2 ^ 255) % 2 = 1 <;> simp [topM, h1]
  · rw [c0_readFe8_of_agree hag' (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
        (.inr (by have := c0_tblX_toNat hi; omega)),
      c0_readFe8_of_agree hag4 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
        (.inl (by have := c0_tblX_toNat hi; omega)), htbl2 i hi]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
