/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1CallKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1SafeGcd

/-!
# Core 1 Precomputation & Win64 Driver (`Ecdh4Bio.Core1PreDriver`)

Proves `CoreObsIoExec 1` for Stages 1–6 of `p256_ecdh_4core_c1`:
1. `c1_stages1to2_exec`: `_start` `0x0000..0x004e` (Stage 1 to_mont + Stage 2 DBLU).
2. `c1_stages3to4_exec`: `0x0050..0x00c8` (6× ZADDU + SafeGCD #1 + `syncAllC1` + `S_WIN = 7`).
3. `c1_stages5to6_exec`: `0x00ca..0x013a` (7× backward norm + Win64 init + `S_WIN = 63`).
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

/-! ## 1. Stage 1–6 Trace Slices & Helper Lemmas -/

noncomputable def c1Stages1to2Trace (px : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  [ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
     (0x0006#32, some (true, c1ShAddr, 4), .pure),
     (0x0008#32, none, .pure), (0x000a#32, none, .pure),
     (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 px 4) (limb32 px 5) (limb32 px 6) (limb32 px 7)
      (w8OfNat ecdh4R2),
    [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 0),
    [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
    pop8Trace 0x03bc 3 c1CurY (w8OfNat M.st1.y2M),
    [(0x001a#32, none, .pure), (0x001c#32, none, .pure), (0x001e#32, none, .pure)],
    feFreezeTrace 0x059c#32 0x0424#32 (c1TblY 0) c1CurY 0x0020#32,
    [(0x0020#32, none, .pure)], syncAllC1Trace c1Sp 0,
    [(0x0022#32, none, .pure), (0x0024#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
    [(0x0026#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st1.pxM 4) (limb32 M.st1.pxM 5) (limb32 M.st1.pxM 6)
      (limb32 M.st1.pxM 7) (w8OfNat M.st2.dVal),
    [(0x002a#32, none, .pure), (0x002c#32, none, .pure)],
    pop8Trace 0x03bc 3 c1Qy (w8OfNat M.st2.y1p),
    [(0x002e#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st2.mm 4) (limb32 M.st2.mm 5) (limb32 M.st2.mm 6)
      (limb32 M.st2.mm 7) (w8OfNat M.st2.dX),
    [(0x0032#32, none, .pure), (0x0034#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat M.st2.pVal),
    [(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)],
    feDblTrace 0x05f4 c1T0 c1T0,
    [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
     (0x0042#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1CurY c1T0 c1Qy 0x0044#32,
    [(0x0044#32, none, .pure), (0x0046#32, none, .pure), (0x0048#32, none, .pure)],
    copy8Trace 0x0418 0x0c94 c1CurY (c1TblY 1),
    [(0x004a#32, none, .pure)], syncAllC1Trace c1Sp 7,
    [(0x004c#32, none, .pure), (0x004e#32, some (true, c1IterAddr, 4), .pure)] ].flatten

noncomputable def c1Stages3to4Trace (M : Ecdh4Model) : List CoreStepSpec :=
  [ c1ZadduIterTrace 2 2 (zadduStepAt M.st1 M.st2 0),
    c1ZadduIterTrace 0 3 (zadduStepAt M.st1 M.st2 1),
    c1ZadduIterTrace 1 4 (zadduStepAt M.st1 M.st2 2),
    c1ZadduIterTrace 2 5 (zadduStepAt M.st1 M.st2 3),
    c1ZadduIterTrace 0 6 (zadduStepAt M.st1 M.st2 4),
    c1ZadduIterTrace 1 7 (zadduStepAt M.st1 M.st2 5),
    [(0x00c2#32, none, .pure)], c1SafeGcdTrace M.sg1,
    [(0x00c4#32, none, .pure)], syncAllC1Trace c1Sp 14,
    [(0x00c6#32, none, .pure), (0x00c8#32, some (true, c1IterAddr, 4), .pure)] ].flatten

noncomputable def c1Stages5to6Trace (k : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  [ c1BwdIterTrace 0 7 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0),
    c1BwdIterTrace 1 6 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1),
    c1BwdIterTrace 2 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2),
    c1BwdIterTrace 0 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3),
    c1BwdIterTrace 1 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4),
    c1BwdIterTrace 2 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5),
    c1BwdIterTrace 0 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6),
    [(0x011e#32, none, .fifoPop 0 topM),
     (0x0120#32, none, .pure), (0x0122#32, none, .pure), (0x0124#32, none, .pure)],
    c1Win64LoopTrace 8,
    [(0x0134#32, none, .pure)], syncAllC1Trace c1Sp 7,
    [(0x0136#32, none, .pure), (0x013a#32, some (true, c1IterAddr, 4), .pure)] ].flatten

private theorem c1_ev_nz_pre (ev : BitVec 32) (b : Fin 3)
    (h : ev = 4#32 ∨ ev = 8#32 ∨ ev = 16#32 ∨ ev = 64#32) :
    (ev <<< bankSh b) ≠ 0#32 := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
    rcases b with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr rfl)
  rcases h with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem c1_evSet_mask (ev : BitVec 32) (ev24 : BitVec 24) (b : Fin 3)
    (h : (ev = 32#32 ∧ ev24 = 32#24) ∨ (ev = 128#32 ∧ ev24 = 128#24)) :
    BitVec.setWidth 24 (ev <<< bankSh b) = ev24 <<< bankSh b := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
    rcases b with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr rfl)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem c1_tblY_ptr_add {idx : Nat} (hi : idx < 8) :
    c1Sp + ((BitVec.ofNat 32 idx + BitVec.setWidth 32 (1 : Int64).toBitVec) <<<
      (5 : Int64).toBitVec.toNat) = c1TblY idx := by
  have h5 : (5 : Int64).toBitVec.toNat = 5 := by decide +kernel
  have h1 : BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide +kernel
  rw [h5, h1]
  exact c1_tblY_ptr_calc hi

private theorem c1_sp_init_eq :
    (BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12) +
      BitVec.setWidth 32 (-480 : Int64).toBitVec = c1Sp := by decide +kernel

private theorem c1_st10_parts :
    decodeSLBlock4 1 0x0000 2 = some c1B_0000 ∧
    decodeSLBlock4 1 0x0006 3 = some c1B_0006 ∧
    decodeSLBlock4 1 0x0012 1 = some c1B_0012 ∧
    decodeSLBlock4 1 0x0016 1 = some c1B_0016 ∧
    decodeSLBlock4 1 0x001a 2 = some c1B_001a ∧
    decodeSLBlock4 1 0x0022 1 = some c1B_0022 ∧
    decodeSLBlock4 1 0x002a 1 = some c1B_002a ∧
    decodeSLBlock4 1 0x0032 1 = some c1B_0032 ∧
    decodeSLBlock4 1 0x0036 2 = some c1B_0036 ∧
    decodeSLBlock4 1 0x003c 3 = some c1B_003c ∧
    decodeSLBlock4 1 0x0044 2 = some c1B_0044 ∧
    decodeSLBlock4 1 0x004c 2 = some c1B_004c ∧
    decodeSLBlock4 1 0x0050 3 = some c1B_0050 ∧
    decodeSLBlock4 1 0x0058 2 = some c1B_0058 ∧
    decodeSLBlock4 1 0x0060 1 = some c1B_0060 ∧
    decodeSLBlock4 1 0x0068 1 = some c1B_0068 ∧
    decodeSLBlock4 1 0x006c 1 = some c1B_006c ∧
    decodeSLBlock4 1 0x0070 1 = some c1B_0070 ∧
    decodeSLBlock4 1 0x0074 1 = some c1B_0074 ∧
    decodeSLBlock4 1 0x0078 1 = some c1B_0078 ∧
    decodeSLBlock4 1 0x0080 1 = some c1B_0080 ∧
    decodeSLBlock4 1 0x0084 1 = some c1B_0084 ∧
    decodeSLBlock4 1 0x008a 1 = some c1B_008a ∧
    decodeSLBlock4 1 0x008e 1 = some c1B_008e ∧
    decodeSLBlock4 1 0x0092 3 = some c1B_0092 := by
  have h := c1_cert_st10
  simp only [c1Chk_st10, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c1_st11_parts :
    decodeSLBlock4 1 0x009a 2 = some c1B_009a ∧
    decodeSLBlock4 1 0x00a0 5 = some c1B_00a0 ∧
    decodeSLBlock4 1 0x00ae 1 = some c1B_00ae ∧
    decodeSLBlock4 1 0x00b6 4 = some c1B_00b6 ∧
    checkEvWaitAt 1 0x000c .a3 2 = true ∧
    checkJalAt 1 0x000e .ra 2958 4 = true ∧
    checkJalAt 1 0x0014 .ra 956 2 = true ∧
    checkJalAt 1 0x0018 .ra 932 2 = true ∧
    checkJalAt 1 0x001e .ra 1406 2 = true ∧
    checkJalAt 1 0x0020 .ra 996 2 = true ∧
    checkJalAt 1 0x0024 .ra 940 2 = true ∧
    checkJalAt 1 0x0026 .ra 2934 4 = true ∧
    checkJalAt 1 0x002c .ra 912 2 = true ∧
    checkJalAt 1 0x002e .ra 2926 4 = true ∧
    checkJalAt 1 0x0034 .ra 864 2 = true ∧
    checkJalAt 1 0x003a .ra 1466 2 = true ∧
    checkJalAt 1 0x0042 .ra 1178 2 = true ∧
    checkJalAt 1 0x0048 .ra 976 2 = true ∧
    checkJalAt 1 0x004a .ra 954 2 = true ∧
    checkJalAt 1 0x0056 .ra 1158 2 = true ∧
    checkJalAt 1 0x005c .ra 2256 4 = true ∧
    checkJalAt 1 0x0062 .ra 878 2 = true ∧
    checkJalAt 1 0x0064 .ra 2872 4 = true ∧
    checkJalAt 1 0x006a .ra 870 2 = true ∧
    checkJalAt 1 0x006e .ra 766 2 = true := by
  have h := c1_cert_st11
  simp only [c1Chk_st11, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c1_st12_parts :
    checkJalAt 1 0x0072 .ra 762 2 = true ∧
    checkJalAt 1 0x0076 .ra 858 2 = true ∧
    checkJalAt 1 0x007a .ra 774 2 = true ∧
    checkJalAt 1 0x007c .ra 2848 4 = true ∧
    checkJalAt 1 0x0082 .ra 786 2 = true ∧
    checkJalAt 1 0x0088 .ra 840 2 = true ∧
    checkJalAt 1 0x008c .ra 796 2 = true ∧
    checkJalAt 1 0x0090 .ra 812 2 = true ∧
    checkJalAt 1 0x0098 .ra 1092 2 = true ∧
    checkJalAt 1 0x009e .ra 1366 2 = true ∧
    checkJalAt 1 0x00ac .ra 876 2 = true ∧
    checkJalAt 1 0x00b2 .ra 810 2 = true ∧
    checkJalAt 1 0x00b4 .ra 820 2 = true ∧
    checkBranchAt 1 0x00be 2 .a0 .a1 (-110) 4 = true := by
  have h := c1_cert_st12
  simp only [c1Chk_st12, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private theorem c1_st20_parts :
    decodeSLBlock4 1 0x00c6 2 = some c1B_00c6 ∧
    decodeSLBlock4 1 0x00ca 1 = some c1B_00ca ∧
    decodeSLBlock4 1 0x00d2 1 = some c1B_00d2 ∧
    decodeSLBlock4 1 0x00d6 1 = some c1B_00d6 ∧
    decodeSLBlock4 1 0x00dc 1 = some c1B_00dc ∧
    decodeSLBlock4 1 0x00e2 1 = some c1B_00e2 ∧
    decodeSLBlock4 1 0x00e6 1 = some c1B_00e6 ∧
    decodeSLBlock4 1 0x00ea 4 = some c1B_00ea ∧
    decodeSLBlock4 1 0x00fa 1 = some c1B_00fa ∧
    decodeSLBlock4 1 0x00fe 5 = some c1B_00fe ∧
    decodeSLBlock4 1 0x010c 1 = some c1B_010c ∧
    decodeSLBlock4 1 0x0114 3 = some c1B_0114 ∧
    decodeSLBlock4 1 0x011e 4 = some c1B_011e ∧
    decodeSLBlock4 1 0x0126 6 = some c1B_0126 ∧
    decodeSLBlock4 1 0x0136 2 = some c1B_0136 ∧
    checkJalAt 1 0x00c2 .ra 498 2 = true ∧
    checkJalAt 1 0x00c4 .ra 832 2 = true := by
  have h := c1_cert_st20
  simp only [c1Chk_st20, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h24, h25⟩

private theorem c1_st21_parts :
    checkJalAt 1 0x00cc .ra 772 2 = true ∧
    checkJalAt 1 0x00ce .ra 2766 4 = true ∧
    checkJalAt 1 0x00d4 .ra 764 2 = true ∧
    checkJalAt 1 0x00da .ra 770 2 = true ∧
    checkJalAt 1 0x00e0 .ra 752 2 = true ∧
    checkJalAt 1 0x00e4 .ra 688 2 = true ∧
    checkJalAt 1 0x00e8 .ra 644 2 = true ∧
    checkJalAt 1 0x00f4 .ra 632 2 = true ∧
    checkJalAt 1 0x00f6 .ra 2726 4 = true ∧
    checkJalAt 1 0x00fc .ra 664 2 = true ∧
    checkJalAt 1 0x010a .ra 1170 2 = true ∧
    checkJalAt 1 0x0110 .ra 716 2 = true ∧
    checkJalAt 1 0x0112 .ra 726 2 = true ∧
    checkBranchAt 1 0x011a 2 .x0 .a0 (-80) 4 = true ∧
    checkBranchAt 1 0x0132 1 .a2 .x0 (-12) 2 = true ∧
    checkJalAt 1 0x0134 .ra 720 2 = true := by
  have h := c1_cert_st21
  simp only [c1Chk_st21, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-! ## 2. Stages 1–2 (`0x0000..0x004e`) -/

theorem c1_stages1to2_exec (px : Nat) (M : Ecdh4Model)
    (hY2MLt : M.st1.y2M < 2 ^ 256) (hTblY0 : M.st1.tblY0 = ecdh4Freeze M.st1.y2M)
    (hY1pLt : M.st2.y1p < 2 ^ 256) (hPValLt : M.st2.pVal < 2 ^ 256)
    (hTwoP : M.st2.twoP = ecdh4Dbl M.st2.pVal) (hY2p : M.st2.y2p = ecdh4Sub M.st2.twoP M.st2.y1p) :
    CoreObsIoExec 1 (c1Stages1to2Trace px M)
      (fun c im => ImemMatchesImage im (imgOfCore 1) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0050#32 ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 2) ∧
        im'.readWord (BitVec.ofNat 10 905) = 2#32 ∧
        (imemReadFe8 im' c1CurY).val = M.st2.y2p ∧
        (imemReadFe8 im' c1Qy).val = M.st2.y1p ∧
        (imemReadFe8 im' (c1TblY 0)).val = M.st1.tblY0 ∧
        (imemReadFe8 im' (c1TblY 1)).val = M.st2.y2p) := by
  refine coreObsIoExec_pointwise fun c₀ im₀ ⟨him0, hnt0, hnp0, hpc0⟩ => ?_
  dsimp only [c1Stages1to2Trace]
  simp only [List.flatten_cons, List.flatten_nil]
  -- 0x0000: sp = c1Sp
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0#32 = c₀ := by rw [← hpc0]; exact SRegs.toCore_ofCore hnt0 hnp0
  have hb0 := (coreObsIoExec_of_slBlock4S c1_st10_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him0) (by simp [SLBlock4PreS, c1B_0000, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0000, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  refine (hb0.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  let r₁ := { r₀ with sp := c1Sp }
  have hb1 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.1 r₁ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him0)
    (by
      simp [SLBlock4PreS, c1B_0006, Mini4PreS, SRegs.get, r₁, c1Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_0006, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set, r₁] at hb1
  rw [show c1Sp + BitVec.setWidth 32 (0 : Int64).toBitVec = c1ShAddr by decide,
    show BitVec.extractLsb' 2 10 c1ShAddr = BitVec.ofNat 10 904 by decide] at hb1
  refine (hb1.conseq (fun c im ⟨hc, himx⟩ => ⟨by simpa [r₁, c1_sp_init_eq, c1Sp] using hc, himx⟩)
    fun _ _ h => h).trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2
  rw [him2]
  let imA := im₀.writeWord (BitVec.ofNat 10 904) 0#32
  have hagA : imemAgreeOutside im₀ imA 904 905 := c1_writeWord_agree im₀ 904 0#32 (by decide)
  have himA : ImemMatchesImage imA (imgOfCore 1) := c1_imem_preserve him0 hagA (by decide)
  have hshA : imA.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) :=
    WordMem.readWord_writeWord_same im₀ _ _
  -- 0x000c: evWait(EV_INIT = 1)
  have hev0 := coreObsIoExec_evWait c1_st11_parts.2.2.2.2.1 (mask := 1#32) (by decide)
    (P := fun c im => c = { r₁ with a3 := 1#32, x27 := 1#32 }.toCore 0x000c#32 ∧ im = imA)
    (Q := fun c im => ImemMatchesImage im (imgOfCore 1) ∧ c.trapped = false ∧
      c.pendingWb = none ∧ c.pc = 0x000e#32 ∧ c.regs.get .sp = c1Sp ∧ im = imA)
    (fun c im ⟨hc, himx⟩ => by
      subst hc himx
      refine ⟨coreImemLoaded_of_imemMatchesImage 1 himA, rfl, rfl, rfl, rfl, fun _ => ?_⟩
      refine ⟨himA, rfl, rfl, ?_, rfl, rfl⟩
      dsimp only
      decide)
  refine hev0.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3,
    him3Eq⟩ => ?_)
  rw [him3Eq] at him3 ⊢
  -- 0x000e: m2h(px, R2)
  refine (c1_call_m2h c1_st11_parts.2.2.2.2.2.1 (by decide) (by decide) px ecdh4R2
    him3 hnt3 hnp3 hpc3 hsp3).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hag4⟩ => ?_)
  have hsh4 : im₄.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) := by
    rw [hag4 904 (by decide) (by decide)]; exact hshA
  -- 0x0012: evWait(4, 0)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0012#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hb4 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him4) (by simp [SLBlock4PreS, c1B_0012, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0012, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  refine (hb4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5]
  refine (c1_call_evWait c1_st11_parts.2.2.2.2.2.2.1 (by decide) (by decide) 4#32 0 (by decide)
    him4 rfl rfl rfl (by exact hsp4) rfl hsh4).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  rw [him6Eq] at him6 ⊢
  -- 0x0016: pop8_f3(c1CurY, y2M)
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x0016#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c1Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.1 r₆ im₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him6) (by simp [SLBlock4PreS, c1B_0016, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0016, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  refine (hb6.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc6.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7
  rw [him7]
  refine (c1_call_pop8 c1_pop8_f3_cert c1_st11_parts.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1CurY) (ws := w8OfNat M.st1.y2M) him6 rfl rfl rfl (by exact hsp6')
    (by simp [SRegs.toCore, BioRegs.get, hsp6', c1Sp, c1CurY]) (w8_len _) c1_stack_curY
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hy8W, hag8⟩ => ?_)
  have hy8Val : (imemReadFe8 im₈ c1CurY).val = M.st1.y2M := c1_readFe8_of_words hy8W hY2MLt
  -- 0x001a: feFreeze(c1TblY 0, c1CurY)
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x001a#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c1Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 1 him8) (by simp [SLBlock4PreS, c1B_001a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_001a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb8
  refine (hb8.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc8.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9
  rw [him9]
  refine (c1_call_feFreeze c1_st11_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1TblY 0) (xPtr := c1CurY) him8 rfl rfl rfl (by exact hsp8')
    (by simp [SRegs.toCore, BioRegs.get, hsp8', c1Sp, c1TblY])
    (by simp [SRegs.toCore, BioRegs.get, hsp8', c1Sp, c1CurY])
    (c1_stack_tblY (by decide)) (by decide) c1_stack_curY).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨him10, hnt10, hnp10, hpc10, hsp10, ht0_10, _,
      hag10⟩ => ?_)
  have ht0Val10 : (imemReadFe8 im₁₀ (c1TblY 0)).val = M.st1.tblY0 := by
    rw [ht0_10, hy8Val, ← hTblY0]
  have hsh10 : im₁₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) := by
    rw [hag10 904 (by decide) (by decide), hag8 904 (by decide) (by decide)]; exact hsh4
  -- 0x0020: syncAllC1(0 -> 1)
  refine (c1_call_syncAll c1_st11_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) 0
    him10 hnt10 hnp10 hpc10 hsp10 hsh10).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨him11, hnt11, hnp11, hpc11, hsp11, hsh11, hag11⟩ => ?_)
  -- Stage 2: 0x0022 evWait(4, 1) -> m2h -> pop8_f3(c1Qy) -> m2h -> pop8_f0(c1T0) -> feDbl -> feSub
  -- -> copy8 -> syncAllC1
  let r₁₁ := SRegs.ofCore c₁₁
  have hc11 : r₁₁.toCore 0x0022#32 = c₁₁ := by rw [← hpc11]; exact SRegs.toCore_ofCore hnt11 hnp11
  have hb11 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.1 r₁₁ im₁₁ []
    (coreImemLoaded_of_imemMatchesImage 1 him11) (by simp [SLBlock4PreS, c1B_0022, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0022, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb11
  refine (hb11.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc11.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂ ⟨hc12, him12⟩ => ?_)
  subst hc12
  rw [him12]
  refine (c1_call_evWait c1_st11_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) 4#32 1
    (by decide) him11 rfl rfl rfl (by exact hsp11) rfl hsh11).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨him13Eq, him13, hnt13, hnp13, hpc13, hsp13⟩ => ?_)
  rw [him13Eq] at him13 ⊢
  refine (c1_call_m2h c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    M.st1.pxM M.st2.dVal him13 hnt13 hnp13 hpc13 hsp13).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ ⟨him14, hnt14, hnp14, hpc14, hsp14, hag14⟩ => ?_)
  let r₁₄ := SRegs.ofCore c₁₄
  have hc14 : r₁₄.toCore 0x002a#32 = c₁₄ := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hsp14' : r₁₄.sp = c1Sp := hsp14
  have hb14 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.1 r₁₄ im₁₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him14) (by simp [SLBlock4PreS, c1B_002a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_002a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb14
  refine (hb14.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc14.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ ⟨hc15, him15⟩ => ?_)
  subst hc15
  rw [him15]
  refine (c1_call_pop8 c1_pop8_f3_cert c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (ptr := c1Qy) (ws := w8OfNat M.st2.y1p) him14 rfl rfl rfl (by exact hsp14')
    (by simp [SRegs.toCore, BioRegs.get, hsp14', c1Sp, c1Qy]) (w8_len _) c1_stack_qy
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₆ im₁₆ ⟨him16, hnt16, hnp16, hpc16, hsp16, hqy16W, hag16⟩ => ?_)
  refine (c1_call_m2h c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    M.st2.mm M.st2.dX him16 hnt16 hnp16 hpc16 hsp16).trans
    (coreObsIoExec_pointwise fun c₁₇ im₁₇ ⟨him17, hnt17, hnp17, hpc17, hsp17, hag17⟩ => ?_)
  let r₁₇ := SRegs.ofCore c₁₇
  have hc17 : r₁₇.toCore 0x0032#32 = c₁₇ := by rw [← hpc17]; exact SRegs.toCore_ofCore hnt17 hnp17
  have hsp17' : r₁₇.sp = c1Sp := hsp17
  have hb17 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.1 r₁₇ im₁₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him17) (by simp [SLBlock4PreS, c1B_0032, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0032, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb17
  refine (hb17.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc17.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₈ im₁₈ ⟨hc18, him18⟩ => ?_)
  subst hc18
  rw [him18]
  refine (c1_call_pop8 c1_pop8_f0_cert c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (ptr := c1T0) (ws := w8OfNat M.st2.pVal) him17 rfl rfl rfl (by exact hsp17')
    (by simp [SRegs.toCore, BioRegs.get, hsp17', c1Sp, c1T0]) (w8_len _) c1_stack_t0
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₉ im₁₉ ⟨him19, hnt19, hnp19, hpc19, hsp19, ht0_19W, hag19⟩ => ?_)
  let r₁₉ := SRegs.ofCore c₁₉
  have hc19 : r₁₉.toCore 0x0036#32 = c₁₉ := by rw [← hpc19]; exact SRegs.toCore_ofCore hnt19 hnp19
  have hsp19' : r₁₉.sp = c1Sp := hsp19
  have hb19 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.1 r₁₉ im₁₉ []
    (coreImemLoaded_of_imemMatchesImage 1 him19) (by simp [SLBlock4PreS, c1B_0036, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0036, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb19
  refine (hb19.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc19.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₀ im₂₀ ⟨hc20, him20⟩ => ?_)
  subst hc20
  rw [him20]
  refine (c1_call_feDbl c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1T0) (xPtr := c1T0) him19 rfl rfl rfl (by exact hsp19')
    (by simp [SRegs.toCore, BioRegs.get, hsp19', c1Sp, c1T0])
    (by simp [SRegs.toCore, BioRegs.get, hsp19', c1Sp, c1T0])
    c1_stack_t0 (by decide) ⟨c1_local_of_stack c1_stack_t0.1, c1_stack_t0.2⟩ (.inl rfl)).trans
    (coreObsIoExec_pointwise fun c₂₁ im₂₁ ⟨him21, hnt21, hnp21, hpc21, hsp21, ht0_21, hag21⟩ => ?_)
  have ht0Val21 : (imemReadFe8 im₂₁ c1T0).val = M.st2.twoP := by
    rw [ht0_21, c1_readFe8_of_words ht0_19W hPValLt, ← hTwoP]
  have hqyVal21 : (imemReadFe8 im₂₁ c1Qy).val = M.st2.y1p := by
    rw [c1_readFe8_of_agree hag21 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag19 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag17 (by decide) (by decide) (by decide)]
    exact c1_readFe8_of_words hqy16W hY1pLt
  let r₂₁ := SRegs.ofCore c₂₁
  have hc21 : r₂₁.toCore 0x003c#32 = c₂₁ := by rw [← hpc21]; exact SRegs.toCore_ofCore hnt21 hnp21
  have hsp21' : r₂₁.sp = c1Sp := hsp21
  have hb21 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.1 r₂₁ im₂₁ []
    (coreImemLoaded_of_imemMatchesImage 1 him21) (by simp [SLBlock4PreS, c1B_003c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_003c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb21
  refine (hb21.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc21.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₂ im₂₂ ⟨hc22, him22⟩ => ?_)
  subst hc22
  rw [him22]
  refine (c1_call_feSub c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1CurY) (xPtr := c1T0) (yPtr := c1Qy) him21 rfl rfl rfl (by exact hsp21')
    (by simp [SRegs.toCore, BioRegs.get, hsp21', c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp21', c1Sp, c1T0])
    (by simp [SRegs.toCore, BioRegs.get, hsp21', c1Sp, c1Qy])
    c1_stack_curY (by decide) c1_stack_t0 c1_stack_qy).trans
    (coreObsIoExec_pointwise fun c₂₃ im₂₃ ⟨him23, hnt23, hnp23, hpc23, hsp23, hy23, hag23⟩ => ?_)
  have hy23Val : (imemReadFe8 im₂₃ c1CurY).val = M.st2.y2p := by
    rw [hy23, ht0Val21, hqyVal21, ← hY2p]
  let r₂₃ := SRegs.ofCore c₂₃
  have hc23 : r₂₃.toCore 0x0044#32 = c₂₃ := by rw [← hpc23]; exact SRegs.toCore_ofCore hnt23 hnp23
  have hsp23' : r₂₃.sp = c1Sp := hsp23
  have hb23 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.1 r₂₃ im₂₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him23) (by simp [SLBlock4PreS, c1B_0044, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0044, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb23
  refine (hb23.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc23.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₄ im₂₄ ⟨hc24, him24⟩ => ?_)
  subst hc24
  rw [him24]
  refine (c1_call_copy8 c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (src := c1CurY) (dst := c1TblY 1) him23 rfl rfl rfl (by exact hsp23')
    (by simp [SRegs.toCore, BioRegs.get, hsp23', c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp23', c1Sp, c1TblY])
    ⟨c1_local_of_stack c1_stack_curY.1, c1_stack_curY.2⟩ (c1_stack_tblY (by decide)) (by decide)
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₂₅ im₂₅ ⟨him25, hnt25, hnp25, hpc25, hsp25, ht1_25, hag25⟩ => ?_)
  have hsh25 : im₂₅.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 1) := by
    rw [hag25 904 (by decide) (by decide), hag23 904 (by decide) (by decide),
      hag21 904 (by decide) (by decide), hag19 904 (by decide) (by decide),
      hag17 904 (by decide) (by decide), hag16 904 (by decide) (by decide),
      hag14 904 (by decide) (by decide)]
    exact hsh11
  refine (c1_call_syncAll c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) 1 him25 hnt25 hnp25 hpc25 hsp25 hsh25).trans
    (coreObsIoExec_pointwise fun c₂₆ im₂₆ ⟨him26, hnt26, hnp26, hpc26, hsp26, hsh26, hag26⟩ => ?_)
  -- 0x004c: S_WIN = 2
  let r₂₆ := SRegs.ofCore c₂₆
  have hc26 : r₂₆.toCore 0x004c#32 = c₂₆ := by rw [← hpc26]; exact SRegs.toCore_ofCore hnt26 hnp26
  have hsp26' : r₂₆.sp = c1Sp := hsp26
  have hb26 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.1 r₂₆ im₂₆ []
    (coreImemLoaded_of_imemMatchesImage 1 him26)
    (by
      simp [SLBlock4PreS, c1B_004c, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp26', c1Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_004c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb26
  rw [show r₂₆.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp26']; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide] at hb26
  refine (hb26.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc26.symm, himx⟩) fun _ _ h => h).trans
    (CoreObsIoExec.nil fun c' im' ⟨hc', him'⟩ => ?_)
  subst hc'
  rw [him']
  let imF := im₂₆.writeWord (BitVec.ofNat 10 905) 2#32
  have hagF : imemAgreeOutside im₂₆ imF 905 906 := c1_writeWord_agree im₂₆ 905 2#32 (by decide)
  have himF : ImemMatchesImage imF (imgOfCore 1) := c1_imem_preserve him26 hagF (by decide)
  have hshF : imF.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 2) := by
    rw [hagF 904 (by decide) (by decide)]; exact hsh26
  have hwinF : imF.readWord (BitVec.ofNat 10 905) = 2#32 :=
    WordMem.readWord_writeWord_same im₂₆ _ _
  have hyF : (imemReadFe8 imF c1CurY).val = M.st2.y2p := by
    rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag26 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag25 (by decide) (by decide) (by decide), hy23Val]
  have hqyF : (imemReadFe8 imF c1Qy).val = M.st2.y1p := by
    rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag26 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag25 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag23 (by decide) (by decide) (by decide), hqyVal21]
  have ht0F : (imemReadFe8 imF (c1TblY 0)).val = M.st1.tblY0 := by
    rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag26 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag25 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag23 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag21 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag19 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag17 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag16 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag14 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag11 (by decide) (by decide) (by decide), ht0Val10]
  have ht1F : (imemReadFe8 imF (c1TblY 1)).val = M.st2.y2p := by
    rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag26 (by decide) (by decide) (by decide), ht1_25, hy23Val]
  exact ⟨himF, rfl, rfl, rfl, hsp26', hshF, hwinF, hyF, hqyF, ht0F, ht1F⟩

/-! ## 3. Stage 3 ZADDU Iteration & Stages 3–4 (`0x0050..0x00c8`) -/

private theorem c1_br_00be_t :
    (BitVec.ofNat 32 0x00be + (-110 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 0x0050 := by decide +kernel

private theorem c1_br_00be_f :
    (BitVec.ofNat 32 0x00be + BitVec.ofNat 32 4) &&& ~~~1#32 =
      BitVec.ofNat 32 0x00c2 := by decide +kernel

private theorem c1_br_011a_t :
    (BitVec.ofNat 32 0x011a + (-80 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 0x00ca := by decide +kernel

private theorem c1_br_011a_f :
    (BitVec.ofNat 32 0x011a + BitVec.ofNat 32 4) &&& ~~~1#32 =
      BitVec.ofNat 32 0x011e := by decide +kernel

private theorem c1_br_0132_t :
    (BitVec.ofNat 32 0x0132 + (-12 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 0x0126 := by decide +kernel

private theorem c1_br_0132_f :
    (BitVec.ofNat 32 0x0132 + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 0x0134 := by decide +kernel

noncomputable def c1ZadduPart1Trace (b : Fin 3) (zs : Ecdh4ZadduStep) : List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x0050#32, none, .pure), (0x0052#32, none, .pure), (0x0054#32, none, .pure),
     (0x0056#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1T0 c1CurY c1Qy 0x0058#32,
    [(0x0058#32, none, .pure), (0x005a#32, none, .pure), (0x005c#32, none, .pure)],
    feSqrCompactTrace 0x092c 0x06fc#32 0x0424#32 c1Sp c1T1 c1T0 0x0060#32,
    [(0x0060#32, none, .pure), (0x0062#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< sh),
    [(0x0064#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 zs.xIn 4) (limb32 zs.xIn 5) (limb32 zs.xIn 6)
      (limb32 zs.xIn 7) (w8OfNat zs.cVal),
    [(0x0068#32, none, .pure), (0x006a#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (8#32 <<< sh),
    [(0x006c#32, none, .pure), (0x006e#32, none, .pure)],
    push8Trace 0x036c 1 c1T1 (w8OfNat zs.rp2),
    [(0x0070#32, none, .pure), (0x0072#32, none, .pure)],
    push8Trace 0x036c 1 c1T0 (w8OfNat zs.rp),
    [(0x0074#32, none, .pure), (0x0076#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (16#32 <<< sh),
    [(0x0078#32, none, .pure), (0x007a#32, none, .pure)],
    push8Trace 0x0380 2 c1Qy (w8OfNat zs.qyIn),
    [(0x007c#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 zs.rp 4) (limb32 zs.rp 5) (limb32 zs.rp 6)
      (limb32 zs.rp 7) (w8OfNat zs.dW) ].flatten

noncomputable def c1ZadduPart2Trace (b : Fin 3) (idx : Nat) (zs : Ecdh4ZadduStep) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x0080#32, none, .pure), (0x0082#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat zs.uVal),
    [(0x0084#32, none, .pure), (0x0088#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (64#32 <<< sh),
    [(0x008a#32, none, .pure), (0x008c#32, none, .pure)],
    pop8Trace 0x03a8 2 c1T1 (w8OfNat zs.tVal),
    [(0x008e#32, none, .pure), (0x0090#32, none, .pure)],
    pop8Trace 0x03bc 3 c1Qy (w8OfNat zs.qyNew),
    [(0x0092#32, none, .pure), (0x0094#32, none, .pure), (0x0096#32, none, .pure),
     (0x0098#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1T0 c1T0 c1T1 0x009a#32,
    [(0x009a#32, none, .pure), (0x009c#32, none, .pure), (0x009e#32, none, .pure)],
    feDblTrace 0x05f4 c1CurY c1T0,
    [(0x00a0#32, some (false, c1IterAddr, 4), .pure), (0x00a2#32, none, .pure),
     (0x00a4#32, none, .pure), (0x00a6#32, none, .pure),
     (0x00aa#32, none, .pure), (0x00ac#32, none, .pure)],
    copy8Trace 0x0418 0x0c94 c1CurY (c1TblY idx),
    [(0x00ae#32, none, .pure), (0x00b2#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (128#24 <<< sh),
    [(0x00b4#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr sh,
    [(0x00b6#32, some (false, c1IterAddr, 4), .pure), (0x00b8#32, none, .pure),
     (0x00ba#32, some (true, c1IterAddr, 4), .pure), (0x00bc#32, none, .pure),
     (0x00be#32, none, .pure)] ].flatten

private theorem c1ZadduIterTrace_split (b : Fin 3) (idx : Nat) (zs : Ecdh4ZadduStep) :
    c1ZadduIterTrace b idx zs = c1ZadduPart1Trace b zs ++ c1ZadduPart2Trace b idx zs := by
  unfold c1ZadduIterTrace c1ZadduPart1Trace c1ZadduPart2Trace
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem c1_zaddu_part1_exec (b : Fin 3) (zs : Ecdh4ZadduStep)
    (hRp : zs.rp = ecdh4Sub zs.yIn zs.qyIn) (hRp2 : zs.rp2 = ecdh4Sqr zs.rp)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0050#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hy0 : (imemReadFe8 im₀ c1CurY).val = zs.yIn)
    (hqy0 : (imemReadFe8 im₀ c1Qy).val = zs.qyIn) :
    CoreObsIoExec 1 (c1ZadduPart1Trace b zs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0080#32 ∧ c'.regs.get .sp = c1Sp ∧
        (∀ w : Nat, w < 1024 → w = 904 ∨ w = 905 ∨ (912 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only [c1ZadduPart1Trace]
  simp only [List.flatten_cons, List.flatten_nil]
  -- 0x0050: feSub(c1T0, c1CurY, c1Qy)
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0050#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c1Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him) (by simp [SLBlock4PreS, c1B_0050, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0050, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  refine (hb0.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  refine (c1_call_feSub c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (outPtr := c1T0) (xPtr := c1CurY) (yPtr := c1Qy) him rfl rfl rfl (by exact hsp0)
    (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1T0])
    (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1Qy])
    c1_stack_t0 (by decide) c1_stack_curY c1_stack_qy).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hrp2, hag2⟩ => ?_)
  have hrp2Eq : (imemReadFe8 im₂ c1T0).val = zs.rp := by rw [hrp2, hy0, hqy0, ← hRp]
  -- 0x0058: feSqr(c1T1, c1T0)
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x0058#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c1Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him2) (by simp [SLBlock4PreS, c1B_0058, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0058, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  refine (hb2.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc2.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3
  rw [him3]
  refine (c1_call_feSqr c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (outPtr := c1T1) (xPtr := c1T0) him2 rfl rfl rfl (by exact hsp2')
    (by simp [SRegs.toCore, BioRegs.get, hsp2', c1Sp, c1T1])
    (by simp [SRegs.toCore, BioRegs.get, hsp2', c1Sp, c1T0])
    c1_stack_t1 (by decide) ⟨c1_local_of_stack c1_stack_t0.1, c1_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hrp2_4, hag4⟩ => ?_)
  have hrp2Val4 : (imemReadFe8 im₄ c1T1).val = zs.rp2 := by rw [hrp2_4, hrp2Eq, ← hRp2]
  have hsh4 : im₄.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag4 904 (by decide) (by decide) (by decide), hag2 904 (by decide) (by decide)]; exact hsh
  -- 0x0060: evWait(4) -> 0x0064: m2h(xIn, cVal) -> 0x0068: evWait(8)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0060#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hb4 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him4) (by simp [SLBlock4PreS, c1B_0060, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0060, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  refine (hb4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5]
  refine (c1_call_evWait c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) 4#32 b (c1_ev_nz_pre 4#32 b (by simp)) him4 rfl rfl rfl (by exact hsp4) rfl
    hsh4).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  rw [him6Eq] at him6 ⊢
  refine (c1_call_m2h c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) zs.xIn zs.cVal him6 hnt6 hnp6 hpc6 hsp6).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7, hnt7, hnp7, hpc7, hsp7, hag7⟩ => ?_)
  have hsh7 : im₇.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag7 904 (by decide) (by decide)]; exact hsh4
  let r₇ := SRegs.ofCore c₇
  have hc7 : r₇.toCore 0x0068#32 = c₇ := by rw [← hpc7]; exact SRegs.toCore_ofCore hnt7 hnp7
  have hb7 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₇ im₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him7) (by simp [SLBlock4PreS, c1B_0068, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0068, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb7
  refine (hb7.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc7.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8
  rw [him8]
  refine (c1_call_evWait c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) 8#32 b (c1_ev_nz_pre 8#32 b (by simp)) him7 rfl rfl rfl (by exact hsp7) rfl
    hsh7).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9Eq, him9, hnt9, hnp9, hpc9, hsp9⟩ => ?_)
  rw [him9Eq] at him9 ⊢
  -- 0x006c: push8_f1(c1T1 = rp2) -> 0x0070: push8_f1(c1T0 = rp) -> 0x0074: evWait(16) -> 0x0078:
  -- push8_f2(c1Qy)
  have ht1W7 : imemReadWords im₇ c1T1 8 = w8OfNat zs.rp2 := by
    rw [imemReadWords_eq_w8OfNat, c1_readFe8_of_agree hag7 (by decide) (by decide) (by decide),
      hrp2Val4]
  have ht0W7 : imemReadWords im₇ c1T0 8 = w8OfNat zs.rp := by
    rw [imemReadWords_eq_w8OfNat, c1_readFe8_of_agree hag7 (by decide) (by decide) (by decide),
      c1_readFe8_of_two hag4 (by decide) (by decide) (by decide) (by decide), hrp2Eq]
  have hqyW7 : imemReadWords im₇ c1Qy 8 = w8OfNat zs.qyIn := by
    rw [imemReadWords_eq_w8OfNat, c1_readFe8_of_agree hag7 (by decide) (by decide) (by decide),
      c1_readFe8_of_two hag4 (by decide) (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag2 (by decide) (by decide) (by decide), hqy0]
  let r₉ := SRegs.ofCore c₉
  have hc9 : r₉.toCore 0x006c#32 = c₉ := by rw [← hpc9]; exact SRegs.toCore_ofCore hnt9 hnp9
  have hsp9' : r₉.sp = c1Sp := hsp9
  have hb9 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₉ im₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him9) (by simp [SLBlock4PreS, c1B_006c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_006c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb9
  refine (hb9.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc9.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨hc10, him10⟩ => ?_)
  subst hc10
  rw [him10]
  refine (c1_call_push8 c1_push8_f1_cert
    c1_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by decide) (by decide) (ptr := c1T1) him9 rfl rfl rfl (by exact hsp9')
    (by simp [SRegs.toCore, BioRegs.get, hsp9', c1Sp, c1T1]) ht1W7
    ⟨c1_local_of_stack c1_stack_t1.1, c1_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨him11Eq, him11, hnt11, hnp11, hpc11, hsp11⟩ => ?_)
  rw [him11Eq] at him11 ⊢
  let r₁₁ := SRegs.ofCore c₁₁
  have hc11 : r₁₁.toCore 0x0070#32 = c₁₁ := by rw [← hpc11]; exact SRegs.toCore_ofCore hnt11 hnp11
  have hsp11' : r₁₁.sp = c1Sp := hsp11
  have hb11 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₁₁ im₇ [] (coreImemLoaded_of_imemMatchesImage 1 him11)
    (by simp [SLBlock4PreS, c1B_0070, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0070, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb11
  refine (hb11.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc11.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂ ⟨hc12, him12⟩ => ?_)
  subst hc12
  rw [him12]
  refine (c1_call_push8 c1_push8_f1_cert c1_st12_parts.1 (by decide) (by decide)
    (ptr := c1T0) him11 rfl rfl rfl (by exact hsp11')
    (by simp [SRegs.toCore, BioRegs.get, hsp11', c1Sp, c1T0]) ht0W7
    ⟨c1_local_of_stack c1_stack_t0.1, c1_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨him13Eq, him13, hnt13, hnp13, hpc13, hsp13⟩ => ?_)
  rw [him13Eq] at him13 ⊢
  let r₁₃ := SRegs.ofCore c₁₃
  have hc13 : r₁₃.toCore 0x0074#32 = c₁₃ := by rw [← hpc13]; exact SRegs.toCore_ofCore hnt13 hnp13
  have hb13 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₁₃ im₇ [] (coreImemLoaded_of_imemMatchesImage 1 him13)
    (by simp [SLBlock4PreS, c1B_0074, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0074, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb13
  refine (hb13.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc13.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ ⟨hc14, him14⟩ => ?_)
  subst hc14
  rw [him14]
  refine (c1_call_evWait c1_st12_parts.2.1 (by decide) (by decide) 16#32 b
    (c1_ev_nz_pre 16#32 b (by simp)) him13 rfl rfl rfl (by exact hsp13) rfl hsh7).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ ⟨him15Eq, him15, hnt15, hnp15, hpc15, hsp15⟩ => ?_)
  rw [him15Eq] at him15 ⊢
  let r₁₅ := SRegs.ofCore c₁₅
  have hc15 : r₁₅.toCore 0x0078#32 = c₁₅ := by rw [← hpc15]; exact SRegs.toCore_ofCore hnt15 hnp15
  have hsp15' : r₁₅.sp = c1Sp := hsp15
  have hb15 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₁₅ im₇ [] (coreImemLoaded_of_imemMatchesImage 1 him15)
    (by simp [SLBlock4PreS, c1B_0078, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0078, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb15
  refine (hb15.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc15.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₆ im₁₆ ⟨hc16, him16⟩ => ?_)
  subst hc16
  rw [him16]
  refine (c1_call_push8 c1_push8_f2_cert c1_st12_parts.2.2.1 (by decide) (by decide)
    (ptr := c1Qy) him15 rfl rfl rfl (by exact hsp15')
    (by simp [SRegs.toCore, BioRegs.get, hsp15', c1Sp, c1Qy]) hqyW7
    ⟨c1_local_of_stack c1_stack_qy.1, c1_stack_qy.2⟩).trans
    (coreObsIoExec_pointwise fun c₁₇ im₁₇ ⟨him17Eq, him17, hnt17, hnp17, hpc17, hsp17⟩ => ?_)
  rw [him17Eq] at him17 ⊢
  -- 0x007c: m2h(rp, dW)
  rw [List.append_nil]
  refine (c1_call_m2h c1_st12_parts.2.2.2.1 (by decide) (by decide) zs.rp zs.dW
    him17 hnt17 hnp17 hpc17 hsp17).conseq (fun _ _ h => h)
    fun c₁₈ im₁₈ ⟨him18, hnt18, hnp18, hpc18, hsp18, hag18⟩ => ?_
  refine ⟨him18, hnt18, hnp18, hpc18, hsp18, fun w hw hrg => ?_⟩
  have hne : (w < 884 ∨ 904 ≤ w) ∧ (w < 992 ∨ 1024 ≤ w) := by omega
  rw [hag18 w hw (by omega), hag7 w hw (by omega), hag4 w hw (by omega) (by simp [c1T1]; omega),
    hag2 w hw (by simp [c1T0]; omega)]

private theorem c1_zaddu_part2_exec (b : Fin 3) (idx : Nat) (hidx2 : 2 ≤ idx) (hidxLt : idx < 8)
    (zs : Ecdh4ZadduStep) (tblY : Nat → Nat)
    (hULt : zs.uVal < 2 ^ 256) (hTLt : zs.tVal < 2 ^ 256) (hQyNewLt : zs.qyNew < 2 ^ 256)
    (hY3 : zs.y3 = ecdh4Dbl (ecdh4Sub zs.uVal zs.tVal))
    {c₁₈ : BioCoreState} {im₁₈ : Imem}
    (him18 : ImemMatchesImage im₁₈ (imgOfCore 1))
    (hnt18 : c₁₈.trapped = false) (hnp18 : c₁₈.pendingWb = none)
    (hpc18 : c₁₈.pc = 0x0080#32) (hsp18 : c₁₈.regs.get .sp = c1Sp)
    (hsh18 : im₁₈.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hwin18 : im₁₈.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx)
    (htbl18 : ∀ i < idx, (imemReadFe8 im₁₈ (c1TblY i)).val = tblY i) :
    CoreObsIoExec 1 (c1ZadduPart2Trace b idx zs)
      (fun c im => c = c₁₈ ∧ im = im₁₈)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if idx = 7 then 0x00c2#32 else 0x0050#32) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (idx + 1) ∧
        (imemReadFe8 im' c1CurY).val = zs.y3 ∧
        (imemReadFe8 im' c1Qy).val = zs.qyNew ∧
        (∀ i < idx + 1, (imemReadFe8 im' (c1TblY i)).val =
          if i = idx then zs.y3 else tblY i)) := by
  dsimp only [c1ZadduPart2Trace]
  simp only [List.flatten_cons, List.flatten_nil]
  let r₁₈ := SRegs.ofCore c₁₈
  have hc18 : r₁₈.toCore 0x0080#32 = c₁₈ := by rw [← hpc18]; exact SRegs.toCore_ofCore hnt18 hnp18
  have hsp18' : r₁₈.sp = c1Sp := hsp18
  have hb18 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₁₈ im₁₈ [] (coreImemLoaded_of_imemMatchesImage 1 him18)
    (by simp [SLBlock4PreS, c1B_0080, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0080, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb18
  refine (hb18.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc18.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₉ im₁₉ ⟨hc19, him19⟩ => ?_)
  subst hc19
  rw [him19]
  refine (c1_call_pop8 c1_pop8_f0_cert c1_st12_parts.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1T0) (ws := w8OfNat zs.uVal) him18 rfl rfl rfl (by exact hsp18')
    (by simp [SRegs.toCore, BioRegs.get, hsp18', c1Sp, c1T0]) (w8_len _) c1_stack_t0
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₂₀ im₂₀ ⟨him20, hnt20, hnp20, hpc20, hsp20, hu20W, hag20⟩ => ?_)
  have hsh20 : im₂₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag20 904 (by decide) (by decide)]; exact hsh18
  let r₂₀ := SRegs.ofCore c₂₀
  have hc20 : r₂₀.toCore 0x0084#32 = c₂₀ := by rw [← hpc20]; exact SRegs.toCore_ofCore hnt20 hnp20
  have hb20 := (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₂₀ im₂₀ [] (coreImemLoaded_of_imemMatchesImage 1 him20)
    (by simp [SLBlock4PreS, c1B_0084, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0084, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb20
  refine (hb20.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc20.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₁ im₂₁ ⟨hc21, him21⟩ => ?_)
  subst hc21
  rw [him21]
  refine (c1_call_evWait c1_st12_parts.2.2.2.2.2.1 (by decide) (by decide) 64#32 b
    (c1_ev_nz_pre 64#32 b (by simp)) him20 rfl rfl rfl (by exact hsp20) rfl hsh20).trans
    (coreObsIoExec_pointwise fun c₂₂ im₂₂ ⟨him22Eq, him22, hnt22, hnp22, hpc22, hsp22⟩ => ?_)
  rw [him22Eq] at him22 ⊢
  let r₂₂ := SRegs.ofCore c₂₂
  have hc22 : r₂₂.toCore 0x008a#32 = c₂₂ := by rw [← hpc22]; exact SRegs.toCore_ofCore hnt22 hnp22
  have hsp22' : r₂₂.sp = c1Sp := hsp22
  have hb22 :=
    (coreObsIoExec_of_slBlock4S c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₂₂ im₂₀ [] (coreImemLoaded_of_imemMatchesImage 1 him22)
    (by simp [SLBlock4PreS, c1B_008a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_008a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb22
  refine (hb22.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc22.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₃ im₂₃ ⟨hc23, him23⟩ => ?_)
  subst hc23
  rw [him23]
  refine (c1_call_pop8 c1_pop8_f2_cert c1_st12_parts.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1T1) (ws := w8OfNat zs.tVal) him22 rfl rfl rfl (by exact hsp22')
    (by simp [SRegs.toCore, BioRegs.get, hsp22', c1Sp, c1T1]) (w8_len _) c1_stack_t1
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₂₄ im₂₄ ⟨him24, hnt24, hnp24, hpc24, hsp24, ht24W, hag24⟩ => ?_)
  let r₂₄ := SRegs.ofCore c₂₄
  have hc24 : r₂₄.toCore 0x008e#32 = c₂₄ := by rw [← hpc24]; exact SRegs.toCore_ofCore hnt24 hnp24
  have hsp24' : r₂₄.sp = c1Sp := hsp24
  have hb24 := (coreObsIoExec_of_slBlock4S
    c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂₄ im₂₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him24) (by simp [SLBlock4PreS, c1B_008e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_008e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb24
  refine (hb24.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc24.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₅ im₂₅ ⟨hc25, him25⟩ => ?_)
  subst hc25
  rw [him25]
  refine (c1_call_pop8 c1_pop8_f3_cert c1_st12_parts.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1Qy) (ws := w8OfNat zs.qyNew) him24 rfl rfl rfl (by exact hsp24')
    (by simp [SRegs.toCore, BioRegs.get, hsp24', c1Sp, c1Qy]) (w8_len _) c1_stack_qy
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₂₆ im₂₆ ⟨him26, hnt26, hnp26, hpc26, hsp26, hqy26W, hag26⟩ => ?_)
  -- 0x0092: feSub(c1T0, c1T0, c1T1) -> feDbl(c1CurY, c1T0) -> copy8(c1CurY -> c1TblY idx)
  have hu26 : (imemReadFe8 im₂₆ c1T0).val = zs.uVal := by
    rw [c1_readFe8_of_agree hag26 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag24 (by decide) (by decide) (by decide)]
    exact c1_readFe8_of_words hu20W hULt
  have ht26 : (imemReadFe8 im₂₆ c1T1).val = zs.tVal := by
    rw [c1_readFe8_of_agree hag26 (by decide) (by decide) (by decide)]
    exact c1_readFe8_of_words ht24W hTLt
  let r₂₆ := SRegs.ofCore c₂₆
  have hc26 : r₂₆.toCore 0x0092#32 = c₂₆ := by rw [← hpc26]; exact SRegs.toCore_ofCore hnt26 hnp26
  have hsp26' : r₂₆.sp = c1Sp := hsp26
  have hb26 := (coreObsIoExec_of_slBlock4S
    c1_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r₂₆ im₂₆ []
    (coreImemLoaded_of_imemMatchesImage 1 him26) (by simp [SLBlock4PreS, c1B_0092, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0092, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb26
  refine (hb26.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc26.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₇ im₂₇ ⟨hc27, him27⟩ => ?_)
  subst hc27
  rw [him27]
  refine (c1_call_feSub c1_st12_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1T0) (xPtr := c1T0) (yPtr := c1T1) him26 rfl rfl rfl (by exact hsp26')
    (by simp [SRegs.toCore, BioRegs.get, hsp26', c1Sp, c1T0])
    (by simp [SRegs.toCore, BioRegs.get, hsp26', c1Sp, c1T0])
    (by simp [SRegs.toCore, BioRegs.get, hsp26', c1Sp, c1T1])
    c1_stack_t0 (by decide) c1_stack_t0 c1_stack_t1).trans
    (coreObsIoExec_pointwise fun c₂₈ im₂₈ ⟨him28, hnt28, hnp28, hpc28, hsp28, ht0_28, hag28⟩ => ?_)
  let r₂₈ := SRegs.ofCore c₂₈
  have hc28 : r₂₈.toCore 0x009a#32 = c₂₈ := by rw [← hpc28]; exact SRegs.toCore_ofCore hnt28 hnp28
  have hsp28' : r₂₈.sp = c1Sp := hsp28
  have hb28 := (coreObsIoExec_of_slBlock4S c1_st11_parts.1 r₂₈ im₂₈ []
    (coreImemLoaded_of_imemMatchesImage 1 him28) (by simp [SLBlock4PreS, c1B_009a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_009a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb28
  refine (hb28.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc28.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₉ im₂₉ ⟨hc29, him29⟩ => ?_)
  subst hc29
  rw [him29]
  refine (c1_call_feDbl c1_st12_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1CurY) (xPtr := c1T0) him28 rfl rfl rfl (by exact hsp28')
    (by simp [SRegs.toCore, BioRegs.get, hsp28', c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp28', c1Sp, c1T0])
    c1_stack_curY (by decide) ⟨c1_local_of_stack c1_stack_t0.1, c1_stack_t0.2⟩
    (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₃₀ im₃₀ ⟨him30, hnt30, hnp30, hpc30, hsp30, hy30, hag30⟩ => ?_)
  have hy30Val : (imemReadFe8 im₃₀ c1CurY).val = zs.y3 := by
    rw [hy30, ht0_28, hu26, ht26, ← hY3]
  have hpres30 : ∀ w : Nat, w < 1024 → w = 904 ∨ w = 905 ∨ (912 ≤ w ∧ w < 976) →
      im₃₀.readWord (BitVec.ofNat 10 w) = im₁₈.readWord (BitVec.ofNat 10 w) := by
    intro w hw hrg
    have hne : (w < 976 ∨ 1024 ≤ w) := by omega
    rw [hag30 w hw (by simp [c1CurY]; omega), hag28 w hw (by simp [c1T0]; omega),
      hag26 w hw (by simp [c1Qy]; omega), hag24 w hw (by simp [c1T1]; omega),
      hag20 w hw (by simp [c1T0]; omega)]
  have hwin30 : im₃₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx := by
    rw [hpres30 905 (by decide) (by decide)]; exact hwin18
  -- 0x00a0: copy8(c1CurY -> c1TblY idx)
  let r₃₀ := SRegs.ofCore c₃₀
  have hc30 : r₃₀.toCore 0x00a0#32 = c₃₀ := by rw [← hpc30]; exact SRegs.toCore_ofCore hnt30 hnp30
  have hsp30' : r₃₀.sp = c1Sp := hsp30
  have hb30 := (coreObsIoExec_of_slBlock4S c1_st11_parts.2.1 r₃₀ im₃₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him30)
    (by simp [SLBlock4PreS, c1B_00a0, Mini4PreS, SRegs.get, hsp30', c1Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c1B_00a0, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb30
  have hptr31 : r₃₀.sp + ((BitVec.ofNat 32 idx + BitVec.setWidth 32 (1 : Int64).toBitVec) <<<
      (5 : Int64).toBitVec.toNat) = c1TblY idx := by
    rw [hsp30']
    exact c1_tblY_ptr_add hidxLt
  rw [show r₃₀.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp30']; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide, hwin30, hptr31] at hb30
  refine (hb30.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc30.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₁ im₃₁ ⟨hc31, him31⟩ => ?_)
  subst hc31
  rw [him31]
  have hdisj31 : c1CurY.toNat / 4 + 8 ≤ (c1TblY idx).toNat / 4 ∨
      (c1TblY idx).toNat / 4 + 8 ≤ c1CurY.toNat / 4 :=
    .inr (c1_tblY_disj_ge hidxLt (by decide))
  refine (c1_call_copy8 c1_st12_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (src := c1CurY) (dst := c1TblY idx) him30 rfl rfl rfl (by exact hsp30')
    (by simp [SRegs.toCore, BioRegs.get, hsp30', c1Sp, c1CurY]) rfl
    ⟨c1_local_of_stack c1_stack_curY.1, c1_stack_curY.2⟩ (c1_stack_tblY hidxLt)
    (by have := c1_tblY_toNat hidxLt; omega) hdisj31).trans
    (coreObsIoExec_pointwise fun c₃₂ im₃₂ ⟨him32, hnt32, hnp32, hpc32, hsp32, htbl32, hag32⟩ => ?_)
  have hsh32 : im₃₂.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag32 904 (by decide) (.inl (by have := c1_tblY_toNat hidxLt; omega)),
      hpres30 904 (by decide) (by decide)]
    exact hsh18
  -- 0x00ae: evSet(128, b) -> 0x00b4: evAdv(b -> nextBank3 b)
  let r₃₂ := SRegs.ofCore c₃₂
  have hc32 : r₃₂.toCore 0x00ae#32 = c₃₂ := by rw [← hpc32]; exact SRegs.toCore_ofCore hnt32 hnp32
  have hb32 := (coreObsIoExec_of_slBlock4S c1_st11_parts.2.2.1 r₃₂ im₃₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him32) (by simp [SLBlock4PreS, c1B_00ae, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_00ae, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb32
  refine (hb32.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc32.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₃ im₃₃ ⟨hc33, him33⟩ => ?_)
  subst hc33
  rw [him33]
  rw [← c1_evSet_mask 128#32 128#24 b (.inr ⟨rfl, rfl⟩)]
  refine (c1_call_evSet c1_st12_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) 128#32 b
    him32 rfl rfl rfl (by exact hsp32) rfl hsh32).trans
    (coreObsIoExec_pointwise fun c₃₄ im₃₄ ⟨him34Eq, him34, hnt34, hnp34, hpc34, hsp34⟩ => ?_)
  rw [him34Eq] at him34 ⊢
  refine (c1_call_evAdv c1_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) b
    him34 hnt34 hnp34 hpc34 hsp34 hsh32).trans
    (coreObsIoExec_pointwise fun c₃₅ im₃₅ ⟨him35, hnt35, hnp35, hpc35, hsp35, hsh35, hag35⟩ => ?_)
  have hwin35 : im₃₅.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx := by
    rw [hag35 905 (by decide) (by decide),
      hag32 905 (by decide) (.inl (by have := c1_tblY_toNat hidxLt; omega)), hwin30]
  -- 0x00b6: S_WIN = idx + 1; blt a0, 8, -110
  let r₃₅ := SRegs.ofCore c₃₅
  have hc35 : r₃₅.toCore 0x00b6#32 = c₃₅ := by rw [← hpc35]; exact SRegs.toCore_ofCore hnt35 hnp35
  have hsp35' : r₃₅.sp = c1Sp := hsp35
  have hb35 := (coreObsIoExec_of_slBlock4S c1_st11_parts.2.2.2.1 r₃₅ im₃₅ []
    (coreImemLoaded_of_imemMatchesImage 1 him35)
    (by
      simp [SLBlock4PreS, c1B_00b6, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp35', c1Sp,
        isLocalWordAddr, isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_00b6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb35
  have hidx1 : BitVec.ofNat 32 idx + BitVec.setWidth 32 (1 : Int64).toBitVec =
      BitVec.ofNat 32 (idx + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (BitVec.setWidth 32 (1 : Int64).toBitVec).toNat = 1 := by decide
    rw [h1]; omega
  have h8eq : (0#32 : BitVec 32) + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 := by
    decide +kernel
  rw [show r₃₅.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp35']; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide,
    hwin35, hidx1, h8eq] at hb35
  refine (hb35.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc35.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₆ im₃₆ ⟨hc36, him36⟩ => ?_)
  subst hc36
  rw [him36]
  let imF := im₃₅.writeWord (BitVec.ofNat 10 905) (BitVec.ofNat 32 (idx + 1))
  have hagF : imemAgreeOutside im₃₅ imF 905 906 := c1_writeWord_agree im₃₅ 905 _ (by decide)
  have himF : ImemMatchesImage imF (imgOfCore 1) := c1_imem_preserve him35 hagF (by decide)
  have hslt : (BitVec.ofNat 32 (idx + 1)).slt 8#32 = decide (idx ≠ 7) := by
    have : idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let r₃₆ := { r₃₅ with a0 := BitVec.ofNat 32 (idx + 1), a1 := 8#32 }
  have hbr := branchS_exec c1_st12_parts.2.2.2.2.2.2.2.2.2.2.2.2.2 r₃₆ imF
    (coreImemLoaded_of_imemMatchesImage 1 himF)
    (taken := decide (idx ≠ 7)) (nextPc := if idx = 7 then 0x00c2 else 0x0050)
    (by simpa [evalBrCond, SRegs.get, r₃₆] using hslt)
    (by
      by_cases h7 : idx = 7
      · simp only [h7, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact c1_br_00be_f
      · simp only [h7, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact c1_br_00be_t)
  refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc'
  rw [him']
  have hpcF : BitVec.ofNat 32 (if idx = 7 then 0x00c2 else 0x0050) =
      if idx = 7 then 0x00c2#32 else 0x0050#32 := by by_cases h7 : idx = 7 <;> simp [h7]
  have hshF : imF.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) := by
    rw [hagF 904 (by decide) (by decide)]; exact hsh35
  have hwinF : imF.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (idx + 1) :=
    WordMem.readWord_writeWord_same im₃₅ _ _
  have hyF : (imemReadFe8 imF c1CurY).val = zs.y3 := by
    rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag35 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag32 (by decide) (by decide) (.inr (c1_tblY_disj_ge hidxLt (by decide))),
      hy30Val]
  have hqyF : (imemReadFe8 imF c1Qy).val = zs.qyNew := by
    rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag35 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag32 (by decide) (by decide) (.inr (c1_tblY_disj_ge hidxLt (by decide))),
      c1_readFe8_of_agree hag30 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag28 (by decide) (by decide) (by decide)]
    exact c1_readFe8_of_words hqy26W hQyNewLt
  have htblF : ∀ i < idx + 1, (imemReadFe8 imF (c1TblY i)).val =
      if i = idx then zs.y3 else tblY i := by
    intro i hi
    have hi8 : i < 8 := by omega
    have hti := c1_tblY_toNat hi8
    rw [c1_readFe8_of_agree hagF (c1_stack_tblY hi8).1.2.2 (c1_stack_tblY hi8).2 (.inr (by omega)),
      c1_readFe8_of_agree hag35 (c1_stack_tblY hi8).1.2.2 (c1_stack_tblY hi8).2 (.inr (by omega))]
    by_cases heq : i = idx
    · subst heq
      simp only [↓reduceIte]
      rw [htbl32, hy30Val]
    · simp only [heq, ↓reduceIte]
      rw [c1_readFe8_of_agree hag32 (c1_stack_tblY hi8).1.2.2 (c1_stack_tblY hi8).2
          (c1_tblY_ne_disj hi8 hidxLt heq)]
      have hfe30 : imemReadFe8 im₃₀ (c1TblY i) = imemReadFe8 im₁₈ (c1TblY i) := by
        have hword : ∀ k < 8,
            im₃₀.readWord (BitVec.ofNat 10 ((c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
            im₁₈.readWord (BitVec.ofNat 10 ((c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
          intro k hk
          have hidx' : (c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4 = (c1TblY i).toNat / 4 +
            k := by
            rw [bv32_add_const_toNat (by omega)]; omega
          rw [hidx']
          exact hpres30 _ (by omega) (by omega)
        unfold imemReadFe8
        have h0 := hword 0 (by decide)
        have h1 := hword 1 (by decide)
        have h2 := hword 2 (by decide)
        have h3 := hword 3 (by decide)
        have h4 := hword 4 (by decide)
        have h5 := hword 5 (by decide)
        have h6 := hword 6 (by decide)
        have h7 := hword 7 (by decide)
        simp only [Nat.mul_zero, BitVec.add_zero] at h0
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
      rw [congrArg Fe8.val hfe30]
      exact htbl18 i (by omega)
  exact ⟨himF, rfl, rfl, hpcF, hsp35', hshF, hwinF, hyF, hqyF, htblF⟩

private theorem c1_zaddu_iter_exec (b : Fin 3) (idx : Nat) (hidx2 : 2 ≤ idx) (hidxLt : idx < 8)
    (xIn aIn yIn qyIn zIn : Nat) (tblY : Nat → Nat)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0050#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hwin : im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx)
    (hy0 : (imemReadFe8 im₀ c1CurY).val = yIn)
    (hqy0 : (imemReadFe8 im₀ c1Qy).val = qyIn)
    (htbl0 : ∀ i < idx, (imemReadFe8 im₀ (c1TblY i)).val = tblY i) :
    let zs := mkZadduStep xIn aIn yIn qyIn zIn
    CoreObsIoExec 1 (c1ZadduIterTrace b idx zs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if idx = 7 then 0x00c2#32 else 0x0050#32) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (idx + 1) ∧
        (imemReadFe8 im' c1CurY).val = zs.y3 ∧
        (imemReadFe8 im' c1Qy).val = zs.qyNew ∧
        (∀ i < idx + 1, (imemReadFe8 im' (c1TblY i)).val =
          if i = idx then zs.y3 else tblY i)) := by
  dsimp only
  rw [c1ZadduIterTrace_split]
  refine (c1_zaddu_part1_exec b (mkZadduStep xIn aIn yIn qyIn zIn) rfl rfl
    him hnt hnp hpc hsp hsh hy0 hqy0).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hpres1⟩ => ?_)
  have htbl1 : ∀ i < idx, (imemReadFe8 im₁ (c1TblY i)).val = tblY i := by
    intro i hi
    have hi8 : i < 8 := by omega
    have hti := c1_tblY_toNat hi8
    have hfe : imemReadFe8 im₁ (c1TblY i) = imemReadFe8 im₀ (c1TblY i) := by
      have hword : ∀ k < 8,
          im₁.readWord (BitVec.ofNat 10 ((c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
          im₀.readWord (BitVec.ofNat 10 ((c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
        intro k hk
        have hidx' : (c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4 = (c1TblY i).toNat / 4 + k := by
          rw [bv32_add_const_toNat (by omega)]; omega
        rw [hidx']
        exact hpres1 _ (by omega) (by omega)
      unfold imemReadFe8
      have h0 := hword 0 (by decide)
      have h1 := hword 1 (by decide)
      have h2 := hword 2 (by decide)
      have h3 := hword 3 (by decide)
      have h4 := hword 4 (by decide)
      have h5 := hword 5 (by decide)
      have h6 := hword 6 (by decide)
      have h7 := hword 7 (by decide)
      simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [congrArg Fe8.val hfe]
    exact htbl0 i hi
  exact c1_zaddu_part2_exec b idx hidx2 hidxLt (mkZadduStep xIn aIn yIn qyIn zIn) tblY
    (ecdh4Mul_lt _ _) (ecdh4Mul_lt _ _) (ecdh4Add_lt _ _) rfl
    him1 hnt1 hnp1 hpc1 hsp1
    ((hpres1 904 (by decide) (by decide)).trans hsh)
    ((hpres1 905 (by decide) (by decide)).trans hwin) htbl1

private theorem list_range_cons_eq (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 1 + 1)
        = List.range (k + 1) ++ [k + 1] := List.range_succ
      _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
      _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
      _ = 0 :: (List.range k ++ [k]).map (· + 1) := by rw [List.map_append]; rfl
      _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [List.range_succ]

private theorem c1_zaddu_loop_exec (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) :
    ∀ (rem d₀ : Nat) (_ : 1 ≤ rem) (_ : d₀ + rem ≤ 6) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      ImemMatchesImage im₀ (imgOfCore 1) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = 0x0050#32 → c₀.regs.get .sp = c1Sp →
      im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (d₀ + 2) →
      (imemReadFe8 im₀ c1CurY).val = (ecdh4FwdRun s1 s2 d₀).yCur →
      (imemReadFe8 im₀ c1Qy).val = (ecdh4FwdRun s1 s2 d₀).qyCur →
      (∀ i < d₀ + 2, (imemReadFe8 im₀ (c1TblY i)).val = (ecdh4FwdRun s1 s2 d₀).tblY i) →
      CoreObsIoExec 1
        ((List.range rem).flatMap fun k =>
          c1ZadduIterTrace (Nat.iterate nextBank3 k b) (d₀ + k + 2) (zadduStepAt s1 s2 (d₀ + k)))
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = (if d₀ + rem = 6 then 0x00c2#32 else 0x0050#32) ∧ c'.regs.get .sp = c1Sp ∧
          im'.readWord (BitVec.ofNat 10 904) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)) ∧
          (∀ i < d₀ + rem + 2,
            (imemReadFe8 im' (c1TblY i)).val = (ecdh4FwdRun s1 s2 (d₀ + rem)).tblY i))
  | 0, _, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, d₀, _, hle, b, c₀, im₀, him, hnt, hnp, hpc, hsp, hsh, hwin, hy, hqy, htbl => by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Nat.add_zero, Nat.iterate]
    let st := ecdh4FwdRun s1 s2 d₀
    refine (c1_zaddu_iter_exec b (d₀ + 2) (by omega) (by omega)
      st.xCur st.aCur st.yCur st.qyCur st.zCur st.tblY
      him hnt hnp hpc hsp hsh hwin hy hqy htbl).conseq
      (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', _, _, _, htbl'⟩ => ?_
    have hiff : (d₀ + 2 = 7) ↔ (d₀ + 1 = 6) := by omega
    refine ⟨him', hnt', hnp', by simpa [hiff] using hpc', hsp', hsh', ?_⟩
    intro i hi
    have h1 := htbl' i (by omega)
    simpa [ecdh4FwdRun, zadduStepAt] using h1
  | rem + 2, d₀, _, hle, b, c₀, im₀, him, hnt, hnp, hpc, hsp, hsh, hwin, hy, hqy, htbl => by
    have hsplit : (List.range (rem + 2)).flatMap (fun k =>
        c1ZadduIterTrace (Nat.iterate nextBank3 k b) (d₀ + k + 2) (zadduStepAt s1 s2 (d₀ + k))) =
        c1ZadduIterTrace b (d₀ + 2) (zadduStepAt s1 s2 d₀) ++
        (List.range (rem + 1)).flatMap (fun k =>
          c1ZadduIterTrace (Nat.iterate nextBank3 k (nextBank3 b)) (d₀ + 1 + k + 2)
            (zadduStepAt s1 s2 (d₀ + 1 + k))) := by
      have hcomm : ∀ (n : Nat) (x : Fin 3),
          Nat.iterate nextBank3 n (nextBank3 x) = nextBank3 (Nat.iterate nextBank3 n x) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ k ih => intro x; exact congrArg nextBank3 (ih x)
      rw [list_range_cons_eq (rem + 1), List.flatMap_cons, List.flatMap_map]
      congr 1
      apply congrArg (fun f => List.flatMap f (List.range (rem + 1)))
      funext k
      simp only [Nat.iterate, ← hcomm]
      rw [show d₀ + (k + 1) + 2 = d₀ + 1 + k + 2 by omega,
        show d₀ + (k + 1) = d₀ + 1 + k by omega]
    rw [hsplit]
    have hne7 : d₀ + 2 ≠ 7 := by omega
    let st := ecdh4FwdRun s1 s2 d₀
    refine (c1_zaddu_iter_exec b (d₀ + 2) (by omega) (by omega)
      st.xCur st.aCur st.yCur st.qyCur st.zCur st.tblY
      him hnt hnp hpc hsp hsh hwin hy hqy htbl).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hwin1, hy1, hqy1,
        htbl1⟩ => ?_)
    have hrec := c1_zaddu_loop_exec s1 s2 (rem + 1) (d₀ + 1) (by omega) (by omega) (nextBank3 b)
      him1 hnt1 hnp1 (by simpa [hne7] using hpc1) hsp1 hsh1
      (by simpa [show d₀ + 2 + 1 = d₀ + 1 + 2 by omega] using hwin1)
      hy1 hqy1 (by intro i hi; exact htbl1 i (by omega))
    refine hrec.conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', htbl'⟩ => ?_
    have hcomm : ∀ (n : Nat) (x : Fin 3),
        Nat.iterate nextBank3 n (nextBank3 x) = nextBank3 (Nat.iterate nextBank3 n x) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih => intro x; exact congrArg nextBank3 (ih x)
    have hsum : d₀ + 1 + (rem + 1) = d₀ + (rem + 2) := by omega
    refine ⟨him', hnt', hnp', by simpa [hsum] using hpc', hsp',
      by simpa [Nat.iterate, hcomm] using hsh', by simpa [hsum] using htbl'⟩

private theorem flatMap_range6 {α : Type} (f : Nat → List α) :
    (List.range 6).flatMap f = f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5 := by
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hr6]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem flatMap_range7 {α : Type} (f : Nat → List α) :
    (List.range 7).flatMap f = f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5 ++ f 6 := by
  have hr7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [hr7]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem flatten_11 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : List α) :
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].flatten =
      (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5) ++ (a6 ++ a7 ++ a8 ++ a9 ++ a10) := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem flatten_12 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : List α) :
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11].flatten =
      (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6) ++ (a7 ++ a8 ++ a9 ++ a10 ++ a11) := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem c1_stages3to4_exec (M : Ecdh4Model)
    (hFwd : M.fwd6 = ecdh4FwdRun M.st1 M.st2 6)
    (hSg1 : M.sg1 = mkSgRun M.fwd6.zCur constE0Mont)
    (hSg1Nz : ecdh4Freeze M.fwd6.zCur ≠ 0) :
    CoreObsIoExec 1 (c1Stages3to4Trace M)
      (fun c im =>
        ImemMatchesImage im (imgOfCore 1) ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0050#32 ∧ c.regs.get .sp = c1Sp ∧
        im.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 2) ∧
        im.readWord (BitVec.ofNat 10 905) = 2#32 ∧
        (imemReadFe8 im c1CurY).val = M.st2.y2p ∧
        (imemReadFe8 im c1Qy).val = M.st2.y1p ∧
        (imemReadFe8 im (c1TblY 0)).val = M.st1.tblY0 ∧
        (imemReadFe8 im (c1TblY 1)).val = M.st2.y2p)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x00ca#32 ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) ∧
        im'.readWord (BitVec.ofNat 10 905) = 7#32 ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = M.fwd6.tblY i)) := by
  refine coreObsIoExec_pointwise fun c₀ im₀
    ⟨him0, hnt0, hnp0, hpc0, hsp0, hsh0, hwin0, hy0, hqy0, ht0, ht1⟩ => ?_
  have htr : c1Stages3to4Trace M =
      ((List.range 6).flatMap fun k =>
        c1ZadduIterTrace (Nat.iterate nextBank3 k 2) (0 + k +
          2) (zadduStepAt M.st1 M.st2 (0 + k))) ++
      ((0x00c2#32, none, .pure) :: (c1SafeGcdTrace M.sg1 ++
       (((0x00c4#32, none, .pure) :: syncAllC1Trace c1Sp 14) ++
        [(0x00c6#32, none, .pure), (0x00c8#32, some (true, c1IterAddr, 4), .pure)]))) := by
    unfold c1Stages3to4Trace
    rw [flatten_11, flatMap_range6]
    have hb0 : Nat.iterate nextBank3 0 2 = 2 := rfl
    have hb1 : Nat.iterate nextBank3 1 2 = 0 := by decide
    have hb2 : Nat.iterate nextBank3 2 2 = 1 := by decide
    have hb3 : Nat.iterate nextBank3 3 2 = 2 := by decide
    have hb4 : Nat.iterate nextBank3 4 2 = 0 := by decide
    have hb5 : Nat.iterate nextBank3 5 2 = 1 := by decide
    rw [hb0, hb1, hb2, hb3, hb4, hb5]
    simp only [Nat.zero_add, List.cons_append, List.nil_append, List.append_assoc]
  rw [htr]
  have htbl0 : ∀ i < 2, (imemReadFe8 im₀ (c1TblY i)).val = (ecdh4FwdRun M.st1 M.st2 0).tblY i := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ht0
    · exact ht1
  refine (c1_zaddu_loop_exec M.st1 M.st2 6 0 (by decide) (by decide) 2
    him0 hnt0 hnp0 hpc0 hsp0 hsh0 hwin0 hy0 hqy0 htbl0).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hsh6, htbl6⟩ => ?_)
  have hpc6' : c₆.pc = 0x00c2#32 := by simpa using hpc6
  -- 0x00c2: call safegcd_fg_c1 (M.sg1)
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x00c2#32 = c₆ := by rw [← hpc6']; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c1Sp := hsp6
  have hj6 := jalRaS_exec c1_st20_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₆ im₆
    (coreImemLoaded_of_imemMatchesImage 1 him6) (tgtPc := 0x02b4) (by decide) (by decide)
  rw [hSg1]
  refine (hj6.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc6.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7
  rw [him7]
  refine (c1_safegcd_exec M.fwd6.zCur constE0Mont hSg1Nz (ra := 0x00c4#32)
    him6 rfl rfl rfl (by exact hsp6') rfl (by decide)).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hpres8⟩ => ?_)
  have hsh8 : im₈.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 2) := by
    rw [hpres8 904 (.inl rfl)]; simpa [Nat.iterate, nextBank3] using hsh6
  -- 0x00c4: syncAllC1 (2 -> 0)
  refine (c1_call_syncAll c1_st20_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) 2
    him8 hnt8 hnp8 hpc8 hsp8 hsh8).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, hsh9, hag9⟩ => ?_)
  -- 0x00c6: S_WIN = 7
  let r₉ := SRegs.ofCore c₉
  have hc9 : r₉.toCore 0x00c6#32 = c₉ := by rw [← hpc9]; exact SRegs.toCore_ofCore hnt9 hnp9
  have hsp9' : r₉.sp = c1Sp := hsp9
  have hb9 := (coreObsIoExec_of_slBlock4S c1_st20_parts.1 r₉ im₉ []
    (coreImemLoaded_of_imemMatchesImage 1 him9)
    (by
      simp [SLBlock4PreS, c1B_00c6, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp9', c1Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_00c6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb9
  rw [show r₉.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp9']; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide] at hb9
  refine (hb9.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc9.symm, himx⟩) fun _ _ h => h).trans
    (CoreObsIoExec.nil fun c' im' ⟨hc', him'⟩ => ?_)
  subst hc'
  rw [him']
  let imF := im₉.writeWord (BitVec.ofNat 10 905) 7#32
  have hagF : imemAgreeOutside im₉ imF 905 906 := c1_writeWord_agree im₉ 905 7#32 (by decide)
  have himF : ImemMatchesImage imF (imgOfCore 1) := c1_imem_preserve him9 hagF (by decide)
  have hshF : imF.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) := by
    rw [hagF 904 (by decide) (by decide)]; exact hsh9
  have hwinF : imF.readWord (BitVec.ofNat 10 905) = 7#32 :=
    WordMem.readWord_writeWord_same im₉ _ _
  have htblF : ∀ i < 8, (imemReadFe8 imF (c1TblY i)).val = M.fwd6.tblY i := by
    intro i hi
    have hti := c1_tblY_toNat hi
    rw [c1_readFe8_of_agree hagF (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
      c1_readFe8_of_agree hag9 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega))]
    have hfe8 : imemReadFe8 im₈ (c1TblY i) = imemReadFe8 im₆ (c1TblY i) := by
      have hword : ∀ k < 8,
          im₈.readWord (BitVec.ofNat 10 ((c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
          im₆.readWord (BitVec.ofNat 10 ((c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
        intro k hk
        have hidx' : (c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4 = (c1TblY i).toNat / 4 + k := by
          rw [bv32_add_const_toNat (by omega)]; omega
        rw [hidx']
        exact hpres8 _ (.inr (by omega))
      unfold imemReadFe8
      have h0 := hword 0 (by decide)
      have h1 := hword 1 (by decide)
      have h2 := hword 2 (by decide)
      have h3 := hword 3 (by decide)
      have h4 := hword 4 (by decide)
      have h5 := hword 5 (by decide)
      have h6 := hword 6 (by decide)
      have h7 := hword 7 (by decide)
      simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [congrArg Fe8.val hfe8, hFwd]
    exact htbl6 i hi
  exact ⟨himF, rfl, rfl, rfl, hsp9', hshF, hwinF, htblF⟩

/-! ## 4. Stage 5 Backward Norm, Stage 6 Win64 Loop & `c1_stages5to6_exec` -/

noncomputable def c1BwdPart1Trace (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x00ca#32, none, .pure), (0x00cc#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< sh),
    [(0x00ce#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 bs.xIn 4) (limb32 bs.xIn 5) (limb32 bs.xIn 6)
      (limb32 bs.xIn 7) (w8OfNat bs.invZ2),
    [(0x00d2#32, none, .pure), (0x00d4#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (8#32 <<< sh),
    [(0x00d6#32, none, .pure), (0x00da#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (32#24 <<< sh),
    [(0x00dc#32, none, .pure), (0x00e0#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (64#32 <<< sh),
    [(0x00e2#32, none, .pure), (0x00e4#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat bs.invZ3),
    [(0x00e6#32, none, .pure), (0x00e8#32, none, .pure)],
    push8Trace 0x036c 1 c1T0 (w8OfNat bs.invZ3),
    [(0x00ea#32, some (false, c1IterAddr, 4), .pure), (0x00ec#32, none, .pure),
     (0x00ee#32, none, .pure), (0x00f0#32, none, .pure), (0x00f4#32, none, .pure)],
    push8Trace 0x036c 1 (c1TblY idx) (w8OfNat bs.yIn),
    [(0x00f6#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 bs.yIn 4) (limb32 bs.yIn 5) (limb32 bs.yIn 6)
      (limb32 bs.yIn 7) (w8OfNat bs.invZ3) ].flatten

noncomputable def c1BwdPart2Trace (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x00fa#32, none, .pure), (0x00fc#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat bs.yRaw),
    [(0x00fe#32, some (false, c1IterAddr, 4), .pure), (0x0100#32, none, .pure),
     (0x0102#32, none, .pure), (0x0104#32, none, .pure),
     (0x0108#32, none, .pure), (0x010a#32, none, .pure)],
    feFreezeTrace 0x059c#32 0x0424#32 (c1TblY idx) c1T0 0x010c#32,
    [(0x010c#32, none, .pure), (0x0110#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (128#24 <<< sh),
    [(0x0112#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr sh,
    [(0x0114#32, some (false, c1IterAddr, 4), .pure), (0x0116#32, none, .pure),
     (0x0118#32, some (true, c1IterAddr, 4), .pure), (0x011a#32, none, .pure)] ].flatten

private theorem c1BwdIterTrace_split (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) :
    c1BwdIterTrace b idx bs = c1BwdPart1Trace b idx bs ++ c1BwdPart2Trace b idx bs := by
  unfold c1BwdIterTrace c1BwdPart1Trace c1BwdPart2Trace
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem c1_bwd_part1_exec (b : Fin 3) (idx : Nat) (hidxLt : idx < 8)
    (bs : Ecdh4BwdStep) (tblY : Nat → Nat) (hbsYIn : bs.yIn = tblY idx)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00ca#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hwin : im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx)
    (htbl0 : ∀ i < 8, (imemReadFe8 im₀ (c1TblY i)).val = tblY i) :
    CoreObsIoExec 1 (c1BwdPart1Trace b idx bs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x00fa#32 ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) ∧
        im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = tblY i)) := by
  dsimp only [c1BwdPart1Trace]
  simp only [List.flatten_cons, List.flatten_nil]
  -- 0x00ca: evWait(4) -> m2h(xIn, invZ2) -> evWait(8) -> evSet(32) -> evWait(64)
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x00ca#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb0 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him) (by simp [SLBlock4PreS, c1B_00ca, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_00ca, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  refine (hb0.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  refine (c1_call_evWait c1_st21_parts.1 (by decide) (by decide) 4#32 b
    (c1_ev_nz_pre 4#32 b (by simp)) him rfl rfl rfl (by exact hsp) rfl hsh).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2Eq, him2, hnt2, hnp2, hpc2, hsp2⟩ => ?_)
  rw [him2Eq] at him2 ⊢
  refine (c1_call_m2h c1_st21_parts.2.1 (by decide) (by decide) bs.xIn bs.invZ2
    him2 hnt2 hnp2 hpc2 hsp2).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hag3⟩ => ?_)
  have hsh3 : im₃.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag3 904 (by decide) (by decide)]; exact hsh
  let r₃ := SRegs.ofCore c₃
  have hc3 : r₃.toCore 0x00d2#32 = c₃ := by rw [← hpc3]; exact SRegs.toCore_ofCore hnt3 hnp3
  have hb3 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.1 r₃ im₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him3) (by simp [SLBlock4PreS, c1B_00d2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_00d2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb3
  refine (hb3.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc3.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4
  rw [him4]
  refine (c1_call_evWait c1_st21_parts.2.2.1 (by decide) (by decide) 8#32 b
    (c1_ev_nz_pre 8#32 b (by simp)) him3 rfl rfl rfl (by exact hsp3) rfl hsh3).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5Eq, him5, hnt5, hnp5, hpc5, hsp5⟩ => ?_)
  rw [him5Eq] at him5 ⊢
  let r₅ := SRegs.ofCore c₅
  have hc5 : r₅.toCore 0x00d6#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hb5 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.1 r₅ im₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him5) (by simp [SLBlock4PreS, c1B_00d6, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_00d6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb5
  refine (hb5.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6
  rw [him6]
  rw [← c1_evSet_mask 32#32 32#24 b (.inl ⟨rfl, rfl⟩)]
  refine (c1_call_evSet c1_st21_parts.2.2.2.1 (by decide) (by decide) 32#32 b
    him5 rfl rfl rfl (by exact hsp5) rfl hsh3).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7Eq, him7, hnt7, hnp7, hpc7, hsp7⟩ => ?_)
  rw [him7Eq] at him7 ⊢
  let r₇ := SRegs.ofCore c₇
  have hc7 : r₇.toCore 0x00dc#32 = c₇ := by rw [← hpc7]; exact SRegs.toCore_ofCore hnt7 hnp7
  have hb7 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.1 r₇ im₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him7) (by simp [SLBlock4PreS, c1B_00dc, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_00dc, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb7
  refine (hb7.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc7.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8
  rw [him8]
  refine (c1_call_evWait c1_st21_parts.2.2.2.2.1 (by decide) (by decide) 64#32 b
    (c1_ev_nz_pre 64#32 b (by simp)) him7 rfl rfl rfl (by exact hsp7) rfl hsh3).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9Eq, him9, hnt9, hnp9, hpc9, hsp9⟩ => ?_)
  rw [him9Eq] at him9 ⊢
  -- 0x00e2: pop8_f0(c1T0, invZ3) -> push8_f1(c1T0) -> push8_f1(c1TblY idx) -> m2h(yIn, invZ3)
  let r₉ := SRegs.ofCore c₉
  have hc9 : r₉.toCore 0x00e2#32 = c₉ := by rw [← hpc9]; exact SRegs.toCore_ofCore hnt9 hnp9
  have hsp9' : r₉.sp = c1Sp := hsp9
  have hb9 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.1 r₉ im₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him9) (by simp [SLBlock4PreS, c1B_00e2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_00e2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb9
  refine (hb9.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc9.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨hc10, him10⟩ => ?_)
  subst hc10
  rw [him10]
  refine (c1_call_pop8 c1_pop8_f0_cert c1_st21_parts.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1T0) (ws := w8OfNat bs.invZ3) him9 rfl rfl rfl (by exact hsp9')
    (by simp [SRegs.toCore, BioRegs.get, hsp9', c1Sp, c1T0]) (w8_len _) c1_stack_t0
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨him11, hnt11, hnp11, hpc11, hsp11, ht0_11W, hag11⟩ => ?_)
  let r₁₁ := SRegs.ofCore c₁₁
  have hc11 : r₁₁.toCore 0x00e6#32 = c₁₁ := by rw [← hpc11]; exact SRegs.toCore_ofCore hnt11 hnp11
  have hsp11' : r₁₁.sp = c1Sp := hsp11
  have hb11 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.1 r₁₁ im₁₁ []
    (coreImemLoaded_of_imemMatchesImage 1 him11) (by simp [SLBlock4PreS, c1B_00e6, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_00e6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb11
  refine (hb11.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc11.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂ ⟨hc12, him12⟩ => ?_)
  subst hc12
  rw [him12]
  refine (c1_call_push8 c1_push8_f1_cert c1_st21_parts.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1T0) him11 rfl rfl rfl (by exact hsp11')
    (by simp [SRegs.toCore, BioRegs.get, hsp11', c1Sp, c1T0]) ht0_11W
    ⟨c1_local_of_stack c1_stack_t0.1, c1_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨him13Eq, him13, hnt13, hnp13, hpc13, hsp13⟩ => ?_)
  rw [him13Eq] at him13 ⊢
  have hwin11 : im₁₁.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx := by
    rw [hag11 905 (by decide) (by decide), hag3 905 (by decide) (by decide)]; exact hwin
  have htblIdxW : imemReadWords im₁₁ (c1TblY idx) 8 = w8OfNat bs.yIn := by
    have hti := c1_tblY_toNat hidxLt
    rw [imemReadWords_eq_w8OfNat,
      c1_readFe8_of_agree hag11 (c1_stack_tblY hidxLt).1.2.2 (c1_stack_tblY hidxLt).2
        (.inl (by simp [c1T0]; omega)),
      c1_readFe8_of_agree hag3 (c1_stack_tblY hidxLt).1.2.2 (c1_stack_tblY hidxLt).2
        (.inr (by omega)),
      htbl0 idx hidxLt, ← hbsYIn]
  let r₁₃ := SRegs.ofCore c₁₃
  have hc13 : r₁₃.toCore 0x00ea#32 = c₁₃ := by rw [← hpc13]; exact SRegs.toCore_ofCore hnt13 hnp13
  have hsp13' : r₁₃.sp = c1Sp := hsp13
  have hb13 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.2.1 r₁₃ im₁₁ []
    (coreImemLoaded_of_imemMatchesImage 1 him13)
    (by simp [SLBlock4PreS, c1B_00ea, Mini4PreS, SRegs.get, hsp13', c1Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c1B_00ea, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb13
  have hptr14 : r₁₃.sp + ((BitVec.ofNat 32 idx + BitVec.setWidth 32 (1 : Int64).toBitVec) <<<
      (5 : Int64).toBitVec.toNat) = c1TblY idx := by
    rw [hsp13']; exact c1_tblY_ptr_add hidxLt
  rw [show r₁₃.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp13']; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide, hwin11, hptr14] at hb13
  refine (hb13.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc13.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ ⟨hc14, him14⟩ => ?_)
  subst hc14
  rw [him14]
  refine (c1_call_push8 c1_push8_f1_cert c1_st21_parts.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1TblY idx) him13 rfl rfl rfl (by exact hsp13') rfl htblIdxW
    ⟨c1_local_of_stack (c1_stack_tblY hidxLt).1, (c1_stack_tblY hidxLt).2⟩).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ ⟨him15Eq, him15, hnt15, hnp15, hpc15, hsp15⟩ => ?_)
  rw [him15Eq] at him15 ⊢
  rw [List.append_nil]
  refine (c1_call_m2h c1_st21_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide) bs.yIn bs.invZ3
    him15 hnt15 hnp15 hpc15 hsp15).conseq (fun _ _ h => h)
    fun c₁₆ im₁₆ ⟨him16, hnt16, hnp16, hpc16, hsp16, hag16⟩ => ?_
  have hsh16 : im₁₆.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag16 904 (by decide) (by decide), hag11 904 (by decide) (by decide)]; exact hsh3
  have hwin16 : im₁₆.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx := by
    rw [hag16 905 (by decide) (by decide)]; exact hwin11
  have htbl16 : ∀ i < 8, (imemReadFe8 im₁₆ (c1TblY i)).val = tblY i := by
    intro i hi
    have hti := c1_tblY_toNat hi
    rw [c1_readFe8_of_agree hag16 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
      c1_readFe8_of_agree hag11 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
        (.inl (by simp [c1T0]; omega)),
      c1_readFe8_of_agree hag3 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega))]
    exact htbl0 i hi
  exact ⟨him16, hnt16, hnp16, hpc16, hsp16, hsh16, hwin16, htbl16⟩

private theorem c1_bwd_part2_exec (b : Fin 3) (idx : Nat) (hidx1 : 1 ≤ idx) (hidxLt : idx < 8)
    (bs : Ecdh4BwdStep) (tblY : Nat → Nat)
    (hbsYRaw : bs.yRaw < 2 ^ 256) (hbsYOut : bs.yOut = ecdh4Freeze bs.yRaw)
    {c₁₆ : BioCoreState} {im₁₆ : Imem}
    (him16 : ImemMatchesImage im₁₆ (imgOfCore 1))
    (hnt16 : c₁₆.trapped = false) (hnp16 : c₁₆.pendingWb = none)
    (hpc16 : c₁₆.pc = 0x00fa#32) (hsp16 : c₁₆.regs.get .sp = c1Sp)
    (hsh16 : im₁₆.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hwin16 : im₁₆.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx)
    (htbl16 : ∀ i < 8, (imemReadFe8 im₁₆ (c1TblY i)).val = tblY i) :
    CoreObsIoExec 1 (c1BwdPart2Trace b idx bs)
      (fun c im => c = c₁₆ ∧ im = im₁₆)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if idx = 1 then 0x011e#32 else 0x00ca#32) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (idx - 1) ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val =
          if i = idx then bs.yOut else tblY i)) := by
  dsimp only [c1BwdPart2Trace]
  simp only [List.flatten_cons, List.flatten_nil]
  -- 0x00fa: pop8_f0(c1T0, yRaw) -> 0x00fe: feFreeze(c1TblY idx, c1T0)
  let r₁₆ := SRegs.ofCore c₁₆
  have hc16 : r₁₆.toCore 0x00fa#32 = c₁₆ := by rw [← hpc16]; exact SRegs.toCore_ofCore hnt16 hnp16
  have hsp16' : r₁₆.sp = c1Sp := hsp16
  have hb16 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.2.2.1 r₁₆ im₁₆ []
    (coreImemLoaded_of_imemMatchesImage 1 him16) (by simp [SLBlock4PreS, c1B_00fa, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_00fa, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb16
  refine (hb16.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc16.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₇ im₁₇ ⟨hc17, him17⟩ => ?_)
  subst hc17
  rw [him17]
  refine (c1_call_pop8 c1_pop8_f0_cert c1_st21_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1T0) (ws := w8OfNat bs.yRaw) him16 rfl rfl rfl (by exact hsp16')
    (by simp [SRegs.toCore, BioRegs.get, hsp16', c1Sp, c1T0]) (w8_len _) c1_stack_t0
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₈ im₁₈ ⟨him18, hnt18, hnp18, hpc18, hsp18, ht0_18W, hag18⟩ => ?_)
  have hwin18 : im₁₈.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx := by
    rw [hag18 905 (by decide) (by decide)]; exact hwin16
  let r₁₈ := SRegs.ofCore c₁₈
  have hc18 : r₁₈.toCore 0x00fe#32 = c₁₈ := by rw [← hpc18]; exact SRegs.toCore_ofCore hnt18 hnp18
  have hsp18' : r₁₈.sp = c1Sp := hsp18
  have hb18 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.2.2.2.1 r₁₈ im₁₈ []
    (coreImemLoaded_of_imemMatchesImage 1 him18)
    (by simp [SLBlock4PreS, c1B_00fe, Mini4PreS, SRegs.get, hsp18', c1Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c1B_00fe, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb18
  have hptr19 : r₁₈.sp + ((BitVec.ofNat 32 idx + BitVec.setWidth 32 (1 : Int64).toBitVec) <<<
      (5 : Int64).toBitVec.toNat) = c1TblY idx := by
    rw [hsp18']; exact c1_tblY_ptr_add hidxLt
  rw [show r₁₈.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp18']; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide, hwin18, hptr19] at hb18
  refine (hb18.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc18.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₉ im₁₉ ⟨hc19, him19⟩ => ?_)
  subst hc19
  rw [him19]
  refine (c1_call_feFreeze c1_st21_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1TblY idx) (xPtr := c1T0) him18 rfl rfl rfl (by exact hsp18') rfl
    (by simp [SRegs.toCore, BioRegs.get, hsp18', c1Sp, c1T0])
    (c1_stack_tblY hidxLt) (by have := c1_tblY_toNat hidxLt; omega) c1_stack_t0).trans
    (coreObsIoExec_pointwise fun c₂₀ im₂₀ ⟨him20, hnt20, hnp20, hpc20, hsp20, hfr20, _,
      hag20⟩ => ?_)
  have hfr20Eq : (imemReadFe8 im₂₀ (c1TblY idx)).val = bs.yOut := by
    rw [hfr20, c1_readFe8_of_words ht0_18W hbsYRaw, ← hbsYOut]
  have hsh20 : im₂₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag20 904 (by decide) (.inl (by have := c1_tblY_toNat hidxLt; omega)),
      hag18 904 (by decide) (by decide)]
    exact hsh16
  -- 0x010c: evSet(128) -> evAdv -> S_WIN = idx - 1; bgtz a0, -80
  let r₂₀ := SRegs.ofCore c₂₀
  have hc20 : r₂₀.toCore 0x010c#32 = c₂₀ := by rw [← hpc20]; exact SRegs.toCore_ofCore hnt20 hnp20
  have hb20 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.2.2.2.2.1 r₂₀ im₂₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him20) (by simp [SLBlock4PreS, c1B_010c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_010c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb20
  refine (hb20.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc20.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₁ im₂₁ ⟨hc21, him21⟩ => ?_)
  subst hc21
  rw [him21]
  rw [← c1_evSet_mask 128#32 128#24 b (.inr ⟨rfl, rfl⟩)]
  refine (c1_call_evSet c1_st21_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) 128#32 b
    him20 rfl rfl rfl (by exact hsp20) rfl hsh20).trans
    (coreObsIoExec_pointwise fun c₂₂ im₂₂ ⟨him22Eq, him22, hnt22, hnp22, hpc22, hsp22⟩ => ?_)
  rw [him22Eq] at him22 ⊢
  refine (c1_call_evAdv c1_st21_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) b
    him22 hnt22 hnp22 hpc22 hsp22 hsh20).trans
    (coreObsIoExec_pointwise fun c₂₃ im₂₃ ⟨him23, hnt23, hnp23, hpc23, hsp23, hsh23, hag23⟩ => ?_)
  have hwin23 : im₂₃.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx := by
    rw [hag23 905 (by decide) (by decide),
      hag20 905 (by decide) (.inl (by have := c1_tblY_toNat hidxLt; omega)), hwin18]
  let r₂₃ := SRegs.ofCore c₂₃
  have hc23 : r₂₃.toCore 0x0114#32 = c₂₃ := by rw [← hpc23]; exact SRegs.toCore_ofCore hnt23 hnp23
  have hsp23' : r₂₃.sp = c1Sp := hsp23
  have hb23 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.2.2.2.2.2.1 r₂₃ im₂₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him23)
    (by
      simp [SLBlock4PreS, c1B_0114, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp23', c1Sp,
        isLocalWordAddr, isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_0114, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb23
  have hidxM1 : BitVec.ofNat 32 idx + BitVec.setWidth 32 (-1 : Int64).toBitVec =
      BitVec.ofNat 32 (idx - 1) := by
    rw [bv32_int64_neg1]
    exact bv32_add_neg1 hidx1 (by omega)
  rw [show r₂₃.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp23']; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide,
    hwin23, hidxM1] at hb23
  refine (hb23.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc23.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₄ im₂₄ ⟨hc24, him24⟩ => ?_)
  subst hc24
  rw [him24]
  let imF := im₂₃.writeWord (BitVec.ofNat 10 905) (BitVec.ofNat 32 (idx - 1))
  have hagF : imemAgreeOutside im₂₃ imF 905 906 := c1_writeWord_agree im₂₃ 905 _ (by decide)
  have himF : ImemMatchesImage imF (imgOfCore 1) := c1_imem_preserve him23 hagF (by decide)
  have hslt : (0#32 : BitVec 32).slt (BitVec.ofNat 32 (idx - 1)) = decide (idx ≠ 1) := by
    have : idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let r₂₄ := { r₂₃ with a0 := BitVec.ofNat 32 (idx - 1) }
  have hbr := branchS_exec c1_st21_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂₄ imF
    (coreImemLoaded_of_imemMatchesImage 1 himF)
    (taken := decide (idx ≠ 1)) (nextPc := if idx = 1 then 0x011e else 0x00ca)
    (by simpa [evalBrCond, SRegs.get, r₂₄] using hslt)
    (by
      by_cases h1 : idx = 1
      · simp only [h1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact c1_br_011a_f
      · simp only [h1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact c1_br_011a_t)
  refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc'
  rw [him']
  have hpcF : BitVec.ofNat 32 (if idx = 1 then 0x011e else 0x00ca) =
      if idx = 1 then 0x011e#32 else 0x00ca#32 := by by_cases h1 : idx = 1 <;> simp [h1]
  have hshF : imF.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) := by
    rw [hagF 904 (by decide) (by decide)]; exact hsh23
  have hwinF : imF.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (idx - 1) :=
    WordMem.readWord_writeWord_same im₂₃ _ _
  have htblF : ∀ i < 8, (imemReadFe8 imF (c1TblY i)).val =
      if i = idx then bs.yOut else tblY i := by
    intro i hi
    have hti := c1_tblY_toNat hi
    rw [c1_readFe8_of_agree hagF (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
      c1_readFe8_of_agree hag23 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega))]
    by_cases heq : i = idx
    · subst heq; simp only [↓reduceIte]; exact hfr20Eq
    · simp only [heq, ↓reduceIte]
      rw [c1_readFe8_of_agree hag20 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
          (c1_tblY_ne_disj hi hidxLt heq),
        c1_readFe8_of_agree hag18 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
          (.inl (by simp [c1T0]; omega))]
      exact htbl16 i hi
  exact ⟨himF, rfl, rfl, hpcF, hsp23', hshF, hwinF, htblF⟩

private theorem c1_bwd_iter_exec (b : Fin 3) (idx : Nat) (hidx1 : 1 ≤ idx) (hidxLt : idx < 8)
    (bs : Ecdh4BwdStep) (tblY : Nat → Nat)
    (_ : bs.invZ3 < 2 ^ 256) (hbsYIn : bs.yIn = tblY idx)
    (hbsYRaw : bs.yRaw < 2 ^ 256) (hbsYOut : bs.yOut = ecdh4Freeze bs.yRaw)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00ca#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hwin : im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 idx)
    (htbl0 : ∀ i < 8, (imemReadFe8 im₀ (c1TblY i)).val = tblY i) :
    CoreObsIoExec 1 (c1BwdIterTrace b idx bs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if idx = 1 then 0x011e#32 else 0x00ca#32) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (idx - 1) ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val =
          if i = idx then bs.yOut else tblY i)) := by
  rw [c1BwdIterTrace_split]
  refine (c1_bwd_part1_exec b idx hidxLt bs tblY hbsYIn him hnt hnp hpc hsp hsh hwin htbl0).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hwin1, htbl1⟩ => ?_)
  exact c1_bwd_part2_exec b idx hidx1 hidxLt bs tblY hbsYRaw hbsYOut
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hwin1 htbl1

private theorem c1_win64_loop_exec (topM : BitVec 32) :
    ∀ (rem : Nat) (_ : rem ≤ 8) {c₀ : BioCoreState} {im₀ : Imem},
      ImemMatchesImage im₀ (imgOfCore 1) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = (if rem = 0 then 0x0134#32 else 0x0126#32) → c₀.regs.get .sp = c1Sp →
      c₀.regs.get .a0 = 0x0e40#32 + BitVec.ofNat 32 (4 * (8 - rem)) →
      c₀.regs.get .a1 = 0x0f40#32 + BitVec.ofNat 32 (4 * (8 - rem)) →
      c₀.regs.get .a2 = BitVec.ofNat 32 rem →
      c₀.regs.get .a3 = topM →
      CoreObsIoExec 1 (c1Win64LoopTrace rem)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x0134#32 ∧ c'.regs.get .sp = c1Sp ∧
          (∀ k, 8 - rem ≤ k → k < 8 →
            im'.readWord (BitVec.ofNat 10 (976 + k)) =
              im₀.readWord (BitVec.ofNat 10 (912 + k)) &&& topM) ∧
          imemAgreeOutside im₀ im' (976 + (8 - rem)) 984)
  | 0, _, c₀, im₀, him, hnt, hnp, hpc, hsp, _, _, _, _ => by
    dsimp only [c1Win64LoopTrace]
    refine CoreObsIoExec.nil fun c' im' ⟨hc', him'⟩ => ?_
    subst hc'
    rw [him']
    exact ⟨him, hnt, hnp, by simpa using hpc, hsp, fun _ h1 h2 => by omega, fun _ _ _ => rfl⟩
  | rem + 1, hrem, c₀, im₀, him, hnt, hnp, hpc, hsp, ha0, ha1, ha2, ha3 => by
    let j := 7 - rem
    have hj : j < 8 := by omega
    have hpc0 : c₀.pc = 0x0126#32 := by simpa using hpc
    dsimp only [c1Win64LoopTrace]
    let r₀ := SRegs.ofCore c₀
    have hc0 : r₀.toCore 0x0126#32 = c₀ := by rw [← hpc0]; exact SRegs.toCore_ofCore hnt hnp
    have hsp0 : r₀.sp = c1Sp := hsp
    have ha0' : r₀.a0 = 0x0e40#32 + BitVec.ofNat 32 (4 * j) := by
      change c₀.regs.get .a0 = _; rw [ha0]; congr 2; omega
    have ha1' : r₀.a1 = 0x0f40#32 + BitVec.ofNat 32 (4 * j) := by
      change c₀.regs.get .a1 = _; rw [ha1]; congr 2; omega
    have ha2' : r₀.a2 = BitVec.ofNat 32 (rem + 1) := ha2
    have ha3' : r₀.a3 = topM := ha3
    have hsrcLoc : isLocalWordAddr (0x0e40#32 + BitVec.ofNat 32 (4 * j)) := by
      unfold isLocalWordAddr
      have ht : (0x0e40#32 + BitVec.ofNat 32 (4 * j)).toNat = 0x0e40 + 4 * j :=
        bv32_add_const_toNat (by simp; omega)
      omega
    have hdstStk : isCoreStackAddr 1 (0x0f40#32 + BitVec.ofNat 32 (4 * j)) := by
      unfold isCoreStackAddr
      have ht : (0x0f40#32 + BitVec.ofNat 32 (4 * j)).toNat = 0x0f40 + 4 * j :=
        bv32_add_const_toNat (by simp; omega)
      rw [show coreStackBase 1 = 0x0dd0 by decide]
      omega
    have hb0 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
      (coreImemLoaded_of_imemMatchesImage 1 him)
      (by
        simp [SLBlock4PreS, c1B_0126, Mini4PreS, SRegs.get, SRegs.set, execMini4S,
          ha0', ha1', hsrcLoc, hdstStk])).1
    dsimp only [evalSLBlock4S, c1B_0126, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at hb0
    have hsrcAdd : r₀.a0 + BitVec.setWidth 32 (0 : Int64).toBitVec =
        0x0e40#32 + BitVec.ofNat 32 (4 * j) := by rw [ha0']; simp
    have hdstAdd : r₀.a1 + BitVec.setWidth 32 (0 : Int64).toBitVec =
        0x0f40#32 + BitVec.ofNat 32 (4 * j) := by rw [ha1']; simp
    have hsrcIdx : BitVec.extractLsb' 2 10 (0x0e40#32 + BitVec.ofNat 32 (4 * j)) =
        BitVec.ofNat 10 (912 + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
      have ht : (0x0e40#32 + BitVec.ofNat 32 (4 * j)).toNat = 0x0e40 + 4 * j :=
        bv32_add_const_toNat (by simp; omega)
      rw [ht]; omega
    have hdstIdx : BitVec.extractLsb' 2 10 (0x0f40#32 + BitVec.ofNat 32 (4 * j)) =
        BitVec.ofNat 10 (976 + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
      have ht : (0x0f40#32 + BitVec.ofNat 32 (4 * j)).toNat = 0x0f40 + 4 * j :=
        bv32_add_const_toNat (by simp; omega)
      rw [ht]; omega
    have ha2Next : r₀.a2 + BitVec.setWidth 32 (-1 : Int64).toBitVec = BitVec.ofNat 32 rem := by
      rw [ha2', bv32_int64_neg1]
      exact bv32_add_neg1 (by omega) (by omega)
    rw [hsrcAdd, hdstAdd, hsrcIdx, hdstIdx, ha2Next, ha3'] at hb0
    change CoreObsIoExec 1
      (([(0x0126#32, some (false, 0x0e40#32 + BitVec.ofNat 32 (4 * j), 4), .pure),
        (0x0128#32, none, .pure),
        (0x012a#32, some (true, 0x0f40#32 + BitVec.ofNat 32 (4 * j), 4), .pure),
        (0x012c#32, none, .pure), (0x012e#32, none, .pure),
        (0x0130#32, none, .pure)] ++ [(0x0132#32, none, .pure)]) ++ c1Win64LoopTrace rem) _ _
    rw [List.append_assoc]
    refine (hb0.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
    subst hc1
    rw [him1]
    let w := im₀.readWord (BitVec.ofNat 10 (912 + j)) &&& topM
    let im1 := im₀.writeWord (BitVec.ofNat 10 (976 + j)) w
    have hag1 : imemAgreeOutside im₀ im1 (976 + j) (976 + j + 1) :=
      c1_writeWord_agree im₀ (976 + j) w (by omega)
    have him1 : ImemMatchesImage im1 (imgOfCore 1) := c1_imem_preserve him hag1 (by omega)
    let r₁ : SRegs :=
      { r₀ with
        a0 := r₀.a0 + BitVec.setWidth 32 (4 : Int64).toBitVec
        a1 := r₀.a1 + BitVec.setWidth 32 (4 : Int64).toBitVec
        a2 := BitVec.ofNat 32 rem
        a3 := topM
        a4 := w }
    have hbn : (BitVec.ofNat 32 rem != 0#32) = decide (rem ≠ 0) := by
      have : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hbr := branchS_exec c1_st21_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁ im1
      (coreImemLoaded_of_imemMatchesImage 1 him1)
      (taken := decide (rem ≠ 0)) (nextPc := if rem = 0 then 0x0134 else 0x0126)
      (by simpa [evalBrCond, SRegs.get, r₁] using hbn)
      (by
        by_cases hr0 : rem = 0
        · simp only [hr0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact c1_br_0132_f
        · simp only [hr0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          exact c1_br_0132_t)
    refine hbr.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
    subst hc2
    rw [him2]
    have hpc2 : BitVec.ofNat 32 (if rem = 0 then 0x0134 else 0x0126) =
        if rem = 0 then 0x0134#32 else 0x0126#32 := by by_cases hr0 : rem = 0 <;> simp [hr0]
    have ha0Next : r₀.a0 + BitVec.setWidth 32 (4 : Int64).toBitVec =
        0x0e40#32 + BitVec.ofNat 32 (4 * (8 - rem)) := by
      rw [ha0']
      apply BitVec.eq_of_toNat_eq
      have h4 : (BitVec.setWidth 32 (4 : Int64).toBitVec).toNat = 4 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]
      omega
    have ha1Next : r₀.a1 + BitVec.setWidth 32 (4 : Int64).toBitVec =
        0x0f40#32 + BitVec.ofNat 32 (4 * (8 - rem)) := by
      rw [ha1']
      apply BitVec.eq_of_toNat_eq
      have h4 : (BitVec.setWidth 32 (4 : Int64).toBitVec).toNat = 4 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]
      omega
    refine (c1_win64_loop_exec topM rem (by omega) him1 rfl rfl hpc2 (by exact hsp0)
      (by exact ha0Next) (by exact ha1Next) rfl rfl).conseq
      (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hwr', hag'⟩ => ?_
    refine ⟨him', hnt', hnp', hpc', hsp', ?_, ?_⟩
    · intro k hk1 hk2
      by_cases hkj : k = j
      · subst hkj
        rw [hag' (976 + j) (by omega) (.inl (by omega))]
        exact WordMem.readWord_writeWord_same im₀ _ _
      · rw [hwr' k (by omega) hk2, hag1 (912 + k) (by omega) (.inl (by omega))]
    · intro w' hw' hout'
      rw [hag' w' hw' (by omega), hag1 w' hw' (by omega)]

private theorem ecdh4BwdRun_tblY_lt (fwd : Ecdh4FwdState) (invZ8 : Nat)
    (h0 : fwd.tblY 0 < p256) :
    ∀ (d : Nat) (_ : d ≤ 7) (i : Nat),
      (i = 0 ∨ (8 - d ≤ i ∧ i < 8)) → (ecdh4BwdRun fwd invZ8 d).tblY i < p256
  | 0, _, i, hi => by
    rcases hi with rfl | ⟨h1, h2⟩
    · exact h0
    · omega
  | d + 1, hd, i, hi => by
    dsimp only [ecdh4BwdRun]
    by_cases heq : i = 7 - d
    · simp only [heq, ↓reduceIte]
      exact ecdh4Freeze_lt _
    · simp only [heq, ↓reduceIte]
      exact ecdh4BwdRun_tblY_lt fwd invZ8 h0 d (by omega) i (by omega)

private theorem c1_bwd_loop_exec (fwd : Ecdh4FwdState) (invZ8 : Nat) :
    ∀ (rem d₀ : Nat) (_ : 1 ≤ rem) (_ : d₀ + rem ≤ 7) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      ImemMatchesImage im₀ (imgOfCore 1) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = 0x00ca#32 → c₀.regs.get .sp = c1Sp →
      im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (7 - d₀) →
      (∀ i < 8, (imemReadFe8 im₀ (c1TblY i)).val = (ecdh4BwdRun fwd invZ8 d₀).tblY i) →
      CoreObsIoExec 1
        ((List.range rem).flatMap fun k =>
          c1BwdIterTrace (Nat.iterate nextBank3 k b) (7 - (d₀ + k))
            (ecdh4BwdStepAt fwd invZ8 (d₀ + k)))
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = (if d₀ + rem = 7 then 0x011e#32 else 0x00ca#32) ∧ c'.regs.get .sp = c1Sp ∧
          im'.readWord (BitVec.ofNat 10 904) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)) ∧
          (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = (ecdh4BwdRun fwd invZ8 (d₀ + rem)).tblY i))
  | 0, _, h1, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, d₀, _, hle, b, c₀, im₀, him, hnt, hnp, hpc, hsp, hsh, hwin, htbl => by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Nat.add_zero, Nat.iterate]
    refine (c1_bwd_iter_exec b (7 - d₀) (by omega) (by omega) (ecdh4BwdStepAt fwd invZ8 d₀)
      (ecdh4BwdRun fwd invZ8 d₀).tblY (ecdh4Mul_lt _ _) rfl (ecdh4Mul_lt _ _) rfl
      him hnt hnp hpc hsp hsh hwin htbl).conseq
      (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', _, htbl'⟩ => ?_
    have hiff : (7 - d₀ = 1) ↔ (d₀ + 1 = 7) := by omega
    exact ⟨him', hnt', hnp', by simpa [hiff] using hpc', hsp', hsh', htbl'⟩
  | rem + 2, d₀, _, hle, b, c₀, im₀, him, hnt, hnp, hpc, hsp, hsh, hwin, htbl => by
    have hsplit : (List.range (rem + 2)).flatMap (fun k =>
        c1BwdIterTrace (Nat.iterate nextBank3 k b) (7 - (d₀ + k))
          (ecdh4BwdStepAt fwd invZ8 (d₀ + k))) =
        c1BwdIterTrace b (7 - d₀) (ecdh4BwdStepAt fwd invZ8 d₀) ++
        (List.range (rem + 1)).flatMap (fun k =>
          c1BwdIterTrace (Nat.iterate nextBank3 k (nextBank3 b)) (7 - (d₀ + 1 + k))
            (ecdh4BwdStepAt fwd invZ8 (d₀ + 1 + k))) := by
      have hcomm : ∀ (n : Nat) (x : Fin 3),
          Nat.iterate nextBank3 n (nextBank3 x) = nextBank3 (Nat.iterate nextBank3 n x) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ k ih => intro x; exact congrArg nextBank3 (ih x)
      rw [list_range_cons_eq (rem + 1), List.flatMap_cons, List.flatMap_map]
      congr 1
      apply congrArg (fun f => List.flatMap f (List.range (rem + 1)))
      funext k
      simp only [Nat.iterate, ← hcomm]
      rw [show d₀ + (k + 1) = d₀ + 1 + k by omega]
    rw [hsplit]
    have hne1 : 7 - d₀ ≠ 1 := by omega
    refine (c1_bwd_iter_exec b (7 - d₀) (by omega) (by omega)
      (ecdh4BwdStepAt fwd invZ8 d₀) (ecdh4BwdRun fwd invZ8 d₀).tblY
      (ecdh4Mul_lt _ _) rfl (ecdh4Mul_lt _ _) rfl
      him hnt hnp hpc hsp hsh hwin htbl).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hwin1, htbl1⟩ => ?_)
    have hrec := c1_bwd_loop_exec fwd invZ8 (rem + 1) (d₀ + 1) (by omega) (by omega) (nextBank3 b)
      him1 hnt1 hnp1 (by simpa [hne1] using hpc1) hsp1 hsh1
      (by simpa [show 7 - d₀ - 1 = 7 - (d₀ + 1) by omega] using hwin1) htbl1
    refine hrec.conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', htbl'⟩ => ?_
    have hcomm : ∀ (n : Nat) (x : Fin 3),
        Nat.iterate nextBank3 n (nextBank3 x) = nextBank3 (Nat.iterate nextBank3 n x) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih => intro x; exact congrArg nextBank3 (ih x)
    have hsum : d₀ + 1 + (rem + 1) = d₀ + (rem + 2) := by omega
    exact ⟨him', hnt', hnp', by simpa [hsum] using hpc', hsp',
      by simpa [Nat.iterate, hcomm] using hsh', by simpa [hsum] using htbl'⟩

theorem c1_stages5to6_exec (k : Nat) (M : Ecdh4Model)
    (hBwd : M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7)
    (hTblY0Lt : M.fwd6.tblY 0 < p256)
    (hWin64 : M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY) :
    CoreObsIoExec 1 (c1Stages5to6Trace k M)
      (fun c im =>
        ImemMatchesImage im (imgOfCore 1) ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x00ca#32 ∧ c.regs.get .sp = c1Sp ∧
        im.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) ∧
        im.readWord (BitVec.ofNat 10 905) = 7#32 ∧
        (∀ i < 8, (imemReadFe8 im (c1TblY i)).val = M.fwd6.tblY i))
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x013c#32 ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 2) ∧
        im'.readWord (BitVec.ofNat 10 905) = 63#32 ∧
        (imemReadFe8 im' c1CurY).val = M.win64.y ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = M.bwd7.tblY i) ∧
        (∀ i < 8, M.bwd7.tblY i ≤ p256)) := by
  refine coreObsIoExec_pointwise fun c₀ im₀ ⟨him0, hnt0, hnp0, hpc0, hsp0, hsh0, hwin0, htbl0⟩ => ?_
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  have htr : c1Stages5to6Trace k M =
      ((List.range 7).flatMap fun k =>
        c1BwdIterTrace (Nat.iterate nextBank3 k 0) (7 - (0 + k))
          (ecdh4BwdStepAt M.fwd6 M.sg1.dOut (0 + k))) ++
      ([(0x011e#32, none, .fifoPop 0 topM),
        (0x0120#32, none, .pure), (0x0122#32, none, .pure), (0x0124#32, none, .pure)] ++
       c1Win64LoopTrace 8 ++
       (0x0134#32, none, .pure) :: syncAllC1Trace c1Sp 7 ++
       [(0x0136#32, none, .pure), (0x013a#32, some (true, c1IterAddr, 4), .pure)]) := by
    unfold c1Stages5to6Trace
    rw [flatten_12, flatMap_range7]
    have hb0 : Nat.iterate nextBank3 0 0 = 0 := rfl
    have hb1 : Nat.iterate nextBank3 1 0 = 1 := by decide
    have hb2 : Nat.iterate nextBank3 2 0 = 2 := by decide
    have hb3 : Nat.iterate nextBank3 3 0 = 0 := by decide
    have hb4 : Nat.iterate nextBank3 4 0 = 1 := by decide
    have hb5 : Nat.iterate nextBank3 5 0 = 2 := by decide
    have hb6 : Nat.iterate nextBank3 6 0 = 0 := by decide
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]
    simp only [Nat.zero_add, List.cons_append, List.nil_append, List.append_assoc]
    rfl
  rw [htr]
  refine (c1_bwd_loop_exec M.fwd6 M.sg1.dOut 7 0 (by decide) (by decide) 0
    him0 hnt0 hnp0 hpc0 hsp0 hsh0 hwin0 htbl0).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7, hnt7, hnp7, hpc7, hsp7, hsh7, htbl7⟩ => ?_)
  have hpc7' : c₇.pc = 0x011e#32 := by simpa using hpc7
  have hsh7' : im₇.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 1) := by
    simpa [Nat.iterate, nextBank3] using hsh7
  -- Stage 6: 0x011e pop topM -> Win64 loop -> syncAllC1(1 -> 2) -> S_WIN = 63
  let r₇ := SRegs.ofCore c₇
  have hc7 : r₇.toCore 0x011e#32 = c₇ := by rw [← hpc7']; exact SRegs.toCore_ofCore hnt7 hnp7
  have hsp7' : r₇.sp = c1Sp := hsp7
  have hb7 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r₇ im₇ [topM]
    (coreImemLoaded_of_imemMatchesImage 1 him7) (by simp [SLBlock4PreS, c1B_011e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_011e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set, List.headD_cons, List.tail_cons] at hb7
  rw [List.append_assoc, List.append_assoc]
  refine (hb7.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc7.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8
  rw [him8]
  refine (c1_win64_loop_exec topM 8 (by decide) him7 rfl rfl rfl (by exact hsp7')
    (by simp [SRegs.toCore, BioRegs.get, hsp7', c1Sp])
    (by simp [SRegs.toCore, BioRegs.get, hsp7', c1Sp]) rfl rfl).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, hwr9, hag9⟩ => ?_)
  have hsh9 : im₉.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 1) := by
    rw [hag9 904 (by decide) (by decide)]; exact hsh7'
  -- 0x0134: syncAllC1(1 -> 2)
  refine (c1_call_syncAll c1_st21_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) 1
    him9 hnt9 hnp9 hpc9 hsp9 hsh9).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨him10, hnt10, hnp10, hpc10, hsp10, hsh10, hag10⟩ => ?_)
  -- 0x0136: S_WIN = 63
  let r₁₀ := SRegs.ofCore c₁₀
  have hc10 : r₁₀.toCore 0x0136#32 = c₁₀ := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r₁₀.sp = c1Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c1_st20_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁₀ im₁₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him10)
    (by
      simp [SLBlock4PreS, c1B_0136, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp10', c1Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_0136, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [show r₁₀.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp10']; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc10.symm, himx⟩) fun _ _ h => h).trans
    (CoreObsIoExec.nil fun c' im' ⟨hc', him'⟩ => ?_)
  subst hc'
  rw [him']
  let imF := im₁₀.writeWord (BitVec.ofNat 10 905) 63#32
  have hagF : imemAgreeOutside im₁₀ imF 905 906 := c1_writeWord_agree im₁₀ 905 63#32 (by decide)
  have himF : ImemMatchesImage imF (imgOfCore 1) := c1_imem_preserve him10 hagF (by decide)
  have hshF : imF.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 2) := by
    rw [hagF 904 (by decide) (by decide)]; exact hsh10
  have hwinF : imF.readWord (BitVec.ofNat 10 905) = 63#32 :=
    WordMem.readWord_writeWord_same im₁₀ _ _
  have htblF : ∀ i < 8, (imemReadFe8 imF (c1TblY i)).val = M.bwd7.tblY i := by
    intro i hi
    have hti := c1_tblY_toNat hi
    rw [c1_readFe8_of_agree hagF (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
      c1_readFe8_of_agree hag10 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
      c1_readFe8_of_agree hag9 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inl (by omega)),
        hBwd]
    exact htbl7 i hi
  have hy9 : (imemReadFe8 im₉ c1CurY).val = M.win64.y := by
    rw [hWin64]
    unfold mkWin64Acc
    by_cases hk : (k / 2 ^ 255) % 2 = 1
    · simp only [hk, ↓reduceIte]
      have htm : topM = 0xffffffff#32 := by simp [topM, hk]
      have hfe : imemReadFe8 im₉ c1CurY = imemReadFe8 im₇ (c1TblY 0) := by
        unfold imemReadFe8
        have hw : ∀ j < 8,
            im₉.readWord (BitVec.ofNat 10 ((c1CurY + BitVec.ofNat 32 (4 * j)).toNat / 4)) =
            im₇.readWord (BitVec.ofNat 10 ((c1TblY 0 + BitVec.ofNat 32 (4 * j)).toNat / 4)) := by
          intro j hj
          have h1 : (c1CurY + BitVec.ofNat 32 (4 * j)).toNat / 4 = 976 + j := by
            have hc : c1CurY.toNat = 0x0f40 := by decide
            rw [bv32_add_const_toNat (by omega), hc]; omega
          have h2 : (c1TblY 0 + BitVec.ofNat 32 (4 * j)).toNat / 4 = 912 + j := by
            have hc : (c1TblY 0).toNat = 0x0e40 := by decide
            rw [bv32_add_const_toNat (by omega), hc]; omega
          rw [h1, h2, hwr9 j (by omega) hj, htm,
            show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes]
        have h0 := hw 0 (by decide)
        have h1 := hw 1 (by decide)
        have h2 := hw 2 (by decide)
        have h3 := hw 3 (by decide)
        have h4 := hw 4 (by decide)
        have h5 := hw 5 (by decide)
        have h6 := hw 6 (by decide)
        have h7 := hw 7 (by decide)
        simp only [Nat.mul_zero, BitVec.add_zero] at h0
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
      rw [congrArg Fe8.val hfe, hBwd]
      exact htbl7 0 (by decide)
    · simp only [hk, ↓reduceIte]
      have htm : topM = 0#32 := by simp [topM, hk]
      have hfe : imemReadFe8 im₉ c1CurY = Fe8.mk 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 := by
        unfold imemReadFe8
        have hw : ∀ j < 8,
            im₉.readWord (BitVec.ofNat 10 ((c1CurY + BitVec.ofNat 32 (4 * j)).toNat / 4)) =
              0#32 := by
          intro j hj
          have h1 : (c1CurY + BitVec.ofNat 32 (4 * j)).toNat / 4 = 976 + j := by
            have hc : c1CurY.toNat = 0x0f40 := by decide
            rw [bv32_add_const_toNat (by omega), hc]; omega
          rw [h1, hwr9 j (by omega) hj, htm, BitVec.and_zero]
        have h0 := hw 0 (by decide)
        have h1 := hw 1 (by decide)
        have h2 := hw 2 (by decide)
        have h3 := hw 3 (by decide)
        have h4 := hw 4 (by decide)
        have h5 := hw 5 (by decide)
        have h6 := hw 6 (by decide)
        have h7 := hw 7 (by decide)
        simp only [Nat.mul_zero, BitVec.add_zero] at h0
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
      rw [hfe]; rfl
  have hyF : (imemReadFe8 imF c1CurY).val = M.win64.y := by
    rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag10 (by decide) (by decide) (by decide), hy9]
  have htblLe : ∀ i < 8, M.bwd7.tblY i ≤ p256 := by
    intro i hi
    rw [hBwd]
    exact Nat.le_of_lt (ecdh4BwdRun_tblY_lt M.fwd6 M.sg1.dOut hTblY0Lt 7 (by decide) i (by omega))
  exact ⟨himF, rfl, rfl, rfl, hsp10', hshF, hwinF, hyF, htblF, htblLe⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
