/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3Dbl

/-!
# Core 3 Precomputation Drivers — Stages 1–6 (`Ecdh4Bio.Core3PreDriver`)

Proves `CoreObsIoExec 3` for Stages 1–6 of `p256_ecdh_4core_c3`:
1. `c3_stages1to2_exec`: `_start` `0x0000..0x0056` (Stage 1 `to_mont(Py)` + Stage 2 DBLU).
2. `c3_stages3to4_exec`: `0x0056..0x00d2` (6× Stage 3 ZADDU + Stage 4 `run_sg_c3` + `S_WIN = 5`).
3. `c3_stages5to6_exec`: `0x00d2..0x0156` (7× Stage 5 backward norm + Stage 6 Win64 init +
   `S_WIN = 63`).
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

/-! ## 1. Stage 1–6 Trace Slices & Decode Cert Extractors -/

noncomputable def c3Stages1to2Trace (py : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  [ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
     (0x0006#32, some (true, c3ShAddr, 4), .pure),
     (0x0008#32, none, .pure), (0x000a#32, none, .pure),
     (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure),
     (0x0010#32, none, .pure), (0x0012#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat py),
    [(0x0014#32, none, .pure), (0x0016#32, none, .pure),
     (0x0018#32, none, .pure), (0x001c#32, none, .pure), (0x0020#32, none, .pure)],
    c3Mul2Trace c3Z c3T1 c3RodataR2 0x0024#32 py ecdh4R2,
    [(0x0024#32, none, .pure), (0x0026#32, none, .pure),
     (0x0028#32, none, .pure), (0x002a#32, none, .pure)],
    feAddC3Trace c3Z c3Z c3Z 0x002c#32,
    [(0x002c#32, none, .pure), (0x002e#32, none, .pure)],
    push8Trace 0x03a8 3 c3Z (w8OfNat M.st1.y2M),
    [(0x0030#32, none, .pure), (0x0032#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 0),
    [(0x0034#32, none, .pure)], syncAllC3Trace c3Sp 0,
    [(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3T1 c3Z 0x003e#32,
    [(0x003e#32, none, .pure), (0x0040#32, none, .pure), (0x0042#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3T2 c3T1 0x0046#32,
    [(0x0046#32, none, .pure), (0x0048#32, none, .pure)],
    push8Trace 0x0394 2 c3T1 (w8OfNat M.st2.dVal),
    [(0x004a#32, none, .pure), (0x004c#32, none, .pure)],
    push8Trace 0x03a8 3 c3T2 (w8OfNat M.st2.y1p),
    [(0x004e#32, none, .pure), (0x0050#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 7),
    [(0x0052#32, none, .pure)], syncAllC3Trace c3Sp 7,
    [(0x0054#32, some (true, c3IterAddr, 4), .pure)] ].flatten

noncomputable def c3Stages3to4Trace (M : Ecdh4Model) : List CoreStepSpec :=
  [ c3ZadduIterTrace 2 0 (zadduStepAt M.st1 M.st2 0),
    c3ZadduIterTrace 0 1 (zadduStepAt M.st1 M.st2 1),
    c3ZadduIterTrace 1 2 (zadduStepAt M.st1 M.st2 2),
    c3ZadduIterTrace 2 3 (zadduStepAt M.st1 M.st2 3),
    c3ZadduIterTrace 0 4 (zadduStepAt M.st1 M.st2 4),
    c3ZadduIterTrace 1 5 (zadduStepAt M.st1 M.st2 5),
    [(0x00cc#32, none, .pure)], c3RunSgTrace 2 M.sg1,
    [(0x00ce#32, none, .pure), (0x00d0#32, some (true, c3IterAddr, 4), .pure)] ].flatten

noncomputable def c3Stages5to6Trace (k : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  [ c3BwdIterTrace 0 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false,
    c3BwdIterTrace 1 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) false,
    c3BwdIterTrace 2 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) false,
    c3BwdIterTrace 0 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) false,
    c3BwdIterTrace 1 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) false,
    c3BwdIterTrace 2 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) false,
    c3BwdIterTrace 0 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 true,
    [(0x012a#32, none, .fifoPop 2 topM),
     (0x012c#32, none, .pure), (0x0130#32, none, .pure),
     (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)],
    c3Win64LoopTrace 8,
    [(0x014e#32, none, .pure)], syncAllC3Trace c3Sp 7,
    [(0x0150#32, none, .pure), (0x0154#32, some (true, c3IterAddr, 4), .pure)] ].flatten

private theorem c3_st10_parts :
    decodeSLBlock4 3 0x0000 2 = some c3B_0000 ∧
    decodeSLBlock4 3 0x0006 3 = some c3B_0006 ∧
    decodeSLBlock4 3 0x000e 2 = some c3B_000e ∧
    decodeSLBlock4 3 0x0014 4 = some c3B_0014 ∧
    decodeSLBlock4 3 0x0024 3 = some c3B_0024 ∧
    decodeSLBlock4 3 0x002c 1 = some c3B_002c ∧
    decodeSLBlock4 3 0x0030 1 = some c3B_0030 ∧
    decodeSLBlock4 3 0x0036 2 = some c3B_0036 ∧
    decodeSLBlock4 3 0x003e 2 = some c3B_003e ∧
    decodeSLBlock4 3 0x0046 1 = some c3B_0046 ∧
    decodeSLBlock4 3 0x004a 1 = some c3B_004a ∧
    decodeSLBlock4 3 0x004e 1 = some c3B_004e ∧
    decodeSLBlock4 3 0x0054 1 = some c3B_0054 ∧
    decodeSLBlock4 3 0x0056 4 = some c3B_0056 ∧
    decodeSLBlock4 3 0x0062 1 = some c3B_0062 ∧
    decodeSLBlock4 3 0x0066 6 = some c3B_0066 ∧
    decodeSLBlock4 3 0x0078 1 = some c3B_0078 ∧
    decodeSLBlock4 3 0x007c 1 = some c3B_007c ∧
    decodeSLBlock4 3 0x0080 3 = some c3B_0080 ∧
    decodeSLBlock4 3 0x008a 1 = some c3B_008a ∧
    decodeSLBlock4 3 0x008e 1 = some c3B_008e ∧
    decodeSLBlock4 3 0x0092 1 = some c3B_0092 ∧
    decodeSLBlock4 3 0x0096 1 = some c3B_0096 ∧
    decodeSLBlock4 3 0x009a 1 = some c3B_009a ∧
    decodeSLBlock4 3 0x009e 1 = some c3B_009e := by
  have h := c3_cert_st10
  simp only [c3Chk_st10, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c3_st11_parts :
    decodeSLBlock4 3 0x00a4 3 = some c3B_00a4 ∧
    decodeSLBlock4 3 0x00ae 3 = some c3B_00ae ∧
    decodeSLBlock4 3 0x00b6 1 = some c3B_00b6 ∧
    decodeSLBlock4 3 0x00ba 1 = some c3B_00ba ∧
    decodeSLBlock4 3 0x00c0 4 = some c3B_00c0 ∧
    checkEvWaitAt 3 0x000c .a3 2 = true ∧
    checkJalAt 3 0x0012 .ra 958 2 = true ∧
    checkJalAt 3 0x0020 .ra 2912 4 = true ∧
    checkJalAt 3 0x002a .ra 1242 2 = true ∧
    checkJalAt 3 0x002e .ra 890 2 = true ∧
    checkJalAt 3 0x0032 .ra 958 2 = true ∧
    checkJalAt 3 0x0034 .ra 1016 2 = true ∧
    checkJalAt 3 0x003a .ra 2262 4 = true ∧
    checkJalAt 3 0x0042 .ra 2254 4 = true ∧
    checkJalAt 3 0x0048 .ra 844 2 = true ∧
    checkJalAt 3 0x004c .ra 860 2 = true ∧
    checkJalAt 3 0x0050 .ra 928 2 = true ∧
    checkJalAt 3 0x0052 .ra 986 2 = true ∧
    checkJalAt 3 0x0060 .ra 880 2 = true ∧
    checkJalAt 3 0x0064 .ra 876 2 = true ∧
    checkJalAt 3 0x0074 .ra 2828 4 = true ∧
    checkJalAt 3 0x007a .ra 886 2 = true ∧
    checkJalAt 3 0x007e .ra 850 2 = true ∧
    checkJalAt 3 0x0086 .ra 2810 4 = true ∧
    checkJalAt 3 0x008c .ra 796 2 = true := by
  have h := c3_cert_st11
  simp only [c3Chk_st11, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c3_st12_parts :
    checkJalAt 3 0x0090 .ra 864 2 = true ∧
    checkJalAt 3 0x0094 .ra 828 2 = true ∧
    checkJalAt 3 0x0098 .ra 856 2 = true ∧
    checkJalAt 3 0x009c .ra 820 2 = true ∧
    checkJalAt 3 0x00a2 .ra 846 2 = true ∧
    checkJalAt 3 0x00aa .ra 2774 4 = true ∧
    checkJalAt 3 0x00b4 .ra 1104 2 = true ∧
    checkJalAt 3 0x00b8 .ra 732 2 = true ∧
    checkJalAt 3 0x00bc .ra 748 2 = true ∧
    checkJalAt 3 0x00be .ra 878 2 = true ∧
    checkBranchAt 3 0x00c8 2 .a0 .a1 (-114) 4 = true ∧
    checkJalAt 3 0x00cc .ra 248 2 = true := by
  have h := c3_cert_st12
  simp only [c3Chk_st12, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem c3_st20_lo :
    decodeSLBlock4 3 0x00ce 2 = some c3B_00ce ∧
    decodeSLBlock4 3 0x00d2 2 = some c3B_00d2 ∧
    decodeSLBlock4 3 0x00da 1 = some c3B_00da ∧
    decodeSLBlock4 3 0x00de 1 = some c3B_00de ∧
    decodeSLBlock4 3 0x00e2 3 = some c3B_00e2 ∧
    decodeSLBlock4 3 0x00ec 1 = some c3B_00ec ∧
    decodeSLBlock4 3 0x00f0 1 = some c3B_00f0 ∧
    decodeSLBlock4 3 0x00f6 1 = some c3B_00f6 ∧
    decodeSLBlock4 3 0x00fa 1 = some c3B_00fa ∧
    decodeSLBlock4 3 0x0100 1 = some c3B_0100 ∧
    decodeSLBlock4 3 0x0106 5 = some c3B_0106 ∧
    decodeSLBlock4 3 0x0116 1 = some c3B_0116 ∧
    decodeSLBlock4 3 0x011e 4 = some c3B_011e ∧
    decodeSLBlock4 3 0x012a 6 = some c3B_012a ∧
    decodeSLBlock4 3 0x013a 8 = some c3B_013a ∧
    decodeSLBlock4 3 0x0150 2 = some c3B_0150 := by
  have h := c3_cert_st20
  simp only [c3Chk_st20, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

theorem c3_st21_lo :
    checkJalAt 3 0x00d6 .ra 2106 4 = true ∧
    checkJalAt 3 0x00dc .ra 676 2 = true ∧
    checkJalAt 3 0x00e0 .ra 784 2 = true ∧
    checkJalAt 3 0x00e8 .ra 2712 4 = true ∧
    checkJalAt 3 0x00ee .ra 770 2 = true ∧
    checkJalAt 3 0x00f4 .ra 752 2 = true ∧
    checkJalAt 3 0x00f8 .ra 628 2 = true ∧
    checkJalAt 3 0x00fe .ra 754 2 = true ∧
    checkBranchAt 3 0x0102 2 .a3 .x0 20 4 = true ∧
    checkJalAt 3 0x0112 .ra 2670 4 = true ∧
    checkJalAt 3 0x011a .ra 714 2 = true ∧
    checkJalAt 3 0x011c .ra 736 2 = true ∧
    checkBranchAt 3 0x0126 3 .a0 .a1 (-84) 4 = true ∧
    checkBranchAt 3 0x014a 1 .t0 .x0 (-16) 4 = true ∧
    checkJalAt 3 0x014e .ra 734 2 = true := by
  have h := c3_cert_st21
  simp only [c3Chk_st21, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

private theorem bv32_c3_neg416 :
    0x1000#32 + BitVec.setWidth 32 (-416 : Int64).toBitVec = c3Sp := by decide +kernel
private theorem bv32_c3_neg660 :
    0x0018#32 + 0x1000#32 + BitVec.setWidth 32 (-660 : Int64).toBitVec = c3RodataR2 := by
  decide +kernel
theorem bv32_c3_neg968 :
    0x012c#32 + 0x1000#32 + BitVec.setWidth 32 (-968 : Int64).toBitVec = c3RodataR := by
  decide +kernel
theorem bv32_c3_neg114 :
    (0x00c8#32 + BitVec.setWidth 32 (-114 : Int64).toBitVec) &&& ~~~1#32 = 0x0056#32 := by
  decide +kernel
theorem bv32_c3_neg84 :
    (0x0126#32 + BitVec.setWidth 32 (-84 : Int64).toBitVec) &&& ~~~1#32 = 0x00d2#32 := by
  decide +kernel
theorem bv32_c3_neg16 :
    (0x014a#32 + BitVec.setWidth 32 (-16 : Int64).toBitVec) &&& ~~~1#32 = 0x013a#32 := by
  decide +kernel
theorem bv32_c3_neg1 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel

theorem bv32_toInt_ofNat_lt_c3 (n : Nat) (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  simp only [show 2 * n < 2 ^ 32 by omega, ↓reduceIte]

theorem c3_bv32_bwd_dec (n : Nat) (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem c3_nat_iterate_succ (f : Fin 3 → Fin 3) (n : Nat) (b : Fin 3) :
    Nat.iterate f n (f b) = Nat.iterate f (n + 1) b := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg f ih

/-! ## 1b. Reusable Private Block+Call Combinators -/

private theorem st_pop8 {pc subPc : Nat} {fid : FifoId} {off ofs : Int64} {ptr : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a0 .sp off, 2)])
    (hcert : Pop8Cert 3 fid subPc) (hjal : checkJalAt 3 (pc + 2) .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 2) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 (pc + 2) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 4))
    (hoff : c3Sp + BitVec.setWidth 32 off.toBitVec = ptr)
    (x : Nat) (hxLt : x < 2 ^ 256)
    (hstk : isCoreStackAddr 3 ptr ∧ ptr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ ptr.toNat / 4)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + 2), none, .pure) ::
        pop8Trace subPc fid ptr (w8OfNat x))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 4) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' ptr).val = x ∧
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hsp0, hoff] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  refine (c3_call_pop8 hcert hjal htgt hret (ptr := ptr) (ws := w8OfNat x)
    him rfl rfl rfl rfl rfl (w8_len x) hstk hlo).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hw', hag'⟩ =>
      ⟨him', hnt', hnp', hpc', hsp', c3_readFe8_of_words hw' hxLt, hag'⟩

private theorem st_push8 {pc subPc : Nat} {fid : FifoId} {off ofs : Int64} {ptr : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a0 .sp off, 2)])
    (hcert : Push8Cert 3 fid subPc) (hjal : checkJalAt 3 (pc + 2) .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 2) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 (pc + 2) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 4))
    (hoff : c3Sp + BitVec.setWidth 32 off.toBitVec = ptr)
    (x : Nat) (hxLt : x < 2 ^ 256)
    (hstk : isCoreStackAddr 3 ptr ∧ ptr.toNat + 32 ≤ 0x1000)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp) (hx : (imemReadFe8 im₀ ptr).val = x) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + 2), none, .pure) ::
        push8Trace subPc fid ptr (w8OfNat x))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + 4) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hsp0, hoff] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  have hw : imemReadWords im₀ ptr 8 = w8OfNat x := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hx.trans (fe8OfNat_val x hxLt).symm),
      fe8OfNat_toList]
  exact c3_call_push8 hcert hjal htgt hret (ptr := ptr) him rfl rfl rfl rfl rfl hw
    ⟨c3_local_of_stack hstk.1, hstk.2⟩

private theorem st_evSet {pc len : Nat} {imm ofs : Int64}
    (hdec : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a3 .x0 imm, len)])
    (hjal : checkJalAt 3 (pc + len) .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + len) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03f0#32)
    (hret : (BitVec.ofNat 32 (pc + len) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + len + 2))
    (m32 : BitVec 32) (m24 : BitVec 24) (b : Fin 3)
    (himm : 0#32 + BitVec.setWidth 32 imm.toBitVec = m32)
    (hmask : BitVec.setWidth 24 (m32 <<< bankSh b) = m24 <<< bankSh b)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + len), none, .pure) ::
        evSetTrace 0x03f0 c3ShAddr (m24 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + len + 2) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [himm] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  exact c3_call_evSet hjal htgt hret m32 m24 b hmask him rfl rfl rfl (by exact hsp) rfl hsh

private theorem st_feSqr {pc : Nat} {o0 o1 ofs : Int64} {outPtr xPtr : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 2 = some
      [(pc, .imm .addi .a0 .sp o0, 2), (pc + 2, .imm .addi .a1 .sp o1, 2)])
    (hjal : checkJalAt 3 (pc + 4) .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 (pc + 4) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0910#32)
    (hret : (BitVec.ofNat 32 (pc + 4) + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 8))
    (ho0 : c3Sp + BitVec.setWidth 32 o0.toBitVec = outPtr)
    (ho1 : c3Sp + BitVec.setWidth 32 o1.toBitVec = xPtr)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + 2), none, .pure) ::
       (BitVec.ofNat 32 (pc + 4), none, .pure) ::
        feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp outPtr xPtr
          (BitVec.ofNat 32 (pc + 8)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 8) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Sqr (imemReadFe8 im₀ xPtr).val ∧
        ∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  have hpc4 : pc + 2 + 2 = pc + 4 := by omega
  have hpc8 : pc + 4 + 4 = pc + 8 := by omega
  rw [hsp0, ho0, ho1, hpc4] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  have hcall := c3_call_feSqr hjal htgt hret (outPtr := outPtr) (xPtr := xPtr)
    (c₀ := { r₀ with sp := c3Sp, a0 := outPtr, a1 := xPtr }.toCore (BitVec.ofNat 32 (pc + 4)))
    him rfl rfl rfl rfl rfl rfl hout hlo hx
  rwa [hpc8] at hcall

private theorem st_feMul2 {pc : Nat} {o0 o1 o2 ofs : Int64} {outPtr aPtr bPtr : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 3 = some
      [(pc, .imm .addi .a0 .sp o0, 2), (pc + 2, .imm .addi .a1 .sp o1, 2),
       (pc + 4, .imm .addi .a2 .sp o2, 2)])
    (hjal : checkJalAt 3 (pc + 6) .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 (pc + 6) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0b80#32)
    (hret : (BitVec.ofNat 32 (pc + 6) + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 10))
    (ho0 : c3Sp + BitVec.setWidth 32 o0.toBitVec = outPtr)
    (ho1 : c3Sp + BitVec.setWidth 32 o1.toBitVec = aPtr)
    (ho2 : c3Sp + BitVec.setWidth 32 o2.toBitVec = bPtr)
    {a b : Nat} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp)
    (ha : (imemReadFe8 im₀ aPtr).val = a) (hb : (imemReadFe8 im₀ bPtr).val = b)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (haLoc : isLocalWordAddr aPtr ∧ aPtr.toNat + 32 ≤ 0x1000)
    (hbLoc : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (hd1 : aPtr.toNat / 4 + 8 ≤ 900 ∨ 920 ≤ aPtr.toNat / 4)
    (hd2 : bPtr.toNat / 4 + 8 ≤ 900 ∨ 920 ≤ bPtr.toNat / 4) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + 2), none, .pure) ::
       (BitVec.ofNat 32 (pc + 4), none, .pure) :: (BitVec.ofNat 32 (pc + 6), none, .pure) ::
        c3Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (pc + 10)) a b)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 10) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Mul a b ∧
        ∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb0
  have hpc6 : pc + 2 + 2 + 2 = pc + 6 := by omega
  have hpc10 : pc + 6 + 4 = pc + 10 := by omega
  rw [hsp0, ho0, ho1, ho2, hpc6] at hb0
  have hcall := c3_call_feMul2 hjal htgt hret (outPtr := outPtr) (aPtr := aPtr) (bPtr := bPtr)
    (c₀ := { r₀ with sp := c3Sp, a0 := outPtr, a1 := aPtr, a2 := bPtr }.toCore
      (BitVec.ofNat 32 (pc + 6)))
    him rfl rfl rfl rfl rfl rfl rfl ha hb hout hlo haLoc hbLoc hd1 hd2
  rw [hpc10] at hcall
  generalize c3Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (pc + 10)) a b = trM at hcall ⊢
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]; exact hcall

private theorem st_feAdd_self {pc : Nat} {o0 o1 ofs : Int64} {outPtr xPtr : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 3 = some
      [(pc, .imm .addi .a0 .sp o0, 2), (pc + 2, .imm .addi .a1 .sp o1, 2),
       (pc + 4, .bin .add .a2 .x0 .a1, 2)])
    (hjal : checkJalAt 3 (pc + 6) .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 6) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0504#32)
    (hret : (BitVec.ofNat 32 (pc + 6) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 8))
    (ho0 : c3Sp + BitVec.setWidth 32 o0.toBitVec = outPtr)
    (ho1 : c3Sp + BitVec.setWidth 32 o1.toBitVec = xPtr)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (hx : isCoreStackAddr 3 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + 2), none, .pure) ::
       (BitVec.ofNat 32 (pc + 4), none, .pure) :: (BitVec.ofNat 32 (pc + 6), none, .pure) ::
        feAddC3Trace outPtr xPtr xPtr (BitVec.ofNat 32 (pc + 8)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 8) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val =
          ecdh4Add (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ xPtr).val ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb
  have hpc6 : pc + 2 + 2 + 2 = pc + 6 := by omega
  have hpc8 : pc + 6 + 2 = pc + 8 := by omega
  rw [hsp0, ho0, ho1, BitVec.zero_add, hpc6] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  have hcall := c3_call_feAdd hjal htgt hret (outPtr := outPtr) (xPtr := xPtr) (yPtr := xPtr)
    (c₀ := { r₀ with sp := c3Sp, a0 := outPtr, a1 := xPtr, a2 := xPtr }.toCore
      (BitVec.ofNat 32 (pc + 6)))
    him rfl rfl rfl rfl rfl rfl rfl hout hlo hx hx
  rwa [hpc8] at hcall

/-! ## 2. Stage 1 & Stage 2 (`0x0000..0x0056`) -/

private theorem c3_stage1_exec (py : Nat) (M : Ecdh4Model) (hpy : py < 2 ^ 256)
    (hs1 : M.st1 = mkStage1 M.px py)
    {c₀ : BioCoreState} {im₀ : Imem} (him : ImemMatchesImage im₀ (imgOfCore 3))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0000#32) :
    CoreObsIoExec 3
      ([(0x0000#32, none, .pure), (0x0004#32, none, .pure),
        (0x0006#32, some (true, c3ShAddr, 4), .pure),
        (0x0008#32, none, .pure), (0x000a#32, none, .pure),
        (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure),
        (0x0010#32, none, .pure), (0x0012#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat py) ++
       [(0x0014#32, none, .pure), (0x0016#32, none, .pure),
        (0x0018#32, none, .pure), (0x001c#32, none, .pure), (0x0020#32, none, .pure)] ++
       c3Mul2Trace c3Z c3T1 c3RodataR2 0x0024#32 py ecdh4R2 ++
       [(0x0024#32, none, .pure), (0x0026#32, none, .pure),
        (0x0028#32, none, .pure), (0x002a#32, none, .pure)] ++
       feAddC3Trace c3Z c3Z c3Z 0x002c#32 ++
       [(0x002c#32, none, .pure), (0x002e#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3Z (w8OfNat M.st1.y2M) ++
       [(0x0030#32, none, .pure), (0x0032#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< 0) ++
       [(0x0034#32, none, .pure)] ++ syncAllC3Trace c3Sp 0)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0036#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 1) ∧
        (imemReadFe8 im' c3Z).val = M.st1.y2M) := by
  generalize htrM : c3Mul2Trace c3Z c3T1 c3RodataR2 0x0024#32 py ecdh4R2 = trM
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0000#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb0 := (coreObsIoExec_of_slBlock4S c3_st10_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_0000, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [show (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 by decide +kernel,
    bv32_c3_neg416] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hb1 := (coreObsIoExec_of_slBlock4S c3_st10_parts.2.1 { r₀ with sp := c3Sp } im₁ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      dsimp only [SLBlock4PreS, c3B_0006, Mini4PreS, SRegs.get]
      exact ⟨by unfold c3Sp isCoreStackAddr coreStackBase; decide +kernel, trivial, trivial,
        trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_0006, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb1
  rw [show c3Sp + BitVec.setWidth 32 (0 : Int64).toBitVec = c3ShAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3ShAddr = BitVec.ofNat 10 920 by decide +kernel,
    show 0#32 + BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 by decide +kernel,
      BitVec.zero_add] at hb1
  let im1 := im₁.writeWord (BitVec.ofNat 10 920) 0#32
  have hag1 := c3_writeWord_agree im₁ 920 0#32 (by decide +kernel)
  have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide +kernel)
  refine hb1.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2Eq⟩ => ?_)
  subst hc2 him2Eq
  have hev := coreObsIoExec_evWait c3_st11_parts.2.2.2.2.2.1 (mask := 1#32) (by decide +kernel)
    (P := fun c im => c = { r₀ with sp := c3Sp, a3 := 1#32, x27 := 1#32 }.toCore 0x000c#32 ∧
      im = im1)
    (Q := fun c im => ImemMatchesImage im (imgOfCore 3) ∧ c.trapped = false ∧
      c.pendingWb = none ∧ c.pc = 0x000e#32 ∧ c.regs.get .sp = c3Sp ∧ im = im1)
    (fun c im ⟨hc, himx⟩ => by
      subst hc himx
      exact ⟨coreImemLoaded_of_imemMatchesImage 3 him1, rfl, rfl, rfl, rfl,
        fun _ => ⟨him1, rfl, rfl, by dsimp only; decide, rfl, rfl⟩⟩)
  refine hev.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, him3Eq⟩ => ?_)
  subst him3Eq
  let r₃ := SRegs.ofCore c₃
  have hc3 : r₃.toCore 0x000e#32 = c₃ := by rw [← hpc3]; exact SRegs.toCore_ofCore hnt3 hnp3
  have hsp3' : r₃.sp = c3Sp := hsp3
  have hb3 := (coreObsIoExec_of_slBlock4S c3_st10_parts.2.2.1 r₃ im1 []
    (coreImemLoaded_of_imemMatchesImage 3 him3) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_000e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb3
  rw [hsp3', show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide +kernel] at hb3
  refine (hb3.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc3.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4 him4
  refine (c3_call_pop8 c3_pop8_f2_cert c3_st11_parts.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (ptr := c3T1) (ws := w8OfNat py) him1 rfl rfl rfl rfl rfl (w8_len py)
    c3_stack_t1 (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hrw5, hag5⟩ => ?_)
  have hpy5 : (imemReadFe8 im₅ c3T1).val = py := c3_readFe8_of_words hrw5 hpy
  have hr2_5 : (imemReadFe8 im₅ c3RodataR2).val = ecdh4R2 := c3_rodata_r2 him5
  let r₅ := SRegs.ofCore c₅
  have hc5 : r₅.toCore 0x0014#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hsp5' : r₅.sp = c3Sp := hsp5
  have hb5 := (coreObsIoExec_of_slBlock4S c3_st10_parts.2.2.2.1 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 3 him5) ⟨trivial, trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_0014, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb5
  rw [hsp5', show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide +kernel,
    show (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 by decide +kernel,
      bv32_c3_neg660] at hb5
  refine (hb5.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc5.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6 him6; rw [← htrM]
  refine (c3_call_feMul2 c3_st11_parts.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c3Z) (aPtr := c3T1) (bPtr := c3RodataR2) him5 rfl rfl rfl rfl rfl rfl rfl
    hpy5 hr2_5 c3_stack_z (by decide +kernel) ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩
    (by unfold c3RodataR2 isLocalWordAddr; decide) (.inr (by decide +kernel))
    (.inl (by unfold c3RodataR2; decide))).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7, hnt7, hnp7, hpc7, hsp7, hz7, hag7⟩ => ?_)
  refine (st_feAdd_self c3_st10_parts.2.2.2.2.1 c3_st11_parts.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    him7 hnt7 hnp7 hpc7 hsp7 c3_stack_z (by decide +kernel) c3_stack_z).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, hz9, hag9⟩ => ?_)
  have hy2Eq : ecdh4Add (ecdh4Mul py ecdh4R2) (ecdh4Mul py ecdh4R2) = M.st1.y2M := by rw [hs1]; rfl
  rw [hz7, hy2Eq] at hz9
  refine (st_push8 c3_st10_parts.2.2.2.2.2.1 c3_push8_f3_cert c3_st11_parts.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) M.st1.y2M
    (hs1 ▸ ecdh4Add_lt _ _) c3_stack_z him9 hnt9 hnp9 hpc9 hsp9 hz9).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨him11Eq, him11, hnt11, hnp11, hpc11, hsp11⟩ => ?_)
  subst him11Eq
  have hsh9 : im11.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 0) :=
    (hag9 920 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag7 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
        ((hag5 920 (by decide +kernel) (.inl (by decide +kernel))).trans
          (WordMem.readWord_writeWord_same ..)))
  refine (st_evSet c3_st10_parts.2.2.2.2.2.2.1 c3_st11_parts.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) 4#32 4#24 0 (by decide +kernel) (by decide +kernel)
    him11 hnt11 hnp11 hpc11 hsp11 hsh9).trans
    (coreObsIoExec_pointwise fun c13 im13 ⟨him13Eq, him13, hnt13, hnp13, hpc13, hsp13⟩ => ?_)
  subst him13Eq
  refine (c3_call_syncAll c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) 0 him13 hnt13 hnp13 hpc13 hsp13 hsh9).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_⟩
  rw [c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel)
    (fun j hj => hag' (c3Z.toNat / 4 + j) (by change 976 + j < 1024; omega)
      (by change 976 + j ≠ 920; omega) (by change 976 + j ≠ 924; omega)), hz9]

theorem c3_stages1to2_exec (py : Nat) (M : Ecdh4Model) (hpy : py < 2 ^ 256)
    (hs1 : M.st1 = mkStage1 M.px py) (hs2 : M.st2 = mkStage2 M.st1)
    {c₀ : BioCoreState} {im₀ : Imem} (him : ImemMatchesImage im₀ (imgOfCore 3))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0000#32) :
    CoreObsIoExec 3 (c3Stages1to2Trace py M)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0056#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 2) ∧
        im'.readWord (BitVec.ofNat 10 921) = 0#32 ∧
        (imemReadFe8 im' c3Z).val = M.st1.y2M) := by
  have htr : c3Stages1to2Trace py M =
      ([(0x0000#32, none, .pure), (0x0004#32, none, .pure),
        (0x0006#32, some (true, c3ShAddr, 4), .pure),
        (0x0008#32, none, .pure), (0x000a#32, none, .pure),
        (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure),
        (0x0010#32, none, .pure), (0x0012#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat py) ++
       [(0x0014#32, none, .pure), (0x0016#32, none, .pure),
        (0x0018#32, none, .pure), (0x001c#32, none, .pure), (0x0020#32, none, .pure)] ++
       c3Mul2Trace c3Z c3T1 c3RodataR2 0x0024#32 py ecdh4R2 ++
       [(0x0024#32, none, .pure), (0x0026#32, none, .pure),
        (0x0028#32, none, .pure), (0x002a#32, none, .pure)] ++
       feAddC3Trace c3Z c3Z c3Z 0x002c#32 ++
       [(0x002c#32, none, .pure), (0x002e#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3Z (w8OfNat M.st1.y2M) ++
       [(0x0030#32, none, .pure), (0x0032#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< 0) ++
       [(0x0034#32, none, .pure)] ++ syncAllC3Trace c3Sp 0) ++
      ([(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)] ++
       feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3T1 c3Z 0x003e#32 ++
       [(0x003e#32, none, .pure), (0x0040#32, none, .pure), (0x0042#32, none, .pure)] ++
       feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3T2 c3T1 0x0046#32 ++
       [(0x0046#32, none, .pure), (0x0048#32, none, .pure)] ++
       push8Trace 0x0394 2 c3T1 (w8OfNat M.st2.dVal) ++
       [(0x004a#32, none, .pure), (0x004c#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3T2 (w8OfNat M.st2.y1p) ++
       [(0x004e#32, none, .pure), (0x0050#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< 7) ++
       [(0x0052#32, none, .pure)] ++ syncAllC3Trace c3Sp 7 ++
       [(0x0054#32, some (true, c3IterAddr, 4), .pure)]) := by
    unfold c3Stages1to2Trace
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c3_stage1_exec py M hpy hs1 him hnt hnp hpc).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hz1⟩ => ?_)
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (st_feSqr c3_st10_parts.2.2.2.2.2.2.2.1 c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    him1 hnt1 hnp1 hpc1 hsp1 c3_stack_t1 (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hd3, hag3⟩ => ?_)
  have hdEq : ecdh4Sqr M.st1.y2M = M.st2.dVal := by rw [hs2]; rfl
  rw [hz1, hdEq] at hd3
  refine (st_feSqr c3_st10_parts.2.2.2.2.2.2.2.2.1 c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    him3 hnt3 hnp3 hpc3 hsp3 c3_stack_t2 (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hy1p5, hag5⟩ => ?_)
  have hy1pEq : ecdh4Sqr M.st2.dVal = M.st2.y1p := by rw [hs2]; rfl
  rw [hd3, hy1pEq] at hy1p5
  have hd5 : (imemReadFe8 im₅ c3T1).val = M.st2.dVal := by
    rw [c3_readFe8_of_two hag5 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
      (.inl (by decide +kernel)), hd3]
  refine (st_push8 c3_st10_parts.2.2.2.2.2.2.2.2.2.1 c3_push8_f2_cert
    c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) M.st2.dVal (hs2 ▸ ecdh4Sqr_lt _) c3_stack_t1
    him5 hnt5 hnp5 hpc5 hsp5 hd5).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7Eq, him7, hnt7, hnp7, hpc7, hsp7⟩ => ?_)
  subst him7Eq
  refine (st_push8 c3_st10_parts.2.2.2.2.2.2.2.2.2.2.1 c3_push8_f3_cert
    c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) M.st2.y1p (hs2 ▸ ecdh4Sqr_lt _) c3_stack_t2
    him7 hnt7 hnp7 hpc7 hsp7 hy1p5).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9Eq, him9, hnt9, hnp9, hpc9, hsp9⟩ => ?_)
  subst him9Eq
  have hsh5 : im₉.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 1) :=
    (hag5 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
      ((hag3 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
        hsh1)
  refine (st_evSet c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.1
    c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    4#32 4#24 1 (by decide +kernel) (by decide +kernel) him9 hnt9 hnp9 hpc9 hsp9 hsh5).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨him11Eq, him11, hnt11, hnp11, hpc11, hsp11⟩ => ?_)
  subst him11Eq
  refine (c3_call_syncAll c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) 1 him11 hnt11 hnp11 hpc11 hsp11 hsh5).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hsh12, hag12⟩ => ?_)
  let r12 := SRegs.ofCore c12
  have hc12 : r12.toCore 0x0054#32 = c12 := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hsp12' : r12.sp = c3Sp := hsp12
  have hb12 := (coreObsIoExec_of_slBlock4S c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r12 im12 []
    (coreImemLoaded_of_imemMatchesImage 3 him12) (by
      dsimp only [SLBlock4PreS, c3B_0054, Mini4PreS, SRegs.get]; rw [hsp12']
      exact ⟨by unfold c3Sp isCoreStackAddr coreStackBase; decide +kernel, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_0054, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb12
  rw [hsp12', show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel] at hb12
  let im13 := im12.writeWord (BitVec.ofNat 10 921) 0#32
  have hag13 := c3_writeWord_agree im12 921 0#32 (by decide +kernel)
  have him13 : ImemMatchesImage im13 (imgOfCore 3) :=
    c3_imem_preserve him12 hag13 (by decide +kernel)
  refine (hb12.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc12.symm, hi⟩) fun _ _ h => h).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  refine ⟨him13, rfl, rfl, rfl, hsp12',
    (hag13 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh12,
    WordMem.readWord_writeWord_same .., ?_⟩
  have hT1 : c3T1.toNat / 4 = 1008 := by decide +kernel
  have hT2 : c3T2.toNat / 4 = 1016 := by decide +kernel
  rw [c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel) (fun j hj =>
    (hag13 (976 + j) (by omega) (.inr (by omega))).trans
      ((hag12 (976 + j) (by omega) (by omega) (by omega)).trans
        ((hag5 (976 + j) (by omega) (.inr (by omega)) (.inl (by omega))).trans
          (hag3 (976 + j) (by omega) (.inr (by omega)) (.inl (by omega)))))), hz1]

/-! ## 3. Stage 3 (`ZADDU` × 6) & Stage 4 (`run_sg_c3`, `0x0056..0x00d2`) -/

private theorem c3_zaddu_part1_exec (b : Fin 3) (i : Nat) (zs : Ecdh4ZadduStep)
    (hi : i < 6) (hh2Lt : zs.h2 < 2 ^ 256) (haLt : zs.aIn < 2 ^ 256) (hcLt : zs.cVal < 2 ^ 256)
    (hw2Lt : zs.w2 < 2 ^ 256) (hzNew : zs.zNew = ecdh4Mul zs.zIn zs.h2)
    (hw2Eq : zs.w2 = ecdh4Mul zs.aIn zs.cVal)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0056#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hit : im₀.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 i)
    (hz : (imemReadFe8 im₀ c3Z).val = zs.zIn) :
    CoreObsIoExec 3
      ([(0x0056#32, some (false, c3IterAddr, 4), .pure), (0x0058#32, none, .pure),
        (0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x0060#32, none, .pure)] ++
       pop8Trace 0x03d0 2 (c3Htbl i) (w8OfNat zs.h2) ++
       [(0x0062#32, none, .pure), (0x0064#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T2 (w8OfNat zs.aIn) ++
       [(0x0066#32, some (false, c3IterAddr, 4), .pure), (0x0068#32, none, .pure),
        (0x006a#32, none, .pure), (0x006c#32, none, .pure), (0x0070#32, none, .pure),
        (0x0072#32, none, .pure), (0x0074#32, none, .pure)] ++
       c3Mul2Trace c3Z c3Z (c3Htbl i) 0x0078#32 zs.zIn zs.h2 ++
       [(0x0078#32, none, .pure), (0x007a#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
       [(0x007c#32, none, .pure), (0x007e#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat zs.cVal) ++
       [(0x0080#32, none, .pure), (0x0082#32, none, .pure),
        (0x0084#32, none, .pure), (0x0086#32, none, .pure)] ++
       c3Mul2Trace c3A c3T2 c3T1 0x008a#32 zs.aIn zs.cVal ++
       [(0x008a#32, none, .pure), (0x008c#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3A (w8OfNat zs.w2) ++
       [(0x008e#32, none, .pure), (0x0090#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0092#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) ∧
        im'.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 i ∧
        (imemReadFe8 im' c3Z).val = zs.zNew ∧
        (imemReadFe8 im' (c3Htbl i)).val = zs.h2 ∧
        (∀ j < 6, j ≠ i → (imemReadFe8 im' (c3Htbl j)).val =
          (imemReadFe8 im₀ (c3Htbl j)).val)) := by
  generalize htrM1 : c3Mul2Trace c3Z c3Z (c3Htbl i) 0x0078#32 zs.zIn zs.h2 = trM1
  generalize htrM2 : c3Mul2Trace c3A c3T2 c3T1 0x008a#32 zs.aIn zs.cVal = trM2
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  have hht := c3_htbl_toNat hi
  have hstkH := c3_stack_htbl hi
  have hptr := c3_htbl_ptr_calc hi
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0056#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      dsimp only [SLBlock4PreS, c3B_0056, Mini4PreS, SRegs.get]; rw [hsp0]
      exact ⟨by unfold c3Sp isLocalWordAddr; decide +kernel, trivial, trivial, trivial,
        trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_0056, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel, hit,
      hptr] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc0.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (c3_call_pop8 c3_pop8_f2_cert c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c3Htbl i) (ws :=
      w8OfNat zs.h2) him rfl rfl rfl rfl rfl (w8_len _) hstkH (by omega)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hrw2, hag2⟩ => ?_)
  have hh2_2 : (imemReadFe8 im₂ (c3Htbl i)).val = zs.h2 := c3_readFe8_of_words hrw2 hh2Lt
  refine (st_pop8 c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_pop8_f2_cert
    c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) zs.aIn haLt c3_stack_t2 (by decide +kernel)
    him2 hnt2 hnp2 hpc2 hsp2).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, ha4, hag4⟩ => ?_)
  have hhw : (c3Htbl i).toNat / 4 = 928 + 8 * i := by omega
  rw [hhw] at hag2
  have hit4 : im₄.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 i :=
    (hag4 921 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag2 921 (by decide +kernel) (.inl (by omega))).trans hit)
  have hz4 : (imemReadFe8 im₄ c3Z).val = zs.zIn := by
    rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c3_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inr (by
        change 928 + 8 * i + 8 ≤ 976; omega)), hz]
  have hh4 : (imemReadFe8 im₄ (c3Htbl i)).val = zs.h2 := by
    rw [c3_readFe8_of_agree hag4 hstkH.1.2.2 hstkH.2
      (.inl (by change (c3Htbl i).toNat / 4 + 8 ≤ 1016; omega)), hh2_2]
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0066#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) (by
      dsimp only [SLBlock4PreS, c3B_0066, Mini4PreS, SRegs.get]; rw [hsp4']
      exact ⟨by unfold c3Sp isLocalWordAddr; decide +kernel, trivial, trivial, trivial, trivial,
        trivial, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_0066, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel, hit4, hptr,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc4.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5; rw [← htrM1]
  refine (c3_call_feMul2 c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (outPtr := c3Z) (aPtr := c3Z) (bPtr := c3Htbl i) him4
    rfl rfl rfl rfl rfl rfl rfl hz4 hh4 c3_stack_z (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩ ⟨c3_local_of_stack hstkH.1, hstkH.2⟩
    (.inr (by decide +kernel)) (.inr (by omega))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hz6, hag6⟩ => ?_)
  rw [← hzNew] at hz6
  have hsh6 : im₆.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag6 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
      ((hag4 920 (by decide +kernel) (.inl (by decide +kernel))).trans
        ((hag2 920 (by decide +kernel) (.inl (by omega))).trans hsh))
  refine (st_evSet c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel)
    4#32 4#24 b (by decide +kernel) (c3_evSet_mask24 4#32 4#24 b (.inl ⟨rfl, rfl⟩))
    him6 hnt6 hnp6 hpc6 hsp6 hsh6).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  subst him8Eq
  refine (st_pop8 c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_pop8_f2_cert
    c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) zs.cVal hcLt c3_stack_t1 (by decide +kernel)
    him8 hnt8 hnp8 hpc8 hsp8).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hc10Val, hag10⟩ => ?_)
  have ha10 : (imemReadFe8 im10 c3T2).val = zs.aIn := by
    rw [c3_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)),
      c3_readFe8_of_two hag6 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inr (by decide +kernel)), ha4]
  rw [← htrM2]
  refine (st_feMul2 c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    him10 hnt10 hnp10 hpc10 hsp10 ha10 hc10Val c3_stack_a (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_t2.1, c3_stack_t2.2⟩
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩
    (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hw12, hag12⟩ => ?_)
  rw [← hw2Eq] at hw12
  refine (st_push8 c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_push8_f3_cert
    c3_st11_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) zs.w2 hw2Lt c3_stack_a
    him12 hnt12 hnp12 hpc12 hsp12 hw12).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14Eq, him14, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  subst him14Eq
  have hsh12 : im14.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag12 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
      ((hag10 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh6)
  refine (st_evSet c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_st12_parts.1
    (by decide +kernel) (by decide +kernel) 8#32 8#24 b (by decide +kernel)
    (c3_evSet_mask24 8#32 8#24 b (.inr (.inl ⟨rfl, rfl⟩)))
    him14 hnt14 hnp14 hpc14 hsp14 hsh12).conseq (fun _ _ h => h)
    fun c' im' ⟨himEq', him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq'
  have hA : c3A.toNat / 4 = 1000 := by decide +kernel
  have hT1 : c3T1.toNat / 4 = 1008 := by decide +kernel
  have hZ : c3Z.toNat / 4 = 976 := by decide +kernel
  have hT2 : c3T2.toNat / 4 = 1016 := by decide +kernel
  have hag612 : ∀ w : Nat, w < 1024 → (w = 921 ∨ (928 ≤ w ∧ w < 984)) →
      im'.readWord (BitVec.ofNat 10 w) = im₈.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag12 w hw (by omega) (by omega)).trans (hag10 w hw (by omega))
  refine ⟨him', hnt', hnp', hpc', hsp', hsh12,
    (hag612 921 (by decide +kernel) (.inl rfl)).trans
      ((hag6 921 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
        hit4), ?_, ?_, fun j hj hne => ?_⟩
  · rw [c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel)
      (fun t ht => hag612 (976 + t) (by omega) (.inr (by omega))), hz6]
  · rw [c3_readFe8_of_range hstkH.1.2.2 hstkH.2
      (fun t ht => (hag612 ((c3Htbl i).toNat / 4 + t) (by omega) (.inr (by omega))).trans
        (hag6 ((c3Htbl i).toNat / 4 + t) (by omega) (.inr (by omega)) (.inl (by omega)))), hh4]
  · have hhj := c3_htbl_toNat hj
    have hstkJ := c3_stack_htbl hj
    have hdj := c3_htbl_ne_disj hj hi hne
    rw [c3_readFe8_of_range hstkJ.1.2.2 hstkJ.2 (fun t ht =>
      (hag612 ((c3Htbl j).toNat / 4 + t) (by omega) (.inr (by omega))).trans
        ((hag6 ((c3Htbl j).toNat / 4 + t) (by omega) (.inr (by omega)) (.inl (by omega))).trans
          ((hag4 ((c3Htbl j).toNat / 4 + t) (by omega) (.inl (by omega))).trans
            (hag2 ((c3Htbl j).toNat / 4 + t) (by omega) (by omega)))))]

private theorem c3_zaddu_part2_exec (b : Fin 3) (i : Nat) (zs : Ecdh4ZadduStep)
    (hi : i < 6) (hdLt : zs.dVal < 2 ^ 256) (hqyLt : zs.qyIn < 2 ^ 256)
    (htLt : zs.tVal < 2 ^ 256) (hqyNewLt : zs.qyNew < 2 ^ 256)
    (htEq : zs.tVal = ecdh4Mul zs.qyIn zs.dVal)
    (hqyNewEq : zs.qyNew = ecdh4Add zs.tVal zs.tVal)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0092#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hit : im₀.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 i) :
    CoreObsIoExec 3
      ([(0x0092#32, none, .pure), (0x0094#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat zs.dVal) ++
       [(0x0096#32, none, .pure), (0x0098#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (16#24 <<< bankSh b) ++
       [(0x009a#32, none, .pure), (0x009c#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T2 (w8OfNat zs.qyIn) ++
       [(0x009e#32, none, .pure), (0x00a2#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (32#24 <<< bankSh b) ++
       [(0x00a4#32, none, .pure), (0x00a6#32, none, .pure),
        (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)] ++
       c3Mul2Trace c3A c3T2 c3T1 0x00ae#32 zs.qyIn zs.dVal ++
       [(0x00ae#32, none, .pure), (0x00b0#32, none, .pure),
        (0x00b2#32, none, .pure), (0x00b4#32, none, .pure)] ++
       feAddC3Trace c3T1 c3A c3A 0x00b6#32 ++
       [(0x00b6#32, none, .pure), (0x00b8#32, none, .pure)] ++
       push8Trace 0x0394 2 c3A (w8OfNat zs.tVal) ++
       [(0x00ba#32, none, .pure), (0x00bc#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3T1 (w8OfNat zs.qyNew) ++
       [(0x00be#32, none, .pure)] ++ syncAllC3Trace c3Sp (bankSh b) ++
       [(0x00c0#32, some (false, c3IterAddr, 4), .pure), (0x00c2#32, none, .pure),
        (0x00c4#32, some (true, c3IterAddr, 4), .pure), (0x00c6#32, none, .pure),
        (0x00c8#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if i + 1 < 6 then 0x0056#32 else 0x00cc#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 (i + 1) ∧
        (∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 984) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  generalize htrM : c3Mul2Trace c3A c3T2 c3T1 0x00ae#32 zs.qyIn zs.dVal = trM
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (st_pop8 c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_pop8_f2_cert
    c3_st12_parts.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    zs.dVal hdLt c3_stack_t1 (by decide +kernel) him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hd2, hag2⟩ => ?_)
  have hsh2 : im₂.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag2 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh
  refine (st_evSet c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_st12_parts.2.2.1
    (by decide +kernel) (by decide +kernel) 16#32 16#24 b (by decide +kernel)
    (c3_evSet_mask24 16#32 16#24 b (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    him2 hnt2 hnp2 hpc2 hsp2 hsh2).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  subst him4Eq
  refine (st_pop8 c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_pop8_f2_cert
    c3_st12_parts.2.2.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    zs.qyIn hqyLt c3_stack_t2 (by decide +kernel) him4 hnt4 hnp4 hpc4 hsp4).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hqy6, hag6⟩ => ?_)
  have hd6 : (imemReadFe8 im₆ c3T1).val = zs.dVal := by
    rw [c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      hd2]
  have hsh6 : im₆.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag6 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh2
  refine (st_evSet c3_st10_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    c3_st12_parts.2.2.2.2.1 (by decide +kernel) (by decide +kernel) 32#32 32#24 b
    (by decide +kernel) (c3_evSet_mask24 32#32 32#24 b (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    him6 hnt6 hnp6 hpc6 hsp6 hsh6).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  subst him8Eq; rw [← htrM]
  refine (st_feMul2 c3_st11_parts.1 c3_st12_parts.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    him8 hnt8 hnp8 hpc8 hsp8 hqy6 hd6 c3_stack_a (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_t2.1, c3_stack_t2.2⟩
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩
    (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, ht10, hag10⟩ => ?_)
  rw [← htEq] at ht10
  refine (st_feAdd_self c3_st11_parts.2.1 c3_st12_parts.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    him10 hnt10 hnp10 hpc10 hsp10 c3_stack_t1 (by decide +kernel) c3_stack_a).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hqy12, hag12⟩ => ?_)
  rw [ht10, ← hqyNewEq] at hqy12
  have ht12 : (imemReadFe8 im12 c3A).val = zs.tVal := by
    rw [c3_readFe8_of_agree hag12 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), ht10]
  refine (st_push8 c3_st11_parts.2.2.1 c3_push8_f2_cert c3_st12_parts.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) zs.tVal htLt c3_stack_a
    him12 hnt12 hnp12 hpc12 hsp12 ht12).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14Eq, him14, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  subst him14Eq
  refine (st_push8 c3_st11_parts.2.2.2.1 c3_push8_f3_cert c3_st12_parts.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) zs.qyNew hqyNewLt c3_stack_t1
    him14 hnt14 hnp14 hpc14 hsp14 hqy12).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16Eq, him16, hnt16, hnp16, hpc16, hsp16⟩ => ?_)
  subst him16Eq
  have hsh12 : im16.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag12 920 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag10 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
        hsh6)
  refine (c3_call_syncAll c3_st12_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) b him16 hnt16 hnp16 hpc16 hsp16 hsh12).trans
    (coreObsIoExec_pointwise fun c17 im17 ⟨him17, hnt17, hnp17, hpc17, hsp17, hsh17, hag17⟩ => ?_)
  have hit17 : im17.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 i :=
    (hag17 921 (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      ((hag12 921 (by decide +kernel) (.inl (by decide +kernel))).trans
        ((hag10 921 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
          ((hag6 921 (by decide +kernel) (.inl (by decide +kernel))).trans
            ((hag2 921 (by decide +kernel) (.inl (by decide +kernel))).trans hit))))
  let r17 := SRegs.ofCore c17
  have hc17 : r17.toCore 0x00c0#32 = c17 := by rw [← hpc17]; exact SRegs.toCore_ofCore hnt17 hnp17
  have hsp17' : r17.sp = c3Sp := hsp17
  have hb17 := (coreObsIoExec_of_slBlock4S c3_st11_parts.2.2.2.2.1 r17 im17 []
    (coreImemLoaded_of_imemMatchesImage 3 him17) (by
      dsimp only [SLBlock4PreS, c3B_00c0, Mini4PreS, execMini4S, SRegs.get, SRegs.set]; rw [hsp17']
      exact ⟨by unfold c3Sp isLocalWordAddr; decide +kernel, trivial,
        by unfold c3Sp isCoreStackAddr coreStackBase; decide +kernel, trivial, trivial⟩)).1
  have hinc : BitVec.ofNat 32 i + BitVec.setWidth 32 (1 : Int64).toBitVec =
      BitVec.ofNat 32 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : (BitVec.setWidth 32 (1 : Int64).toBitVec).toNat = 1 := by decide +kernel
    rw [h1]; omega
  dsimp only [evalSLBlock4S, c3B_00c0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb17
  rw [hsp17', show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel, hit17, hinc,
    show 0#32 + BitVec.setWidth 32 (6 : Int64).toBitVec = 6#32 by decide +kernel] at hb17
  let im18 := im17.writeWord (BitVec.ofNat 10 921) (BitVec.ofNat 32 (i + 1))
  have hag18 := c3_writeWord_agree im17 921 (BitVec.ofNat 32 (i + 1)) (by decide +kernel)
  have him18 : ImemMatchesImage im18 (imgOfCore 3) :=
    c3_imem_preserve him17 hag18 (by decide +kernel)
  refine (hb17.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc17.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c18 im18' ⟨hc18, him18Eq⟩ => ?_)
  subst hc18 him18Eq
  have hA : c3A.toNat / 4 = 1000 := by decide +kernel
  have hT1 : c3T1.toNat / 4 = 1008 := by decide +kernel
  have hT2 : c3T2.toNat / 4 = 1016 := by decide +kernel
  have hpres : ∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 984) →
      im18.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag18 w hw (.inr (by omega))).trans
      ((hag17 w hw (by omega) (by omega)).trans
        ((hag12 w hw (.inl (by omega))).trans
          ((hag10 w hw (.inr (by omega)) (.inl (by omega))).trans
            ((hag6 w hw (.inl (by omega))).trans (hag2 w hw (.inl (by omega)))))))
  have hsh18 : im18.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) :=
    (hag18 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh17
  have hit18 : im18.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 (i + 1) :=
    WordMem.readWord_writeWord_same ..
  let r18 : SRegs := { r17 with sp := c3Sp, a0 := BitVec.ofNat 32 (i + 1), a1 := 6#32 }
  by_cases hlt : i + 1 < 6
  · have htk : evalBrCond 2 (BitVec.ofNat 32 (i + 1)) 6#32 = true := by
      simp only [evalBrCond, BitVec.slt, bv32_toInt_ofNat_lt_c3 (i + 1) (by omega),
        bv32_toInt_ofNat_lt_c3 6 (by decide +kernel), decide_eq_true_eq]
      omega
    refine (branchS_exec c3_st12_parts.2.2.2.2.2.2.2.2.2.2.1 r18 im18
      (coreImemLoaded_of_imemMatchesImage 3 him18) (taken := true) (nextPc := 0x0056)
      htk bv32_c3_neg114).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'; simp only [hlt, ↓reduceIte]
    exact ⟨him18, rfl, rfl, rfl, rfl, hsh18, hit18, hpres⟩
  · have hntk : evalBrCond 2 (BitVec.ofNat 32 (i + 1)) 6#32 = false := by
      have hi5 : i = 5 := by omega
      subst hi5; decide +kernel
    refine (branchS_exec c3_st12_parts.2.2.2.2.2.2.2.2.2.2.1 r18 im18
      (coreImemLoaded_of_imemMatchesImage 3 him18) (taken := false) (nextPc := 0x00cc)
      hntk (by decide +kernel)).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'; simp only [hlt, ↓reduceIte]
    exact ⟨him18, rfl, rfl, rfl, rfl, hsh18, hit18, hpres⟩

private theorem c3_zaddu_iter_exec (b : Fin 3) (i : Nat) (zs : Ecdh4ZadduStep) (hi : i < 6)
    (hh2Lt : zs.h2 < 2 ^ 256) (haLt : zs.aIn < 2 ^ 256) (hcLt : zs.cVal < 2 ^ 256)
    (hdLt : zs.dVal < 2 ^ 256) (hqyLt : zs.qyIn < 2 ^ 256) (hw2Lt : zs.w2 < 2 ^ 256)
    (htLt : zs.tVal < 2 ^ 256) (hqyNewLt : zs.qyNew < 2 ^ 256)
    (hzNew : zs.zNew = ecdh4Mul zs.zIn zs.h2) (hw2Eq : zs.w2 = ecdh4Mul zs.aIn zs.cVal)
    (htEq : zs.tVal = ecdh4Mul zs.qyIn zs.dVal) (hqyNewEq : zs.qyNew = ecdh4Add zs.tVal zs.tVal)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0056#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hit : im₀.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 i)
    (hz : (imemReadFe8 im₀ c3Z).val = zs.zIn) :
    CoreObsIoExec 3 (c3ZadduIterTrace b i zs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if i + 1 < 6 then 0x0056#32 else 0x00cc#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 (i + 1) ∧
        (imemReadFe8 im' c3Z).val = zs.zNew ∧
        (imemReadFe8 im' (c3Htbl i)).val = zs.h2 ∧
        (∀ j < 6, j ≠ i → (imemReadFe8 im' (c3Htbl j)).val =
          (imemReadFe8 im₀ (c3Htbl j)).val)) := by
  have hp1 := c3_zaddu_part1_exec b i zs hi hh2Lt haLt hcLt hw2Lt hzNew hw2Eq him hnt hnp hpc hsp
    hsh hit hz
  have hp2 := fun c₁ im₁ him1 hnt1 hnp1 hpc1 hsp1 hsh1 hit1 =>
    c3_zaddu_part2_exec b i zs hi hdLt hqyLt htLt hqyNewLt htEq hqyNewEq (c₀ := c₁) (im₀ := im₁)
      him1 hnt1 hnp1 hpc1 hsp1 hsh1 hit1
  have htr :
      ([(0x0056#32, some (false, c3IterAddr, 4), .pure), (0x0058#32, none, .pure),
        (0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x0060#32, none, .pure)] ++
       pop8Trace 0x03d0 2 (c3Htbl i) (w8OfNat zs.h2) ++
       [(0x0062#32, none, .pure), (0x0064#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T2 (w8OfNat zs.aIn) ++
       [(0x0066#32, some (false, c3IterAddr, 4), .pure), (0x0068#32, none, .pure),
        (0x006a#32, none, .pure), (0x006c#32, none, .pure), (0x0070#32, none, .pure),
        (0x0072#32, none, .pure), (0x0074#32, none, .pure)] ++
       c3Mul2Trace c3Z c3Z (c3Htbl i) 0x0078#32 zs.zIn zs.h2 ++
       [(0x0078#32, none, .pure), (0x007a#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
       [(0x007c#32, none, .pure), (0x007e#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat zs.cVal) ++
       [(0x0080#32, none, .pure), (0x0082#32, none, .pure),
        (0x0084#32, none, .pure), (0x0086#32, none, .pure)] ++
       c3Mul2Trace c3A c3T2 c3T1 0x008a#32 zs.aIn zs.cVal ++
       [(0x008a#32, none, .pure), (0x008c#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3A (w8OfNat zs.w2) ++
       [(0x008e#32, none, .pure), (0x0090#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b)) ++
      ([(0x0092#32, none, .pure), (0x0094#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat zs.dVal) ++
       [(0x0096#32, none, .pure), (0x0098#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (16#24 <<< bankSh b) ++
       [(0x009a#32, none, .pure), (0x009c#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T2 (w8OfNat zs.qyIn) ++
       [(0x009e#32, none, .pure), (0x00a2#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (32#24 <<< bankSh b) ++
       [(0x00a4#32, none, .pure), (0x00a6#32, none, .pure),
        (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)] ++
       c3Mul2Trace c3A c3T2 c3T1 0x00ae#32 zs.qyIn zs.dVal ++
       [(0x00ae#32, none, .pure), (0x00b0#32, none, .pure),
        (0x00b2#32, none, .pure), (0x00b4#32, none, .pure)] ++
       feAddC3Trace c3T1 c3A c3A 0x00b6#32 ++
       [(0x00b6#32, none, .pure), (0x00b8#32, none, .pure)] ++
       push8Trace 0x0394 2 c3A (w8OfNat zs.tVal) ++
       [(0x00ba#32, none, .pure), (0x00bc#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3T1 (w8OfNat zs.qyNew) ++
       [(0x00be#32, none, .pure)] ++ syncAllC3Trace c3Sp (bankSh b) ++
       [(0x00c0#32, some (false, c3IterAddr, 4), .pure), (0x00c2#32, none, .pure),
        (0x00c4#32, some (true, c3IterAddr, 4), .pure), (0x00c6#32, none, .pure),
        (0x00c8#32, none, .pure)]) = c3ZadduIterTrace b i zs := by
    unfold c3ZadduIterTrace
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [← htr]
  refine hp1.trans (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hit1,
      hz1, hh1, hoth1⟩ => ?_)
  refine (hp2 c₁ im₁ him1 hnt1 hnp1 hpc1 hsp1 hsh1 hit1).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hit', hpr'⟩ => ?_
  have hht := c3_htbl_toNat hi
  have hstkH := c3_stack_htbl hi
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', hit', ?_, ?_, fun j hj hne => ?_⟩
  · rw [c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel)
      (fun t ht => hpr' (976 + t) (by omega) (by omega)), hz1]
  · rw [c3_readFe8_of_range hstkH.1.2.2 hstkH.2
      (fun t ht => hpr' ((c3Htbl i).toNat / 4 + t) (by omega) (by omega)), hh1]
  · have hhj := c3_htbl_toNat hj
    have hstkJ := c3_stack_htbl hj
    rw [c3_readFe8_of_range hstkJ.1.2.2 hstkJ.2
      (fun t ht => hpr' ((c3Htbl j).toNat / 4 + t) (by omega) (by omega)), hoth1 j hj hne]

private noncomputable def c3ZadduLoopTrace (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) :
    Nat → Fin 3 → List CoreStepSpec
  | 0, _ => []
  | rem + 1, b =>
    let i := 5 - rem
    c3ZadduIterTrace b i (zadduStepAt s1 s2 i) ++
      c3ZadduLoopTrace s1 s2 rem (nextBank3 b)

private theorem c3_zaddu_loop_exec (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2)
    (hs1Lt : s1.pxM < 2 ^ 256 ∧ s1.pyM < 2 ^ 256 ∧ s1.y2M < 2 ^ 256 ∧ s1.tblY0 < 2 ^ 256)
    (hs2Lt : s2.x1p < 2 ^ 256 ∧ s2.y1p < 2 ^ 256 ∧ s2.x2Out < 2 ^ 256 ∧ s2.y2p < 2 ^ 256) :
    ∀ (rem : Nat) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      rem ≤ 6 →
      ImemMatchesImage im₀ (imgOfCore 3) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = (if rem = 0 then 0x00cc#32 else 0x0056#32) → c₀.regs.get .sp = c3Sp →
      im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 (6 - rem) →
      (imemReadFe8 im₀ c3Z).val = (ecdh4FwdRun s1 s2 (6 - rem)).zCur →
      (∀ j < 6 - rem, (imemReadFe8 im₀ (c3Htbl j)).val = (ecdh4FwdRun s1 s2 (6 - rem)).h2s j) →
      CoreObsIoExec 3 (c3ZadduLoopTrace s1 s2 rem b)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x00cc#32 ∧ c'.regs.get .sp = c3Sp ∧
          im'.readWord (BitVec.ofNat 10 920) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)) ∧
          (imemReadFe8 im' c3Z).val = (ecdh4FwdRun s1 s2 6).zCur ∧
          (∀ j < 6, (imemReadFe8 im' (c3Htbl j)).val = (ecdh4FwdRun s1 s2 6).h2s j))
  | 0, b, c₀, im₀, _, him, hnt, hnp, hpc, hsp, hsh, _, hz, htbl =>
    .nil fun c im ⟨hc, himEq⟩ => by
      subst hc himEq
      exact ⟨him, hnt, hnp, by simpa using hpc, hsp, hsh, hz, htbl⟩
  | rem + 1, b, c₀, im₀, hle, him, hnt, hnp, hpc, hsp, hsh, hit, hz, htbl => by
    have hidx : 6 - (rem + 1) = 5 - rem := by omega
    have hnxt : 6 - rem = (5 - rem) + 1 := by omega
    have hpc' : c₀.pc = 0x0056#32 := by simpa using hpc
    have hfwdLt := ecdh4FwdRun_lt s1 s2 hs1Lt hs2Lt (5 - rem)
    rw [hidx] at hit hz htbl
    dsimp only [c3ZadduLoopTrace]
    refine (c3_zaddu_iter_exec b (5 - rem) (zadduStepAt s1 s2 (5 - rem)) (by omega)
      (ecdh4Dbl_lt _) hfwdLt.2.1 (ecdh4Sqr_lt _) (ecdh4Sub_lt _ _) hfwdLt.2.2.2.1
      (ecdh4Mul_lt _ _) (ecdh4Mul_lt _ _) (ecdh4Add_lt _ _) rfl rfl rfl rfl
      him hnt hnp hpc' hsp hsh hit hz).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hit1, hz1, hh1,
        hoth1⟩ => ?_)
    have hpc1' : c₁.pc = (if rem = 0 then 0x00cc#32 else 0x0056#32) := by
      by_cases hr0 : rem = 0 <;> simp [hr0] at hpc1 ⊢
      · exact hpc1
      · have hlt6 : 5 - rem + 1 < 6 := by omega
        simpa [hlt6] using hpc1
    have htbl1 : ∀ j < 6 - rem,
        (imemReadFe8 im₁ (c3Htbl j)).val = (ecdh4FwdRun s1 s2 (6 - rem)).h2s j := by
      intro j hj
      rw [hnxt] at hj ⊢
      dsimp only [ecdh4FwdRun]
      by_cases hje : j = 5 - rem
      · subst hje; simp only [↓reduceIte]; exact hh1
      · simp only [hje, ↓reduceIte]
        exact (hoth1 j (by omega) hje).trans (htbl j (by omega))
    refine (c3_zaddu_loop_exec s1 s2 hs1Lt hs2Lt rem (nextBank3 b) (by omega)
      him1 hnt1 hnp1 hpc1' hsp1 hsh1 (by rw [hnxt]; exact hit1) (by rw [hnxt]; exact hz1)
      htbl1).conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hz', htbl'⟩ =>
        ⟨him', hnt', hnp', hpc', hsp', by rw [c3_nat_iterate_succ] at hsh'; exact hsh',
          hz', htbl'⟩

theorem c3_stages3to4_exec (M : Ecdh4Model)
    (hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256)
    (hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256)
    (hfwd6 : M.fwd6 = ecdh4FwdRun M.st1 M.st2 6)
    (hsg1 : M.sg1 = mkSgRun M.fwd6.zCur constE0Mont)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0056#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 2))
    (hit : im₀.readWord (BitVec.ofNat 10 921) = 0#32)
    (hz : (imemReadFe8 im₀ c3Z).val = M.st1.y2M) :
    CoreObsIoExec 3 (c3Stages3to4Trace M)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x00d2#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 0) ∧
        im'.readWord (BitVec.ofNat 10 921) = 5#32 ∧
        (imemReadFe8 im' c3Z).val = M.sg1.dOut ∧
        (∀ j < 6, (imemReadFe8 im' (c3Htbl j)).val = M.fwd6.h2s j)) := by
  have htr : c3Stages3to4Trace M =
      c3ZadduLoopTrace M.st1 M.st2 6 2 ++
      ((0x00cc#32, none, .pure) ::
        (c3RunSgTrace 2 M.sg1 ++
         [(0x00ce#32, none, .pure), (0x00d0#32, some (true, c3IterAddr, 4), .pure)])) := by
    dsimp only [c3Stages3to4Trace, c3ZadduLoopTrace, nextBank3]
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.append_nil, List.append_assoc]
    rfl
  rw [htr]
  refine (c3_zaddu_loop_exec M.st1 M.st2 hs1Lt hs2Lt 6 2 (Nat.le_refl 6) him hnt hnp
    (by simpa using hpc) hsp hsh hit hz (fun j hj => by omega)).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hz1, htbl1⟩ => ?_)
  have hb6 : Nat.iterate nextBank3 6 2 = 2 := rfl
  rw [hb6] at hsh1
  rw [← hfwd6] at hz1 htbl1
  let r₁ := SRegs.ofCore c₁
  have hc1 : r₁.toCore 0x00cc#32 = c₁ := by rw [← hpc1]; exact SRegs.toCore_ofCore hnt1 hnp1
  have hj := jalRaS_exec c3_st12_parts.2.2.2.2.2.2.2.2.2.2.2 r₁ im₁
    (coreImemLoaded_of_imemMatchesImage 3 him1) (tgtPc := 0x01c4)
    (by decide +kernel) (by decide +kernel)
  refine (hj.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc1.symm, hi'⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2 him2
  have hzFr : M.sg1.zFr = ecdh4Freeze M.fwd6.zCur := by rw [hsg1]; rfl
  have hdOutLt : M.sg1.dOut < 2 ^ 256 := hsg1 ▸ mkSgRun_dOut_lt _ _
  refine (c3_run_sg_exec 2 M.sg1 M.fwd6.zCur 0x00ce#32 hzFr hdOutLt him1 rfl rfl rfl
    (by exact hsp1) rfl hsh1 hz1).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hz3, hpr3⟩ => ?_)
  have hpc3' : c₃.pc = 0x00ce#32 := by rw [hpc3]; decide
  let r₃ := SRegs.ofCore c₃
  have hc3 : r₃.toCore 0x00ce#32 = c₃ := by rw [← hpc3']; exact SRegs.toCore_ofCore hnt3 hnp3
  have hsp3' : r₃.sp = c3Sp := hsp3
  have hb3 := (coreObsIoExec_of_slBlock4S c3_st20_lo.1 r₃ im₃ []
    (coreImemLoaded_of_imemMatchesImage 3 him3) (by
      dsimp only [SLBlock4PreS, c3B_00ce, Mini4PreS, execMini4S, SRegs.get, SRegs.set]; rw [hsp3']
      exact ⟨trivial, by unfold c3Sp isCoreStackAddr coreStackBase; decide +kernel, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_00ce, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb3
  rw [hsp3', show 0#32 + BitVec.setWidth 32 (5 : Int64).toBitVec = 5#32 by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel] at hb3
  let im4 := im₃.writeWord (BitVec.ofNat 10 921) 5#32
  have hag4 := c3_writeWord_agree im₃ 921 5#32 (by decide +kernel)
  have him4 : ImemMatchesImage im4 (imgOfCore 3) := c3_imem_preserve him3 hag4 (by decide +kernel)
  refine (hb3.conseq (fun c im ⟨hc, hi'⟩ => ⟨hc.trans hc3.symm, hi'⟩) fun _ _ h => h).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  refine ⟨him4, rfl, rfl, rfl, rfl,
    (hag4 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh3,
    WordMem.readWord_writeWord_same .., ?_, fun j hj => ?_⟩
  · rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hz3]
  · have hhj := c3_htbl_toNat hj
    have hstkJ := c3_stack_htbl hj
    rw [c3_readFe8_of_range hstkJ.1.2.2 hstkJ.2 (fun t ht =>
      (hag4 ((c3Htbl j).toNat / 4 + t) (by omega) (.inr (by omega))).trans
        (hpr3 ((c3Htbl j).toNat / 4 + t) (by omega) (by omega))), htbl1 j hj]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
