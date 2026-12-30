/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit

/-!
# Core 2 Full Firmware Driver Verification (`Ecdh4Bio.Core2Driver`)

Complete end-to-end `CoreObsIoExec 2` verification of `p256_ecdh_4core_c2`:
1. `do_dbl_n_c2` (`0x009c..0x00d6`): 4-iter main-loop doubling and 1-iter Stage 8 doubling.
2. `do_madd_2y_c2` (`0x00d8..0x0106`): 2Y mixed-addition waves 1–5 helper + `fe_sqr`.
3. `safegcd_de_c2` (`0x0108..0x01ae`): 20-batch 600-step SafeGCD `d/e` updater + freeze + cneg.
4. `_start` (`0x0000..0x0098`): Stages 1–10 through final `fe_freeze`, `push8_f2`, `ack` on `F1`,
   and park at `0x0098` (`CoreEndState 2`).
5. Secret-independent public observation trace (`core2_pubObs`) and exact stripped IO-op match
   with `chainIoOps (ecdh4Chain inp) 2` (`core2_stripPureOps`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Core 2 Stack Geometry & Named Decode Certificates -/

def c2Sp : BitVec 32 := 0x0f60#32
def c2P0 : BitVec 32 := 0x0f60#32
def c2P1 : BitVec 32 := 0x0f80#32
def c2P2 : BitVec 32 := 0x0fa0#32
def c2ShAddr : BitVec 32 := 0x0fc0#32

theorem c2_rodata_le_972 :
    (imemWordsOfImage (imgOfCore 2)).length ≤ 972 := by decide +kernel
theorem c2_stack_972 : isCoreStackAddr 2 (c2Sp - 48#32) := by
  unfold isCoreStackAddr coreStackBase c2Sp
  decide
theorem c2_stack_980 : isCoreStackAddr 2 (c2Sp - 16#32) := by
  unfold isCoreStackAddr coreStackBase c2Sp
  decide
theorem c2_stack_p0 : isCoreStackAddr 2 c2P0 ∧ c2P0.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c2P0
  decide
theorem c2_stack_p1 : isCoreStackAddr 2 c2P1 ∧ c2P1.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c2P1
  decide
theorem c2_stack_p2 : isCoreStackAddr 2 c2P2 ∧ c2P2.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c2P2
  decide
theorem c2_stack_sh : isCoreStackAddr 2 c2ShAddr := by
  unfold isCoreStackAddr coreStackBase c2ShAddr
  decide
theorem c2_local_p0 : isLocalWordAddr c2P0 ∧ c2P0.toNat + 32 ≤ 0x1000 := by
  simp [isLocalWordAddr, c2P0]
theorem c2_local_p1 : isLocalWordAddr c2P1 ∧ c2P1.toNat + 32 ≤ 0x1000 := by
  simp [isLocalWordAddr, c2P1]
theorem c2_local_p2 : isLocalWordAddr c2P2 ∧ c2P2.toNat + 32 ≤ 0x1000 := by
  simp [isLocalWordAddr, c2P2]
theorem c2_local_sh : isLocalWordAddr c2ShAddr := by
  simp [isLocalWordAddr, c2ShAddr]
theorem c2_local_e0m :
    isLocalWordAddr 0x0dc0#32 ∧ (0x0dc0#32 : BitVec 32).toNat + 32 ≤ 0x1000 := by
  simp [isLocalWordAddr]
theorem c2_local_e0f :
    isLocalWordAddr 0x0de0#32 ∧ (0x0de0#32 : BitVec 32).toNat + 32 ≤ 0x1000 := by
  simp [isLocalWordAddr]

theorem c2_imem_preserve {im₀ im₁ : Imem} {lo hi : Nat}
    (him : ImemMatchesImage im₀ (imgOfCore 2))
    (hag : imemAgreeOutside im₀ im₁ lo hi) (hlo : 972 ≤ lo) :
    ImemMatchesImage im₁ (imgOfCore 2) := fun w hw => by
  have hlt : w < 972 := Nat.lt_of_lt_of_le hw c2_rodata_le_972
  rw [hag w (by omega) (.inl (by omega))]
  exact him w hw

theorem c2_imem_preserve_two {im₀ im₁ : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (him : ImemMatchesImage im₀ (imgOfCore 2))
    (hag : ∀ w : Nat, w < 1024 → (w < lo1 ∨ hi1 ≤ w) → (w < lo2 ∨ hi2 ≤ w) →
      im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))
    (hlo1 : 972 ≤ lo1) (hlo2 : 972 ≤ lo2) :
    ImemMatchesImage im₁ (imgOfCore 2) := fun w hw => by
  have hlt : w < 972 := Nat.lt_of_lt_of_le hw c2_rodata_le_972
  rw [hag w (by omega) (.inl (by omega)) (.inl (by omega))]
  exact him w hw

theorem c2_writeWord_agree (im : Imem) (w : Nat) (v : BitVec 32) (hw : w < 1024) :
    imemAgreeOutside im (im.writeWord (BitVec.ofNat 10 w) v) w (w + 1) := by
  intro w' hw' hout
  apply WordMem.readWord_writeWord_ne
  intro heq
  have := congrArg BitVec.toNat heq
  simp [BitVec.toNat_ofNat] at this
  omega

-- Named 1-line decode certificates for Core 2 (`_start`, `do_dbl_n_c2`, `do_madd_2y_c2`,
-- `safegcd_de_c2`)
def c2BStartPro : List (Nat × MiniOp4 × Nat) :=
  [(0x0000, .imm .lui .sp .x0 1, 4), (0x0004, .imm .addi .sp .sp (-160), 2),
   (0x0006, .sw .x0 .sp 96, 2), (0x0008, .imm .addi .a3 .x0 1, 2),
   (0x000a, .bin .add .x27 .x0 .a3, 2)]
def c2BSt3Init : List (Nat × MiniOp4 × Nat) :=
  [(0x0016, .imm .addi .a0 .x0 6, 2), (0x0018, .sw .a0 .sp 100, 2)]
def c2BSt3EvB : List (Nat × MiniOp4 × Nat) := [(0x001e, .imm .addi .a3 .x0 4, 2)]
def c2BSt3EvY4 : List (Nat × MiniOp4 × Nat) := [(0x0026, .imm .addi .a3 .x0 32, 4)]
noncomputable def c2BSt3Dec : List (Nat × MiniOp4 × Nat) :=
  [(0x0032, .lw .a0 .sp 100, 2), (0x0034, .imm .addi .a0 .a0 (-1), 2), (0x0036, .sw .a0 .sp 100, 2)]
def c2BSt4Li : List (Nat × MiniOp4 × Nat) := [(0x003a, .imm .addi .a0 .x0 0, 2)]
noncomputable def c2BSt5Init : List (Nat × MiniOp4 × Nat) :=
  [(0x0040, .imm .addi .a0 .x0 7, 2), (0x0042, .sw .a0 .sp 100, 2)]
noncomputable def c2BSt5Chk : List (Nat × MiniOp4 × Nat) :=
  [(0x0048, .lw .a0 .sp 100, 2), (0x004a, .imm .addi .a1 .x0 1, 2)]
noncomputable def c2BSt5Dec : List (Nat × MiniOp4 × Nat) :=
  [(0x0056, .lw .a0 .sp 100, 2), (0x0058, .imm .addi .a0 .a0 (-1), 2), (0x005a, .sw .a0 .sp 100, 2)]
noncomputable def c2BSt7Init : List (Nat × MiniOp4 × Nat) :=
  [(0x0062, .imm .addi .a0 .x0 63, 4), (0x0066, .sw .a0 .sp 100, 2)]
noncomputable def c2BSt7Li4 : List (Nat × MiniOp4 × Nat) := [(0x0068, .imm .addi .a0 .x0 4, 2)]
noncomputable def c2BSt7Ld : List (Nat × MiniOp4 × Nat) := [(0x006e, .lw .a0 .sp 100, 2)]
noncomputable def c2BSt7Dec : List (Nat × MiniOp4 × Nat) :=
  [(0x0072, .imm .addi .a0 .a0 (-1), 2), (0x0074, .sw .a0 .sp 100, 2)]
noncomputable def c2BSt8Li1 : List (Nat × MiniOp4 × Nat) := [(0x007a, .imm .addi .a0 .x0 1, 2)]
noncomputable def c2BSt9Li1 : List (Nat × MiniOp4 × Nat) := [(0x007e, .imm .addi .a0 .x0 1, 2)]
noncomputable def c2BSt10EvB : List (Nat × MiniOp4 × Nat) := [(0x0084, .imm .addi .a3 .x0 4, 2)]
def c2BSt10PopA : List (Nat × MiniOp4 × Nat) := [(0x0088, .bin .add .a0 .x0 .sp, 2)]
def c2BSt10FrzA : List (Nat × MiniOp4 × Nat) :=
  [(0x008c, .bin .add .a0 .x0 .sp, 2), (0x008e, .bin .add .a1 .x0 .sp, 2)]
def c2BSt10PushA : List (Nat × MiniOp4 × Nat) := [(0x0092, .bin .add .a0 .x0 .sp, 2)]
def c2BSt10Ack : List (Nat × MiniOp4 × Nat) := [(0x0096, .fifoPushZero 1, 2)]

def c2BDblPro : List (Nat × MiniOp4 × Nat) :=
  [(0x009c, .sw .ra .sp 108, 2), (0x009e, .sw .a0 .sp 104, 2)]
def c2BDblPopA : List (Nat × MiniOp4 × Nat) := [(0x00aa, .bin .add .a0 .x0 .sp, 2)]
noncomputable def c2BDblSqrA : List (Nat × MiniOp4 × Nat) :=
  [(0x00ae, .imm .addi .a0 .sp 32, 2), (0x00b0, .bin .add .a1 .x0 .sp, 2)]
def c2BDblEvC : List (Nat × MiniOp4 × Nat) := [(0x00b4, .imm .addi .a3 .x0 8, 2)]
noncomputable def c2BDblPushA : List (Nat × MiniOp4 × Nat) := [(0x00b8, .imm .addi .a0 .sp 32, 2)]
noncomputable def c2BDblDec : List (Nat × MiniOp4 × Nat) :=
  [(0x00bc, .lw .a3 .sp 104, 2), (0x00be, .imm .addi .a3 .a3 (-1), 2), (0x00c0, .sw .a3 .sp 104, 2)]
noncomputable def c2BDblEvY4 : List (Nat × MiniOp4 × Nat) := [(0x00c4, .imm .addi .a3 .x0 32, 4)]
noncomputable def c2BDblLdCnt : List (Nat × MiniOp4 × Nat) := [(0x00d0, .lw .a3 .sp 104, 2)]
noncomputable def c2BDblEpi : List (Nat × MiniOp4 × Nat) := [(0x00d4, .lw .ra .sp 108, 2)]

noncomputable def c2BMaddPro : List (Nat × MiniOp4 × Nat) := [(0x00d8, .sw .ra .sp 108, 2)]
noncomputable def c2BMaddEvC1 : List (Nat × MiniOp4 × Nat) := [(0x00de, .imm .addi .a3 .x0 8, 2)]
def c2BMaddPopA : List (Nat × MiniOp4 × Nat) := [(0x00e6, .bin .add .a0 .x0 .sp, 2)]
noncomputable def c2BMaddSqrA : List (Nat × MiniOp4 × Nat) :=
  [(0x00ea, .imm .addi .a0 .sp 32, 2), (0x00ec, .bin .add .a1 .x0 .sp, 2)]
noncomputable def c2BMaddPushA : List (Nat × MiniOp4 × Nat) := [(0x00f0, .imm .addi .a0 .sp 32, 2)]
noncomputable def c2BMaddEvC2 : List (Nat × MiniOp4 × Nat) := [(0x00fa, .imm .addi .a3 .x0 8, 2)]
noncomputable def c2BMaddEpi : List (Nat × MiniOp4 × Nat) := [(0x0104, .lw .ra .sp 108, 2)]

noncomputable def c2BSgPro : List (Nat × MiniOp4 × Nat) :=
  [(0x0108, .sw .ra .sp 108, 2), (0x010a, .imm .auipc .a4 .x0 1, 4),
   (0x010e, .imm .addi .a4 .a4 (-842), 4)]
noncomputable def c2BSgE0Fin : List (Nat × MiniOp4 × Nat) :=
  [(0x0114, .imm .auipc .a4 .x0 1, 4), (0x0118, .imm .addi .a4 .a4 (-820), 4)]
noncomputable def c2BSgZeroA : List (Nat × MiniOp4 × Nat) :=
  [(0x011c, .sw .a4 .sp 128, 2), (0x011e, .bin .add .a0 .x0 .sp, 2),
    (0x0120, .imm .addi .a1 .x0 8, 2)]
noncomputable def c2BSgCopyA : List (Nat × MiniOp4 × Nat) :=
  [(0x0126, .lw .a0 .sp 128, 2), (0x0128, .imm .addi .a1 .sp 32, 2),
    (0x012a, .imm .addi .a2 .x0 8, 2)]
noncomputable def c2BSgInit : List (Nat × MiniOp4 × Nat) :=
  [(0x0130, .fifoPop .a2 2, 2), (0x0132, .sw .a2 .sp 124, 2),
   (0x0134, .imm .addi .a3 .x0 (-1), 2), (0x0136, .sw .a3 .sp 112, 2),
   (0x0138, .sw .a3 .sp 120, 2), (0x013a, .imm .addi .a3 .x0 20, 2),
   (0x013c, .sw .a3 .sp 136, 2), (0x013e, .nop, 2)]
noncomputable def c2BSgDsArgs : List (Nat × MiniOp4 × Nat) :=
  [(0x0140, .lw .a0 .sp 112, 2), (0x0142, .lw .a1 .sp 120, 2),
   (0x0144, .lw .a2 .sp 124, 2), (0x0146, .imm .addi .t2 .x0 3, 2)]
noncomputable def c2BSgPostDs : List (Nat × MiniOp4 × Nat) :=
  [(0x014c, .sw .a0 .sp 112, 2), (0x014e, .sw .t0 .sp 128, 2), (0x0150, .sw .t1 .sp 132, 2),
   (0x0152, .fifoPush 3 .s0, 2), (0x0154, .fifoPush 3 .s1, 2),
   (0x0156, .lw .a3 .sp 136, 2), (0x0158, .imm .addi .a3 .a3 (-1), 2), (0x015a, .sw .a3 .sp 136, 2)]
noncomputable def c2BSgUpdD : List (Nat × MiniOp4 × Nat) :=
  [(0x015e, .fifoPush 3 .t0, 2), (0x0160, .fifoPush 3 .t1, 2),
   (0x0162, .imm .addi .a0 .sp 64, 2), (0x0164, .bin .add .a1 .x0 .sp, 2),
   (0x0166, .imm .addi .a2 .sp 32, 2)]
noncomputable def c2BSgUpdE : List (Nat × MiniOp4 × Nat) :=
  [(0x016c, .lw .s0 .sp 128, 2), (0x016e, .lw .s1 .sp 132, 2),
   (0x0170, .imm .addi .a0 .sp 32, 2), (0x0172, .bin .add .a1 .x0 .sp, 2),
   (0x0174, .imm .addi .a2 .sp 32, 2)]
noncomputable def c2BSgCopyD : List (Nat × MiniOp4 × Nat) :=
  [(0x017a, .imm .addi .a0 .sp 64, 2), (0x017c, .bin .add .a1 .x0 .sp, 2),
   (0x017e, .imm .addi .a2 .x0 8, 2)]
noncomputable def c2BSgPopFg : List (Nat × MiniOp4 × Nat) :=
  [(0x0184, .fifoPop .a1 2, 2), (0x0186, .fifoPop .a2 2, 2),
   (0x0188, .sw .a1 .sp 120, 2), (0x018a, .sw .a2 .sp 124, 2)]
noncomputable def c2BSgFinD : List (Nat × MiniOp4 × Nat) :=
  [(0x018e, .imm .addi .a0 .sp 64, 2), (0x0190, .bin .add .a1 .x0 .sp, 2),
   (0x0192, .imm .addi .a2 .sp 32, 2)]
noncomputable def c2BSgFinFrz : List (Nat × MiniOp4 × Nat) :=
  [(0x0198, .imm .addi .a0 .sp 64, 2), (0x019a, .bin .add .a1 .x0 .a0, 2)]
noncomputable def c2BSgFinCneg : List (Nat × MiniOp4 × Nat) :=
  [(0x019e, .fifoPop .a2 2, 2), (0x01a0, .imm .srli .a2 .a2 31, 2),
   (0x01a2, .bin .add .a0 .x0 .sp, 2), (0x01a4, .imm .addi .a1 .sp 64, 2)]
def c2BSgFinPush : List (Nat × MiniOp4 × Nat) := [(0x01a8, .bin .add .a0 .x0 .sp, 2)]
noncomputable def c2BSgEpi : List (Nat × MiniOp4 × Nat) := [(0x01ac, .lw .ra .sp 108, 2)]

-- Individual named certs (0.005s each, zero deep tuple projections!)
theorem c2_d_0000 : decodeSLBlock4 2 0x0000 5 = some c2BStartPro := by decide +kernel
theorem c2_w_000c : checkEvWaitAt 2 0x000c .a3 2 = true := by decide +kernel
theorem c2_j_000e : checkJalAt 2 0x000e .ra 2482 4 = true := by decide +kernel
theorem c2_j_0012 : checkJalAt 2 0x0012 .ra 506 2 = true := by decide +kernel
theorem c2_j_0014 : checkJalAt 2 0x0014 .ra 504 2 = true := by decide +kernel
theorem c2_d_0016 : decodeSLBlock4 2 0x0016 2 = some c2BSt3Init := by decide +kernel
theorem c2_j_001a : checkJalAt 2 0x001a .ra 2470 4 = true := by decide +kernel
theorem c2_d_001e : decodeSLBlock4 2 0x001e 1 = some c2BSt3EvB := by decide +kernel
theorem c2_j_0020 : checkJalAt 2 0x0020 .ra 480 2 = true := by decide +kernel
theorem c2_j_0022 : checkJalAt 2 0x0022 .ra 2462 4 = true := by decide +kernel
theorem c2_d_0026 : decodeSLBlock4 2 0x0026 1 = some c2BSt3EvY4 := by decide +kernel
theorem c2_j_002a : checkJalAt 2 0x002a .ra 470 2 = true := by decide +kernel
theorem c2_j_002c : checkJalAt 2 0x002c .ra 2452 4 = true := by decide +kernel
theorem c2_j_0030 : checkJalAt 2 0x0030 .ra 476 2 = true := by decide +kernel
theorem c2_d_0032 : decodeSLBlock4 2 0x0032 3 = some c2BSt3Dec := by decide +kernel
theorem c2_b_0038 : checkBranchAt 2 0x0038 1 .a0 .x0 (-30) 2 = true := by decide +kernel
theorem c2_d_003a : decodeSLBlock4 2 0x003a 1 = some c2BSt4Li := by decide +kernel
theorem c2_j_003c : checkJalAt 2 0x003c .ra 204 2 = true := by decide +kernel
theorem c2_j_003e : checkJalAt 2 0x003e .ra 462 2 = true := by decide +kernel
theorem c2_d_0040 : decodeSLBlock4 2 0x0040 2 = some c2BSt5Init := by decide +kernel
theorem c2_j_0044 : checkJalAt 2 0x0044 .ra 2428 4 = true := by decide +kernel
theorem c2_d_0048 : decodeSLBlock4 2 0x0048 2 = some c2BSt5Chk := by decide +kernel
theorem c2_b_004c : checkBranchAt 2 0x004c 0 .a0 .a1 8 4 = true := by decide +kernel
theorem c2_j_0050 : checkJalAt 2 0x0050 .ra 2416 4 = true := by decide +kernel
theorem c2_j_0054 : checkJalAt 2 0x0054 .ra 440 2 = true := by decide +kernel
theorem c2_d_0056 : decodeSLBlock4 2 0x0056 3 = some c2BSt5Dec := by decide +kernel
theorem c2_b_005c : checkBranchAt 2 0x005c 2 .x0 .a0 (-24) 4 = true := by decide +kernel
theorem c2_j_0060 : checkJalAt 2 0x0060 .ra 428 2 = true := by decide +kernel
theorem c2_d_0062 : decodeSLBlock4 2 0x0062 2 = some c2BSt7Init := by decide +kernel
theorem c2_d_0068 : decodeSLBlock4 2 0x0068 1 = some c2BSt7Li4 := by decide +kernel
theorem c2_j_006a : checkJalAt 2 0x006a .ra 50 2 = true := by decide +kernel
theorem c2_j_006c : checkJalAt 2 0x006c .ra 108 2 = true := by decide +kernel
theorem c2_d_006e : decodeSLBlock4 2 0x006e 1 = some c2BSt7Ld := by decide +kernel
theorem c2_b_0070 : checkBranchAt 2 0x0070 0 .a0 .x0 8 2 = true := by decide +kernel
theorem c2_d_0072 : decodeSLBlock4 2 0x0072 2 = some c2BSt7Dec := by decide +kernel
theorem c2_j_0076 : checkJalAt 2 0x0076 .x0 (-14) 2 = true := by decide +kernel
theorem c2_j_0078 : checkJalAt 2 0x0078 .ra 404 2 = true := by decide +kernel
theorem c2_d_007a : decodeSLBlock4 2 0x007a 1 = some c2BSt8Li1 := by decide +kernel
theorem c2_j_007c : checkJalAt 2 0x007c .ra 32 2 = true := by decide +kernel
theorem c2_d_007e : decodeSLBlock4 2 0x007e 1 = some c2BSt9Li1 := by decide +kernel
theorem c2_j_0080 : checkJalAt 2 0x0080 .ra 136 2 = true := by decide +kernel
theorem c2_j_0082 : checkJalAt 2 0x0082 .ra 394 2 = true := by decide +kernel
theorem c2_d_0084 : decodeSLBlock4 2 0x0084 1 = some c2BSt10EvB := by decide +kernel
theorem c2_j_0086 : checkJalAt 2 0x0086 .ra 378 2 = true := by decide +kernel
theorem c2_d_0088 : decodeSLBlock4 2 0x0088 1 = some c2BSt10PopA := by decide +kernel
theorem c2_j_008a : checkJalAt 2 0x008a .ra 334 2 = true := by decide +kernel
theorem c2_d_008c : decodeSLBlock4 2 0x008c 2 = some c2BSt10FrzA := by decide +kernel
theorem c2_j_0090 : checkJalAt 2 0x0090 .ra 592 2 = true := by decide +kernel
theorem c2_d_0092 : decodeSLBlock4 2 0x0092 1 = some c2BSt10PushA := by decide +kernel
theorem c2_j_0094 : checkJalAt 2 0x0094 .ra 304 2 = true := by decide +kernel
theorem c2_d_0096 : decodeSLBlock4 2 0x0096 1 = some c2BSt10Ack := by decide +kernel

theorem c2_d_009c : decodeSLBlock4 2 0x009c 2 = some c2BDblPro := by decide +kernel
theorem c2_j_00a0 : checkJalAt 2 0x00a0 .ra 2336 4 = true := by decide +kernel
theorem c2_j_00a4 : checkJalAt 2 0x00a4 .ra 360 2 = true := by decide +kernel
theorem c2_j_00a6 : checkJalAt 2 0x00a6 .ra 2330 4 = true := by decide +kernel
theorem c2_d_00aa : decodeSLBlock4 2 0x00aa 1 = some c2BDblPopA := by decide +kernel
theorem c2_j_00ac : checkJalAt 2 0x00ac .ra 320 2 = true := by decide +kernel
theorem c2_d_00ae : decodeSLBlock4 2 0x00ae 2 = some c2BDblSqrA := by decide +kernel
theorem c2_j_00b2 : checkJalAt 2 0x00b2 .ra 730 2 = true := by decide +kernel
theorem c2_d_00b4 : decodeSLBlock4 2 0x00b4 1 = some c2BDblEvC := by decide +kernel
theorem c2_j_00b6 : checkJalAt 2 0x00b6 .ra 330 2 = true := by decide +kernel
theorem c2_d_00b8 : decodeSLBlock4 2 0x00b8 1 = some c2BDblPushA := by decide +kernel
theorem c2_j_00ba : checkJalAt 2 0x00ba .ra 266 2 = true := by decide +kernel
theorem c2_d_00bc : decodeSLBlock4 2 0x00bc 3 = some c2BDblDec := by decide +kernel
theorem c2_b_00c2 : checkBranchAt 2 0x00c2 0 .a3 .x0 12 2 = true := by decide +kernel
theorem c2_d_00c4 : decodeSLBlock4 2 0x00c4 1 = some c2BDblEvY4 := by decide +kernel
theorem c2_j_00c8 : checkJalAt 2 0x00c8 .ra 312 2 = true := by decide +kernel
theorem c2_j_00ca : checkJalAt 2 0x00ca .ra 2294 4 = true := by decide +kernel
theorem c2_j_00ce : checkJalAt 2 0x00ce .ra 318 2 = true := by decide +kernel
theorem c2_d_00d0 : decodeSLBlock4 2 0x00d0 1 = some c2BDblLdCnt := by decide +kernel
theorem c2_b_00d2 : checkBranchAt 2 0x00d2 1 .a3 .x0 (-44) 2 = true := by decide +kernel
theorem c2_d_00d4 : decodeSLBlock4 2 0x00d4 1 = some c2BDblEpi := by decide +kernel
theorem c2_r_00d6 : checkRetAt 2 0x00d6 2 = true := by decide +kernel

theorem c2_d_00d8 : decodeSLBlock4 2 0x00d8 1 = some c2BMaddPro := by decide +kernel
theorem c2_j_00da : checkJalAt 2 0x00da .ra 2278 4 = true := by decide +kernel
theorem c2_d_00de : decodeSLBlock4 2 0x00de 1 = some c2BMaddEvC1 := by decide +kernel
theorem c2_j_00e0 : checkJalAt 2 0x00e0 .ra 288 2 = true := by decide +kernel
theorem c2_j_00e2 : checkJalAt 2 0x00e2 .ra 2270 4 = true := by decide +kernel
theorem c2_d_00e6 : decodeSLBlock4 2 0x00e6 1 = some c2BMaddPopA := by decide +kernel
theorem c2_j_00e8 : checkJalAt 2 0x00e8 .ra 260 2 = true := by decide +kernel
theorem c2_d_00ea : decodeSLBlock4 2 0x00ea 2 = some c2BMaddSqrA := by decide +kernel
theorem c2_j_00ee : checkJalAt 2 0x00ee .ra 670 2 = true := by decide +kernel
theorem c2_d_00f0 : decodeSLBlock4 2 0x00f0 1 = some c2BMaddPushA := by decide +kernel
theorem c2_j_00f2 : checkJalAt 2 0x00f2 .ra 210 2 = true := by decide +kernel
theorem c2_j_00f4 : checkJalAt 2 0x00f4 .ra 280 2 = true := by decide +kernel
theorem c2_j_00f6 : checkJalAt 2 0x00f6 .ra 2250 4 = true := by decide +kernel
theorem c2_d_00fa : decodeSLBlock4 2 0x00fa 1 = some c2BMaddEvC2 := by decide +kernel
theorem c2_j_00fc : checkJalAt 2 0x00fc .ra 260 2 = true := by decide +kernel
theorem c2_j_00fe : checkJalAt 2 0x00fe .ra 2242 4 = true := by decide +kernel
theorem c2_j_0102 : checkJalAt 2 0x0102 .ra 266 2 = true := by decide +kernel
theorem c2_d_0104 : decodeSLBlock4 2 0x0104 1 = some c2BMaddEpi := by decide +kernel
theorem c2_r_0106 : checkRetAt 2 0x0106 2 = true := by decide +kernel

theorem c2_d_0108 : decodeSLBlock4 2 0x0108 3 = some c2BSgPro := by decide +kernel
theorem c2_b_0112 : checkBranchAt 2 0x0112 0 .a0 .x0 10 2 = true := by decide +kernel
theorem c2_d_0114 : decodeSLBlock4 2 0x0114 2 = some c2BSgE0Fin := by decide +kernel
theorem c2_d_011c : decodeSLBlock4 2 0x011c 3 = some c2BSgZeroA := by decide +kernel
theorem c2_j_0122 : checkJalAt 2 0x0122 .ra 3218 4 = true := by decide +kernel
theorem c2_d_0126 : decodeSLBlock4 2 0x0126 3 = some c2BSgCopyA := by decide +kernel
theorem c2_j_012c : checkJalAt 2 0x012c .ra 3168 4 = true := by decide +kernel
theorem c2_d_0130 : decodeSLBlock4 2 0x0130 8 = some c2BSgInit := by decide +kernel
theorem c2_d_0140 : decodeSLBlock4 2 0x0140 4 = some c2BSgDsArgs := by decide +kernel
theorem c2_j_0148 : checkJalAt 2 0x0148 .ra 2772 4 = true := by decide +kernel
theorem c2_d_014c : decodeSLBlock4 2 0x014c 8 = some c2BSgPostDs := by decide +kernel
theorem c2_b_015c : checkBranchAt 2 0x015c 0 .a3 .x0 50 2 = true := by decide +kernel
theorem c2_d_015e : decodeSLBlock4 2 0x015e 5 = some c2BSgUpdD := by decide +kernel
theorem c2_j_0168 : checkJalAt 2 0x0168 .ra 2880 4 = true := by decide +kernel
theorem c2_d_016c : decodeSLBlock4 2 0x016c 5 = some c2BSgUpdE := by decide +kernel
theorem c2_j_0176 : checkJalAt 2 0x0176 .ra 2866 4 = true := by decide +kernel
theorem c2_d_017a : decodeSLBlock4 2 0x017a 3 = some c2BSgCopyD := by decide +kernel
theorem c2_j_0180 : checkJalAt 2 0x0180 .ra 3084 4 = true := by decide +kernel
theorem c2_d_0184 : decodeSLBlock4 2 0x0184 4 = some c2BSgPopFg := by decide +kernel
theorem c2_j_018c : checkJalAt 2 0x018c .x0 (-76) 2 = true := by decide +kernel
theorem c2_d_018e : decodeSLBlock4 2 0x018e 3 = some c2BSgFinD := by decide +kernel
theorem c2_j_0194 : checkJalAt 2 0x0194 .ra 2836 4 = true := by decide +kernel
theorem c2_d_0198 : decodeSLBlock4 2 0x0198 2 = some c2BSgFinFrz := by decide +kernel
theorem c2_j_019c : checkJalAt 2 0x019c .ra 324 2 = true := by decide +kernel
theorem c2_d_019e : decodeSLBlock4 2 0x019e 4 = some c2BSgFinCneg := by decide +kernel
theorem c2_j_01a6 : checkJalAt 2 0x01a6 .ra 402 2 = true := by decide +kernel
theorem c2_d_01a8 : decodeSLBlock4 2 0x01a8 1 = some c2BSgFinPush := by decide +kernel
theorem c2_j_01aa : checkJalAt 2 0x01aa .ra 6 2 = true := by decide +kernel
theorem c2_d_01ac : decodeSLBlock4 2 0x01ac 1 = some c2BSgEpi := by decide +kernel
theorem c2_r_01ae : checkRetAt 2 0x01ae 2 = true := by decide +kernel

/-! ## 2. Shared Core 2 Arithmetic & Subroutine Call Helpers -/

theorem fin3_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

theorem c2_readFe8_of_readWords {im : Imem} {p : BitVec 32} {n : Nat}
    (hw : imemReadWords im p 8 = w8OfNat n) (hn : n < 2 ^ 256) :
    (imemReadFe8 im p).val = n := by
  rw [fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, hw, w8OfNat]
  exact ecdh4WordsVal_natToWords32 8 n hn

private theorem mDivstep2N_m_bound : ∀ (k : Nat) (s : DivstepState),
    (mDivstep2N k s).m.natAbs ≤ s.m.natAbs + 2 * k
  | 0, _ => by simp [mDivstep2N]
  | k + 1, s => by
    have h1 := mDivstep2N_m_bound k (mDivstep2Step s)
    have hstep : (mDivstep2Step s).m.natAbs ≤ s.m.natAbs + 2 := by
      unfold mDivstep2Step
      split
      · dsimp only
        omega
      · split <;> (dsimp only; omega)
    dsimp only [mDivstep2N]
    omega

theorem sgStateAt_m_bound (zFr b : Nat) (hb : b ≤ 20) :
    -(2 ^ 28 : Int) ≤ (sgStateAt zFr b).m ∧ (sgStateAt zFr b).m < 2 ^ 28 := by
  have h1 : (sgStateAt zFr b).m.natAbs ≤ 1 + 2 * (30 * b) := by
    unfold sgStateAt
    exact mDivstep2N_m_bound (30 * b) ⟨-1, (p256 : Int), (zFr : Int), SwarMat.id⟩
  omega

theorem bv32_ofInt_mod_pow30 (x : Int) :
    ((BitVec.ofInt 32 x).toNat : Int) % (2 ^ 30 : Int) = x % (2 ^ 30 : Int) := by
  have htoNat : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_ofInt]
    have hp : (0 : Int) < (2 ^ 32 : Int) := by decide
    exact Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ne_of_gt hp))
  rw [htoNat]
  exact Int.emod_emod_of_dvd x ⟨4, by decide⟩

theorem nextBank_eq_bankSh (b : Fin 3) : nextBank (bankSh b) = bankSh (nextBank3 b) := by
  rcases fin3_cases b with rfl | rfl | rfl <;> rfl

theorem bankSh_ok (b : Fin 3) : bankSh b = 0 ∨ bankSh b = 7 ∨ bankSh b = 14 := by
  rcases fin3_cases b with rfl | rfl | rfl <;> simp [bankSh]

theorem bankSh_lt32 (b : Fin 3) : bankSh b < 32 := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

theorem c2_call_m2h {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 2 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x09c0#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    (a b : Nat) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c2Sp) :
    CoreObsIoExec 2
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 a 4) (limb32 a 5) (limb32 a 6) (limb32 a 7)
          (w8OfNat b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c2Sp ∧
        imemAgreeOutside im₀ im' 980 981) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 2 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 4) }.toCore 0x09c0#32).regs.get .sp =
    c2Sp := hsp
  have hm := feMul2Helper_exec c2_feMul2Helper_cert (sp0 := c2Sp)
    (ra := BitVec.ofNat 32 (callPc + 4))
    (a4 := limb32 a 4) (a5 := limb32 a 5) (a6 := limb32 a 6) (a7 := limb32 a 7)
    (bs := w8OfNat b) (coreImemLoaded_of_imemMatchesImage 2 him) rfl rfl rfl hsp1 rfl
    (by simp [w8OfNat, ecdh4NatToWords32_length]) ⟨c2_stack_980, by decide⟩
  refine hm.conseq (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', hsp', _, _, _, hag'⟩ => ?_
  have hpcEq : BitVec.ofNat 32 (callPc + 4) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4) := by
    rw [← hret]
    simpa [BitVec.and_self] using BitVec.and_assoc (BitVec.ofNat 32 callPc +
      4#32) (~~~1#32) (~~~1#32)
  rw [hpcEq] at hpc'
  exact ⟨c2_imem_preserve him hag' (by decide), hnt', hnp', hpc', hsp', hag'⟩

theorem c2_call_evAdv {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 2 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x020c#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c2Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 2
      ((BitVec.ofNat 32 callPc, none, .pure) :: evAdvWaitATrace 0x020c c2ShAddr (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        imemAgreeOutside im₀ im' 1008 1009) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 2 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x020c#32).regs.get .sp =
    c2Sp := hsp
  have hev := evAdvWaitA_of_cert c2_evAdvWaitA_cert (sp0 := c2Sp)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 2 him) rfl rfl rfl hsp1 rfl c2_stack_sh hsh (bankSh_ok b)
  refine hev.conseq (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', hpres, hsh', hag'⟩ => ?_
  have hpcEq : BitVec.ofNat 32 (callPc + 2) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2) := by
    rw [← hret]
    simpa [BitVec.and_self] using BitVec.and_assoc (BitVec.ofNat 32 callPc +
      2#32) (~~~1#32) (~~~1#32)
  rw [hpcEq] at hpc'
  rw [nextBank_eq_bankSh] at hsh'
  exact ⟨c2_imem_preserve him hag' (by decide), hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp1, hsh', hag'⟩

theorem c2_call_evWait {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 2 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0200#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (evConst : BitVec 32) (b : Fin 3) (hnz : (evConst <<< bankSh b) ≠ 0#32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c2Sp)
    (ha3 : c₀.regs.get .a3 = evConst)
    (hsh : im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 2
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        evWaitTrace 0x0200 c2ShAddr (evConst <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c2Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 2 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x0200#32).regs.get .sp =
    c2Sp := hsp
  have ha31 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x0200#32).regs.get .a3 =
    evConst := ha3
  have hev := evWait_of_cert c2_evWait_cert (sp0 := c2Sp) (evConst := evConst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 2 him) rfl rfl rfl hsp1 ha31 rfl
    c2_local_sh hsh (bankSh_lt32 b) hnz
  refine hev.conseq (fun _ _ h => h) fun c' im' ⟨him', _, hnt', hnp', hpc', hpres⟩ => ?_
  have hpcEq : BitVec.ofNat 32 (callPc + 2) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2) := by
    rw [← hret]
    simpa [BitVec.and_self] using BitVec.and_assoc (BitVec.ofNat 32 callPc +
      2#32) (~~~1#32) (~~~1#32)
  rw [hpcEq] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp1⟩

/-! ## 3. Core 2 Trace Builders (Stage-by-Stage) -/

abbrev catT : List (List CoreStepSpec) → List CoreStepSpec
  | [] => []
  | [x] => x
  | x :: xs => x ++ catT xs

noncomputable def c2DblIterTrace (b : Fin 3) (s : Ecdh4DblStep) (isLast : Bool) :
    List CoreStepSpec :=
  catT
    [[(0x00a6#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 s.yIn 4) (limb32 s.yIn 5) (limb32 s.yIn 6)
       (limb32 s.yIn 7) (w8OfNat s.zIn),
     [(0x00aa#32, none, .pure), (0x00ac#32, none, .pure)],
     pop8Trace 0x01ec 3 c2P0 (w8OfNat s.zNew),
     [(0x00ae#32, none, .pure), (0x00b0#32, none, .pure), (0x00b2#32, none, .pure)],
     feSqrC2Trace c2Sp c2P1 c2P0,
     [(0x00b4#32, none, .pure), (0x00b6#32, none, .pure)],
     evWaitTrace 0x0200 c2ShAddr (8#32 <<< bankSh b),
     [(0x00b8#32, none, .pure), (0x00ba#32, none, .pure)],
     push8Trace 0x01c4 2 c2P1 (w8OfNat s.zsqNew),
     [(0x00bc#32, some (false, 0x0fc8#32, 4), .pure),
      (0x00be#32, none, .pure),
      (0x00c0#32, some (true, 0x0fc8#32, 4), .pure),
      (0x00c2#32, none, .pure)],
     if isLast then []
     else
       catT
         [[(0x00c4#32, none, .pure), (0x00c8#32, none, .pure)],
          evWaitTrace 0x0200 c2ShAddr (32#32 <<< bankSh b),
          [(0x00ca#32, none, .pure)],
          mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 s.aPreA 4) (limb32 s.aPreA 5)
            (limb32 s.aPreA 6) (limb32 s.aPreA 7) (w8OfNat s.aPreT)],
     [(0x00ce#32, none, .pure)],
     evAdvWaitATrace 0x020c c2ShAddr (bankSh b),
     [(0x00d0#32, some (false, 0x0fc8#32, 4), .pure), (0x00d2#32, none, .pure)]]

noncomputable def c2DblLoopTrace : Fin 3 → List Ecdh4DblStep → List CoreStepSpec
  | _, [] => []
  | bk, [s] => c2DblIterTrace bk s true
  | bk, s :: rest => c2DblIterTrace bk s false ++ c2DblLoopTrace (nextBank3 bk) rest

noncomputable def c2DblNTrace (b : Fin 3) (pA pT : Nat) (steps : List Ecdh4DblStep) :
    List CoreStepSpec :=
  catT
    [[(0x009c#32, some (true, 0x0fcc#32, 4), .pure),
      (0x009e#32, some (true, 0x0fc8#32, 4), .pure),
      (0x00a0#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 pA 4) (limb32 pA 5) (limb32 pA 6) (limb32 pA 7)
       (w8OfNat pT),
     [(0x00a4#32, none, .pure)],
     evAdvWaitATrace 0x020c c2ShAddr (bankSh b),
     c2DblLoopTrace (nextBank3 b) steps,
     [(0x00d4#32, some (false, 0x0fcc#32, 4), .pure), (0x00d6#32, none, .pure)]]

noncomputable def c2MaddTrace (b : Fin 3) (m : Ecdh4Madd) : List CoreStepSpec :=
  let b1 := nextBank3 b
  catT
    [[(0x00d8#32, some (true, 0x0fcc#32, 4), .pure), (0x00da#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 m.accIn.z 4) (limb32 m.accIn.z 5)
       (limb32 m.accIn.z 6) (limb32 m.accIn.z 7) (w8OfNat m.accIn.zsq),
     [(0x00de#32, none, .pure), (0x00e0#32, none, .pure)],
     evWaitTrace 0x0200 c2ShAddr (8#32 <<< bankSh b),
     [(0x00e2#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 m.h2 4) (limb32 m.h2 5) (limb32 m.h2 6)
       (limb32 m.h2 7) (w8OfNat m.accIn.z),
     [(0x00e6#32, none, .pure), (0x00e8#32, none, .pure)],
     pop8Trace 0x01ec 3 c2P0 (w8OfNat m.z3),
     [(0x00ea#32, none, .pure), (0x00ec#32, none, .pure), (0x00ee#32, none, .pure)],
     feSqrC2Trace c2Sp c2P1 c2P0,
     [(0x00f0#32, none, .pure), (0x00f2#32, none, .pure)],
     push8Trace 0x01c4 2 c2P1 (w8OfNat m.zsqOut),
     [(0x00f4#32, none, .pure)],
     evAdvWaitATrace 0x020c c2ShAddr (bankSh b),
     [(0x00f6#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 m.accIn.x 4) (limb32 m.accIn.x 5)
       (limb32 m.accIn.x 6) (limb32 m.accIn.x 7) (w8OfNat m.iVal),
     [(0x00fa#32, none, .pure), (0x00fc#32, none, .pure)],
     evWaitTrace 0x0200 c2ShAddr (8#32 <<< bankSh b1),
     [(0x00fe#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 m.jVal 4) (limb32 m.jVal 5) (limb32 m.jVal 6)
       (limb32 m.jVal 7) (w8OfNat m.accIn.y),
     [(0x0102#32, none, .pure)],
     evAdvWaitATrace 0x020c c2ShAddr (bankSh b1),
     [(0x0104#32, some (false, 0x0fcc#32, 4), .pure), (0x0106#32, none, .pure)]]

noncomputable def c2SgBatchTrace (sg : Ecdh4SgRun) (b : Nat) (isLast : Bool) :
    List CoreStepSpec :=
  let bt := sg.batches b
  catT
    [[(0x0140#32, some (false, 0x0fd0#32, 4), .pure),
      (0x0142#32, some (false, 0x0fd8#32, 4), .pure),
      (0x0144#32, some (false, 0x0fdc#32, 4), .pure),
      (0x0146#32, none, .pure), (0x0148#32, none, .pure)],
     divstepsNC2Trace c2Sp,
     [(0x014c#32, some (true, 0x0fd0#32, 4), .pure),
      (0x014e#32, some (true, 0x0fe0#32, 4), .pure),
      (0x0150#32, some (true, 0x0fe4#32, 4), .pure),
      (0x0152#32, none, .fifoPush 3 bt.u),
      (0x0154#32, none, .fifoPush 3 bt.v),
      (0x0156#32, some (false, 0x0fe8#32, 4), .pure),
      (0x0158#32, none, .pure),
      (0x015a#32, some (true, 0x0fe8#32, 4), .pure),
      (0x015c#32, none, .pure)],
     if isLast then []
     else
       catT
         [[(0x015e#32, none, .fifoPush 3 bt.q),
           (0x0160#32, none, .fifoPush 3 bt.r),
           (0x0162#32, none, .pure), (0x0164#32, none, .pure),
           (0x0166#32, none, .pure), (0x0168#32, none, .pure)],
          sgUpdateDePC2Trace c2P2 c2P0 c2P1,
          [(0x016c#32, some (false, 0x0fe0#32, 4), .pure),
           (0x016e#32, some (false, 0x0fe4#32, 4), .pure),
           (0x0170#32, none, .pure), (0x0172#32, none, .pure),
           (0x0174#32, none, .pure), (0x0176#32, none, .pure)],
          sgUpdateDePC2Trace c2P1 c2P0 c2P1,
          [(0x017a#32, none, .pure), (0x017c#32, none, .pure),
           (0x017e#32, none, .pure), (0x0180#32, none, .pure)],
          copyWTrace 0x0d8c c2P2 c2P0 8,
          [(0x0184#32, none, .fifoPop 2 bt.f0Out),
           (0x0186#32, none, .fifoPop 2 bt.g0Out),
           (0x0188#32, some (true, 0x0fd8#32, 4), .pure),
           (0x018a#32, some (true, 0x0fdc#32, 4), .pure),
           (0x018c#32, none, .pure)]]]

noncomputable def c2SgLoopTrace (sg : Ecdh4SgRun) : Nat → Nat → List CoreStepSpec
  | _, 0 => []
  | b, 1 => c2SgBatchTrace sg b true
  | b, k + 2 => c2SgBatchTrace sg b false ++ c2SgLoopTrace sg (b + 1) (k + 1)

noncomputable def c2SafeGcdTrace (sg : Ecdh4SgRun) (isFin : Bool) : List CoreStepSpec :=
  let e0Ptr : BitVec 32 := if isFin then 0x0de0#32 else 0x0dc0#32
  catT
    [[(0x0108#32, some (true, 0x0fcc#32, 4), .pure),
      (0x010a#32, none, .pure), (0x010e#32, none, .pure), (0x0112#32, none, .pure)],
     if isFin then [(0x0114#32, none, .pure), (0x0118#32, none, .pure)] else [],
     [(0x011c#32, some (true, 0x0fe0#32, 4), .pure),
      (0x011e#32, none, .pure), (0x0120#32, none, .pure), (0x0122#32, none, .pure)],
     zeroWTrace 0x0db4#32 c2P0 0x0126#32 8,
     [(0x0126#32, some (false, 0x0fe0#32, 4), .pure),
      (0x0128#32, none, .pure), (0x012a#32, none, .pure), (0x012c#32, none, .pure)],
     copyWTrace 0x0d8c e0Ptr c2P1 8,
     [(0x0130#32, none, .fifoPop 2 sg.g0Init),
      (0x0132#32, some (true, 0x0fdc#32, 4), .pure),
      (0x0134#32, none, .pure),
      (0x0136#32, some (true, 0x0fd0#32, 4), .pure),
      (0x0138#32, some (true, 0x0fd8#32, 4), .pure),
      (0x013a#32, none, .pure),
      (0x013c#32, some (true, 0x0fe8#32, 4), .pure),
      (0x013e#32, none, .pure)],
     c2SgLoopTrace sg 0 20,
     [(0x018e#32, none, .pure), (0x0190#32, none, .pure),
      (0x0192#32, none, .pure), (0x0194#32, none, .pure)],
     sgUpdateDePC2Trace c2P2 c2P0 c2P1,
     [(0x0198#32, none, .pure), (0x019a#32, none, .pure), (0x019c#32, none, .pure)],
     feFreezeTrace 0x02e0#32 0x0228#32 c2P2 c2P2 0x019e#32,
     [(0x019e#32, none, .fifoPop 2 sg.fSignW),
      (0x01a0#32, none, .pure), (0x01a2#32, none, .pure),
      (0x01a4#32, none, .pure), (0x01a6#32, none, .pure)],
     feCnegPTrace 0x0338 c2P0 c2P2,
     [(0x01a8#32, none, .pure), (0x01aa#32, none, .pure)],
     push8Trace 0x01b0 1 c2P0 (w8OfNat sg.dOut),
     [(0x01ac#32, some (false, 0x0fcc#32, 4), .pure), (0x01ae#32, none, .pure)]]

noncomputable def c2ZadduIterTrace (b : Fin 3) (zs : Ecdh4ZadduStep) : List CoreStepSpec :=
  catT
    [[(0x001a#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 zs.zIn 4) (limb32 zs.zIn 5) (limb32 zs.zIn 6)
       (limb32 zs.zIn 7) (w8OfNat zs.h2),
     [(0x001e#32, none, .pure), (0x0020#32, none, .pure)],
     evWaitTrace 0x0200 c2ShAddr (4#32 <<< bankSh b),
     [(0x0022#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 zs.aIn 4) (limb32 zs.aIn 5) (limb32 zs.aIn 6)
       (limb32 zs.aIn 7) (w8OfNat zs.cVal),
     [(0x0026#32, none, .pure), (0x002a#32, none, .pure)],
     evWaitTrace 0x0200 c2ShAddr (32#32 <<< bankSh b),
     [(0x002c#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 zs.qyIn 4) (limb32 zs.qyIn 5) (limb32 zs.qyIn 6)
       (limb32 zs.qyIn 7) (w8OfNat zs.dVal),
     [(0x0030#32, none, .pure)],
     evAdvWaitATrace 0x020c c2ShAddr (bankSh b),
     [(0x0032#32, some (false, 0x0fc4#32, 4), .pure),
      (0x0034#32, none, .pure),
      (0x0036#32, some (true, 0x0fc4#32, 4), .pure),
      (0x0038#32, none, .pure)]]

noncomputable def c2BwdIterTrace (b : Fin 3) (bs : Ecdh4BwdStep) (h2v : Nat) (isLast : Bool) :
    List CoreStepSpec :=
  catT
    [[(0x0044#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 bs.invZ2 4) (limb32 bs.invZ2 5)
       (limb32 bs.invZ2 6) (limb32 bs.invZ2 7) (w8OfNat bs.invZIn),
     [(0x0048#32, some (false, 0x0fc4#32, 4), .pure),
      (0x004a#32, none, .pure), (0x004c#32, none, .pure)],
     if isLast then []
     else
       [(0x0050#32, none, .pure)] ++
       mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 bs.invZIn 4) (limb32 bs.invZIn 5)
         (limb32 bs.invZIn 6) (limb32 bs.invZIn 7) (w8OfNat h2v),
     [(0x0054#32, none, .pure)],
     evAdvWaitATrace 0x020c c2ShAddr (bankSh b),
     [(0x0056#32, some (false, 0x0fc4#32, 4), .pure),
      (0x0058#32, none, .pure),
      (0x005a#32, some (true, 0x0fc4#32, 4), .pure),
      (0x005c#32, none, .pure)]]

noncomputable def c2WinTrace (b : Fin 3) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4) (m : Ecdh4Madd)
    (isLast : Bool) : List CoreStepSpec :=
  let (pA, pT) := calcAPre acc.x acc.zsq
  catT
    [[(0x0068#32, none, .pure), (0x006a#32, none, .pure)],
     c2DblNTrace b pA pT [d4.s0, d4.s1, d4.s2, d4.s3],
     [(0x006c#32, none, .pure)],
     c2MaddTrace (next2Bank3 b) m,
     [(0x006e#32, some (false, 0x0fc4#32, 4), .pure), (0x0070#32, none, .pure)],
     if isLast then []
     else
       [(0x0072#32, none, .pure),
        (0x0074#32, some (true, 0x0fc4#32, 4), .pure),
        (0x0076#32, none, .pure)]]

noncomputable def c2WinLoopTrace (k : Nat) (tblX tblY : Nat → Nat) :
    Nat → Fin 3 → List CoreStepSpec
  | 0, _ => []
  | rem + 1, b =>
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    c2WinTrace b prev d4 m (rem == 0) ++ c2WinLoopTrace k tblX tblY rem (nextBank3 b)

noncomputable def core2FullTraceOf (k py : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  let (s8A, s8T) := calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq
  catT
    [[(0x0000#32, none, .pure), (0x0004#32, none, .pure),
      (0x0006#32, some (true, 0x0fc0#32, 4), .pure),
      (0x0008#32, none, .pure), (0x000a#32, none, .pure),
      (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 py 4) (limb32 py 5) (limb32 py 6) (limb32 py 7)
       (w8OfNat ecdh4R2),
     [(0x0012#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
     [(0x0014#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
     [(0x0016#32, none, .pure), (0x0018#32, some (true, 0x0fc4#32, 4), .pure)],
     c2ZadduIterTrace 2 (zadduStepAt M.st1 M.st2 0),
     c2ZadduIterTrace 0 (zadduStepAt M.st1 M.st2 1),
     c2ZadduIterTrace 1 (zadduStepAt M.st1 M.st2 2),
     c2ZadduIterTrace 2 (zadduStepAt M.st1 M.st2 3),
     c2ZadduIterTrace 0 (zadduStepAt M.st1 M.st2 4),
     c2ZadduIterTrace 1 (zadduStepAt M.st1 M.st2 5),
     [(0x003a#32, none, .pure), (0x003c#32, none, .pure)],
     c2SafeGcdTrace M.sg1 false,
     [(0x003e#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 14,
     [(0x0040#32, none, .pure), (0x0042#32, some (true, 0x0fc4#32, 4), .pure)],
     c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false,
     c2BwdIterTrace 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) false,
     c2BwdIterTrace 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) false,
     c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) false,
     c2BwdIterTrace 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) false,
     c2BwdIterTrace 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) false,
     c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 true,
     [(0x0060#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
     [(0x0062#32, none, .pure), (0x0066#32, some (true, 0x0fc4#32, 4), .pure)],
     c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2,
     [(0x0078#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
     [(0x007a#32, none, .pure), (0x007c#32, none, .pure)],
     c2DblNTrace 1 s8A s8T [M.dbl1Step],
     [(0x007e#32, none, .pure), (0x0080#32, none, .pure)],
     c2SafeGcdTrace M.sg2 true,
     [(0x0082#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
     [(0x0084#32, none, .pure), (0x0086#32, none, .pure)],
     evWaitTrace 0x0200 c2ShAddr (4#32 <<< 7),
     [(0x0088#32, none, .pure), (0x008a#32, none, .pure)],
     pop8Trace 0x01d8 2 c2P0 (w8OfNat M.sharedRaw),
     [(0x008c#32, none, .pure), (0x008e#32, none, .pure), (0x0090#32, none, .pure)],
     feFreezeTrace 0x02e0#32 0x0228#32 c2P0 c2P0 0x0092#32,
     [(0x0092#32, none, .pure), (0x0094#32, none, .pure)],
     push8Trace 0x01c4 2 c2P0 (w8OfNat M.sharedOut),
     [(0x0096#32, none, .fifoPush 1 0#32)]]

noncomputable def core2FullTrace (inp : P256Ecdh4Input) : List CoreStepSpec :=
  core2FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2)
    (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))

/-! ## 4. Secret-Independent Public Observation Trace (`core2_pubObs`) -/

private theorem pubObs_m2h_nat (a₁ b₁ a₂ b₂ : Nat) :
    (mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 a₁ 4) (limb32 a₁ 5) (limb32 a₁ 6) (limb32 a₁ 7)
        (w8OfNat b₁)).map CoreStepSpec.pubObs =
    (mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 a₂ 4) (limb32 a₂ 5) (limb32 a₂ 6) (limb32 a₂ 7)
        (w8OfNat b₂)).map CoreStepSpec.pubObs := by
  rw [← fe8OfNat_toList b₁, ← fe8OfNat_toList b₂]
  exact pubObs_mul2Helper_indep 0x09c0 3 2 c2Sp
    (fe8OfNat a₁) (fe8OfNat b₁) (fe8OfNat a₂) (fe8OfNat b₂)

private theorem pubObs_c2DblIter (b : Fin 3) (s₁ s₂ : Ecdh4DblStep) (isLast : Bool) :
    (c2DblIterTrace b s₁ isLast).map CoreStepSpec.pubObs =
    (c2DblIterTrace b s₂ isLast).map CoreStepSpec.pubObs := by
  have hm1 := pubObs_m2h_nat s₁.yIn s₁.zIn s₂.yIn s₂.zIn
  have hm2 := pubObs_m2h_nat s₁.aPreA s₁.aPreT s₂.aPreA s₂.aPreT
  have hpop := pubObs_pop8_indep 0x01ec 3 c2P0 (w8OfNat s₁.zNew) (w8OfNat s₂.zNew)
    (by simp [w8OfNat, ecdh4NatToWords32_length]) (by simp [w8OfNat, ecdh4NatToWords32_length])
  have hpush := pubObs_push8_indep 0x01c4 2 c2P1 (w8OfNat s₁.zsqNew) (w8OfNat s₂.zsqNew)
    (by simp [w8OfNat, ecdh4NatToWords32_length]) (by simp [w8OfNat, ecdh4NatToWords32_length])
  unfold c2DblIterTrace
  cases isLast
  · simp only [List.map_append, Bool.false_eq_true, ↓reduceIte, hm1, hm2, hpop, hpush]
  · simp only [List.map_append, ↓reduceIte, hm1, hpop, hpush]

private theorem pubObs_c2DblLoop : ∀ (b : Fin 3) (xs ys : List Ecdh4DblStep),
    xs.length = ys.length →
    (c2DblLoopTrace b xs).map CoreStepSpec.pubObs = (c2DblLoopTrace b ys).map CoreStepSpec.pubObs
  | _, [], [], _ => rfl
  | b, [x], [y], _ => pubObs_c2DblIter b x y true
  | b, x :: x2 :: xr, y :: y2 :: yr, hlen => by
    simp only [c2DblLoopTrace, List.map_append]
    rw [pubObs_c2DblIter b x y false,
      pubObs_c2DblLoop (nextBank3 b) (x2 :: xr) (y2 :: yr)
        (by simp only [List.length_cons] at hlen ⊢; omega)]
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen
  | _, [_], _ :: _ :: _, hlen => by simp at hlen
  | _, _ :: _ :: _, [_], hlen => by simp at hlen

private theorem pubObs_c2DblN (b : Fin 3) (a1 t1 a2 t2 : Nat)
    (xs ys : List Ecdh4DblStep) (hlen : xs.length = ys.length) :
    (c2DblNTrace b a1 t1 xs).map CoreStepSpec.pubObs =
    (c2DblNTrace b a2 t2 ys).map CoreStepSpec.pubObs := by
  have hm := pubObs_m2h_nat a1 t1 a2 t2
  unfold c2DblNTrace
  simp only [List.map_append, hm, pubObs_c2DblLoop (nextBank3 b) xs ys hlen]

private theorem pubObs_c2Madd (b : Fin 3) (m₁ m₂ : Ecdh4Madd) :
    (c2MaddTrace b m₁).map CoreStepSpec.pubObs = (c2MaddTrace b m₂).map CoreStepSpec.pubObs := by
  have hm1 := pubObs_m2h_nat m₁.accIn.z m₁.accIn.zsq m₂.accIn.z m₂.accIn.zsq
  have hm2 := pubObs_m2h_nat m₁.h2 m₁.accIn.z m₂.h2 m₂.accIn.z
  have hm3 := pubObs_m2h_nat m₁.accIn.x m₁.iVal m₂.accIn.x m₂.iVal
  have hm4 := pubObs_m2h_nat m₁.jVal m₁.accIn.y m₂.jVal m₂.accIn.y
  have hpop := pubObs_pop8_indep 0x01ec 3 c2P0 (w8OfNat m₁.z3) (w8OfNat m₂.z3)
    (by simp [w8OfNat, ecdh4NatToWords32_length]) (by simp [w8OfNat, ecdh4NatToWords32_length])
  have hpush := pubObs_push8_indep 0x01c4 2 c2P1 (w8OfNat m₁.zsqOut) (w8OfNat m₂.zsqOut)
    (by simp [w8OfNat, ecdh4NatToWords32_length]) (by simp [w8OfNat, ecdh4NatToWords32_length])
  unfold c2MaddTrace
  simp only [List.map_append, hm1, hm2, hm3, hm4, hpop, hpush]

private theorem pubObs_c2SgBatch (sg₁ sg₂ : Ecdh4SgRun) (b : Nat) (isLast : Bool) :
    (c2SgBatchTrace sg₁ b isLast).map CoreStepSpec.pubObs =
    (c2SgBatchTrace sg₂ b isLast).map CoreStepSpec.pubObs := by
  unfold c2SgBatchTrace
  cases isLast <;>
    simp only [List.map_append, List.map_cons, List.map_nil, ↓reduceIte, Bool.false_eq_true,
      CoreStepSpec.pubObs, BioIoOp.commKind]

private theorem pubObs_c2SgLoop (sg₁ sg₂ : Ecdh4SgRun) : ∀ (b k : Nat),
    (c2SgLoopTrace sg₁ b k).map CoreStepSpec.pubObs =
    (c2SgLoopTrace sg₂ b k).map CoreStepSpec.pubObs
  | _, 0 => rfl
  | b, 1 => pubObs_c2SgBatch sg₁ sg₂ b true
  | b, k + 2 => by
    simp only [c2SgLoopTrace, List.map_append]
    rw [pubObs_c2SgBatch sg₁ sg₂ b false, pubObs_c2SgLoop sg₁ sg₂ (b + 1) (k + 1)]

private theorem pubObs_c2SafeGcd (sg₁ sg₂ : Ecdh4SgRun) (isFin : Bool) :
    (c2SafeGcdTrace sg₁ isFin).map CoreStepSpec.pubObs =
    (c2SafeGcdTrace sg₂ isFin).map CoreStepSpec.pubObs := by
  have hpush := pubObs_push8_indep 0x01b0 1 c2P0 (w8OfNat sg₁.dOut) (w8OfNat sg₂.dOut)
    (by simp [w8OfNat, ecdh4NatToWords32_length]) (by simp [w8OfNat, ecdh4NatToWords32_length])
  unfold c2SafeGcdTrace
  simp only [List.map_append, List.map_cons, List.map_nil, CoreStepSpec.pubObs, BioIoOp.commKind,
    pubObs_c2SgLoop sg₁ sg₂ 0 20, hpush]

private theorem pubObs_c2ZadduIter (b : Fin 3) (z₁ z₂ : Ecdh4ZadduStep) :
    (c2ZadduIterTrace b z₁).map CoreStepSpec.pubObs =
    (c2ZadduIterTrace b z₂).map CoreStepSpec.pubObs := by
  have hm1 := pubObs_m2h_nat z₁.zIn z₁.h2 z₂.zIn z₂.h2
  have hm2 := pubObs_m2h_nat z₁.aIn z₁.cVal z₂.aIn z₂.cVal
  have hm3 := pubObs_m2h_nat z₁.qyIn z₁.dVal z₂.qyIn z₂.dVal
  unfold c2ZadduIterTrace
  simp only [List.map_append, hm1, hm2, hm3]

private theorem pubObs_c2BwdIter (b : Fin 3) (bs₁ bs₂ : Ecdh4BwdStep) (h₁ h₂ : Nat)
    (isLast : Bool) :
    (c2BwdIterTrace b bs₁ h₁ isLast).map CoreStepSpec.pubObs =
    (c2BwdIterTrace b bs₂ h₂ isLast).map CoreStepSpec.pubObs := by
  have hm1 := pubObs_m2h_nat bs₁.invZ2 bs₁.invZIn bs₂.invZ2 bs₂.invZIn
  have hm2 := pubObs_m2h_nat bs₁.invZIn h₁ bs₂.invZIn h₂
  unfold c2BwdIterTrace
  cases isLast
  · simp only [List.map_append, Bool.false_eq_true, ↓reduceIte, hm1, hm2]
  · simp only [List.map_append, ↓reduceIte, hm1]

private theorem pubObs_c2WinTrace (b : Fin 3) (acc₁ acc₂ : Ecdh4Acc)
    (d4₁ d4₂ : Ecdh4Dbl4) (m₁ m₂ : Ecdh4Madd) (isLast : Bool) :
    (c2WinTrace b acc₁ d4₁ m₁ isLast).map CoreStepSpec.pubObs =
    (c2WinTrace b acc₂ d4₂ m₂ isLast).map CoreStepSpec.pubObs := by
  unfold c2WinTrace
  cases calcAPre acc₁.x acc₁.zsq with
  | mk a₁ t₁ =>
    cases calcAPre acc₂.x acc₂.zsq with
    | mk a₂ t₂ =>
      simp only [List.map_append]
      rw [pubObs_c2DblN b a₁ t₁ a₂ t₂
            [d4₁.s0, d4₁.s1, d4₁.s2, d4₁.s3] [d4₂.s0, d4₂.s1, d4₂.s2, d4₂.s3] rfl,
          pubObs_c2Madd (next2Bank3 b) m₁ m₂]

private theorem pubObs_c2WinLoop (k₁ k₂ : Nat) (tx₁ ty₁ tx₂ ty₂ : Nat → Nat) :
    ∀ (rem : Nat) (b : Fin 3),
      (c2WinLoopTrace k₁ tx₁ ty₁ rem b).map CoreStepSpec.pubObs =
      (c2WinLoopTrace k₂ tx₂ ty₂ rem b).map CoreStepSpec.pubObs
  | 0, _ => rfl
  | rem + 1, b => by
    simp only [c2WinLoopTrace, List.map_append]
    rw [pubObs_c2WinTrace b _ _ _ _ _ _ (rem == 0),
      pubObs_c2WinLoop k₁ k₂ tx₁ ty₁ tx₂ ty₂ rem (nextBank3 b)]

private theorem core2_pubObs_of (k₁ py₁ k₂ py₂ : Nat) (M₁ M₂ : Ecdh4Model) :
    (core2FullTraceOf k₁ py₁ M₁).map CoreStepSpec.pubObs =
    (core2FullTraceOf k₂ py₂ M₂).map CoreStepSpec.pubObs := by
  unfold core2FullTraceOf
  cases calcAPre M₁.win0Dbl4.accOut.x M₁.win0Dbl4.accOut.zsq with
  | mk s8A₁ s8T₁ =>
    cases calcAPre M₂.win0Dbl4.accOut.x M₂.win0Dbl4.accOut.zsq with
    | mk s8A₂ s8T₂ =>
      have hm1 := pubObs_m2h_nat py₁ ecdh4R2 py₂ ecdh4R2
      have hpop := pubObs_pop8_indep 0x01d8 2 c2P0 (w8OfNat M₁.sharedRaw) (w8OfNat M₂.sharedRaw)
        (by simp [w8OfNat, ecdh4NatToWords32_length]) (by simp [w8OfNat, ecdh4NatToWords32_length])
      have hpush := pubObs_push8_indep 0x01c4 2 c2P0 (w8OfNat M₁.sharedOut) (w8OfNat M₂.sharedOut)
        (by simp [w8OfNat, ecdh4NatToWords32_length]) (by simp [w8OfNat, ecdh4NatToWords32_length])
      simp only [List.map_append]
      rw [hm1,
          pubObs_c2ZadduIter 2 (zadduStepAt M₁.st1 M₁.st2 0) (zadduStepAt M₂.st1 M₂.st2 0),
          pubObs_c2ZadduIter 0 (zadduStepAt M₁.st1 M₁.st2 1) (zadduStepAt M₂.st1 M₂.st2 1),
          pubObs_c2ZadduIter 1 (zadduStepAt M₁.st1 M₁.st2 2) (zadduStepAt M₂.st1 M₂.st2 2),
          pubObs_c2ZadduIter 2 (zadduStepAt M₁.st1 M₁.st2 3) (zadduStepAt M₂.st1 M₂.st2 3),
          pubObs_c2ZadduIter 0 (zadduStepAt M₁.st1 M₁.st2 4) (zadduStepAt M₂.st1 M₂.st2 4),
          pubObs_c2ZadduIter 1 (zadduStepAt M₁.st1 M₁.st2 5) (zadduStepAt M₂.st1 M₂.st2 5),
          pubObs_c2SafeGcd M₁.sg1 M₂.sg1 false,
          pubObs_c2BwdIter 0 (ecdh4BwdStepAt M₁.fwd6 M₁.sg1.dOut 0)
            (ecdh4BwdStepAt M₂.fwd6 M₂.sg1.dOut 0) (M₁.fwd6.h2s 5) (M₂.fwd6.h2s 5) false,
          pubObs_c2BwdIter 1 (ecdh4BwdStepAt M₁.fwd6 M₁.sg1.dOut 1)
            (ecdh4BwdStepAt M₂.fwd6 M₂.sg1.dOut 1) (M₁.fwd6.h2s 4) (M₂.fwd6.h2s 4) false,
          pubObs_c2BwdIter 2 (ecdh4BwdStepAt M₁.fwd6 M₁.sg1.dOut 2)
            (ecdh4BwdStepAt M₂.fwd6 M₂.sg1.dOut 2) (M₁.fwd6.h2s 3) (M₂.fwd6.h2s 3) false,
          pubObs_c2BwdIter 0 (ecdh4BwdStepAt M₁.fwd6 M₁.sg1.dOut 3)
            (ecdh4BwdStepAt M₂.fwd6 M₂.sg1.dOut 3) (M₁.fwd6.h2s 2) (M₂.fwd6.h2s 2) false,
          pubObs_c2BwdIter 1 (ecdh4BwdStepAt M₁.fwd6 M₁.sg1.dOut 4)
            (ecdh4BwdStepAt M₂.fwd6 M₂.sg1.dOut 4) (M₁.fwd6.h2s 1) (M₂.fwd6.h2s 1) false,
          pubObs_c2BwdIter 2 (ecdh4BwdStepAt M₁.fwd6 M₁.sg1.dOut 5)
            (ecdh4BwdStepAt M₂.fwd6 M₂.sg1.dOut 5) (M₁.fwd6.h2s 0) (M₂.fwd6.h2s 0) false,
          pubObs_c2BwdIter 0 (ecdh4BwdStepAt M₁.fwd6 M₁.sg1.dOut 6)
            (ecdh4BwdStepAt M₂.fwd6 M₂.sg1.dOut 6) 0 0 true,
          pubObs_c2WinLoop k₁ k₂ M₁.bwd7.tblX M₁.bwd7.tblY M₂.bwd7.tblX M₂.bwd7.tblY 64 2,
          pubObs_c2DblN 1 s8A₁ s8T₁ s8A₂ s8T₂ [M₁.dbl1Step] [M₂.dbl1Step] rfl,
          pubObs_c2SafeGcd M₁.sg2 M₂.sg2 true, hpop, hpush]

/-- Universal secret-independence of Core 2's full `(pc, memAccess, commKind)` trace! -/
theorem core2_pubObs (inp₁ inp₂ : P256Ecdh4Input) :
    (core2FullTrace inp₁).map CoreStepSpec.pubObs =
    (core2FullTrace inp₂).map CoreStepSpec.pubObs :=
  core2_pubObs_of _ _ _ _ _ _

/-! ## 5. Core 2 Helper Subroutines (`do_dbl_n_c2`, `do_madd_2y_c2`, `safegcd_de_c2`) -/

theorem bv32_int64_neg1 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel

theorem bv32_add_neg1 {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 4294967295 % 2 ^ 32 = 2 ^ 32 - 1 from rfl,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32),
    show n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
theorem c2_sp_add_96 : c2Sp + BitVec.setWidth 32 (96 : Int64).toBitVec = 0x0fc0#32 := by
  decide +kernel
theorem c2_sp_add_100 : c2Sp + BitVec.setWidth 32 (100 : Int64).toBitVec = 0x0fc4#32 := by
  decide +kernel
theorem c2_sp_add_104 : c2Sp + BitVec.setWidth 32 (104 : Int64).toBitVec = 0x0fc8#32 := by
  decide +kernel
theorem c2_sp_add_108 : c2Sp + BitVec.setWidth 32 (108 : Int64).toBitVec = 0x0fcc#32 := by
  decide +kernel
theorem c2_sp_add_112 : c2Sp + BitVec.setWidth 32 (112 : Int64).toBitVec = 0x0fd0#32 := by
  decide +kernel
theorem c2_sp_add_120 : c2Sp + BitVec.setWidth 32 (120 : Int64).toBitVec = 0x0fd8#32 := by
  decide +kernel
theorem c2_sp_add_124 : c2Sp + BitVec.setWidth 32 (124 : Int64).toBitVec = 0x0fdc#32 := by
  decide +kernel
theorem c2_sp_add_128 : c2Sp + BitVec.setWidth 32 (128 : Int64).toBitVec = 0x0fe0#32 := by
  decide +kernel
theorem c2_sp_add_132 : c2Sp + BitVec.setWidth 32 (132 : Int64).toBitVec = 0x0fe4#32 := by
  decide +kernel
theorem c2_sp_add_136 : c2Sp + BitVec.setWidth 32 (136 : Int64).toBitVec = 0x0fe8#32 := by
  decide +kernel

theorem c2_call_pop8 {fid : FifoId} {subrPc callPc : Nat} {ofs : Int64}
    (hc : Pop8Cert 2 fid subrPc)
    (hjal : checkJalAt 2 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subrPc)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {ptr : BitVec 32} {ws : List (BitVec 32)} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c2Sp)
    (ha0 : c₀.regs.get .a0 = ptr) (hws : ws.length = 8)
    (hptr : isCoreStackAddr 2 ptr ∧ ptr.toNat + 32 ≤ 0x1000) (hlo : 972 ≤ ptr.toNat / 4) :
    CoreObsIoExec 2
      ((BitVec.ofNat 32 callPc, none, .pure) :: pop8Trace subrPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c2Sp ∧
        imemReadWords im' ptr 8 = ws ∧
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 2 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have ha01 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore
      (BitVec.ofNat 32 subrPc)).regs.get .a0 = ptr := ha0
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore
      (BitVec.ofNat 32 subrPc)).regs.get .sp = c2Sp := hsp
  have hp := pop8_of_cert hc (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 2)) (ws := ws)
    (coreImemLoaded_of_imemMatchesImage 2 him) rfl rfl rfl ha01 rfl hws hptr
  refine hp.conseq (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩ => ?_
  have hpcEq : BitVec.ofNat 32 (callPc + 2) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2) := by
    rw [← hret]
    simpa [BitVec.and_self] using BitVec.and_assoc (BitVec.ofNat 32 callPc +
      2#32) (~~~1#32) (~~~1#32)
  rw [hpcEq] at hpc'
  exact ⟨c2_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp1, hrw, hag'⟩

theorem c2_call_push8 {fid : FifoId} {subrPc callPc : Nat} {ofs : Int64}
    (hc : Push8Cert 2 fid subrPc)
    (hjal : checkJalAt 2 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subrPc)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {ptr : BitVec 32} {ws : List (BitVec 32)} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c2Sp)
    (ha0 : c₀.regs.get .a0 = ptr) (hrw : imemReadWords im₀ ptr 8 = ws)
    (hptr : isLocalWordAddr ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 2
      ((BitVec.ofNat 32 callPc, none, .pure) :: push8Trace subrPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c2Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 2 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have ha01 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore
      (BitVec.ofNat 32 subrPc)).regs.get .a0 = ptr := ha0
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore
      (BitVec.ofNat 32 subrPc)).regs.get .sp = c2Sp := hsp
  have hp := push8_of_cert hc (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 2))
    (coreImemLoaded_of_imemMatchesImage 2 him) rfl rfl rfl ha01 rfl hptr
  rw [hrw] at hp
  refine hp.conseq (fun _ _ h => h) fun c' im' ⟨him', _, hnt', hnp', hpc', hpres⟩ => ?_
  have hpcEq : BitVec.ofNat 32 (callPc + 2) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2) := by
    rw [← hret]
    simpa [BitVec.and_self] using BitVec.and_assoc (BitVec.ofNat 32 callPc +
      2#32) (~~~1#32) (~~~1#32)
  rw [hpcEq] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp1⟩

theorem c2_call_feSqr {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 2 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x038c#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c2Sp)
    (ha0 : c₀.regs.get .a0 = c2P1) (ha1 : c₀.regs.get .a1 = c2P0) :
    CoreObsIoExec 2
      ((BitVec.ofNat 32 callPc, none, .pure) :: feSqrC2Trace c2Sp c2P1 c2P0)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c2Sp ∧
        (imemReadFe8 im' c2P1).val = ecdh4Sqr (imemReadFe8 im₀ c2P0).val ∧
        (∀ w : Nat, w < 1024 → (w < 972 ∨ 984 ≤ w) → (w < 992 ∨ 1000 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 2 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x038c#32).regs.get .sp =
    c2Sp := hsp
  have ha01 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x038c#32).regs.get .a0 =
    c2P1 := ha0
  have ha11 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x038c#32).regs.get .a1 =
    c2P0 := ha1
  have hs := feSqr_c2_exec (ra := BitVec.ofNat 32 (callPc + 2))
    (coreImemLoaded_of_imemMatchesImage 2 him) rfl rfl rfl
    hsp1 ha01 ha11 rfl (by decide) (by decide) c2_stack_972 c2_stack_p1 c2_local_p0
  refine hs.conseq (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', _, _, hsp', hval', _, hag'⟩ =>
    ?_
  have hpcEq : BitVec.ofNat 32 (callPc + 2) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2) := by
    rw [← hret]
    simpa [BitVec.and_self] using BitVec.and_assoc (BitVec.ofNat 32 callPc +
      2#32) (~~~1#32) (~~~1#32)
  rw [hpcEq] at hpc'
  have hag2 : ∀ w : Nat, w < 1024 → (w < 972 ∨ 984 ≤ w) → (w < 992 ∨ 1000 ≤ w) →
      im'.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := by
    intro w hw h1 h2
    exact hag' w hw h1 h2
  exact ⟨c2_imem_preserve_two him hag2 (lo1 := 972) (hi1 := 984) (lo2 := 992) (hi2 := 1000)
    (by decide) (by decide), hnt', hnp', hpc', hsp', hval', hag2⟩

theorem c2_dbl_iter_exec (b : Fin 3) (s : Ecdh4DblStep) (cnt : Nat)
    (hcnt1 : 1 ≤ cnt) (hcntLe : cnt ≤ 4) (hzNewLt : s.zNew < 2 ^ 256)
    (hzsqEq : s.zsqNew = ecdh4Sqr s.zNew)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00a6#32) (hsp : c₀.regs.get .sp = c2Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b))
    (hcntW : im₀.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 cnt) :
    CoreObsIoExec 2 (c2DblIterTrace b s (decide (cnt = 1)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt = 1 then 0x00d4#32 else 0x00a6#32) ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 (cnt - 1) ∧
        im'.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) ∧
        im'.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011)) := by
  unfold c2DblIterTrace
  simp only [List.cons_append, List.nil_append]
  -- 1. 0x00a6: jal fe_mul2_helper (yIn, zIn)
  have h1 := c2_call_m2h c2_j_00a6 (by decide) (by decide) s.yIn s.zIn him hnt hnp hpc hsp
  refine h1.trans (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hag1⟩ => ?_)
  have hsh1 : im₁.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 1008 (by decide) (.inr (by decide))).trans hsh
  have hcnt1W : im₁.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 cnt :=
    (hag1 1010 (by decide) (.inr (by decide))).trans hcntW
  have h1009_1 : im₁.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    hag1 1009 (by decide) (.inr (by decide))
  have h1011_1 : im₁.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011) :=
    hag1 1011 (by decide) (.inr (by decide))
  -- 2. 0x00aa: mv a0, sp
  let r₁ := SRegs.ofCore c₁
  have hc1Eq : r₁.toCore 0x00aa#32 = c₁ := by rw [← hpc1]; exact SRegs.toCore_ofCore hnt1 hnp1
  have hr1sp : r₁.sp = c2Sp := hsp1
  have h2 := (coreObsIoExec_of_slBlock4S c2_d_00aa r₁ im₁ []
    (coreImemLoaded_of_imemMatchesImage 2 him1) (by simp [SLBlock4PreS, c2BDblPopA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BDblPopA, execMini4S, slBlockEndPc, evalBinOp4, SRegs.get,
    SRegs.set] at h2
  refine (h2.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc1Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2 him2
  -- 3. 0x00ac: jal pop8_f3 (c2P0, zNew)
  refine (c2_call_pop8 c2_pop8_f3_cert c2_j_00ac (by decide) (by decide)
    (ptr := c2P0) (ws := w8OfNat s.zNew) him1 rfl rfl rfl (by exact hr1sp)
    (by simp [SRegs.toCore, BioRegs.get, hr1sp, c2Sp, c2P0])
    (by simp [w8OfNat, ecdh4NatToWords32_length]) c2_stack_p0 (by decide)).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hrw3, hag3⟩ => ?_)
  have hsh3 : im₃.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag3 1008 (by decide) (.inr (by decide))).trans hsh1
  have hcnt3W : im₃.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 cnt :=
    (hag3 1010 (by decide) (.inr (by decide))).trans hcnt1W
  have h1009_3 : im₃.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag3 1009 (by decide) (.inr (by decide))).trans h1009_1
  have h1011_3 : im₃.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011) :=
    (hag3 1011 (by decide) (.inr (by decide))).trans h1011_1
  -- 4. 0x00ae..0x00b0: addi a0, sp, 32; mv a1, sp
  let r₃ := SRegs.ofCore c₃
  have hc3Eq : r₃.toCore 0x00ae#32 = c₃ := by rw [← hpc3]; exact SRegs.toCore_ofCore hnt3 hnp3
  have hr3sp : r₃.sp = c2Sp := hsp3
  have h4 := (coreObsIoExec_of_slBlock4S c2_d_00ae r₃ im₃ []
    (coreImemLoaded_of_imemMatchesImage 2 him3) (by simp [SLBlock4PreS, c2BDblSqrA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BDblSqrA, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at h4
  refine (h4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc3Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4 him4
  -- 5. 0x00b2: jal fe_sqr (c2P1, c2P0)
  refine (c2_call_feSqr c2_j_00b2 (by decide) (by decide) him3 rfl rfl rfl (by exact hr3sp)
    (by simp [SRegs.toCore, BioRegs.get, hr3sp, c2Sp, c2P1])
    (by simp [SRegs.toCore, BioRegs.get, hr3sp, c2Sp, c2P0])).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hval5, hag5⟩ => ?_)
  have hzsqW : imemReadWords im₅ c2P1 8 = w8OfNat s.zsqNew := by
    rw [imemReadWords_eq_w8OfNat, hval5, c2_readFe8_of_readWords hrw3 hzNewLt, ← hzsqEq]
  have hsh5 : im₅.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag5 1008 (by decide) (.inr (by decide)) (.inr (by decide))).trans hsh3
  have hcnt5W : im₅.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 cnt :=
    (hag5 1010 (by decide) (.inr (by decide)) (.inr (by decide))).trans hcnt3W
  have h1009_5 : im₅.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag5 1009 (by decide) (.inr (by decide)) (.inr (by decide))).trans h1009_3
  have h1011_5 : im₅.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011) :=
    (hag5 1011 (by decide) (.inr (by decide)) (.inr (by decide))).trans h1011_3
  -- 6. 0x00b4: li a3, 8; 0x00b6: jal ev_wait (8 <<< bankSh b)
  let r₅ := SRegs.ofCore c₅
  have hc5Eq : r₅.toCore 0x00b4#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hr5sp : r₅.sp = c2Sp := hsp5
  have h6 := (coreObsIoExec_of_slBlock4S c2_d_00b4 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him5) (by simp [SLBlock4PreS, c2BDblEvC, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BDblEvC, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
    SRegs.set] at h6
  refine (h6.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6 him6
  refine (c2_call_evWait c2_j_00b6 (by decide) (by decide) 8#32 b
    (by rcases fin3_cases b with rfl | rfl | rfl <;> decide)
    him5 rfl rfl rfl (by exact hr5sp) (by simp [SRegs.toCore, BioRegs.get]) hsh5).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨rfl, him7, hnt7, hnp7, hpc7, hsp7⟩ => ?_)
  -- 7. 0x00b8: addi a0, sp, 32; 0x00ba: jal push8_f2 (c2P1, zsqNew)
  let r₇ := SRegs.ofCore c₇
  have hc7Eq : r₇.toCore 0x00b8#32 = c₇ := by rw [← hpc7]; exact SRegs.toCore_ofCore hnt7 hnp7
  have hr7sp : r₇.sp = c2Sp := hsp7
  have h8 := (coreObsIoExec_of_slBlock4S c2_d_00b8 r₇ im₇ []
    (coreImemLoaded_of_imemMatchesImage 2 him7) (by simp [SLBlock4PreS, c2BDblPushA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BDblPushA, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
    SRegs.set] at h8
  refine (h8.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc7Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst him8
  refine (c2_call_push8 c2_push8_f2_cert c2_j_00ba (by decide) (by decide)
    (ptr := c2P1) (ws := w8OfNat s.zsqNew) (c₀ := c₈) him7
    (hc8 ▸ rfl) (hc8 ▸ rfl) (hc8 ▸ rfl) (hc8 ▸ hr7sp)
    (by rw [hc8]; simp [SRegs.toCore, BioRegs.get, hr7sp, c2Sp, c2P1])
    hzsqW c2_local_p1).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨rfl, him9, hnt9, hnp9, hpc9, hsp9⟩ => ?_)
  -- 8. 0x00bc..0x00c0: lw a3, 0x68(sp); addi a3, -1; sw a3, 0x68(sp)
  let r₉ := SRegs.ofCore c₉
  have hc9Eq : r₉.toCore 0x00bc#32 = c₉ := by rw [← hpc9]; exact SRegs.toCore_ofCore hnt9 hnp9
  have hr9sp : r₉.sp = c2Sp := hsp9
  have h10 := (coreObsIoExec_of_slBlock4S c2_d_00bc r₉ im₉ []
    (coreImemLoaded_of_imemMatchesImage 2 him9)
    (by
      dsimp only [SLBlock4PreS, c2BDblDec, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr9sp, c2_sp_add_104]
      refine ⟨?_, trivial, ?_, trivial⟩
      · unfold isLocalWordAddr
        decide
      · unfold isCoreStackAddr coreStackBase
        decide)).1
  dsimp only [evalSLBlock4S, c2BDblDec, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
    SRegs.set] at h10
  have haddr10 : r₉.sp + BitVec.setWidth 32 (104 : Int64).toBitVec = 0x0fc8#32 := by
    rw [hr9sp]
    exact c2_sp_add_104
  have ha3Dec : im₉.readWord (BitVec.ofNat 10 1010) + BitVec.setWidth 32 (-1 : Int64).toBitVec =
      BitVec.ofNat 32 (cnt - 1) := by
    rw [hcnt5W, bv32_int64_neg1]
    exact bv32_add_neg1 hcnt1 (by omega)
  rw [haddr10] at h10
  simp only [show (0x0fc8#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1010 from rfl,
    ha3Dec] at h10
  refine (h10.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc9Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨hc10, him10⟩ => ?_)
  subst hc10 him10
  let imW := im₉.writeWord (BitVec.ofNat 10 1010) (BitVec.ofNat 32 (cnt - 1))
  have hagW := c2_writeWord_agree im₉ 1010 (BitVec.ofNat 32 (cnt - 1)) (by decide)
  have himW : ImemMatchesImage imW (imgOfCore 2) := c2_imem_preserve him9 hagW (by decide)
  have hshW : imW.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hagW 1008 (by decide) (.inl (by decide))).trans hsh5
  have hcntWW : imW.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 (cnt - 1) :=
    WordMem.readWord_writeWord_same ..
  have h1009W : imW.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hagW 1009 (by decide) (.inl (by decide))).trans h1009_5
  have h1011W : imW.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011) :=
    (hagW 1011 (by decide) (.inr (by decide))).trans h1011_5
  -- Tail helper from 0x00ce (ev_adv_wait_a + lw a3, 0x68(sp) + bnez)
  have hTail : ∀ (cT : BioCoreState) (imT : Imem),
      ImemMatchesImage imT (imgOfCore 2) → cT.trapped = false → cT.pendingWb = none →
      cT.pc = 0x00ce#32 → cT.regs.get .sp = c2Sp →
      imT.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) →
      imT.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 (cnt - 1) →
      imT.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) →
      imT.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011) →
      CoreObsIoExec 2
        ((0x00ce#32, none, .pure) ::
          (evAdvWaitATrace 0x020c c2ShAddr (bankSh b) ++
            [(0x00d0#32, some (false, 0x0fc8#32, 4), .pure), (0x00d2#32, none, .pure)]))
        (fun c im => c = cT ∧ im = imT)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = (if cnt = 1 then 0x00d4#32 else 0x00a6#32) ∧ c'.regs.get .sp = c2Sp ∧
          im'.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
          im'.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 (cnt - 1) ∧
          im'.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) ∧
          im'.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011)) := by
    intro cT imT himT hntT hnpT hpcT hspT hshT hcntT h09T h11T
    have hev := c2_call_evAdv c2_j_00ce (by decide) (by decide) b himT hntT hnpT hpcT hspT hshT
    rw [← List.cons_append]
    refine hev.trans (coreObsIoExec_pointwise fun cE imE ⟨himE, hntE, hnpE, hpcE, hspE, hshE,
      hagE⟩ => ?_)
    have hcntE : imE.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 (cnt - 1) :=
      (hagE 1010 (by decide) (.inr (by decide))).trans hcntT
    have h09E : imE.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
      (hagE 1009 (by decide) (.inr (by decide))).trans h09T
    have h11E : imE.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011) :=
      (hagE 1011 (by decide) (.inr (by decide))).trans h11T
    let rE := SRegs.ofCore cE
    have hcEEq : rE.toCore 0x00d0#32 = cE := by rw [← hpcE]; exact SRegs.toCore_ofCore hntE hnpE
    have hrEsp : rE.sp = c2Sp := hspE
    have hld := (coreObsIoExec_of_slBlock4S c2_d_00d0 rE imE []
      (coreImemLoaded_of_imemMatchesImage 2 himE)
      (by simp [SLBlock4PreS, c2BDblLdCnt, Mini4PreS, SRegs.get, hrEsp, c2Sp, isLocalWordAddr])).1
    dsimp only [evalSLBlock4S, c2BDblLdCnt, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hld
    have haddrE : rE.sp + BitVec.setWidth 32 (104 : Int64).toBitVec = 0x0fc8#32 := by
      rw [hrEsp]
      exact c2_sp_add_104
    rw [haddrE] at hld
    simp only [show (0x0fc8#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1010 from rfl,
      hcntE] at hld
    refine (hld.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hcEEq.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun cL imL ⟨hcL, himL⟩ => ?_)
    subst hcL himL
    by_cases h1c : cnt = 1
    · refine (branchS_exec c2_b_00d2 { rE with a3 := BitVec.ofNat 32 (cnt - 1) } imL
        (coreImemLoaded_of_imemMatchesImage 2 himE)
        (taken := false) (nextPc := 0x00d4)
        (by simp [evalBrCond, SRegs.get, h1c]) (by decide)).conseq
        (fun _ _ h => h) fun cF imF ⟨hcF, himF⟩ => ?_
      subst hcF himF
      exact ⟨himE, rfl, rfl, by simp [SRegs.toCore, h1c], hrEsp,
        hshE, hcntE, h09E, h11E⟩
    · have hne0 : BitVec.ofNat 32 (cnt - 1) ≠ 0#32 := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat] at this
        omega
      refine (branchS_exec c2_b_00d2 { rE with a3 := BitVec.ofNat 32 (cnt - 1) } imL
        (coreImemLoaded_of_imemMatchesImage 2 himE)
        (taken := true) (nextPc := 0x00a6)
        (by simp [evalBrCond, SRegs.get, hne0]) (by decide)).conseq
        (fun _ _ h => h) fun cF imF ⟨hcF, himF⟩ => ?_
      subst hcF himF
      exact ⟨himE, rfl, rfl, by simp [SRegs.toCore, h1c], hrEsp,
        hshE, hcntE, h09E, h11E⟩
  -- 9. 0x00c2: beqz a3, 0x00ce (split on cnt = 1 vs cnt > 1)
  by_cases h1c : cnt = 1
  · subst h1c
    simp only [decide_true, ↓reduceIte, List.nil_append]
    refine (branchS_exec c2_b_00c2 { r₉ with a3 := BitVec.ofNat 32 (1 - 1) } imW
      (coreImemLoaded_of_imemMatchesImage 2 himW)
      (taken := true) (nextPc := 0x00ce) (by simp [evalBrCond, SRegs.get]) (by decide)).trans
      (coreObsIoExec_pointwise fun cT imT ⟨hcT, himT⟩ => ?_)
    subst hcT
    rw [himT]
    have h := hTail ({ r₉ with a3 := BitVec.ofNat 32 (1 - 1) }.toCore 0x00ce#32)
      imW himW rfl rfl rfl (by exact hr9sp) hshW hcntWW h1009W h1011W
    simp only [↓reduceIte] at h
    exact h
  · simp only [h1c, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    have hne0 : BitVec.ofNat 32 (cnt - 1) ≠ 0#32 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    refine (branchS_exec c2_b_00c2 { r₉ with a3 := BitVec.ofNat 32 (cnt - 1) } imW
      (coreImemLoaded_of_imemMatchesImage 2 himW)
      (taken := false) (nextPc := 0x00c4) (by simp [evalBrCond, SRegs.get, hne0]) (by decide)).trans
      (coreObsIoExec_pointwise fun cB imB ⟨hcB, himB⟩ => ?_)
    subst hcB himB
    have hli := (coreObsIoExec_of_slBlock4S c2_d_00c4
      { r₉ with
        a3 :=
        BitVec.ofNat 32 (cnt - 1) } imW []
      (coreImemLoaded_of_imemMatchesImage 2 himW) (by simp [SLBlock4PreS, c2BDblEvY4, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c2BDblEvY4, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
      SRegs.set] at hli
    refine hli.trans (coreObsIoExec_pointwise fun cC imC ⟨hcC, himC⟩ => ?_)
    subst hcC himC
    refine (c2_call_evWait c2_j_00c8 (by decide) (by decide) 32#32 b
      (by rcases fin3_cases b with rfl | rfl | rfl <;> decide)
      himW rfl rfl rfl (by exact hr9sp) (by simp [SRegs.toCore, BioRegs.get]) hshW).trans
      (coreObsIoExec_pointwise fun cD imD ⟨himDEq, himD, hntD, hnpD, hpcD, hspD⟩ => ?_)
    subst himDEq
    have hm2 := c2_call_m2h c2_j_00ca (by decide) (by decide) s.aPreA s.aPreT
      himD hntD hnpD hpcD hspD
    refine hm2.trans (coreObsIoExec_pointwise fun cE imE ⟨himE, hntE, hnpE, hpcE, hspE, hagE⟩ => ?_)
    have h := hTail cE imE himE hntE hnpE hpcE hspE
      ((hagE 1008 (by decide) (.inr (by decide))).trans hshW)
      ((hagE 1010 (by decide) (.inr (by decide))).trans hcntWW)
      ((hagE 1009 (by decide) (.inr (by decide))).trans h1009W)
      ((hagE 1011 (by decide) (.inr (by decide))).trans h1011W)
    simp only [h1c, ↓reduceIte] at h ⊢
    exact h

theorem c2_do_dbl_n_exec (b : Fin 3) (pA pT : Nat) (steps : List Ecdh4DblStep)
    (hlen1 : 1 ≤ steps.length) (hlenLe : steps.length ≤ 4)
    (hsteps : ∀ s ∈ steps, s.zNew < 2 ^ 256 ∧ s.zsqNew = ecdh4Sqr s.zNew)
    {c₀ : BioCoreState} {im₀ : Imem} {ra : BitVec 32}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x009c#32) (hsp : c₀.regs.get .sp = c2Sp)
    (ha0 : c₀.regs.get .a0 = BitVec.ofNat 32 steps.length)
    (hra : c₀.regs.get .ra = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 2 (c2DblNTrace b pA pT steps)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) =
          BitVec.ofNat 32 (bankSh ⟨(b.val + 1 + steps.length) % 3, Nat.mod_lt _ (by decide)⟩) ∧
        im'.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009)) := by
  unfold c2DblNTrace
  simp only [List.cons_append, List.nil_append]
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0x009c#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr0sp : r₀.sp = c2Sp := hsp
  have hr0ra : r₀.ra = ra := hra
  have hr0a0 : r₀.a0 = BitVec.ofNat 32 steps.length := ha0
  have hpro := (coreObsIoExec_of_slBlock4S c2_d_009c r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 2 him)
    (by
      simp [SLBlock4PreS, c2BDblPro, Mini4PreS, execMini4S, SRegs.get, hr0sp, c2Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BDblPro, execMini4S, slBlockEndPc, SRegs.get] at hpro
  have had1 : r₀.sp + BitVec.setWidth 32 (108 : Int64).toBitVec = 0x0fcc#32 := hr0sp ▸ c2_sp_add_108
  have had2 : r₀.sp + BitVec.setWidth 32 (104 : Int64).toBitVec = 0x0fc8#32 := hr0sp ▸ c2_sp_add_104
  rw [had1, had2] at hpro
  simp only [show (0x0fcc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1011 from rfl,
    show (0x0fc8#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1010 from rfl,
    hr0ra, hr0a0] at hpro
  refine (hpro.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  let imA := im₀.writeWord (BitVec.ofNat 10 1011) ra
  let imB := imA.writeWord (BitVec.ofNat 10 1010) (BitVec.ofNat 32 steps.length)
  have hagA := c2_writeWord_agree im₀ 1011 ra (by decide)
  have hagB := c2_writeWord_agree imA 1010 (BitVec.ofNat 32 steps.length) (by decide)
  have himB : ImemMatchesImage imB (imgOfCore 2) :=
    c2_imem_preserve (c2_imem_preserve him hagA (by decide)) hagB (by decide)
  have hshB : imB.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hagB 1008 (by decide) (.inl (by decide))).trans
      ((hagA 1008 (by decide) (.inl (by decide))).trans hsh)
  have hcntB : imB.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 steps.length :=
    WordMem.readWord_writeWord_same ..
  have h09B : imB.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hagB 1009 (by decide) (.inl (by decide))).trans (hagA 1009 (by decide) (.inl (by decide)))
  have h11B : imB.readWord (BitVec.ofNat 10 1011) = ra :=
    (hagB 1011 (by decide) (.inr (by decide))).trans (WordMem.readWord_writeWord_same ..)
  refine (c2_call_m2h c2_j_00a0 (by decide) (by decide) pA pT himB rfl rfl rfl
    (by exact hr0sp)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hag2⟩ => ?_)
  have hev0 := c2_call_evAdv c2_j_00a4 (by decide) (by decide) b him2 hnt2 hnp2 hpc2 hsp2
    ((hag2 1008 (by decide) (.inr (by decide))).trans hshB)
  refine hev0.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3,
    hag3⟩ => ?_)
  have hcnt3 : im₃.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 steps.length :=
    (hag3 1010 (by decide) (.inr (by decide))).trans
      ((hag2 1010 (by decide) (.inr (by decide))).trans hcntB)
  have h09_3 : im₃.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag3 1009 (by decide) (.inr (by decide))).trans
      ((hag2 1009 (by decide) (.inr (by decide))).trans h09B)
  have h11_3 : im₃.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag3 1011 (by decide) (.inr (by decide))).trans
      ((hag2 1011 (by decide) (.inr (by decide))).trans h11B)
  -- Loop induction over steps
  have hLoop : ∀ (ss : List Ecdh4DblStep) (bk : Fin 3) (cL : BioCoreState) (imL : Imem),
      1 ≤ ss.length → ss.length ≤ 4 →
      (∀ s ∈ ss, s.zNew < 2 ^ 256 ∧ s.zsqNew = ecdh4Sqr s.zNew) →
      ImemMatchesImage imL (imgOfCore 2) → cL.trapped = false → cL.pendingWb = none →
      cL.pc = 0x00a6#32 → cL.regs.get .sp = c2Sp →
      imL.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh bk) →
      imL.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 ss.length →
      CoreObsIoExec 2 (c2DblLoopTrace bk ss)
        (fun c im => c = cL ∧ im = imL)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x00d4#32 ∧ c'.regs.get .sp = c2Sp ∧
          im'.readWord (BitVec.ofNat 10 1008) =
            BitVec.ofNat 32 (bankSh ⟨(bk.val + ss.length) % 3, Nat.mod_lt _ (by decide)⟩) ∧
          im'.readWord (BitVec.ofNat 10 1009) = imL.readWord (BitVec.ofNat 10 1009) ∧
          im'.readWord (BitVec.ofNat 10 1011) = imL.readWord (BitVec.ofNat 10 1011)) := by
    intro ss
    induction ss with
    | nil => intro _ _ _ h1; simp at h1
    | cons s rest ih =>
      intro bk cL imL _ hle hss himL hntL hnpL hpcL hspL hshL hcntL
      have hs := hss s (List.mem_cons_self ..)
      cases rest with
      | nil =>
        have hit := c2_dbl_iter_exec bk s 1 (by decide) (by decide) hs.1 hs.2
          himL hntL hnpL hpcL hspL hshL hcntL
        refine hit.conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', _, h09',
          h11'⟩ => ?_
        have hbk : nextBank3 bk = ⟨(bk.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := rfl
        rw [hbk] at hsh'
        exact ⟨him', hnt', hnp', by simpa using hpc', hsp', hsh', h09', h11'⟩
      | cons s2 r2 =>
        have hne1 : (s :: s2 :: r2).length ≠ 1 := by simp
        have hit := c2_dbl_iter_exec bk s (s :: s2 :: r2).length (by simp) hle hs.1 hs.2
          himL hntL hnpL hpcL hspL hshL hcntL
        simp only [c2DblLoopTrace, hne1, decide_false, ↓reduceIte] at hit ⊢
        refine hit.trans (coreObsIoExec_pointwise fun cM imM ⟨himM, hntM, hnpM, hpcM, hspM, hshM,
          hcntM, h09M, h11M⟩ => ?_)
        have hcntM' : imM.readWord (BitVec.ofNat 10 1010) = BitVec.ofNat 32 (s2 :: r2).length := by
          simpa using hcntM
        have hrec := ih (nextBank3 bk) cM imM (by simp) (by simp at hle ⊢; omega)
          (fun x hx => hss x (List.mem_cons_of_mem _ hx))
          himM hntM hnpM hpcM hspM hshM hcntM'
        refine hrec.conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', h09',
          h11'⟩ => ?_
        have hbkEq : (⟨((nextBank3 bk).val + (s2 :: r2).length) % 3,
          Nat.mod_lt _ (by decide)⟩ : Fin 3) =
            ⟨(bk.val + (s :: s2 :: r2).length) % 3, Nat.mod_lt _ (by decide)⟩ := by
          apply Fin.ext
          change ((bk.val + 1) % 3 + (r2.length + 1)) % 3 = (bk.val + (r2.length + 1 + 1)) % 3
          rw [Nat.add_mod ((bk.val + 1) % 3), Nat.mod_mod, ← Nat.add_mod,
            show bk.val + 1 + (r2.length + 1) = bk.val + (r2.length + 1 + 1) by omega]
        rw [hbkEq] at hsh'
        exact ⟨him', hnt', hnp', hpc', hsp', hsh', h09'.trans h09M, h11'.trans h11M⟩
  have hL := hLoop steps
    (nextBank3 b) c₃ im₃ hlen1 hlenLe hsteps him3 hnt3 hnp3 hpc3 hsp3 hsh3 hcnt3
  refine hL.trans (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, h09_4,
    h11_4⟩ => ?_)
  have hbkEnd : (⟨((nextBank3 b).val + steps.length) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
      ⟨(b.val + 1 + steps.length) % 3, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    change ((b.val + 1) % 3 + steps.length) % 3 = (b.val + 1 + steps.length) % 3
    rw [Nat.add_mod ((b.val + 1) % 3), Nat.mod_mod, ← Nat.add_mod]
  rw [hbkEnd] at hsh4
  let r₄ := SRegs.ofCore c₄
  have hc4Eq : r₄.toCore 0x00d4#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hr4sp : r₄.sp = c2Sp := hsp4
  have hepi := (coreObsIoExec_of_slBlock4S c2_d_00d4 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 2 him4)
    (by simp [SLBlock4PreS, c2BDblEpi, Mini4PreS, SRegs.get, hr4sp, c2Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c2BDblEpi, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hepi
  have had4 : r₄.sp + BitVec.setWidth 32 (108 : Int64).toBitVec = 0x0fcc#32 := hr4sp ▸ c2_sp_add_108
  rw [had4] at hepi
  simp only [show (0x0fcc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1011 from rfl,
    h11_4.trans h11_3] at hepi
  refine (hepi.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (retS_exec c2_r_00d6 _ im₅ (coreImemLoaded_of_imemMatchesImage 2 him4)).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨him4, rfl, rfl, hraEv, hr4sp, hsh4, h09_4.trans h09_3⟩

theorem c2_do_madd_exec (b : Fin 3) (m : Ecdh4Madd)
    (hz3Lt : m.z3 < 2 ^ 256) (hzsqEq : m.zsqOut = ecdh4Sqr m.z3)
    {c₀ : BioCoreState} {im₀ : Imem} {ra : BitVec 32}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x00d8#32) (hsp : c₀.regs.get .sp = c2Sp)
    (hra : c₀.regs.get .ra = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 2 (c2MaddTrace b m)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009)) := by
  unfold c2MaddTrace
  simp only [List.cons_append, List.nil_append]
  let b1 := nextBank3 b
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0x00d8#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr0sp : r₀.sp = c2Sp := hsp
  have hr0ra : r₀.ra = ra := hra
  have hpro := (coreObsIoExec_of_slBlock4S c2_d_00d8 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 2 him)
    (by
      simp [SLBlock4PreS, c2BMaddPro, Mini4PreS, SRegs.get, hr0sp, c2Sp, isCoreStackAddr,
        coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BMaddPro, execMini4S, slBlockEndPc, SRegs.get] at hpro
  have had0 : r₀.sp + BitVec.setWidth 32 (108 : Int64).toBitVec = 0x0fcc#32 := hr0sp ▸ c2_sp_add_108
  rw [had0] at hpro
  simp only [show (0x0fcc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1011 from rfl,
    hr0ra] at hpro
  refine (hpro.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  let imA := im₀.writeWord (BitVec.ofNat 10 1011) ra
  have hagA := c2_writeWord_agree im₀ 1011 ra (by decide)
  have himA : ImemMatchesImage imA (imgOfCore 2) := c2_imem_preserve him hagA (by decide)
  have hshA : imA.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hagA 1008 (by decide) (.inl (by decide))).trans hsh
  have h09A : imA.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    hagA 1009 (by decide) (.inl (by decide))
  have h11A : imA.readWord (BitVec.ofNat 10 1011) = ra := WordMem.readWord_writeWord_same ..
  -- 0x00da: mul2_helper (z, zsq)
  refine (c2_call_m2h c2_j_00da (by decide) (by decide) m.accIn.z m.accIn.zsq
    himA rfl rfl rfl (by exact hr0sp)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hag2⟩ => ?_)
  have hsh2 : im₂.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag2 1008 (by decide) (.inr (by decide))).trans hshA
  have h09_2 : im₂.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag2 1009 (by decide) (.inr (by decide))).trans h09A
  have h11_2 : im₂.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag2 1011 (by decide) (.inr (by decide))).trans h11A
  -- 0x00de: li a3, 8; 0x00e0: ev_wait (8 <<< bankSh b)
  let r₂ := SRegs.ofCore c₂
  have hc2Eq : r₂.toCore 0x00de#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hr2sp : r₂.sp = c2Sp := hsp2
  have h3 := (coreObsIoExec_of_slBlock4S c2_d_00de r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 2 him2) (by simp [SLBlock4PreS, c2BMaddEvC1, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BMaddEvC1, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
    SRegs.set] at h3
  refine (h3.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc2Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (c2_call_evWait c2_j_00e0 (by decide) (by decide) 8#32 b
    (by rcases fin3_cases b with rfl | rfl | rfl <;> decide)
    him2 rfl rfl rfl (by exact hr2sp) (by simp [SRegs.toCore, BioRegs.get]) hsh2).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  subst him4Eq
  -- 0x00e2: mul2_helper (h2, z)
  have hm2 := c2_call_m2h c2_j_00e2 (by decide) (by decide) m.h2 m.accIn.z him4 hnt4 hnp4 hpc4 hsp4
  refine hm2.trans (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hag5⟩ => ?_)
  have hsh5 : im₅.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag5 1008 (by decide) (.inr (by decide))).trans hsh2
  have h09_5 : im₅.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag5 1009 (by decide) (.inr (by decide))).trans h09_2
  have h11_5 : im₅.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag5 1011 (by decide) (.inr (by decide))).trans h11_2
  -- 0x00e6: mv a0, sp; 0x00e8: pop8_f3 (c2P0, z3)
  let r₅ := SRegs.ofCore c₅
  have hc5Eq : r₅.toCore 0x00e6#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hr5sp : r₅.sp = c2Sp := hsp5
  have h6 := (coreObsIoExec_of_slBlock4S c2_d_00e6 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him5) (by simp [SLBlock4PreS, c2BMaddPopA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BMaddPopA, execMini4S, slBlockEndPc, evalBinOp4, SRegs.get,
    SRegs.set] at h6
  refine (h6.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6 him6
  refine (c2_call_pop8 c2_pop8_f3_cert c2_j_00e8 (by decide) (by decide)
    (ptr := c2P0) (ws := w8OfNat m.z3) him5 rfl rfl rfl (by exact hr5sp)
    (by simp [SRegs.toCore, BioRegs.get, hr5sp, c2Sp, c2P0])
    (by simp [w8OfNat, ecdh4NatToWords32_length]) c2_stack_p0 (by decide)).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7, hnt7, hnp7, hpc7, hsp7, hrw7, hag7⟩ => ?_)
  have hsh7 : im₇.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag7 1008 (by decide) (.inr (by decide))).trans hsh5
  have h09_7 : im₇.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag7 1009 (by decide) (.inr (by decide))).trans h09_5
  have h11_7 : im₇.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag7 1011 (by decide) (.inr (by decide))).trans h11_5
  -- 0x00ea..0x00ee: fe_sqr (c2P1, c2P0)
  let r₇ := SRegs.ofCore c₇
  have hc7Eq : r₇.toCore 0x00ea#32 = c₇ := by rw [← hpc7]; exact SRegs.toCore_ofCore hnt7 hnp7
  have hr7sp : r₇.sp = c2Sp := hsp7
  have h8 := (coreObsIoExec_of_slBlock4S c2_d_00ea r₇ im₇ []
    (coreImemLoaded_of_imemMatchesImage 2 him7) (by simp [SLBlock4PreS, c2BMaddSqrA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BMaddSqrA, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at h8
  refine (h8.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc7Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8 him8
  refine (c2_call_feSqr c2_j_00ee (by decide) (by decide) him7 rfl rfl rfl (by exact hr7sp)
    (by simp [SRegs.toCore, BioRegs.get, hr7sp, c2Sp, c2P1])
    (by simp [SRegs.toCore, BioRegs.get, hr7sp, c2Sp, c2P0])).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, hval9, hag9⟩ => ?_)
  have hzsqW : imemReadWords im₉ c2P1 8 = w8OfNat m.zsqOut := by
    rw [imemReadWords_eq_w8OfNat, hval9, c2_readFe8_of_readWords hrw7 hz3Lt, ← hzsqEq]
  have hsh9 : im₉.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag9 1008 (by decide) (.inr (by decide)) (.inr (by decide))).trans hsh7
  have h09_9 : im₉.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag9 1009 (by decide) (.inr (by decide)) (.inr (by decide))).trans h09_7
  have h11_9 : im₉.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag9 1011 (by decide) (.inr (by decide)) (.inr (by decide))).trans h11_7
  -- 0x00f0..0x00f2: push8_f2 (c2P1, zsqOut); 0x00f4: ev_adv_wait_a b -> b1
  let r₉ := SRegs.ofCore c₉
  have hc9Eq : r₉.toCore 0x00f0#32 = c₉ := by rw [← hpc9]; exact SRegs.toCore_ofCore hnt9 hnp9
  have hr9sp : r₉.sp = c2Sp := hsp9
  have h10 := (coreObsIoExec_of_slBlock4S c2_d_00f0 r₉ im₉ []
    (coreImemLoaded_of_imemMatchesImage 2 him9) (by simp [SLBlock4PreS, c2BMaddPushA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BMaddPushA, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
    SRegs.set] at h10
  refine (h10.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc9Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨hc10, him10⟩ => ?_)
  subst hc10 him10
  refine (c2_call_push8 c2_push8_f2_cert c2_j_00f2 (by decide) (by decide)
    (ptr := c2P1) (ws := w8OfNat m.zsqOut) him9 rfl rfl rfl (by exact hr9sp)
    (by simp [SRegs.toCore, BioRegs.get, hr9sp, c2Sp, c2P1]) hzsqW c2_local_p1).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨him11Eq, him11, hnt11, hnp11, hpc11, hsp11⟩ => ?_)
  subst him11Eq
  have h12 := c2_call_evAdv c2_j_00f4 (by decide) (by decide) b him11 hnt11 hnp11 hpc11 hsp11 hsh9
  refine h12.trans (coreObsIoExec_pointwise fun c₁₂ im₁₂ ⟨him12, hnt12, hnp12, hpc12, hsp12, hsh12,
    hag12⟩ => ?_)
  have h09_12 : im₁₂.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag12 1009 (by decide) (.inr (by decide))).trans h09_9
  have h11_12 : im₁₂.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag12 1011 (by decide) (.inr (by decide))).trans h11_9
  -- 0x00f6: mul2_helper (x, iVal); 0x00fa..0x00fc: ev_wait (8 <<< bankSh b1)
  have hm3 := c2_call_m2h c2_j_00f6 (by decide) (by decide) m.accIn.x m.iVal
    him12 hnt12 hnp12 hpc12 hsp12
  refine hm3.trans (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨him13, hnt13, hnp13, hpc13, hsp13,
    hag13⟩ => ?_)
  have hsh13 : im₁₃.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b1) :=
    (hag13 1008 (by decide) (.inr (by decide))).trans hsh12
  have h09_13 : im₁₃.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag13 1009 (by decide) (.inr (by decide))).trans h09_12
  have h11_13 : im₁₃.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag13 1011 (by decide) (.inr (by decide))).trans h11_12
  let r₁₃ := SRegs.ofCore c₁₃
  have hc13Eq : r₁₃.toCore 0x00fa#32 = c₁₃ := by rw [← hpc13]; exact SRegs.toCore_ofCore hnt13 hnp13
  have hr13sp : r₁₃.sp = c2Sp := hsp13
  have h14 := (coreObsIoExec_of_slBlock4S c2_d_00fa r₁₃ im₁₃ []
    (coreImemLoaded_of_imemMatchesImage 2 him13) (by simp [SLBlock4PreS, c2BMaddEvC2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BMaddEvC2, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
    SRegs.set] at h14
  refine (h14.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc13Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ ⟨hc14, him14⟩ => ?_)
  subst hc14 him14
  refine (c2_call_evWait c2_j_00fc (by decide) (by decide) 8#32 b1
    (by dsimp only [b1]; rcases fin3_cases b with rfl | rfl | rfl <;> decide)
    him13 rfl rfl rfl (by exact hr13sp) (by simp [SRegs.toCore, BioRegs.get]) hsh13).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ ⟨rfl, him15, hnt15, hnp15, hpc15, hsp15⟩ => ?_)
  -- 0x00fe: mul2_helper (jVal, y); 0x0102: ev_adv_wait_a b1 -> next2Bank3 b
  have hm4 := c2_call_m2h c2_j_00fe (by decide) (by decide) m.jVal m.accIn.y
    him15 hnt15 hnp15 hpc15 hsp15
  refine hm4.trans (coreObsIoExec_pointwise fun c₁₆ im₁₆ ⟨him16, hnt16, hnp16, hpc16, hsp16,
    hag16⟩ => ?_)
  have hsh16 : im₁₆.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b1) :=
    (hag16 1008 (by decide) (.inr (by decide))).trans hsh13
  have h09_16 : im₁₆.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag16 1009 (by decide) (.inr (by decide))).trans h09_13
  have h11_16 : im₁₆.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag16 1011 (by decide) (.inr (by decide))).trans h11_13
  have h17 := c2_call_evAdv c2_j_0102 (by decide) (by decide) b1 him16 hnt16 hnp16 hpc16 hsp16 hsh16
  refine h17.trans (coreObsIoExec_pointwise fun c₁₇ im₁₇ ⟨him17, hnt17, hnp17, hpc17, hsp17, hsh17,
    hag17⟩ => ?_)
  have hnb2 : nextBank3 b1 = next2Bank3 b := by
    dsimp only [b1]
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  rw [hnb2] at hsh17
  have h09_17 : im₁₇.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag17 1009 (by decide) (.inr (by decide))).trans h09_16
  have h11_17 : im₁₇.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag17 1011 (by decide) (.inr (by decide))).trans h11_16
  -- 0x0104: lw ra, 0x6c(sp); 0x0106: ret
  let r₁₇ := SRegs.ofCore c₁₇
  have hc17Eq : r₁₇.toCore 0x0104#32 = c₁₇ := by rw [← hpc17]; exact SRegs.toCore_ofCore hnt17 hnp17
  have hr17sp : r₁₇.sp = c2Sp := hsp17
  have hepi := (coreObsIoExec_of_slBlock4S c2_d_0104 r₁₇ im₁₇ []
    (coreImemLoaded_of_imemMatchesImage 2 him17)
    (by simp [SLBlock4PreS, c2BMaddEpi, Mini4PreS, SRegs.get, hr17sp, c2Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c2BMaddEpi, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hepi
  have had17 : r₁₇.sp + BitVec.setWidth 32 (108 : Int64).toBitVec = 0x0fcc#32 :=
    hr17sp ▸ c2_sp_add_108
  rw [had17] at hepi
  simp only [show (0x0fcc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1011 from rfl,
    h11_17] at hepi
  refine (hepi.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc17Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₈ im₁₈ ⟨hc18, him18⟩ => ?_)
  subst hc18 him18
  refine (retS_exec c2_r_0106 _ im₁₈ (coreImemLoaded_of_imemMatchesImage 2 him17)).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨him17, rfl, rfl, hraEv, hr17sp, hsh17, h09_17⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
