/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519StrausBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveClosed
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyMath

/-!
# Phase-2B Tier 3C: `VerifyingKey::verify_raw` Straus Multi-Scalar Multiplication & Compress Proof
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519StrausProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proofs directly over `Boot0Steps` on `bao1x-boot0.img`:

1. `bao1xBoot0_verify_raw_compress_epilogue_correct` (`0x6001_3688..0x6001_3802`, **100% ZERO
   ASSUMPTIONS**, re-exported from `Boot0Ed25519StrausBase`).
2. `bao1xBoot0_straus_loop_correct` (`0x6001_34ea..0x6001_3688`): full inductive proof of the
   Straus width-5 NAF double-scalar-multiplication loop from any `i0 < 256` down to `0`,
   discharging ALL 4 bounds-check panic edges (`0x6001_353e`, `0x6001_358e`, `0x6001_35f2`,
   `0x6001_3642` → `0x6001_3804 → 0x6000_ddec`) via `naf5_dispatch_spec` and proving exact
   equivalence to `strausLoopSpec`.
3. `bao1xBoot0_verify_raw_straus_compress_correct` (`0x6001_3490..0x6001_3802`): end-to-end
   composition of identity init (`memset` + `memcpy` `.rodata ONE`), Straus loop, and
   zero-assumption `bao1xBoot0_verify_raw_compress_epilogue_correct`, outputting the exact
   32-byte RFC 8032 canonical encoding `edPointEncode (projAsExt (strausLoopSpec ...))` to `pOut32`,
4. `bao1xBoot0_verify_raw_straus_compress_zeroAssump`: **100% ZERO-ASSUMPTION** closure of
   `bao1xBoot0_verify_raw_straus_compress_correct` (instantiating `StrausLoopContracts` from
   `curveBaseContracts_concrete` + `bao1xBoot0_completedPoint_as_{projective,extended}_gen`),
   further bridging `strausLoopSpec` via `Boot0Ed25519VerifyMath` to prove the 32 bytes written
   to `pOut32` equal `edPointEncode (edPointAdd (edZMul (nafSum aNaf) A) (edZMul (nafSum bNaf) B))`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Loop Representation Invariants & Verified Machine-Code Traces -/

/-- Projective point representation invariant (up to `-1` projective scale) in `verify_raw`. -/
@[expose] def ProjRep (qxW qyW qzW : Nat → BitVec 32) (Q : ExtPoint) (neg : Bool) : Prop :=
  let s : Nat := if neg then p25519 - 1 else 1
  feVal qxW % p25519 = feMul s Q.X ∧
  feVal qyW % p25519 = feMul s Q.Y ∧
  feVal qzW % p25519 = feMul s Q.Z ∧
  Fe2625Bnd (2 ^ 26) qxW ∧ Fe2625Bnd (2 ^ 26) qyW ∧ Fe2625Bnd (2 ^ 26) qzW

/-- Completed point representation invariant (up to `-1` projective scale) in `verify_raw`. -/
@[expose] def CompletedRep (rxW ryW rzW rtW : Nat → BitVec 32) (P : ExtPoint) (neg : Bool) :
    Prop :=
  let s : Nat := if neg then p25519 - 1 else 1
  feMul (feVal rxW) (feVal rtW) = feMul s P.X ∧
  feMul (feVal ryW) (feVal rzW) = feMul s P.Y ∧
  feMul (feVal rzW) (feVal rtW) = feMul s P.Z ∧
  feMul (feVal rxW) (feVal ryW) = feMul s P.T ∧
  CompletedWideBounds rxW ryW rzW rtW

private theorem feMul_one_eq_mod (a : Nat) : feMul 1 a = a % p25519 := by
  unfold feMul; rw [Nat.one_mul]

private theorem projRep_double_eq {qxW qyW qzW : Nat → BitVec 32} {Q : ExtPoint} {neg : Bool}
    (h : ProjRep qxW qyW qzW Q neg) :
    edPointDouble ⟨feVal qxW, feVal qyW, feVal qzW, 0⟩ = edPointDouble Q := by
  rcases h with ⟨hX, hY, hZ, _, _, _⟩
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, feMul_one_eq_mod] at hX hY hZ
    exact edPointDouble_mod_congr _ _ hX hY hZ
  · simp only [↓reduceIte] at hX hY hZ
    exact edPointDouble_scale_pm1 Q _ hX hY hZ

private theorem projRep_projAsExt_eq {qxW qyW qzW : Nat → BitVec 32} {Q : ExtPoint} {neg : Bool}
    (h : ProjRep qxW qyW qzW Q neg) :
    projAsExt ⟨feVal qxW, feVal qyW, feVal qzW, 0⟩ = projAsExt Q := by
  rcases h with ⟨hX, hY, hZ, _, _, _⟩
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, feMul_one_eq_mod] at hX hY hZ
    exact projAsExt_mod_congr _ _ hX hY hZ
  · simp only [↓reduceIte] at hX hY hZ
    exact projAsExt_scale_pm1 _ Q hX hY hZ

private theorem add_of_scale {exW eyW ezW etW : Nat → BitVec 32} {P Q : ExtPoint} {neg : Bool}
    (hX : feVal exW % p25519 = feMul (if neg then p25519 - 1 else 1) P.X)
    (hY : feVal eyW % p25519 = feMul (if neg then p25519 - 1 else 1) P.Y)
    (hZ : feVal ezW % p25519 = feMul (if neg then p25519 - 1 else 1) P.Z)
    (hT : feVal etW % p25519 = feMul (if neg then p25519 - 1 else 1) P.T) :
    edPointAdd ⟨feVal exW, feVal eyW, feVal ezW, feVal etW⟩ Q = edPointAdd P Q := by
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, feMul_one_eq_mod] at hX hY hZ hT
    exact edPointAdd_mod_left _ _ _ hX hY hZ hT
  · simp only [↓reduceIte] at hX hY hZ hT
    exact edPointAdd_scale_pm1_left P _ Q hX hY hZ hT

private theorem sub_of_scale {exW eyW ezW etW : Nat → BitVec 32} {P Q : ExtPoint} {neg : Bool}
    (hX : feVal exW % p25519 = feMul (if neg then p25519 - 1 else 1) P.X)
    (hY : feVal eyW % p25519 = feMul (if neg then p25519 - 1 else 1) P.Y)
    (hZ : feVal ezW % p25519 = feMul (if neg then p25519 - 1 else 1) P.Z)
    (hT : feVal etW % p25519 = feMul (if neg then p25519 - 1 else 1) P.T) :
    edPointSub ⟨feVal exW, feVal eyW, feVal ezW, feVal etW⟩ Q = edPointSub P Q := by
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, feMul_one_eq_mod] at hX hY hZ hT
    exact edPointSub_mod_left _ _ _ hX hY hZ hT
  · simp only [↓reduceIte] at hX hY hZ hT
    exact edPointSub_scale_pm1_left _ P Q hX hY hZ hT

private def roOneW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_FE2625_ONE_OFF + 4 * i)

private theorem roOneEq :
    (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep =
      (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_6830#32)) (by decide)

private noncomputable def tr_init_0 : List (BitVec 32 × Nat × Operation) := [
  (0x60013490#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013494#32, 4, .ADDI .a0 .a0 (.int64 1649)),
  (0x60013498#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x6001349c#32, 2, .ADDI .a1 .x0 (.int64 0)),
  (0x6001349e#32, 4, .AUIPC .ra (.int64 0x1)), (0x600134a2#32, 4, .JALR .ra .ra (.int64 (-1698)))
]
private noncomputable def tr_init_1 : List (BitVec 32 × Nat × Operation) := [
  (0x600134a6#32, 4, .ADDI .s3 .sp (.int64 2047)), (0x600134aa#32, 4, .ADDI .s3 .s3 (.int64 1689)),
  (0x600134ae#32, 4, .LUI .s5 (.int64 0x60017)),
  (0x600134b2#32, 4, .ADDI .s5 .s5 (.int64 (-2000))),
  (0x600134b6#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x600134ba#32, 2, .ADD .a0 .x0 .s3),
  (0x600134bc#32, 2, .ADD .a1 .x0 .s5), (0x600134be#32, 4, .AUIPC .ra (.int64 0x1)),
  (0x600134c2#32, 4, .JALR .ra .ra (.int64 (-1738)))
]
private noncomputable def tr_init_2 : List (BitVec 32 × Nat × Operation) := [
  (0x600134c6#32, 4, .ADDI .s4 .sp (.int64 2047)), (0x600134ca#32, 4, .ADDI .s4 .s4 (.int64 1729)),
  (0x600134ce#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x600134d2#32, 2, .ADD .a0 .x0 .s4),
  (0x600134d4#32, 2, .ADD .a1 .x0 .s5), (0x600134d6#32, 4, .AUIPC .ra (.int64 0x1)),
  (0x600134da#32, 4, .JALR .ra .ra (.int64 (-1762)))
]
private noncomputable def tr_init_3 : List (BitVec 32 × Nat × Operation) := [
  (0x600134de#32, 4, .ADDI .s5 .sp (.int64 624)), (0x600134e2#32, 4, .ADDI .s8 .sp (.int64 880)),
  (0x600134e6#32, 2, .ADDI .s9 .x0 (.int64 1)), (0x600134e8#32, 2, .ADDI .s10 .x0 (.int64 16))
]
private noncomputable def tr_lp_dbl : List (BitVec 32 × Nat × Operation) := [
  (0x600134ea#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x600134ee#32, 4, .ADDI .a0 .a0 (.int64 1769)),
  (0x600134f2#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x600134f6#32, 4, .ADDI .a1 .a1 (.int64 1649)),
  (0x600134fa#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600134fe#32, 4, .JALR .ra .ra (.int64 (-1782)))
]
private noncomputable def tr_da_ld : List (BitVec 32 × Nat × Operation) := [
  (0x60013502#32, 4, .ADD .a0 .s5 .s0), (0x60013506#32, 4, .LB .s1 ⟨.a0, (.int64 0)⟩)
]
private noncomputable def tr_da_tag : List (BitVec 32 × Nat × Operation) := [
  (0x6001350a#32, 4, .SLT .a0 .x0 .s1), (0x6001350e#32, 4, .SLTI .a1 .s1 (.int64 0)),
  (0x60013512#32, 2, .SUB .a0 .a0 .a1), (0x60013514#32, 4, .ANDI .a0 .a0 (.int64 255))
]
private noncomputable def tr_da_nz : List (BitVec 32 × Nat × Operation) := [
  (0x6001351a#32, 4, .ANDI .s11 .s1 (.int64 255))
]
private noncomputable def tr_da_pext : List (BitVec 32 × Nat × Operation) := [
  (0x60013522#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013526#32, 4, .ADDI .a0 .a0 (.int64 1929)),
  (0x6001352a#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x6001352e#32, 4, .ADDI .a1 .a1 (.int64 1769)),
  (0x60013532#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60013536#32, 4, .JALR .ra .ra (.int64 (-1480)))
]
private noncomputable def tr_da_psh : List (BitVec 32 × Nat × Operation) := [
  (0x6001353a#32, 4, .SRLI .a0 .s1 1)
]
private noncomputable def tr_da_padd : List (BitVec 32 × Nat × Operation) := [
  (0x60013542#32, 4, .SLLI .a1 .a0 5), (0x60013546#32, 2, .SLLI .a0 .a0 7),
  (0x60013548#32, 2, .ADD .a0 .a0 .a1), (0x6001354a#32, 4, .ADD .a2 .s6 .a0),
  (0x6001354e#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013552#32, 4, .ADDI .a0 .a0 (.int64 1769)),
  (0x60013556#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x6001355a#32, 4, .ADDI .a1 .a1 (.int64 1929)),
  (0x6001355e#32, 4, .AUIPC .ra (.int64 0xffffd)), (0x60013562#32, 4, .JALR .ra .ra (.int64 1734))
]
private noncomputable def tr_da_pjmp : List (BitVec 32 × Nat × Operation) := [
  (0x60013566#32, 2, .JAL .x0 (.int64 80))
]
private noncomputable def tr_da_next : List (BitVec 32 × Nat × Operation) := [
  (0x60013568#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x6001356c#32, 4, .ADDI .a0 .a0 (.int64 1929)),
  (0x60013570#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x60013574#32, 4, .ADDI .a1 .a1 (.int64 1769)),
  (0x60013578#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x6001357c#32, 4, .JALR .ra .ra (.int64 (-1550)))
]
private noncomputable def tr_da_nsh : List (BitVec 32 × Nat × Operation) := [
  (0x60013580#32, 4, .SUB .a0 .x0 .s11), (0x60013584#32, 4, .ANDI .a1 .a0 (.int64 255)),
  (0x60013588#32, 2, .SLLI .a0 .a0 24), (0x6001358a#32, 2, .SRAI .a0 .a0 24),
  (0x6001358c#32, 2, .SRLI .a0 .a0 1)
]
private noncomputable def tr_da_nsub : List (BitVec 32 × Nat × Operation) := [
  (0x60013592#32, 4, .SLLI .a1 .a0 5), (0x60013596#32, 2, .SLLI .a0 .a0 7),
  (0x60013598#32, 2, .ADD .a0 .a0 .a1), (0x6001359a#32, 4, .ADD .a2 .s6 .a0),
  (0x6001359e#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x600135a2#32, 4, .ADDI .a0 .a0 (.int64 1769)),
  (0x600135a6#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x600135aa#32, 4, .ADDI .a1 .a1 (.int64 1929)),
  (0x600135ae#32, 4, .AUIPC .ra (.int64 0xffffe)), (0x600135b2#32, 4, .JALR .ra .ra (.int64 320))
]
private noncomputable def tr_db_ld : List (BitVec 32 × Nat × Operation) := [
  (0x600135b6#32, 4, .ADD .a0 .s8 .s0), (0x600135ba#32, 4, .LB .s1 ⟨.a0, (.int64 0)⟩)
]
private noncomputable def tr_db_tag : List (BitVec 32 × Nat × Operation) := [
  (0x600135be#32, 4, .SLT .a0 .x0 .s1), (0x600135c2#32, 4, .SLTI .a1 .s1 (.int64 0)),
  (0x600135c6#32, 2, .SUB .a0 .a0 .a1), (0x600135c8#32, 4, .ANDI .a0 .a0 (.int64 255))
]
private noncomputable def tr_db_nz : List (BitVec 32 × Nat × Operation) := [
  (0x600135ce#32, 4, .ANDI .s11 .s1 (.int64 255))
]
private noncomputable def tr_db_pext : List (BitVec 32 × Nat × Operation) := [
  (0x600135d6#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x600135da#32, 4, .ADDI .a0 .a0 (.int64 1929)),
  (0x600135de#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x600135e2#32, 4, .ADDI .a1 .a1 (.int64 1769)),
  (0x600135e6#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600135ea#32, 4, .JALR .ra .ra (.int64 (-1660)))
]
private noncomputable def tr_db_psh : List (BitVec 32 × Nat × Operation) := [
  (0x600135ee#32, 4, .SRLI .a0 .s1 1)
]
private noncomputable def tr_db_padd : List (BitVec 32 × Nat × Operation) := [
  (0x600135f6#32, 4, .SLLI .a1 .a0 5), (0x600135fa#32, 2, .SLLI .a0 .a0 7),
  (0x600135fc#32, 2, .ADD .a0 .a0 .a1), (0x600135fe#32, 4, .ADD .a2 .s7 .a0),
  (0x60013602#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013606#32, 4, .ADDI .a0 .a0 (.int64 1769)),
  (0x6001360a#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x6001360e#32, 4, .ADDI .a1 .a1 (.int64 1929)),
  (0x60013612#32, 4, .AUIPC .ra (.int64 0xffffd)), (0x60013616#32, 4, .JALR .ra .ra (.int64 1554))
]
private noncomputable def tr_db_pjmp : List (BitVec 32 × Nat × Operation) := [
  (0x6001361a#32, 2, .JAL .x0 (.int64 80))
]
private noncomputable def tr_db_next : List (BitVec 32 × Nat × Operation) := [
  (0x6001361c#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013620#32, 4, .ADDI .a0 .a0 (.int64 1929)),
  (0x60013624#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x60013628#32, 4, .ADDI .a1 .a1 (.int64 1769)),
  (0x6001362c#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60013630#32, 4, .JALR .ra .ra (.int64 (-1730)))
]
private noncomputable def tr_db_nsh : List (BitVec 32 × Nat × Operation) := [
  (0x60013634#32, 4, .SUB .a0 .x0 .s11), (0x60013638#32, 4, .ANDI .a1 .a0 (.int64 255)),
  (0x6001363c#32, 2, .SLLI .a0 .a0 24), (0x6001363e#32, 2, .SRAI .a0 .a0 24),
  (0x60013640#32, 2, .SRLI .a0 .a0 1)
]
private noncomputable def tr_db_nsub : List (BitVec 32 × Nat × Operation) := [
  (0x60013646#32, 4, .SLLI .a1 .a0 5), (0x6001364a#32, 2, .SLLI .a0 .a0 7),
  (0x6001364c#32, 2, .ADD .a0 .a0 .a1), (0x6001364e#32, 4, .ADD .a2 .s7 .a0),
  (0x60013652#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013656#32, 4, .ADDI .a0 .a0 (.int64 1769)),
  (0x6001365a#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x6001365e#32, 4, .ADDI .a1 .a1 (.int64 1929)),
  (0x60013662#32, 4, .AUIPC .ra (.int64 0xffffe)), (0x60013666#32, 4, .JALR .ra .ra (.int64 140))
]
private noncomputable def tr_lp_proj : List (BitVec 32 × Nat × Operation) := [
  (0x6001366a#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x6001366e#32, 4, .ADDI .a0 .a0 (.int64 1649)),
  (0x60013672#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x60013676#32, 4, .ADDI .a1 .a1 (.int64 1769)),
  (0x6001367a#32, 4, .AUIPC .ra (.int64 0xffffd)), (0x6001367e#32, 4, .JALR .ra .ra (.int64 1854))
]
private noncomputable def tr_lp_dec : List (BitVec 32 × Nat × Operation) := [
  (0x60013684#32, 2, .ADDI .s0 .s0 (.int64 (-1))), (0x60013686#32, 2, .JAL .x0 (.int64 (-412)))
]

private theorem chk_str_traces :
    boot0CheckTrace tr_init_0 ∧ boot0CheckTrace tr_init_1 ∧ boot0CheckTrace tr_init_2 ∧
    boot0CheckTrace tr_init_3 ∧ boot0CheckTrace tr_lp_dbl ∧ boot0CheckTrace tr_da_ld ∧
    boot0CheckTrace tr_da_tag ∧ boot0CheckTrace tr_da_nz ∧ boot0CheckTrace tr_da_pext ∧
    boot0CheckTrace tr_da_psh ∧ boot0CheckTrace tr_da_padd ∧ boot0CheckTrace tr_da_pjmp ∧
    boot0CheckTrace tr_da_next ∧ boot0CheckTrace tr_da_nsh ∧ boot0CheckTrace tr_da_nsub ∧
    boot0CheckTrace tr_db_ld ∧ boot0CheckTrace tr_db_tag ∧ boot0CheckTrace tr_db_nz ∧
    boot0CheckTrace tr_db_pext ∧ boot0CheckTrace tr_db_psh ∧ boot0CheckTrace tr_db_padd ∧
    boot0CheckTrace tr_db_pjmp ∧ boot0CheckTrace tr_db_next ∧ boot0CheckTrace tr_db_nsh ∧
    boot0CheckTrace tr_db_nsub ∧ boot0CheckTrace tr_lp_proj ∧ boot0CheckTrace tr_lp_dec := by
  decide

private theorem chk_str_brs :
    boot0FetchDecode 0x60013518#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 158)⟩) ∧
    boot0FetchDecode 0x6001351e#32 = some (4, ⟨.BNE .a0 .s9 (.int64 74)⟩) ∧
    boot0FetchDecode 0x6001353e#32 = some (4, ⟨.BGEU .s11 .s10 (.int64 710)⟩) ∧
    boot0FetchDecode 0x6001358e#32 = some (4, ⟨.BGEU .a1 .s10 (.int64 630)⟩) ∧
    boot0FetchDecode 0x600135cc#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 158)⟩) ∧
    boot0FetchDecode 0x600135d2#32 = some (4, ⟨.BNE .a0 .s9 (.int64 74)⟩) ∧
    boot0FetchDecode 0x600135f2#32 = some (4, ⟨.BGEU .s11 .s10 (.int64 530)⟩) ∧
    boot0FetchDecode 0x60013642#32 = some (4, ⟨.BGEU .a1 .s10 (.int64 450)⟩) ∧
    boot0FetchDecode 0x60013682#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 6)⟩) := by decide

/-! ## 2. Parametric Byte Load & 3-Way Straus Digit Dispatch (Discharging All 4 Panic Edges) -/

private theorem slot_valid_of_frame' {spF : BitVec 32} (hAl : spF.toNat % 4 = 0)
    (hFit : spF.toNat + 4192 < 2 ^ 32) (off nW : Nat) (hOffAl : off % 4 = 0)
    (hEnd : off + 4 * nW ≤ 4192) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 off) nW w).Valid ∧
    (spF + BitVec.ofNat 32 off).toNat % 4 = 0 ∧
    (spF + BitVec.ofNat 32 off).toNat + 4 * nW < 2 ^ 32 := by
  have hO : (BitVec.ofNat 32 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN : (spF + BitVec.ofNat 32 off).toNat = spF.toNat + off := by
    rw [BitVec.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨by rw [hN]; omega, by rw [hN]; omega⟩, by rw [hN]; omega, by rw [hN]; omega⟩

private theorem withSet_a0_eq {α : Type} (r : CryptoRegsV2) (v : RVal) (f : CryptoRegsV2 → α) :
    r.withSet .a0 v f = f (r.set .a0 v) := by
  rcases r with ⟨⟨_, _, _, _⟩, _⟩; rfl

private theorem withSet_s1_eq {α : Type} (r : CryptoRegsV2) (v : RVal) (f : CryptoRegsV2 → α) :
    r.withSet .s1 v f = f (r.set .s1 v) := by
  rcases r with ⟨⟨_, _, _, _⟩, _⟩; rfl

private theorem opV2_add_a0_ptr_val {pc pcNext pNaf : BitVec 32} {regNaf : Reg} {idx : Nat}
    {r : CryptoRegsV2} {m : CryptoMemV2}
    (hRN : r.get regNaf = .ptr 0 pNaf 0#32) (hS0 : r.get .s0 = .val (BitVec.ofNat 32 idx))
    (hPc : pc + 4#32 = pcNext) :
    cryptoSymOpV2 4 (.ADD .a0 regNaf .s0) ⟨pc, r, m⟩ =
      some ⟨pcNext, r.set .a0 (.ptr 0 pNaf (0#32 + BitVec.ofNat 32 idx)), m⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2; dsimp only
  rw [hRN, hS0]; dsimp only
  rw [withSet_a0_eq, show pc + BitVec.ofNat 32 4 = pcNext from hPc]

private theorem opV2_lb_s1_byte {pc pcNext pNaf : BitVec 32} {idx : Nat} {nafB : Nat → UInt8}
    {r : CryptoRegsV2} (hGa0 : r.get .a0 = .ptr 0 pNaf (0#32 + BitVec.ofNat 32 idx))
    (hIdx : idx < 256) (hPc : pc + 4#32 = pcNext) :
    let m : CryptoMemV2 := ⟨.byte pNaf 256 nafB, .empty, .empty, .empty, .empty, .empty⟩
    cryptoSymOpV2 4 (.LB .s1 ⟨.a0, .int64 0⟩) ⟨pc, r, m⟩ =
      some ⟨pcNext, r.set .s1 (.val ((nafB idx).toBitVec.signExtend 32)), m⟩ := by
  intro m
  have hAluNone : cryptoSymAluV2 4 (.LB .s1 ⟨.a0, .int64 0⟩) ⟨pc, r, m⟩ = none := rfl
  have hMem0 : m.get 0 = some (.byte pNaf 256 nafB) := rfl
  have hEff : (0#32 + BitVec.ofNat 32 idx) + (0 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 idx := by simp
  have hEffN : (BitVec.ofNat 32 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBlt : Nat.blt idx 256 = true := Nat.blt_eq.mpr hIdx
  unfold cryptoSymOpV2; rw [hAluNone]; dsimp only; unfold cryptoSymMemV2; dsimp only
  rw [hGa0]; dsimp only; rw [hMem0]; dsimp only
  rw [hEff, hEffN, hBlt]; simp only [↓reduceIte, withSet_s1_eq]
  rw [show pc + BitVec.ofNat 32 4 = pcNext from hPc]

private theorem stepLoadNafByte_aux {env : MmioEnv 32} {st0 s : MmioState 32}
    {pcAddr pcLb pcNext spF pNaf : BitVec 32} {regNaf : Reg} {idx : Nat}
    {nafB : Nat → UInt8} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (r0 : CryptoRegsV2)
    (hChk : boot0CheckTrace
      [(pcAddr, 4, .ADD .a0 regNaf .s0), (pcLb, 4, .LB .s1 ⟨.a0, .int64 0⟩)])
    (hPc1 : pcAddr + 4#32 = pcLb) (hPc2 : pcLb + 4#32 = pcNext) (hIdx : idx < 256)
    (hVN : (CryptoRegionV2.byte pNaf 256 nafB).Valid)
    (hAt : CurveAt env st0 s pcAddr spF c0 M)
    (hMF : M = (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr)
    (hAg0 : r0.agrees ⟨.byte pNaf 256 nafB, .empty, .empty, .empty, .empty, .empty⟩
      s.mach.data.regs)
    (hG_rn : r0.get regNaf = .ptr 0 pNaf 0#32)
    (hG_s0 : r0.get .s0 = .val (BitVec.ofNat 32 idx)) :
    ∃ s', CurveAt env st0 s' pcNext spF
      { c0 with s1 := (nafB idx).toBitVec.signExtend 32 } M := by
  let rf := s.mach.data.regs
  let m0 : CryptoMemV2 := ⟨.byte pNaf 256 nafB, .empty, .empty, .empty, .empty, .empty⟩
  let r1 := r0.set .a0 (.ptr 0 pNaf (0#32 + BitVec.ofNat 32 idx))
  let r2 := r1.set .s1 (.val ((nafB idx).toBitVec.signExtend 32))
  have hGa0 : r1.get .a0 = .ptr 0 pNaf (0#32 + BitVec.ofNat 32 idx) := by
    dsimp only [r1]; rw [CryptoRegsV2.get_set]; simp
  have hSt1 := opV2_add_a0_ptr_val (m := m0) hG_rn hG_s0 hPc1
  have hSt2 := opV2_lb_s1_byte (nafB := nafB) hGa0 hIdx hPc2
  have hTr : cryptoSymTraceV2
      [(pcAddr, 4, .ADD .a0 regNaf .s0), (pcLb, 4, .LB .s1 ⟨.a0, .int64 0⟩)] ⟨pcAddr, r0, m0⟩ =
      some ⟨pcNext, r2, m0⟩ := by
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte]
    rw [hSt1]; dsimp only
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte]
    rw [hSt2]; rfl
  obtain ⟨s', hB', hL', ⟨hPc', hAg', hM'⟩⟩ := cryptoSymTraceV2_sound env _ hChk
    ⟨hAt.2.2.1, hAg0, cryptoMemV2_mk1_matches hVN (hMF ▸ hAt.2.2.2.2.2)⟩ hTr
  have hGetOther : ∀ reg : Reg, reg ≠ .s1 → reg ≠ .a0 → (r2.get reg).eval = rf.get reg := by
    intro reg hr1 hra
    have h1 : ¬(Reg.s1 = reg ∧ Reg.s1 ≠ .x0) := fun h => hr1 h.1.symm
    have h2 : ¬(Reg.a0 = reg ∧ Reg.a0 ≠ .x0) := fun h => hra h.1.symm
    dsimp only [r2, r1]
    simp only [CryptoRegsV2.get_set, h1, h2, ↓reduceIte]
    exact (hAg0 reg).1.symm
  rcases hAt.1 with ⟨_, hB0⟩
  refine ⟨s', ⟨_, hB0.trans hB'⟩, hL'.trans hAt.2.1, hPc',
    ((hAg' .sp).1.trans (hGetOther .sp (by decide) (by decide))).trans hAt.2.2.2.1, ?_,
    hMF.symm ▸ (cryptoMemV2_mk1_unmatch hM').2⟩
  have hC0 := hAt.2.2.2.2.1
  have hO := fun reg h1 h2 => (hAg' reg).1.trans (hGetOther reg h1 h2)
  apply CurveCal12.ext
  · exact (hO .s0 (by decide) (by decide)).trans (congrArg CurveCal12.s0 hC0)
  · exact (hAg' .s1).1.trans (by dsimp only [r2]; rw [CryptoRegsV2.get_set]; simp; rfl)
  · exact (hO .s2 (by decide) (by decide)).trans (congrArg CurveCal12.s2 hC0)
  · exact (hO .s3 (by decide) (by decide)).trans (congrArg CurveCal12.s3 hC0)
  · exact (hO .s4 (by decide) (by decide)).trans (congrArg CurveCal12.s4 hC0)
  · exact (hO .s5 (by decide) (by decide)).trans (congrArg CurveCal12.s5 hC0)
  · exact (hO .s6 (by decide) (by decide)).trans (congrArg CurveCal12.s6 hC0)
  · exact (hO .s7 (by decide) (by decide)).trans (congrArg CurveCal12.s7 hC0)
  · exact (hO .s8 (by decide) (by decide)).trans (congrArg CurveCal12.s8 hC0)
  · exact (hO .s9 (by decide) (by decide)).trans (congrArg CurveCal12.s9 hC0)
  · exact (hO .s10 (by decide) (by decide)).trans (congrArg CurveCal12.s10 hC0)
  · exact (hO .s11 (by decide) (by decide)).trans (congrArg CurveCal12.s11 hC0)

private theorem stepLoadNafByte {env : MmioEnv 32} {st0 s : MmioState 32}
    {pcAddr pcLb pcNext spF pNaf : BitVec 32} {regNaf : Reg} {idx : Nat}
    {nafB : Nat → UInt8} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (hRN : regNaf = .s5 ∨ regNaf = .s8)
    (hChk : boot0CheckTrace
      [(pcAddr, 4, .ADD .a0 regNaf .s0), (pcLb, 4, .LB .s1 ⟨.a0, .int64 0⟩)])
    (hPc1 : pcAddr + 4#32 = pcLb) (hPc2 : pcLb + 4#32 = pcNext)
    (hIdx : idx < 256) (hS0 : c0.s0 = BitVec.ofNat 32 idx)
    (hPN : (if regNaf == .s5 then c0.s5 else c0.s8) = pNaf)
    (hVN : (CryptoRegionV2.byte pNaf 256 nafB).Valid)
    (hAt : CurveAt env st0 s pcAddr spF c0 M)
    (hMF : M = (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) :
    ∃ s', CurveAt env st0 s' pcNext spF
      { c0 with s1 := (nafB idx).toBitVec.signExtend 32 } M := by
  let rf := s.mach.data.regs
  let r0 := mkCryptoRegsV2 rf [(.s0, .val (BitVec.ofNat 32 idx)), (regNaf, .ptr 0 pNaf 0#32)]
  have hNe : regNaf ≠ .x0 ∧ regNaf ≠ .s0 := by rcases hRN with rfl | rfl <;> decide
  have hAg0 : r0.agrees ⟨.byte pNaf 256 nafB, .empty, .empty, .empty, .empty, .empty⟩ rf := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by dsimp only; decide, (congrArg CurveCal12.s0 hAt.2.2.2.2.1).trans hS0, trivial⟩
    · refine ⟨hNe.1, ?_, rfl⟩
      rcases hRN with rfl | rfl
      · change rf.get .s5 = pNaf + 0#32; rw [BitVec.add_zero]
        exact (congrArg CurveCal12.s5 hAt.2.2.2.2.1).trans hPN
      · change rf.get .s8 = pNaf + 0#32; rw [BitVec.add_zero]
        exact (congrArg CurveCal12.s8 hAt.2.2.2.2.1).trans hPN
  have hG_rn : r0.get regNaf = .ptr 0 pNaf 0#32 := by
    dsimp only [r0, mkCryptoRegsV2]
    have hNeS0 : ¬(Reg.s0 = regNaf ∧ Reg.s0 ≠ .x0) := fun h => hNe.2 h.1.symm
    simp only [CryptoRegsV2.get_set, hNeS0, ↓reduceIte, true_and]
    split
    · rfl
    · exact absurd hNe.1 (by assumption)
  have hG_s0 : r0.get .s0 = .val (BitVec.ofNat 32 idx) := by
    dsimp only [r0, mkCryptoRegsV2]; rw [CryptoRegsV2.get_set]; simp
  exact stepLoadNafByte_aux r0 hChk hPc1 hPc2 hIdx hVN hAt hMF hAg0 hG_rn hG_s0

private theorem sep_tbl_addsub (A B C D E F G H : Mem 32 → Prop) :
    A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ G ⋆ H = A ⋆ B ⋆ C ⋆ E ⋆ (D ⋆ F ⋆ (G ⋆ H)) := by ac_rfl

private theorem sep_tbl_restore (A B C D E F G H : Mem 32 → Prop) :
    A ⋆ B ⋆ C ⋆ E ⋆ (D ⋆ F ⋆ (G ⋆ H)) = A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ G ⋆ H := by ac_rfl

private theorem sep_ext_swap (A B C D E F : Mem 32 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F = A ⋆ C ⋆ B ⋆ (D ⋆ E ⋆ F) := by ac_rfl

private theorem sep_ext_unswap (A B C D E F : Mem 32 → Prop) :
    A ⋆ C ⋆ B ⋆ (D ⋆ E ⋆ F) = A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F := by ac_rfl

/-- Parametric 3-way Straus digit dispatch (`0`, `+`, `-`) reusable for BOTH `aNaf`/`tableA`
(`0x6001_3502..0x6001_35b6`) and `bNaf`/`tableB` (`0x6001_35b6..0x6001_366a`), proving BOTH
bounds-check panic `BGEU` edges are NEVER taken! -/
private theorem straus_digit_dispatch {env : MmioEnv 32} (sc : StrausLoopContracts env)
    {calWords : Nat}
    (hCal : sc.base.memcpyStack + 96 ≤ calWords ∧ sc.base.subStack + 96 ≤ calWords ∧
            320 ≤ calWords ∧ sc.asExtStack ≤ calWords)
    {st0 s : MmioState 32} {spCal pNaf pTbl : BitVec 32} {idx : Nat}
    {cW rxW ryW rzW rtW exW eyW ezW etW tblW : Nat → BitVec 32} {nafB : Nat → UInt8}
    {P T : ExtPoint} {neg : Bool} {c0 : CurveCal12} {fr : Mem 32 → Prop}
    (pc0 pcLb pcTag pcBeq pcNz pcBne pcPExt pcPSh pcPBgeu pcPAdd pcPJmp
     pcNExt pcNSh pcNBgeu pcNSub pcEnd : BitVec 32)
    (regNaf : Reg) (immP immN : Int64)
    (trTag trNz trPExt trPSh trPAdd trPJmp trNExt trNSh trNSub : List (BitVec 32 × Nat × Operation))
    (hRN : regNaf = .s5 ∨ regNaf = .s8)
    (hChkLd : boot0CheckTrace [(pc0, 4, .ADD .a0 regNaf .s0), (pcLb, 4, .LB .s1 ⟨.a0, .int64 0⟩)])
    (hChkTag : boot0CheckTrace trTag) (hChkNz : boot0CheckTrace trNz)
    (hChkPExt : boot0CheckTrace trPExt) (hChkPSh : boot0CheckTrace trPSh)
    (hChkPAdd : boot0CheckTrace trPAdd) (hChkPJmp : boot0CheckTrace trPJmp)
    (hChkNExt : boot0CheckTrace trNExt) (hChkNSh : boot0CheckTrace trNSh)
    (hChkNSub : boot0CheckTrace trNSub)
    (hDecBeq : boot0FetchDecode pcBeq = some (2, ⟨.BEQ .a0 .x0 (.int64 158)⟩))
    (hDecBne : boot0FetchDecode pcBne = some (4, ⟨.BNE .a0 .s9 (.int64 74)⟩))
    (hDecPBgeu : boot0FetchDecode pcPBgeu = some (4, ⟨.BGEU .s11 .s10 (.int64 immP)⟩))
    (hDecNBgeu : boot0FetchDecode pcNBgeu = some (4, ⟨.BGEU .a1 .s10 (.int64 immN)⟩))
    (hPcs : pc0 + 4#32 = pcLb ∧ pcLb + 4#32 = pcTag ∧
      pcBeq + (158 : Int64).toBitVec.setWidth 32 = pcEnd ∧ pcBeq + 2#32 = pcNz ∧
      pcBne + (74 : Int64).toBitVec.setWidth 32 = pcNExt ∧ pcBne + 4#32 = pcPExt ∧
      pcPBgeu + 4#32 = pcPAdd ∧ pcNBgeu + 4#32 = pcNSub ∧
      pcEnd.toNat % 2 = 0 ∧ pcNExt.toNat % 2 = 0 ∧
      (pcPBgeu + immP.toBitVec.setWidth 32).toNat % 2 = 0 ∧
      (pcNBgeu + immN.toBitVec.setWidth 32).toNat % 2 = 0 ∧
      pcPSh.toNat % 2 = 0 ∧ pcPJmp.toNat % 2 = 0 ∧ pcNSh.toNat % 2 = 0)
    (hIdx : idx < 256) (hS0 : c0.s0 = BitVec.ofNat 32 idx)
    (hS9 : c0.s9 = 1#32) (hS10 : c0.s10 = 16#32)
    (hPN : (if regNaf == .s5 then c0.s5 else c0.s8) = pNaf)
    (hDig : naf5ValidDigit (nafB idx))
    (hTbl : ∀ j < 8, NafTable5EntryOk T tblW j)
    (hVC : WordNoWrap spCal calWords)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hVN : (CryptoRegionV2.byte pNaf 256 nafB).Valid)
    (hVTbl : pTbl.toNat % 4 = 0 ∧ pTbl.toNat + 1280 < 2 ^ 32)
    (hComp : CompletedRep rxW ryW rzW rtW P neg)
    (hRunTag : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c1 := { c0 with s1 := s1V }
      let tag := ((if (0#32).slt s1V then 1#32 else 0#32) -
        (if s1V.slt 0#32 then 1#32 else 0#32)) &&& 255#32
      aluStepCheck trTag rf pcTag spF c1 (fun r => (r.get .a0).eval) pcBeq spF c1 tag)
    (hRunNz : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c1 := { c0 with s1 := s1V }
      let c2 := { c1 with s11 := s1V &&& 255#32 }
      aluStepCheck trNz rf pcNz spF c1 (fun r => (r.get .a0).eval) pcBne spF c2 rf.X10)
    (hRunPExt : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { c0 with s1 := s1V, s11 := s1V &&& 255#32 }
      aluStepCheck trPExt rf pcPExt spF c2
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
        PC_COMPLETED_AS_EXT spF c2
        (pcPSh, (spF + 2047#32) + 1929#32, (spF + 2047#32) + 1769#32))
    (hRunPSh : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { c0 with s1 := s1V, s11 := s1V &&& 255#32 }
      aluStepCheck trPSh rf pcPSh spF c2 (fun r => (r.get .a0).eval)
        pcPBgeu spF c2 (s1V.ushiftRight 1))
    (hRunPAdd : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { c0 with s1 := s1V, s11 := s1V &&& 255#32 }
      aluStepCheck trPAdd rf pcPAdd spF c2
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
        PC_ED_ADD_NIELS spF c2
        (pcPJmp, (spF + 2047#32) + 1769#32, (spF + 2047#32) + 1929#32,
         pTbl + ((rf.X10 <<< 7) + (rf.X10 <<< 5))))
    (hRunPJmp : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { c0 with s1 := s1V, s11 := s1V &&& 255#32 }
      aluStepCheck trPJmp rf pcPJmp spF c2 (fun _ => ()) pcEnd spF c2 ())
    (hRunNExt : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { c0 with s1 := s1V, s11 := s1V &&& 255#32 }
      aluStepCheck trNExt rf pcNExt spF c2
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
        PC_COMPLETED_AS_EXT spF c2
        (pcNSh, (spF + 2047#32) + 1929#32, (spF + 2047#32) + 1769#32))
    (hRunNSh : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { c0 with s1 := s1V, s11 := s1V &&& 255#32 }
      let neg := 0#32 - (s1V &&& 255#32)
      aluStepCheck trNSh rf pcNSh spF c2 (fun r => ((r.get .a0).eval, (r.get .a1).eval))
        pcNBgeu spF c2 (((neg <<< 24).sshiftRight 24).ushiftRight 1, neg &&& 255#32))
    (hRunNSub : ∀ rf (s1V : BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c2 := { c0 with s1 := s1V, s11 := s1V &&& 255#32 }
      aluStepCheck trNSub rf pcNSub spF c2
        (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
        PC_ED_SUB_NIELS spF c2
        (pcEnd, (spF + 2047#32) + 1769#32, (spF + 2047#32) + 1929#32,
         pTbl + ((rf.X10 <<< 7) + (rf.X10 <<< 5))))
    (hAt : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      CurveAt env st0 s pc0 spF c0
        ((CryptoRegionV2.word spCal calWords cW).asSep ⋆
         ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
         ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆
         (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
         (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr)) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    ∃ (s' : MmioState 32) (s1' s11' : BitVec 32) (neg' : Bool)
      (cW' rxW' ryW' rzW' rtW' exW' eyW' ezW' etW' : Nat → BitVec 32),
      CurveAt env st0 s' pcEnd spF { c0 with s1 := s1', s11 := s11' }
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion (spF + 3816#32) rxW' ryW' rzW' rtW' ⋆
         ExtPointRegion (spF + 3976#32) exW' eyW' ezW' etW' ⋆
         (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
         (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) ∧
      CompletedRep rxW' ryW' rzW' rtW' (strausDigitStep P T (nafB idx)) neg' := by
  intro spF
  obtain ⟨hP1, hP2, hBeqT, hBeqF, hBneT, hBneF, hPBgeuF, hNBgeuF, hEndAl, hNExtAl, hPBAl, hNBAl,
    hPShAl, hPJmpAl, hNShAl⟩ := hPcs
  let d := nafB idx
  let s1V : BitVec 32 := d.toBitVec.signExtend 32
  let tag : BitVec 32 :=
    ((if (0#32).slt s1V then 1#32 else 0#32) - (if s1V.slt 0#32 then 1#32 else 0#32)) &&& 255#32
  let c1 : CurveCal12 := { c0 with s1 := s1V }
  let c2 : CurveCal12 := { c1 with s11 := s1V &&& 255#32 }
  have hDisp := naf5_dispatch_spec hDig
  have hV3816 : ExtPointValid (spF + 3816#32) := by
    have h := (slot_valid_of_frame' (spF := spF) hSpFAl hSpFNW
      3816 40 (by decide) (by decide) rxW).2
    exact ⟨h.1, h.2⟩
  have hV3976 : ExtPointValid (spF + 3976#32) := by
    have h := (slot_valid_of_frame' (spF := spF) hSpFAl hSpFNW
      3976 40 (by decide) (by decide) exW).2
    exact ⟨h.1, h.2⟩
  have hVTblEntry : ∀ j < 8, ExtPointValid (pTbl + BitVec.ofNat 32 (160 * j)) := fun j hj => by
    have hO : (BitVec.ofNat 32 (160 * j)).toNat = 160 * j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hN : (pTbl + BitVec.ofNat 32 (160 * j)).toNat = pTbl.toNat + 160 * j := by
      rw [BitVec.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by rw [hN]; omega, by rw [hN]; omega⟩
  -- 1. Load signed byte d = nafB[idx] into s1, then compute sign tag in a0
  have hNafPull :
      ((CryptoRegionV2.word spCal calWords cW).asSep ⋆
       ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
       ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆
       (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
       (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) =
      (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆
      ((CryptoRegionV2.word spCal calWords cW).asSep ⋆
       ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
       ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆
       (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆ fr) := by ac_rfl
  obtain ⟨s1, hAt1⟩ := stepLoadNafByte hRN hChkLd hP1 hP2 hIdx hS0 hPN hVN hAt hNafPull
  obtain ⟨s2, _, hAt2, hR2, hO2⟩ :=
    aluStep_curveAt trTag hChkTag _ pcBeq _ c1 _ hAt1 (hRunTag _ s1V)
  have hA0_2 : s2.mach.data.regs.get .a0 = tag := (hR2 .a0).trans hO2
  -- 2. Branch BEQ a0, x0, +158 (-> pcEnd)
  obtain ⟨s3, hSt3, hL3, hPc3, hR3, hD3⟩ :=
    boot0Step_beq env hAt2.2.2.1 hDecBeq (by rw [hBeqT]; exact hEndAl)
  have hAt3Of : ∀ pc3, s3.mach.pc = pc64 pc3 →
      CurveAt env st0 s3 pc3 spF c1
        ((CryptoRegionV2.word spCal calWords cW).asSep ⋆
         ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
         ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆
         (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
         (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) := fun pc3 hP => by
    rcases hAt2.1 with ⟨_, hB2⟩
    exact ⟨⟨_, hB2.trans (boot0Steps_one hSt3)⟩, hL3.trans hAt2.2.1, hP,
      by rw [hR3]; exact hAt2.2.2.2.1, by rw [hR3]; exact hAt2.2.2.2.2.1,
      by rw [hD3]; exact hAt2.2.2.2.2.2⟩
  -- Case split on i8Val d = 0 / > 0 / < 0!
  by_cases hZero : i8Val d = 0
  · have hTag0 : tag = 0#32 := hDisp.1 hZero
    have hBr : (s2.mach.data.regs.get .a0 == s2.mach.data.regs.get .x0) = true := by
      rw [hA0_2, hTag0]; rfl
    simp only [hBr, ↓reduceIte, hBeqT] at hPc3
    have hStepEq : strausDigitStep P T d = P := by
      unfold strausDigitStep; dsimp only; rw [hZero]; simp
    refine ⟨s3, s1V, c0.s11, neg, cW, rxW, ryW, rzW, rtW, exW, eyW, ezW, etW,
      hAt3Of pcEnd hPc3, by rw [hStepEq]; exact hComp⟩
  · -- Nonzero digit: BEQ NOT taken -> ANDI s11, s1, 255 -> BNE a0, s9 (1), +74
    have hTagNe0 : tag ≠ 0#32 := by
      by_cases hPos : i8Val d > 0
      · dsimp only [tag, s1V, d]; rw [(hDisp.2.1 hPos).1]; decide
      · exact (hDisp.2.2 (by dsimp only [d] at hZero hPos ⊢; omega)).1
    have hBr3 : (s2.mach.data.regs.get .a0 == s2.mach.data.regs.get .x0) = false := by
      rw [hA0_2]; exact beq_false_of_ne hTagNe0
    simp only [hBr3, Bool.false_eq_true, ↓reduceIte, hBeqF] at hPc3
    have hAt3 := hAt3Of pcNz hPc3
    obtain ⟨s4, _, hAt4, hR4, hO4⟩ := aluStep_curveAt trNz hChkNz _ pcBne _ c2 _ hAt3 (hRunNz _ s1V)
    have hA0_4 : s4.mach.data.regs.get .a0 = tag :=
      ((hR4 .a0).trans hO4).trans (by change s3.mach.data.regs.get .a0 = tag; rw [hR3]; exact hA0_2)
    have hS9_4 : s4.mach.data.regs.get .s9 = 1#32 :=
      (congrArg CurveCal12.s9 hAt4.2.2.2.2.1).trans hS9
    obtain ⟨s5, hSt5, hL5, hPc5, hR5, hD5⟩ :=
      boot0Step_bne env hAt4.2.2.1 hDecBne (by rw [hBneT]; exact hNExtAl)
    have hAt5Of : ∀ pc5, s5.mach.pc = pc64 pc5 →
        CurveAt env st0 s5 pc5 spF c2
          ((CryptoRegionV2.word spCal calWords cW).asSep ⋆
           ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
           ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆
           (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
           (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) := fun pc5 hP => by
      rcases hAt4.1 with ⟨_, hB4⟩
      exact ⟨⟨_, hB4.trans (boot0Steps_one hSt5)⟩, hL5.trans hAt4.2.1, hP,
        by rw [hR5]; exact hAt4.2.2.2.1, by rw [hR5]; exact hAt4.2.2.2.2.1,
        by rw [hD5]; exact hAt4.2.2.2.2.2⟩
    by_cases hPos : i8Val d > 0
    · -- Positive digit: ADD path (`BNE` not taken -> as_extended -> SRLI -> BGEU -> add_niels)
      obtain ⟨hTag1, hUlt16, hJlt, hOffEq⟩ := hDisp.2.1 hPos
      let j := ((i8Val d).natAbs - 1) / 2
      have hBr5 : (s4.mach.data.regs.get .a0 != s4.mach.data.regs.get .s9) = false := by
        rw [hA0_4, hS9_4]; dsimp only [tag, s1V, d]; rw [hTag1]; rfl
      simp only [hBr5, Bool.false_eq_true, ↓reduceIte, hBneF] at hPc5
      have hAt5 := hAt5Of pcPExt hPc5
      let frP := (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
        (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr
      obtain ⟨s6, cW6, ex6, ey6, ez6, et6, hAt6, hx6, hy6, hz6, ht6, hbx6, hby6, hbz6, hbt6⟩ :=
        stepAsExtStraus sc frP trPExt hChkPExt pcPSh
          ((spF + 2047#32) + 1929#32) ((spF + 2047#32) + 1769#32) c2 hCal.2.2.2 hVC.toValid
          hV3976 hV3816 hPShAl hAt5 (sep_ext_swap _ _ _ _ _ _) hComp.2.2.2.2
          (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl) (hRunPExt _ s1V)
      obtain ⟨s7, _, hAt7, hR7, hO7⟩ :=
        aluStep_curveAt trPSh hChkPSh _ pcPBgeu _ c2 _ hAt6 (hRunPSh _ s1V)
      have hA0_7 : s7.mach.data.regs.get .a0 = s1V.ushiftRight 1 := (hR7 .a0).trans hO7
      have hS11_7 : s7.mach.data.regs.get .s11 = s1V &&& 255#32 :=
        congrArg CurveCal12.s11 hAt7.2.2.2.2.1
      have hS10_7 : s7.mach.data.regs.get .s10 = 16#32 :=
        (congrArg CurveCal12.s10 hAt7.2.2.2.2.1).trans hS10
      obtain ⟨s8, hSt8, hL8, hPc8, hR8, hD8⟩ := boot0Step_bgeu env hAt7.2.2.1 hDecPBgeu hPBAl
      have hNoPanic : (s7.mach.data.regs.get .s11).ult (s7.mach.data.regs.get .s10) = true := by
        rw [hS11_7, hS10_7, hUlt16]
      rw [hNoPanic] at hPc8
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show pcPBgeu + BitVec.ofNat 32 4 = pcPAdd from hPBgeuF] at hPc8
      have hAt8 : CurveAt env st0 s8 pcPAdd spF c2
          ((CryptoRegionV2.word spCal calWords cW6).asSep ⋆
           ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
           ExtPointRegion (spF + 3976#32) ex6 ey6 ez6 et6 ⋆
           (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
           (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) := by
        rcases hAt7.1 with ⟨_, hB7⟩
        exact ⟨⟨_, hB7.trans (boot0Steps_one hSt8)⟩, hL8.trans hAt7.2.1, hPc8,
          by rw [hR8]; exact hAt7.2.2.2.1, by rw [hR8]; exact hAt7.2.2.2.2.1,
          by rw [hD8]; exact sep_ac (sep_ext_unswap _ _ _ _ _ _) hAt7.2.2.2.2.2⟩
      have hEnt := hTbl j hJlt
      let frAdd := (CryptoRegionV2.word pTbl (40 * j) tblW).asSep ⋆
        (CryptoRegionV2.word (pTbl + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
          (fun i => tblW (40 * (j + 1) + i))).asSep ⋆
        ((CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr)
      have hSplitTbl :
          ((CryptoRegionV2.word spCal calWords cW6).asSep ⋆
           ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
           ExtPointRegion (spF + 3976#32) ex6 ey6 ez6 et6 ⋆
           (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
           (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) =
          ((CryptoRegionV2.word spCal calWords cW6).asSep ⋆
           ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
           ExtPointRegion (spF + 3976#32) ex6 ey6 ez6 et6 ⋆
           ExtPointRegion (pTbl + BitVec.ofNat 32 (160 * j))
             (nafEntryAt tblW j 0) (nafEntryAt tblW j 1)
             (nafEntryAt tblW j 2) (nafEntryAt tblW j 3) ⋆ frAdd) := by
        rw [nafTable5_split_entry pTbl j hJlt tblW]; dsimp only [frAdd]
        exact sep_tbl_addsub _ _ _ _ _ _ _ _
      obtain ⟨s9, cW9, rx9, ry9, rz9, rt9, hAt9, hAddEq, hBnd9⟩ :=
        stepAddNiels_straus sc.base (Q := edOddMul T j) frAdd trPAdd hChkPAdd pcPJmp
          ((spF + 2047#32) + 1769#32) ((spF + 2047#32) + 1929#32)
          (pTbl + ((s8.mach.data.regs.X10 <<< 7) + (s8.mach.data.regs.X10 <<< 5))) c2
          ⟨hCal.1, hCal.2.1, hCal.2.2.1⟩ hVC hV3816 hV3976 (hVTblEntry j hJlt)
          hPJmpAl hAt8 hSplitTbl hbx6 hby6 hbz6 hbt6
          hEnt.2.2.2.2.1
          (fun i hi => Nat.lt_trans (hEnt.2.2.2.2.2.1 i hi) (by decide))
          (fun i hi => Nat.lt_trans (hEnt.2.2.2.2.2.2.1 i hi) (by decide))
          (fun i hi => Nat.lt_trans (hEnt.2.2.2.2.2.2.2 i hi) (by decide))
          hEnt.1 hEnt.2.1 hEnt.2.2.1 hEnt.2.2.2.1
          (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl)
          (by rw [show s8.mach.data.regs.X10 = s1V.ushiftRight 1 by
                change s8.mach.data.regs.get .a0 = _; rw [hR8]; exact hA0_7, hOffEq])
          (hRunPAdd _ s1V)
      obtain ⟨s10, _, hAt10, _, _⟩ :=
        aluStep_curveAt trPJmp hChkPJmp _ pcEnd _ c2 _ hAt9 (hRunPJmp _ s1V)
      have hStepEq : strausDigitStep P T d = edPointAdd P (edOddMul T j) := by
        unfold strausDigitStep; dsimp only [j]; simp only [hPos, ↓reduceIte]
      have hPAdd := hAddEq.trans (add_of_scale (hx6.trans hComp.1) (hy6.trans hComp.2.1)
        (hz6.trans hComp.2.2.1) (ht6.trans hComp.2.2.2.1))
      refine ⟨s10, s1V, s1V &&& 255#32, false, cW9, rx9, ry9, rz9, rt9, ex6, ey6, ez6, et6,
        hAt10.reframe (by
          dsimp only [frAdd]
          rw [sep_tbl_restore, ← nafTable5_split_entry pTbl j hJlt tblW]),
        ?_⟩
      rw [hStepEq]; unfold CompletedRep
      simp only [Bool.false_eq_true, ↓reduceIte, feMul_one_eq_mod]
      have hAddX := congrArg ExtPoint.X hPAdd; have hAddY := congrArg ExtPoint.Y hPAdd
      have hAddZ := congrArg ExtPoint.Z hPAdd; have hAddT := congrArg ExtPoint.T hPAdd
      exact ⟨hAddX.trans (feMul_mod_p _ _).symm, hAddY.trans (feMul_mod_p _ _).symm,
        hAddZ.trans (feMul_mod_p _ _).symm, hAddT.trans (feMul_mod_p _ _).symm, hBnd9⟩
    · -- Negative digit: SUB path (`BNE` taken -> as_extended -> neg/shift -> BGEU -> sub_niels)
      have hNeg : i8Val d < 0 := by omega
      obtain ⟨_, hTagNe1, hUlt16, hJlt, hOffEq⟩ := hDisp.2.2 hNeg
      let j := ((i8Val d).natAbs - 1) / 2
      have hBr5 : (s4.mach.data.regs.get .a0 != s4.mach.data.regs.get .s9) = true := by
        rw [hA0_4, hS9_4, bne_iff_ne]; exact hTagNe1
      simp only [hBr5, ↓reduceIte, hBneT] at hPc5
      have hAt5 := hAt5Of pcNExt hPc5
      let frN := (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
        (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr
      obtain ⟨s6, cW6, ex6, ey6, ez6, et6, hAt6, hx6, hy6, hz6, ht6, hbx6, hby6, hbz6, hbt6⟩ :=
        stepAsExtStraus sc frN trNExt hChkNExt pcNSh
          ((spF + 2047#32) + 1929#32) ((spF + 2047#32) + 1769#32) c2 hCal.2.2.2 hVC.toValid
          hV3976 hV3816 hNShAl hAt5 (sep_ext_swap _ _ _ _ _ _) hComp.2.2.2.2
          (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl) (hRunNExt _ s1V)
      obtain ⟨s7, _, hAt7, hR7, hO7⟩ :=
        aluStep_curveAt trNSh hChkNSh _ pcNBgeu _ c2 _ hAt6 (hRunNSh _ s1V)
      let negV := 0#32 - (s1V &&& 255#32)
      have hA0_7 : s7.mach.data.regs.get .a0 = ((negV <<< 24).sshiftRight 24).ushiftRight 1 :=
        (hR7 .a0).trans (congrArg Prod.fst hO7)
      have hA1_7 : s7.mach.data.regs.get .a1 = negV &&& 255#32 :=
        (hR7 .a1).trans (congrArg Prod.snd hO7)
      have hS10_7 : s7.mach.data.regs.get .s10 = 16#32 :=
        (congrArg CurveCal12.s10 hAt7.2.2.2.2.1).trans hS10
      obtain ⟨s8, hSt8, hL8, hPc8, hR8, hD8⟩ := boot0Step_bgeu env hAt7.2.2.1 hDecNBgeu hNBAl
      have hNoPanic : (s7.mach.data.regs.get .a1).ult (s7.mach.data.regs.get .s10) = true := by
        rw [hA1_7, hS10_7, hUlt16]
      rw [hNoPanic] at hPc8
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show pcNBgeu + BitVec.ofNat 32 4 = pcNSub from hNBgeuF] at hPc8
      have hAt8 : CurveAt env st0 s8 pcNSub spF c2
          ((CryptoRegionV2.word spCal calWords cW6).asSep ⋆
           ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
           ExtPointRegion (spF + 3976#32) ex6 ey6 ez6 et6 ⋆
           (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
           (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) := by
        rcases hAt7.1 with ⟨_, hB7⟩
        exact ⟨⟨_, hB7.trans (boot0Steps_one hSt8)⟩, hL8.trans hAt7.2.1, hPc8,
          by rw [hR8]; exact hAt7.2.2.2.1, by rw [hR8]; exact hAt7.2.2.2.2.1,
          by rw [hD8]; exact sep_ac (sep_ext_unswap _ _ _ _ _ _) hAt7.2.2.2.2.2⟩
      have hEnt := hTbl j hJlt
      let frSub := (CryptoRegionV2.word pTbl (40 * j) tblW).asSep ⋆
        (CryptoRegionV2.word (pTbl + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
          (fun i => tblW (40 * (j + 1) + i))).asSep ⋆
        ((CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr)
      have hSplitTbl :
          ((CryptoRegionV2.word spCal calWords cW6).asSep ⋆
           ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
           ExtPointRegion (spF + 3976#32) ex6 ey6 ez6 et6 ⋆
           (CryptoRegionV2.word pTbl 320 tblW).asSep ⋆
           (CryptoRegionV2.byte pNaf 256 nafB).asSep ⋆ fr) =
          ((CryptoRegionV2.word spCal calWords cW6).asSep ⋆
           ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
           ExtPointRegion (spF + 3976#32) ex6 ey6 ez6 et6 ⋆
           ExtPointRegion (pTbl + BitVec.ofNat 32 (160 * j))
             (nafEntryAt tblW j 0) (nafEntryAt tblW j 1)
             (nafEntryAt tblW j 2) (nafEntryAt tblW j 3) ⋆ frSub) := by
        rw [nafTable5_split_entry pTbl j hJlt tblW]; dsimp only [frSub]
        exact sep_tbl_addsub _ _ _ _ _ _ _ _
      obtain ⟨s9, cW9, rx9, ry9, rz9, rt9, hAt9, hSubEq, hBnd9⟩ :=
        stepSubNiels_straus sc.base (Q := edOddMul T j) frSub trNSub hChkNSub pcEnd
          ((spF + 2047#32) + 1769#32) ((spF + 2047#32) + 1929#32)
          (pTbl + ((s8.mach.data.regs.X10 <<< 7) + (s8.mach.data.regs.X10 <<< 5))) c2
          ⟨hCal.1, hCal.2.1, hCal.2.2.1⟩ hVC hV3816 hV3976 (hVTblEntry j hJlt)
          hEndAl hAt8 hSplitTbl hbx6 hby6 hbz6 hbt6
          hEnt.2.2.2.2.1
          (fun i hi => Nat.lt_trans (hEnt.2.2.2.2.2.1 i hi) (by decide))
          (fun i hi => Nat.lt_trans (hEnt.2.2.2.2.2.2.1 i hi) (by decide))
          (fun i hi => Nat.lt_trans (hEnt.2.2.2.2.2.2.2 i hi) (by decide))
          hEnt.1 hEnt.2.1 hEnt.2.2.1 hEnt.2.2.2.1
          (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl)
          (by rw [show s8.mach.data.regs.X10 = ((negV <<< 24).sshiftRight 24).ushiftRight 1 by
                change s8.mach.data.regs.get .a0 = _; rw [hR8]; exact hA0_7, hOffEq])
          (hRunNSub _ s1V)
      have hStepEq : strausDigitStep P T d = edPointSub P (edOddMul T j) := by
        unfold strausDigitStep; dsimp only [j]; simp only [hPos, hNeg, ↓reduceIte]
      have hPSub := hSubEq.trans (sub_of_scale (hx6.trans hComp.1) (hy6.trans hComp.2.1)
        (hz6.trans hComp.2.2.1) (ht6.trans hComp.2.2.2.1))
      refine ⟨s9, s1V, s1V &&& 255#32, false, cW9, rx9, ry9, rz9, rt9, ex6, ey6, ez6, et6,
        hAt9.reframe (by
          dsimp only [frSub]
          rw [sep_tbl_restore, ← nafTable5_split_entry pTbl j hJlt tblW]),
        ?_⟩
      rw [hStepEq]; unfold CompletedRep
      simp only [Bool.false_eq_true, ↓reduceIte, feMul_one_eq_mod]
      have hSubX := congrArg ExtPoint.X hPSub; have hSubY := congrArg ExtPoint.Y hPSub
      have hSubZ := congrArg ExtPoint.Z hPSub; have hSubT := congrArg ExtPoint.T hPSub
      exact ⟨hSubX.trans (feMul_mod_p _ _).symm, hSubY.trans (feMul_mod_p _ _).symm,
        hSubZ.trans (feMul_mod_p _ _).symm, hSubT.trans (feMul_mod_p _ _).symm, hBnd9⟩

/-! ## 3. Full Straus Double-Scalar-Multiplication Loop (`0x6001_34ea..0x6001_3688`) -/

private theorem sep_lp_dbl (A B C D E F G H I : Mem 32 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I =
      A ⋆ G ⋆ F ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ H ⋆ I) := by ac_rfl

private theorem sep_lp_da (A B C D E F G H I : Mem 32 → Prop) :
    A ⋆ G ⋆ F ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ H ⋆ I) =
      A ⋆ G ⋆ H ⋆ D ⋆ B ⋆ (C ⋆ E ⋆ F ⋆ I) := by ac_rfl

private theorem sep_lp_db (A B C D E F G H I : Mem 32 → Prop) :
    A ⋆ G ⋆ H ⋆ D ⋆ B ⋆ (C ⋆ E ⋆ F ⋆ I) =
      A ⋆ G ⋆ H ⋆ E ⋆ C ⋆ (B ⋆ D ⋆ F ⋆ I) := by ac_rfl

private theorem sep_lp_proj (A B C D E F G H I : Mem 32 → Prop) :
    A ⋆ G ⋆ H ⋆ E ⋆ C ⋆ (B ⋆ D ⋆ F ⋆ I) =
      A ⋆ F ⋆ G ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ H ⋆ I) := by ac_rfl

private theorem sep_lp_end (A B C D E F G H I : Mem 32 → Prop) :
    A ⋆ F ⋆ G ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ H ⋆ I) =
      A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I := by ac_rfl

private theorem straus_one_iter {env : MmioEnv 32} (sc : StrausLoopContracts env)
    {calWords : Nat}
    (hCal : sc.base.memcpyStack + 96 ≤ calWords ∧ sc.base.subStack + 96 ≤ calWords ∧
            320 ≤ calWords ∧ sc.asExtStack ≤ calWords ∧ sc.asProjStack ≤ calWords)
    {st0 s : MmioState 32} {spCal pOut32 : BitVec 32} {idx : Nat}
    {aNaf bNaf : Nat → UInt8} {tblA tblB : Nat → BitVec 32} {A B Q : ExtPoint} {neg : Bool}
    {cW qxW qyW qzW rxW ryW rzW rtW exW eyW ezW etW : Nat → BitVec 32}
    {s1Init s11Init : BitVec 32} {fr : Mem 32 → Prop}
    (hIdx : idx < 256) (hDa : naf5ValidDigit (aNaf idx)) (hDb : naf5ValidDigit (bNaf idx))
    (hTblA : ∀ j < 8, NafTable5EntryOk A tblA j) (hTblB : ∀ j < 8, NafTable5EntryOk B tblB j)
    (hVC : WordNoWrap spCal calWords)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hQ : ProjRep qxW qyW qzW Q neg)
    (hAt : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let cIn : CurveCal12 :=
        ⟨BitVec.ofNat 32 idx, s1Init, pOut32, spF + 3736#32, spF + 3776#32,
         spF + 624#32, spF + 1136#32, spF + 2416#32, spF + 880#32, 1#32, 16#32, s11Init⟩
      CurveAt env st0 s PC_VERIFY_RAW_STRAUS_LOOP spF cIn
        ((CryptoRegionV2.word spCal calWords cW).asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
         ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆
         ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
         ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆ fr)) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    let Q' := strausIterStep Q A B (aNaf idx) (bNaf idx)
    let pcNext := if idx = 0 then PC_VERIFY_RAW_COMPRESS else PC_VERIFY_RAW_STRAUS_LOOP
    let idxNext := if idx = 0 then 0 else idx - 1
    ∃ (s' : MmioState 32) (s1' s11' : BitVec 32) (neg' : Bool)
      (cW' qxW' qyW' qzW' rxW' ryW' rzW' rtW' exW' eyW' ezW' etW' : Nat → BitVec 32),
      let cOut : CurveCal12 :=
        ⟨BitVec.ofNat 32 idxNext, s1', pOut32, spF + 3736#32, spF + 3776#32,
         spF + 624#32, spF + 1136#32, spF + 2416#32, spF + 880#32, 1#32, 16#32, s11'⟩
      CurveAt env st0 s' pcNext spF cOut
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
         ProjPointRegion (spF + 3696#32) qxW' qyW' qzW' ⋆
         ExtPointRegion (spF + 3816#32) rxW' ryW' rzW' rtW' ⋆
         ExtPointRegion (spF + 3976#32) exW' eyW' ezW' etW' ⋆ fr) ∧
      ProjRep qxW' qyW' qzW' Q' neg' := by
  intro spF Q' pcNext idxNext
  obtain ⟨_, _, _, _, hcDbl, hcDaLd, hcDaTag, hcDaNz, hcDaPExt, hcDaPSh, hcDaPAdd, hcDaPJmp,
    hcDaNExt, hcDaNSh, hcDaNSub, hcDbLd, hcDbTag, hcDbNz, hcDbPExt, hcDbPSh, hcDbPAdd, hcDbPJmp,
    hcDbNExt, hcDbNSh, hcDbNSub, hcProj, hcDec⟩ := chk_str_traces
  obtain ⟨hDaBeq, hDaBne, hDaPB, hDaNB, hDbBeq, hDbBne, hDbPB, hDbNB, hLpBeq⟩ := chk_str_brs
  have hSl := fun off nW hOA hE w => slot_valid_of_frame' (spF := spF) hSpFAl hSpFNW off nW hOA hE w
  have hV3696 : ProjPointValid (spF + 3696#32) :=
    ⟨(hSl 3696 30 (by decide) (by decide) qxW).2.1, (hSl 3696 30 (by decide) (by decide) qxW).2.2⟩
  have hV3816 : ExtPointValid (spF + 3816#32) :=
    ⟨(hSl 3816 40 (by decide) (by decide) rxW).2.1, (hSl 3816 40 (by decide) (by decide) rxW).2.2⟩
  have hV624B : (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).Valid :=
    (hSl 624 64 (by decide) (by decide) tblA).1.2
  have hV880B : (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).Valid :=
    (hSl 880 64 (by decide) (by decide) tblA).1.2
  have hV1136 : (spF + 1136#32).toNat % 4 = 0 ∧ (spF + 1136#32).toNat + 1280 < 2 ^ 32 :=
    have h := (hSl 1136 320 (by decide) (by decide) tblA).2; ⟨h.1, h.2⟩
  have hV2416 : (spF + 2416#32).toNat % 4 = 0 ∧ (spF + 2416#32).toNat + 1280 < 2 ^ 32 :=
    have h := (hSl 2416 320 (by decide) (by decide) tblB).2; ⟨h.1, h.2⟩
  let cIn : CurveCal12 :=
    ⟨BitVec.ofNat 32 idx, s1Init, pOut32, spF + 3736#32, spF + 3776#32,
     spF + 624#32, spF + 1136#32, spF + 2416#32, spF + 880#32, 1#32, 16#32, s11Init⟩
  -- 1. ProjectivePoint::double(spF + 3816, spF + 3696)
  let frDbl := (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
    (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
    ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆ fr
  obtain ⟨s1, cW1, rx1, ry1, rz1, rt1, hAt1, hDx, hDy, hDz, hDt, hDBnd⟩ :=
    stepDouble4_straus sc.base frDbl tr_lp_dbl hcDbl 0x6001_3502#32
      ((spF + 2047#32) + 1769#32) ((spF + 2047#32) + 1649#32) cIn
      ⟨by omega, by omega, by omega⟩ hVC hV3816 hV3696 (by decide) hAt
      (sep_lp_dbl _ _ _ _ _ _ _ _ _) hQ.2.2.2.1 hQ.2.2.2.2.1 hQ.2.2.2.2.2
      (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl) rfl
  have hComp1 : CompletedRep rx1 ry1 rz1 rt1 (edPointDouble Q) true := by
    have hDEq := projRep_double_eq hQ
    rw [hDEq] at hDx hDy hDz hDt
    exact ⟨hDx, hDy, hDz, hDt, hDBnd⟩
  -- 2. Digit A dispatch (0x6001_3502..0x6001_35b6)
  let frA := (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
    ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆ fr
  obtain ⟨s2, s1a, s11a, neg2, cW2, rx2, ry2, rz2, rt2, ex2, ey2, ez2, et2, hAt2, hComp2⟩ :=
    straus_digit_dispatch sc ⟨hCal.1, hCal.2.1, hCal.2.2.1, hCal.2.2.2.1⟩
      (pNaf := spF + 624#32) (pTbl := spF + 1136#32) (c0 := cIn) (fr := frA)
      0x60013502#32 0x60013506#32 0x6001350a#32 0x60013518#32 0x6001351a#32 0x6001351e#32
      0x60013522#32 0x6001353a#32 0x6001353e#32 0x60013542#32 0x60013566#32
      0x60013568#32 0x60013580#32 0x6001358e#32 0x60013592#32 0x600135b6#32
      .s5 710 630
      tr_da_tag tr_da_nz tr_da_pext tr_da_psh tr_da_padd tr_da_pjmp
      tr_da_next tr_da_nsh tr_da_nsub
      (Or.inl rfl) hcDaLd hcDaTag hcDaNz hcDaPExt hcDaPSh hcDaPAdd hcDaPJmp
      hcDaNExt hcDaNSh hcDaNSub hDaBeq hDaBne hDaPB hDaNB (by decide)
      hIdx rfl rfl rfl rfl hDa hTblA hVC hSpFAl hSpFNW hV624B hV1136 hComp1
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (hAt1.reframe (sep_lp_da _ _ _ _ _ _ _ _ _))
  -- 3. Digit B dispatch (0x6001_35b6..0x6001_366a)
  let frB := (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
    (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
    ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆ fr
  obtain ⟨s3, s1b, s11b, neg3, cW3, rx3, ry3, rz3, rt3, ex3, ey3, ez3, et3, hAt3, hComp3⟩ :=
    straus_digit_dispatch sc ⟨hCal.1, hCal.2.1, hCal.2.2.1, hCal.2.2.2.1⟩
      (pNaf := spF + 880#32) (pTbl := spF + 2416#32)
      (c0 := { cIn with s1 := s1a, s11 := s11a }) (fr := frB)
      0x600135b6#32 0x600135ba#32 0x600135be#32 0x600135cc#32 0x600135ce#32 0x600135d2#32
      0x600135d6#32 0x600135ee#32 0x600135f2#32 0x600135f6#32 0x6001361a#32
      0x6001361c#32 0x60013634#32 0x60013642#32 0x60013646#32 0x6001366a#32
      .s8 530 450
      tr_db_tag tr_db_nz tr_db_pext tr_db_psh tr_db_padd tr_db_pjmp
      tr_db_next tr_db_nsh tr_db_nsub
      (Or.inr rfl) hcDbLd hcDbTag hcDbNz hcDbPExt hcDbPSh hcDbPAdd hcDbPJmp
      hcDbNExt hcDbNSh hcDbNSub hDbBeq hDbBne hDbPB hDbNB (by decide)
      hIdx rfl rfl rfl rfl hDb hTblB hVC hSpFAl hSpFNW hV880B hV2416 hComp2
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (hAt2.reframe (sep_lp_db _ _ _ _ _ _ _ _ _))
  -- 4. CompletedPoint::as_projective(spF + 3696, spF + 3816) -> 0x6001_3682
  let c3 : CurveCal12 := { cIn with s1 := s1b, s11 := s11b }
  let frP := (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
    (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
    ExtPointRegion (spF + 3976#32) ex3 ey3 ez3 et3 ⋆ fr
  obtain ⟨s4, cW4, qx4, qy4, qz4, hAt4, hPx4, hPy4, hPz4, hBx4, hBy4, hBz4⟩ :=
    stepAsProjStraus sc frP tr_lp_proj hcProj 0x6001_3682#32
      ((spF + 2047#32) + 1649#32) ((spF + 2047#32) + 1769#32) c3 hCal.2.2.2.2 hVC.toValid
      hV3696 hV3816 (by decide) hAt3 (sep_lp_proj _ _ _ _ _ _ _ _ _) hComp3.2.2.2.2
      (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl) rfl
  have hQ4 : ProjRep qx4 qy4 qz4 Q' neg3 :=
    ⟨hPx4.trans hComp3.1, hPy4.trans hComp3.2.1, hPz4.trans hComp3.2.2.1, hBx4, hBy4, hBz4⟩
  -- 5. Loop termination branch `BEQ s0, x0, +6` (-> 0x6001_3688) or `s0 := s0 - 1; JAL 0x6001_34ea`
  obtain ⟨s5, hSt5, hL5, hPc5, hR5, hD5⟩ := boot0Step_beq env hAt4.2.2.1 hLpBeq (by decide)
  have hS0_4 : s4.mach.data.regs.get .s0 = BitVec.ofNat 32 idx :=
    congrArg CurveCal12.s0 hAt4.2.2.2.2.1
  by_cases hZ : idx = 0
  · subst hZ
    have hBr5 : (s4.mach.data.regs.get .s0 == s4.mach.data.regs.get .x0) = true := by
      rw [hS0_4]; rfl
    simp only [hBr5, ↓reduceIte] at hPc5
    rcases hAt4.1 with ⟨_, hB4⟩
    refine ⟨s5, s1b, s11b, neg3, cW4, qx4, qy4, qz4, rx3, ry3, rz3, rt3, ex3, ey3, ez3, et3,
      ⟨⟨_, hB4.trans (boot0Steps_one hSt5)⟩, hL5.trans hAt4.2.1, hPc5,
       by rw [hR5]; exact hAt4.2.2.2.1, by rw [hR5]; exact hAt4.2.2.2.2.1,
       by rw [hD5]; exact sep_ac (sep_lp_end _ _ _ _ _ _ _ _ _) hAt4.2.2.2.2.2⟩, hQ4⟩
  · have hNe0 : BitVec.ofNat 32 idx ≠ 0#32 := by
      intro heq; have hN := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN; exact hZ hN
    have hBr5 : (s4.mach.data.regs.get .s0 == s4.mach.data.regs.get .x0) = false := by
      rw [hS0_4]; exact beq_false_of_ne hNe0
    simp only [hBr5, Bool.false_eq_true, ↓reduceIte] at hPc5
    have hAt5 : CurveAt env st0 s5 0x6001_3684#32 spF c3
        ((CryptoRegionV2.word spCal calWords cW4).asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
         ProjPointRegion (spF + 3696#32) qx4 qy4 qz4 ⋆
         ExtPointRegion (spF + 3816#32) rx3 ry3 rz3 rt3 ⋆
         ExtPointRegion (spF + 3976#32) ex3 ey3 ez3 et3 ⋆ fr) := by
      rcases hAt4.1 with ⟨_, hB4⟩
      exact ⟨⟨_, hB4.trans (boot0Steps_one hSt5)⟩, hL5.trans hAt4.2.1, hPc5,
        by rw [hR5]; exact hAt4.2.2.2.1, by rw [hR5]; exact hAt4.2.2.2.2.1,
        by rw [hD5]; exact sep_ac (sep_lp_end _ _ _ _ _ _ _ _ _) hAt4.2.2.2.2.2⟩
    let cDec : CurveCal12 :=
      { c3 with s0 := BitVec.ofNat 32 idx + (-1 : Int64).toBitVec.setWidth 32 }
    obtain ⟨s6, _, hAt6, _, _⟩ :=
      aluStep_curveAt tr_lp_dec hcDec (fun _ => ()) PC_VERIFY_RAW_STRAUS_LOOP spF cDec () hAt5 rfl
    have hDecEq : BitVec.ofNat 32 idx + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (idx - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : idx - 1 < 2 ^ 32),
          show idx + (2 ^ 32 - 1) = (idx - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hAt6' : CurveAt env st0 s6 PC_VERIFY_RAW_STRAUS_LOOP spF
        { c3 with s0 := BitVec.ofNat 32 (idx - 1) } _ :=
      hAt6.updCal (CurveCal12.ext hDecEq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    simp only [pcNext, idxNext, hZ, ↓reduceIte]
    exact ⟨s6, s1b, s11b, neg3, cW4, qx4, qy4, qz4, rx3, ry3, rz3, rt3, ex3, ey3, ez3, et3,
      hAt6', hQ4⟩

/-- **Machine-Code Proof of the Straus 256-Iteration Double-Scalar-Multiplication Loop
(`0x6001_34ea..0x6001_3688`) Directly on `bao1x-boot0.img`:**
Starting at ANY index `i0 < 256` with valid width-5 NAF digit arrays `aNaf`/`bNaf` and valid
`NafLookupTable5` tables `tblA` (for `A`) and `tblB` (for `B`), proves that the loop executes
`i0 + 1` iterations down to `0` with ZERO MMIO events, NEVER takes any of the 4 panic edges
(`0x6001_3804 → 0x6000_ddec`), exits cleanly at `0x6001_3688`, preserves `sp` and all fixed loop
registers (`s2..s10`) and tables, and outputs `Q_out` representing `strausLoopSpec`! -/
theorem bao1xBoot0_straus_loop_correct (env : MmioEnv 32) (sc : StrausLoopContracts env)
    (calWords : Nat)
    (hCal : sc.base.memcpyStack + 96 ≤ calWords ∧ sc.base.subStack + 96 ≤ calWords ∧
            320 ≤ calWords ∧ sc.asExtStack ≤ calWords ∧ sc.asProjStack ≤ calWords)
    (spCal pOut32 : BitVec 32) (aNaf bNaf : Nat → UInt8) (tblA tblB : Nat → BitVec 32)
    (A B : ExtPoint) (frame : Mem 32 → Prop)
    (hDa : ∀ j < 256, naf5ValidDigit (aNaf j)) (hDb : ∀ j < 256, naf5ValidDigit (bNaf j))
    (hTblA : ∀ j < 8, NafTable5EntryOk A tblA j) (hTblB : ∀ j < 8, NafTable5EntryOk B tblB j)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32) :
    ∀ (i0 : Nat), i0 < 256 →
    ∀ (st : MmioState 32) (Q0 : ExtPoint) (neg0 : Bool) (s1Init s11Init : BitVec 32)
      (cW qxW qyW qzW rxW ryW rzW rtW exW eyW ezW etW : Nat → BitVec 32),
      let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      WordNoWrap spCal calWords →
      ProjRep qxW qyW qzW Q0 neg0 →
      st.mach.pc = pc64 PC_VERIFY_RAW_STRAUS_LOOP →
      st.mach.data.regs.get .sp = spF →
      cal12OfRf st.mach.data.regs =
        ⟨BitVec.ofNat 32 i0, s1Init, pOut32, spF + 3736#32, spF + 3776#32,
         spF + 624#32, spF + 1136#32, spF + 2416#32, spF + 880#32, 1#32, 16#32, s11Init⟩ →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords cW).asSep ⋆
        (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
        ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆
        ExtPointRegion (spF + 3816#32) rxW ryW rzW rtW ⋆
        ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆ frame) →
      ∃ (k : Nat) (st' : MmioState 32) (s1' s11' : BitVec 32) (neg' : Bool)
        (cW' qxW' qyW' qzW' rxW' ryW' rzW' rtW' exW' eyW' ezW' etW' : Nat → BitVec 32),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_VERIFY_RAW_COMPRESS ∧ st'.mach.data.regs.get .sp = spF ∧
        cal12OfRf st'.mach.data.regs =
          ⟨0#32, s1', pOut32, spF + 3736#32, spF + 3776#32,
           spF + 624#32, spF + 1136#32, spF + 2416#32, spF + 880#32, 1#32, 16#32, s11'⟩ ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spCal calWords cW').asSep ⋆
          (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
          (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
          (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
          (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
          ProjPointRegion (spF + 3696#32) qxW' qyW' qzW' ⋆
          ExtPointRegion (spF + 3816#32) rxW' ryW' rzW' rtW' ⋆
          ExtPointRegion (spF + 3976#32) exW' eyW' ezW' etW' ⋆ frame) ∧
        ProjRep qxW' qyW' qzW' (strausLoopSpec aNaf bNaf A B i0 Q0) neg'
  | 0, hI, st, Q0, neg0, s1Init, s11Init, cW, qxW, qyW, qzW, rxW, ryW, rzW, rtW,
      exW, eyW, ezW, etW, hVC, hQ0, hPc, hSp, hCal0, hMem => by
    have hAt0 : CurveAt env st st PC_VERIFY_RAW_STRAUS_LOOP
        (spCal + BitVec.ofNat 32 (4 * calWords)) _ _ :=
      ⟨⟨0, .refl (cfg := bao1xCfg) st⟩, rfl, hPc, hSp, hCal0, hMem⟩
    obtain ⟨s', s1', s11', neg', cW', qx', qy', qz', rx', ry', rz', rt', ex', ey', ez', et',
            hAt', hQ'⟩ :=
      straus_one_iter sc hCal hI (hDa 0 hI) (hDb 0 hI) hTblA hTblB hVC hSpFAl hSpFNW hQ0 hAt0
    rcases hAt'.1 with ⟨k, hB⟩
    exact ⟨k, s', s1', s11', neg', cW', qx', qy', qz', rx', ry', rz', rt', ex', ey', ez', et',
      hB, hAt'.2.1, hAt'.2.2.1, hAt'.2.2.2.1, hAt'.2.2.2.2.1, hAt'.2.2.2.2.2, hQ'⟩
  | i + 1, hI, st, Q0, neg0, s1Init, s11Init, cW, qxW, qyW, qzW, rxW, ryW, rzW, rtW,
      exW, eyW, ezW, etW, hVC, hQ0, hPc, hSp, hCal0, hMem => by
    have hAt0 : CurveAt env st st PC_VERIFY_RAW_STRAUS_LOOP
        (spCal + BitVec.ofNat 32 (4 * calWords)) _ _ :=
      ⟨⟨0, .refl (cfg := bao1xCfg) st⟩, rfl, hPc, hSp, hCal0, hMem⟩
    obtain ⟨s1, s1a, s11a, neg1, cW1, qx1, qy1, qz1, rx1, ry1, rz1, rt1, ex1, ey1, ez1, et1,
            hAt1, hQ1⟩ :=
      straus_one_iter sc hCal hI (hDa (i + 1) hI) (hDb (i + 1) hI) hTblA hTblB
        hVC hSpFAl hSpFNW hQ0 hAt0
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hAt1
    obtain ⟨k2, sF, s1F, s11F, negF, cWF, qxF, qyF, qzF, rxF, ryF, rzF, rtF, exF, eyF, ezF, etF,
            hB2, hL2, hPcF, hSpF, hCalF, hMemF, hQF⟩ :=
      bao1xBoot0_straus_loop_correct env sc calWords hCal spCal pOut32 aNaf bNaf tblA tblB A B
        frame hDa hDb hTblA hTblB hSpFAl hSpFNW i (by omega) s1
        (strausIterStep Q0 A B (aNaf (i + 1)) (bNaf (i + 1))) neg1 s1a s11a
        cW1 qx1 qy1 qz1 rx1 ry1 rz1 rt1 ex1 ey1 ez1 et1
        hVC hQ1 hAt1.2.2.1 hAt1.2.2.2.1 hAt1.2.2.2.2.1 hAt1.2.2.2.2.2
    rcases hAt1.1 with ⟨k1, hB1⟩
    exact ⟨k1 + k2, sF, s1F, s11F, negF, cWF, qxF, qyF, qzF, rxF, ryF, rzF, rtF,
      exF, eyF, ezF, etF, hB1.trans hB2, hL2.trans hAt1.2.1, hPcF, hSpF, hCalF, hMemF, hQF⟩

/-! ## 4. End-to-End `verify_raw` Init + Straus + Compress (`0x6001_3490..0x6001_3802`) -/

private theorem glueStk1048 (spF : BitVec 32)
    (loW s624 t624 s880 t880 s1136 t1136 s2416 s2456 t2496 qW s3816 t3896 rW padW svW :
      Nat → BitVec 32) :
    ∃ stkW' : Nat → BitVec 32,
      (CryptoRegionV2.word spF 156 loW).asSep ⋆
      (CryptoRegionV2.word (spF + 624#32) 10 s624).asSep ⋆
      (CryptoRegionV2.word (spF + 664#32) 54 t624).asSep ⋆
      (CryptoRegionV2.word (spF + 880#32) 10 s880).asSep ⋆
      (CryptoRegionV2.word (spF + 920#32) 54 t880).asSep ⋆
      (CryptoRegionV2.word (spF + 1136#32) 10 s1136).asSep ⋆
      (CryptoRegionV2.word (spF + 1176#32) 310 t1136).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 10 s2416).asSep ⋆
      (CryptoRegionV2.word (spF + 2456#32) 10 s2456).asSep ⋆
      (CryptoRegionV2.word (spF + 2496#32) 300 t2496).asSep ⋆
      (CryptoRegionV2.word (spF + 3696#32) 30 qW).asSep ⋆
      (CryptoRegionV2.word (spF + 3816#32) 20 s3816).asSep ⋆
      (CryptoRegionV2.word (spF + 3896#32) 20 t3896).asSep ⋆
      (CryptoRegionV2.word (spF + 3976#32) 40 rW).asSep ⋆
      (CryptoRegionV2.word (spF + 4136#32) 1 padW).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep =
      (CryptoRegionV2.word spF 1048 stkW').asSep := by
  obtain ⟨g1, hg1⟩ := glue2 (b := spF) (n1 := 156) (n2 := 10) loW s624 (by decide)
  obtain ⟨g2, hg2⟩ := glue2 (b := spF) (n1 := 166) (n2 := 54) g1 t624 (by decide)
  obtain ⟨g3, hg3⟩ := glue2 (b := spF) (n1 := 220) (n2 := 10) g2 s880 (by decide)
  obtain ⟨g4, hg4⟩ := glue2 (b := spF) (n1 := 230) (n2 := 54) g3 t880 (by decide)
  obtain ⟨g5, hg5⟩ := glue2 (b := spF) (n1 := 284) (n2 := 10) g4 s1136 (by decide)
  obtain ⟨g6, hg6⟩ := glue2 (b := spF) (n1 := 294) (n2 := 310) g5 t1136 (by decide)
  obtain ⟨g7, hg7⟩ := glue2 (b := spF) (n1 := 604) (n2 := 10) g6 s2416 (by decide)
  obtain ⟨g8, hg8⟩ := glue2 (b := spF) (n1 := 614) (n2 := 10) g7 s2456 (by decide)
  obtain ⟨g9, hg9⟩ := glue2 (b := spF) (n1 := 624) (n2 := 300) g8 t2496 (by decide)
  obtain ⟨g10, hg10⟩ := glue2 (b := spF) (n1 := 924) (n2 := 30) g9 qW (by decide)
  obtain ⟨g11, hg11⟩ := glue2 (b := spF) (n1 := 954) (n2 := 20) g10 s3816 (by decide)
  obtain ⟨g12, hg12⟩ := glue2 (b := spF) (n1 := 974) (n2 := 20) g11 t3896 (by decide)
  obtain ⟨g13, hg13⟩ := glue2 (b := spF) (n1 := 994) (n2 := 40) g12 rW (by decide)
  obtain ⟨g14, hg14⟩ := glue2 (b := spF) (n1 := 1034) (n2 := 1) g13 padW (by decide)
  obtain ⟨g15, hg15⟩ := glue2 (b := spF) (n1 := 1035) (n2 := 13) g14 svW (by decide)
  exact ⟨g15, by
    rw [← hg15, ← hg14, ← hg13, ← hg12, ← hg11, ← hg10, ← hg9, ← hg8, ← hg7, ← hg6, ← hg5,
        ← hg4, ← hg3, ← hg2, ← hg1]⟩

private theorem projPointRegion_eq_word30 (p : BitVec 32) (xW yW zW : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      ProjPointRegion p xW yW zW = (CryptoRegionV2.word p 30 w).asSep := by
  obtain ⟨g1, hg1⟩ := glue2 (b := p) (n1 := 10) (n2 := 10) xW yW (by decide)
  obtain ⟨g2, hg2⟩ := glue2 (b := p) (n1 := 20) (n2 := 10) g1 zW (by decide)
  exact ⟨g2, by unfold ProjPointRegion; rw [← hg2, ← hg1]⟩

private theorem extPointRegion_eq_word40' (p : BitVec 32) (xW yW zW tW : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      ExtPointRegion p xW yW zW tW = (CryptoRegionV2.word p 40 w).asSep := by
  obtain ⟨g1, hg1⟩ := glue2 (b := p) (n1 := 10) (n2 := 10) xW yW (by decide)
  obtain ⟨g2, hg2⟩ := glue2 (b := p) (n1 := 20) (n2 := 10) g1 zW (by decide)
  obtain ⟨g3, hg3⟩ := glue2 (b := p) (n1 := 30) (n2 := 10) g2 tW (by decide)
  exact ⟨g3, by unfold ExtPointRegion; rw [← hg3, ← hg2, ← hg1]⟩

private theorem sep_init_at0 (A B0 B1 B2 B3 B4 C0 C1 C2 F G P S O R K : Mem 32 → Prop) :
    A ⋆ B0 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ (C0 ⋆ C1 ⋆ C2) ⋆ F ⋆ G ⋆ P ⋆ S ⋆ O ⋆ R ⋆ K =
      A ⋆ (B0 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4) ⋆ (C0 ⋆ C1 ⋆ C2) ⋆ F ⋆ G ⋆ R ⋆ (P ⋆ S ⋆ O ⋆ K) := by ac_rfl

private theorem sep_init_mem0 (A B C D E F G H I : Mem 32 → Prop) :
    A ⋆ B ⋆ (C ⋆ D ⋆ E) ⋆ F ⋆ G ⋆ H ⋆ I =
      C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I) := by ac_rfl

private theorem sep_init_mem1 (A B C D E F G H I : Mem 32 → Prop) :
    C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I) =
      A ⋆ D ⋆ H ⋆ (B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ I) := by ac_rfl

private theorem sep_init_mem2 (A B C D E F G H I : Mem 32 → Prop) :
    A ⋆ D ⋆ H ⋆ (B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ I) =
      A ⋆ E ⋆ H ⋆ (B ⋆ C ⋆ D ⋆ F ⋆ G ⋆ I) := by ac_rfl

private theorem sep_init_loop (A B0 B1 B2 B3 B4 C D E F G H I : Mem 32 → Prop) :
    A ⋆ E ⋆ H ⋆ ((B0 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4) ⋆ C ⋆ D ⋆ F ⋆ G ⋆ I) =
      A ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ (C ⋆ D ⋆ E) ⋆ F ⋆ G ⋆ (B0 ⋆ H ⋆ I) := by ac_rfl

private theorem sep_loop_to_cmp (A B1 B2 C1 C2 D1 D2 E1 E2 E3 F G1 G2 H I J K : Mem 32 → Prop) :
    A ⋆ (B1 ⋆ B2) ⋆ (C1 ⋆ C2) ⋆ (D1 ⋆ D2) ⋆ (E1 ⋆ E2 ⋆ E3) ⋆ F ⋆ (G1 ⋆ G2) ⋆ H ⋆ (I ⋆ J ⋆ K) =
      A ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ E2 ⋆ F ⋆ G1 ⋆ H ⋆ I ⋆ J ⋆ (B2 ⋆ C2 ⋆ D2 ⋆ E3 ⋆ G2 ⋆ K) := by ac_rfl

private theorem sep_cmp_to_glue
    (A B1 B2 C1 C2 D1 D2 E1 E2 E3 F G1 G2 H I J L0 R1 P1 K : Mem 32 → Prop) :
    A ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ E2 ⋆ F ⋆ G1 ⋆ H ⋆ I ⋆ J ⋆
        (B2 ⋆ C2 ⋆ D2 ⋆ E3 ⋆ G2 ⋆ (L0 ⋆ R1 ⋆ P1 ⋆ K)) =
      A ⋆ (L0 ⋆ B1 ⋆ B2 ⋆ C1 ⋆ C2 ⋆ D1 ⋆ D2 ⋆ E1 ⋆ E2 ⋆ E3 ⋆ F ⋆ G1 ⋆ G2 ⋆ H ⋆ P1 ⋆ I) ⋆
        J ⋆ R1 ⋆ K := by ac_rfl

/-- **End-to-End Machine-Code Proof of the Entire `VerifyingKey::verify_raw` Core
(`0x6001_3490..0x6001_3802`: Identity Init + Straus Loop + Point Conversion + Compression +
13-Reg Epilogue + `ret`) Directly on `bao1x-boot0.img`:**
Starting right after `NafLookupTable5::from(tableB, B)` returns to `0x6001_3490` with valid width-5
NAF arrays `aNaf`/`bNaf`, valid `NafLookupTable5` tables `tblA` (for `A`, e.g. `-A`) and `tblB`
(for `B`), and start index `i0 < 256` in `s0`:
1. Initializes `Q := edPointNeutral = (0, 1, 1)` via zero-assumption `memset`/`memcpy` from
   `.rodata ONE` (`0x6001_6830`).
2. Executes the Straus loop down to `0` (`0x6001_34ea..0x6001_3688`), proving ALL 4 bounds-check
   panic edges (`0x6001_3804 → 0x6000_ddec`) are NEVER taken.
3. Executes **100% ZERO-ASSUMPTION** `ProjectivePoint::as_extended`, `EdwardsPoint::compress`,
   `memcpy(pOut32, 32)`, restores all 13 saved regs `(ra, s0..s11)` and `sp += 4192`, and returns
   cleanly to `ra` with ZERO MMIO events!
4. Proves the 32 bytes written to `pOut32` equal
   `edPointEncode (projAsExt (strausLoopSpec aNaf bNaf A B i0 edPointNeutral))`! -/
theorem bao1xBoot0_verify_raw_straus_compress_correct (env : MmioEnv 32)
    (sc : StrausLoopContracts env) (calWords : Nat)
    (hCal : sc.base.memcpyStack + 96 ≤ calWords ∧ sc.base.subStack + 96 ≤ calWords ∧
            428 ≤ calWords ∧ sc.asExtStack ≤ calWords ∧ sc.asProjStack ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spCal pOut32 : BitVec 32) (i0 : Nat)
    (aNaf bNaf : Nat → UInt8) (tblA tblB : Nat → BitVec 32) (A B : ExtPoint)
    (calW loW qx0 qy0 qz0 rx0 ry0 rz0 rt0 ex0 ey0 ez0 et0 padW svW : Nat → BitVec 32)
    (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW_INIT)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * calWords))
    (hI0 : i0 < 256) (hS0 : st.mach.data.regs.get .s0 = BitVec.ofNat 32 i0)
    (hS2 : st.mach.data.regs.get .s2 = pOut32)
    (hS6 : st.mach.data.regs.get .s6 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 1136#32)
    (hS7 : st.mach.data.regs.get .s7 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 2416#32)
    (hRaAl : (svW 12).toNat % 2 = 0)
    (hVC : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hOutAl : pOut32.toNat % 4 = 0) (hOutNW : pOut32.toNat + 32 < 2 ^ 32)
    (hDa : ∀ j < 256, naf5ValidDigit (aNaf j)) (hDb : ∀ j < 256, naf5ValidDigit (bNaf j))
    (hTblA : ∀ j < 8, NafTable5EntryOk A tblA j) (hTblB : ∀ j < 8, NafTable5EntryOk B tblB j)
    (hMem : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      st.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW).asSep ⋆
        (CryptoRegionV2.word spF 156 loW).asSep ⋆
        (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
        ProjPointRegion (spF + 3696#32) qx0 qy0 qz0 ⋆
        ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
        ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆
        (CryptoRegionV2.word (spF + 4136#32) 1 padW).asSep ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    let Qres := strausLoopSpec aNaf bNaf A B i0 edPointNeutral
    ∃ (k : Nat) (stF : MmioState 32) (cW' stkW' : Nat → BitVec 32) (outB : Nat → UInt8),
      Boot0Steps env k st stF ∧ stF.mmioLog = st.mmioLog ∧ stF.mach.pc = pc64 (svW 12) ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 1048)) ∧
      cal12OfRf stF.mach.data.regs =
        ⟨svW 11, svW 10, svW 9, svW 8, svW 7, svW 6, svW 5, svW 4,
         svW 3, svW 2, svW 1, svW 0⟩ ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords cW').asSep ⋆
        (CryptoRegionV2.word spF 1048 stkW').asSep ⋆
        (CryptoRegionV2.byte pOut32 32 outB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) ∧
      (List.range 32).map outB = edPointEncode (projAsExt Qres) ∧
      (projAsExt Qres).Equiv Qres := by
  intro spF Qres
  obtain ⟨hcI0, hcI1, hcI2, hcI3, _⟩ := chk_str_traces
  have hSpFAl' : spF.toNat % 4 = 0 := hSpFAl
  have hSpFNW' : spF.toNat + 4192 < 2 ^ 32 := hSpFNW
  have hSl := fun off nW hOA hE w => slot_valid_of_frame' hSpFAl' hSpFNW' off nW hOA hE w
  have hP3736 : (spF + 3696#32) + 40#32 = spF + 3736#32 := by rw [BitVec.add_assoc]; rfl
  have hP3776 : (spF + 3696#32) + 80#32 = spF + 3776#32 := by rw [BitVec.add_assoc]; rfl
  let c0 := cal12OfRf st.mach.data.regs
  let rMid := (CryptoRegionV2.word spF 156 loW).asSep ⋆
    (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
    (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep
  let rEnd := (CryptoRegionV2.word (spF + 4136#32) 1 padW).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆ frame
  have hAt0 : CurveAt env st st PC_VERIFY_RAW_INIT spF c0
      ((CryptoRegionV2.word spCal calWords calW).asSep ⋆ rMid ⋆
       ((CryptoRegionV2.word (spF + 3696#32) 10 qx0).asSep ⋆
        (CryptoRegionV2.word (spF + 3736#32) 10 qy0).asSep ⋆
        (CryptoRegionV2.word (spF + 3776#32) 10 qz0).asSep) ⋆
       ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
       ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆
       (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆ rEnd) := by
    refine ⟨⟨0, .refl (cfg := bao1xCfg) st⟩, rfl, hPc, hSp, rfl, ?_⟩
    dsimp only at hMem
    rw [roOneEq] at hMem; unfold ProjPointRegion at hMem; rw [hP3736, hP3776] at hMem
    dsimp only [rMid, rEnd]; exact sep_ac (sep_init_at0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hMem
  -- 1. Identity init: memset(Q.X, 0, 40), memcpy(Q.Y, ONE, 40), memcpy(Q.Z, ONE, 40), setup regs
  have h3696 := hSl 3696 10 (by decide) (by decide) qx0
  have h3736 := hSl 3736 10 (by decide) (by decide) qy0
  have h3776 := hSl 3776 10 (by decide) (by decide) qz0
  obtain ⟨st1, hAt1, hQx0V, hQx0B⟩ := stepMemsetZero40 _ tr_init_0 hcI0
    0x6001_34a6#32 ((spF + 2047#32) + 1649#32) c0 h3696.2.1 h3696.2.2 (by decide) hAt0
    (sep_init_mem0 _ _ _ _ _ _ _ _ _) (by rw [BitVec.add_assoc spF]; rfl) rfl
  let c1a : CurveCal12 :=
    { c0 with s3 := (spF + 2047#32) + 1689#32,
              s5 := 0x6001_7000#32 + (-2000 : Int64).toBitVec.setWidth 32 }
  let c1 : CurveCal12 := { c0 with s3 := spF + 3736#32, s5 := 0x6001_6830#32 }
  obtain ⟨st2, cW2, hAt2a⟩ := stepMemcpyN_zero (nW := 10) (dInit := qy0) (sW := roOneW)
    _ tr_init_1 hcI1 0x6001_34c6#32 (0#32 + ((spF + 2047#32) + 1689#32))
    (0#32 + (0x6001_7000#32 + (-2000 : Int64).toBitVec.setWidth 32)) c1a
    (by decide) (by omega) hVC hCalNW h3736.2.1 h3736.2.2 (by decide) (by decide) (by decide)
    hAt1 (sep_init_mem1 _ _ _ _ _ _ _ _ _)
    (by rw [BitVec.zero_add, BitVec.add_assoc spF]; rfl) (by decide) rfl
  have hAt2 : CurveAt env st st2 0x6001_34c6#32 spF c1 _ := hAt2a.updCal
    (CurveCal12.ext rfl rfl rfl (by dsimp only [c1a, c1]; rw [BitVec.add_assoc spF]; rfl) rfl
      (by dsimp only [c1a, c1]; decide) rfl rfl rfl rfl rfl rfl)
  let c2a : CurveCal12 := { c1 with s4 := (spF + 2047#32) + 1729#32 }
  let c2 : CurveCal12 := { c1 with s4 := spF + 3776#32 }
  obtain ⟨st3, cW3, hAt3a⟩ := stepMemcpyN_zero (nW := 10) (dInit := qz0) (sW := roOneW)
    _ tr_init_2 hcI2 0x6001_34de#32 (0#32 + ((spF + 2047#32) + 1729#32)) (0#32 + 0x6001_6830#32) c2a
    (by decide) (by omega) ⟨hVC.1, hVC.2⟩ hCalNW h3776.2.1 h3776.2.2 (by decide) (by decide)
    (by decide) hAt2 (sep_init_mem2 _ _ _ _ _ _ _ _ _)
    (by rw [BitVec.zero_add, BitVec.add_assoc spF]; rfl) (by decide) rfl
  have hAt3 : CurveAt env st st3 0x6001_34de#32 spF c2 _ := hAt3a.updCal
    (CurveCal12.ext rfl rfl rfl rfl (by dsimp only [c2a, c2]; rw [BitVec.add_assoc spF]; rfl)
      rfl rfl rfl rfl rfl rfl rfl)
  let cLoop : CurveCal12 :=
    { c2 with s5 := spF + 624#32, s8 := spF + 880#32, s9 := 1#32, s10 := 16#32 }
  obtain ⟨st4, _, hAt4, _, _⟩ :=
    aluStep_curveAt tr_init_3 hcI3 (fun _ => ()) PC_VERIFY_RAW_STRAUS_LOOP spF cLoop () hAt3 rfl
  have hCLoopEq : cLoop =
      ⟨BitVec.ofNat 32 i0, c0.s1, pOut32, spF + 3736#32, spF + 3776#32,
       spF + 624#32, spF + 1136#32, spF + 2416#32, spF + 880#32, 1#32, 16#32, c0.s11⟩ :=
    CurveCal12.ext hS0 rfl hS2 rfl rfl rfl hS6 hS7 rfl rfl rfl rfl
  have hQInit : ProjRep (fun _ => 0#32) roOneW roOneW edPointNeutral false := by
    unfold ProjRep edPointNeutral; simp only [Bool.false_eq_true, ↓reduceIte, feMul_one_eq_mod]
    exact ⟨by rw [hQx0V], by rw [show feVal roOneW = 1 from rodata_one_val],
      by rw [show feVal roOneW = 1 from rodata_one_val],
      hQx0B, rodata_one_bnd, rodata_one_bnd⟩
  -- 2. Straus 256-iteration loop (0x6001_34ea..0x6001_3688)
  let frLoop := (CryptoRegionV2.word spF 156 loW).asSep ⋆
    (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆ rEnd
  have hMemLoop : st4.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords cW3).asSep ⋆
      (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
      (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
      (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
      ProjPointRegion (spF + 3696#32) (fun _ => 0#32) roOneW roOneW ⋆
      ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
      ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆ frLoop := by
    unfold ProjPointRegion; rw [hP3736, hP3776]
    dsimp only [frLoop, rMid] at *
    exact sep_ac (sep_init_loop _ _ _ _ _ _ _ _ _ _ _ _ _) hAt4.2.2.2.2.2
  obtain ⟨kL, st5, s1_5, s11_5, neg5, cW5, qx5, qy5, qz5, rx5, ry5, rz5, rt5, ex5, ey5, ez5, et5,
          hBL, hLL, hPc5, hSp5, hCal5, hMem5, hQ5⟩ :=
    bao1xBoot0_straus_loop_correct env sc calWords
      ⟨hCal.1, hCal.2.1, by omega, hCal.2.2.2.1, hCal.2.2.2.2⟩
      spCal pOut32 aNaf bNaf tblA tblB A B frLoop hDa hDb hTblA hTblB hSpFAl hSpFNW
      i0 hI0 st4 edPointNeutral false c0.s1 c0.s11 cW3 (fun _ => 0#32) roOneW roOneW
      rx0 ry0 rz0 rt0 ex0 ey0 ez0 et0 ⟨hVC.1, hCalNW⟩ hQInit
      hAt4.2.2.1 hAt4.2.2.2.1 (hAt4.2.2.2.2.1.trans hCLoopEq) hMemLoop
  -- 3. Split loop buffers into active compress slots + untouched tails; invoke compress epilogue
  have hSp624 : (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep =
      (CryptoRegionV2.word (spF + 624#32) 10 (leBytesToWord aNaf)).asSep ⋆
      (CryptoRegionV2.word (spF + 664#32) 54 (fun i => leBytesToWord aNaf (10 + i))).asSep := by
    rw [← wordRegionV2_leBytesToWord_eq_byte (spF + 624#32) 64 aNaf,
        wordRegionV2_split_at (spF + 624#32) 10 54 _ (by decide),
        show (spF + 624#32) + BitVec.ofNat 32 (4 * 10) = spF + 664#32 by rw [BitVec.add_assoc]; rfl]
  have hSp880 : (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep =
      (CryptoRegionV2.word (spF + 880#32) 10 (leBytesToWord bNaf)).asSep ⋆
      (CryptoRegionV2.word (spF + 920#32) 54 (fun i => leBytesToWord bNaf (10 + i))).asSep := by
    rw [← wordRegionV2_leBytesToWord_eq_byte (spF + 880#32) 64 bNaf,
        wordRegionV2_split_at (spF + 880#32) 10 54 _ (by decide),
        show (spF + 880#32) + BitVec.ofNat 32 (4 * 10) = spF + 920#32 by rw [BitVec.add_assoc]; rfl]
  have hSp1136 : (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep =
      (CryptoRegionV2.word (spF + 1136#32) 10 tblA).asSep ⋆
      (CryptoRegionV2.word (spF + 1176#32) 310 (fun i => tblA (10 + i))).asSep := by
    rw [wordRegionV2_split_at (spF + 1136#32) 10 310 tblA (by decide),
        show (spF + 1136#32) + BitVec.ofNat 32 (4 * 10) = spF + 1176#32 by
          rw [BitVec.add_assoc]; rfl]
  have hSp2416 : (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep =
      (CryptoRegionV2.word (spF + 2416#32) 10 tblB).asSep ⋆
      (CryptoRegionV2.word (spF + 2456#32) 10 (fun i => tblB (10 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 2496#32) 300 (fun i => tblB (20 + i))).asSep := by
    rw [wordRegionV2_split_at (spF + 2416#32) 10 310 tblB (by decide),
        show (spF + 2416#32) + BitVec.ofNat 32 (4 * 10) = spF + 2456#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_split_at (spF + 2456#32) 10 300 (fun i => tblB (10 + i)) (by decide),
        show (spF + 2456#32) + BitVec.ofNat 32 (4 * 10) = spF + 2496#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr (spF + 2496#32) 300 (fun i => tblB (10 + (10 + i)))
          (fun i => tblB (20 + i)) (fun i _ => by congr 1; omega)]
    rw [Std.ExtHashMap.sep_assoc]
  obtain ⟨r5W, hR5W⟩ := extPointRegion_eq_word40' (spF + 3816#32) rx5 ry5 rz5 rt5
  have hSp3816 : ExtPointRegion (spF + 3816#32) rx5 ry5 rz5 rt5 =
      (CryptoRegionV2.word (spF + 3816#32) 20 r5W).asSep ⋆
      (CryptoRegionV2.word (spF + 3896#32) 20 (fun i => r5W (20 + i))).asSep := by
    rw [hR5W, wordRegionV2_split_at (spF + 3816#32) 20 20 r5W (by decide),
        show (spF + 3816#32) + BitVec.ofNat 32 (4 * 20) = spF + 3896#32 by
          rw [BitVec.add_assoc]; rfl]
  let frCmp :=
    (CryptoRegionV2.word (spF + 664#32) 54 (fun i => leBytesToWord aNaf (10 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 920#32) 54 (fun i => leBytesToWord bNaf (10 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1176#32) 310 (fun i => tblA (10 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 2496#32) 300 (fun i => tblB (20 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3896#32) 20 (fun i => r5W (20 + i))).asSep ⋆
    ((CryptoRegionV2.word spF 156 loW).asSep ⋆
     (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
     (CryptoRegionV2.word (spF + 4136#32) 1 padW).asSep ⋆ frame)
  have hMem5' : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords cW5).asSep ⋆
      (CryptoRegionV2.word (spF + 624#32) 10 (leBytesToWord aNaf)).asSep ⋆
      (CryptoRegionV2.word (spF + 880#32) 10 (leBytesToWord bNaf)).asSep ⋆
      (CryptoRegionV2.word (spF + 1136#32) 10 tblA).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 10 tblB).asSep ⋆
      (CryptoRegionV2.word (spF + 2456#32) 10 (fun i => tblB (10 + i))).asSep ⋆
      ProjPointRegion (spF + 3696#32) qx5 qy5 qz5 ⋆
      (CryptoRegionV2.word (spF + 3816#32) 20 r5W).asSep ⋆
      ExtPointRegion (spF + 3976#32) ex5 ey5 ez5 et5 ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
      (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆ frCmp := by
    rw [hSp624, hSp880, hSp1136, hSp2416, hSp3816] at hMem5
    have hFr : frLoop = (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆
        ((CryptoRegionV2.word spF 156 loW).asSep ⋆
         (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
         (CryptoRegionV2.word (spF + 4136#32) 1 padW).asSep ⋆ frame) := by
      dsimp only [frLoop, rEnd]; ac_rfl
    rw [hFr] at hMem5
    dsimp only [frCmp]
    exact sep_ac (sep_loop_to_cmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hMem5
  obtain ⟨kC, stF, cWF, s624', s880', s1136', s2416', s2456', s3816', rxF, ryF, rzF, rtF, outB,
          hBC, hLC, hPcF, hSpF, hCalF, hMemF, hEnc, _⟩ :=
    bao1xBoot0_verify_raw_compress_epilogue_correct env calWords hCal.2.2.1 st5 frCmp spCal pOut32
      cW5 (leBytesToWord aNaf) (leBytesToWord bNaf) tblA tblB (fun i => tblB (10 + i))
      qx5 qy5 qz5 r5W ex5 ey5 ez5 et5 svW outInit hPc5 hSp5
      (congrArg CurveCal12.s2 hCal5) (congrArg CurveCal12.s3 hCal5) (congrArg CurveCal12.s4 hCal5)
      hRaAl ⟨hVC.1, hVC.2⟩ hCalNW hSpFAl hSpFNW hOutAl hOutNW
      (fun i hi => Nat.lt_trans (hQ5.2.2.2.1 i hi) (by decide))
      (fun i hi => Nat.lt_trans (hQ5.2.2.2.2.1 i hi) (by decide))
      (fun i hi => Nat.lt_trans (hQ5.2.2.2.2.2 i hi) (by decide)) hMem5'
  -- 4. Reassemble full 1048-word stack frame and cancel `-1` projective scale via `projAsExt`
  obtain ⟨qW, hQW⟩ := projPointRegion_eq_word30 (spF + 3696#32) qx5 qy5 qz5
  obtain ⟨rFW, hRFW⟩ := extPointRegion_eq_word40' (spF + 3976#32) rxF ryF rzF rtF
  obtain ⟨stkW', hGlue⟩ := glueStk1048 spF loW s624' (fun i => leBytesToWord aNaf (10 + i))
    s880' (fun i => leBytesToWord bNaf (10 + i)) s1136' (fun i => tblA (10 + i))
    s2416' s2456' (fun i => tblB (20 + i)) qW s3816' (fun i => r5W (20 + i)) rFW padW svW
  rcases hAt4.1 with ⟨kI, hBI⟩
  refine ⟨kI + kL + kC, stF, cWF, stkW', outB, (hBI.trans hBL).trans hBC,
    by rw [hLC, hLL, hAt4.2.1], hPcF, hSpF, hCalF, ?_, ?_, projAsExt_equiv Qres⟩
  · dsimp only [frCmp] at hMemF; rw [hQW, hRFW] at hMemF
    have hM' := sep_ac (sep_cmp_to_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hMemF
    rw [hGlue, ← roOneEq] at hM'; exact hM'
  · rw [hEnc, projRep_projAsExt_eq hQ5]

/-! ## 5. 100% ZERO-ASSUMPTION Closure & RFC 8032 `edZMul` / `edPointEncode` Bridge -/

private theorem mulOk_26_26 : Fe2625MulBoundsOk (2 ^ 26) (2 ^ 26) :=
  ⟨by decide, by decide, by decide⟩
private theorem mulOk_26_27 : Fe2625MulBoundsOk (2 ^ 26) (2 ^ 27) :=
  ⟨by decide, by decide, by decide⟩
private theorem mulOk_26_3x26 : Fe2625MulBoundsOk (2 ^ 26) (3 * 2 ^ 26) :=
  ⟨by decide, by decide, by decide⟩
private theorem mulOk_3x26_26 : Fe2625MulBoundsOk (3 * 2 ^ 26) (2 ^ 26) :=
  ⟨by decide, by decide, by decide⟩
private theorem mulOk_27_26 : Fe2625MulBoundsOk (2 ^ 27) (2 ^ 26) :=
  ⟨by decide, by decide, by decide⟩
private theorem mulOk_27_3x26 : Fe2625MulBoundsOk (2 ^ 27) (3 * 2 ^ 26) :=
  ⟨by decide, by decide, by decide⟩

/-- **ZERO-ASSUMPTION instantiation of `StrausLoopContracts env`:**
Composes `curveBaseContracts_concrete env` with
`bao1xBoot0_completedPoint_as_{extended,projective}_gen` under `CompletedWideBounds`
(`(2^26, 2^27, 3*2^26, 2^26) ∨ (2^26, 2^27, 2^26, 3*2^26)`). -/
noncomputable def strausLoopContracts_concrete (env : MmioEnv 32) : StrausLoopContracts env where
  base := curveBaseContracts_concrete env
  asExtStack := 232
  hAsExtPos := by decide
  asProjStack := 228
  hAsProjPos := by decide
  completedAsExt := fun st frame spBase pOut pIn stackW o0 o1 o2 o3 xW yW zW tW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVO hVI hWide hMem => by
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
    rcases hWide with ⟨hBX, hBY, ⟨hBZ, hBT⟩ | ⟨hBZ, hBT⟩⟩
    · obtain ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp', hCal, hM', hx, hy, hz, ht,
              htx, hty, htz, htt⟩ :=
        bao1xBoot0_completedPoint_as_extended_gen env st frame spBase pOut pIn ra stackW
          o0 o1 o2 o3 xW yW zW tW mulOk_26_26 mulOk_27_3x26 mulOk_3x26_26 mulOk_26_27
          hPc hSp hA0 hA1 hRa hRaAl hVSp hOX.toValid hOY.toValid hOZ.toValid hOT.toValid
          hIX.toValid hIY.toValid hIZ.toValid hIT.toValid hBX hBY hBZ hBT
          (sep_ac (by unfold ExtPointRegion; ac_rfl) hMem)
      exact ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp',
        curveCalleeRegs_of_rvCalleeSaved' hCal,
        sep_ac (by unfold ExtPointRegion; ac_rfl) hM', hx, hy, hz, ht,
        fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
        fe2625TightBound_to_bnd26 htz, fe2625TightBound_to_bnd26 htt⟩
    · obtain ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp', hCal, hM', hx, hy, hz, ht,
              htx, hty, htz, htt⟩ :=
        bao1xBoot0_completedPoint_as_extended_gen env st frame spBase pOut pIn ra stackW
          o0 o1 o2 o3 xW yW zW tW mulOk_26_3x26 mulOk_27_26 mulOk_26_3x26 mulOk_26_27
          hPc hSp hA0 hA1 hRa hRaAl hVSp hOX.toValid hOY.toValid hOZ.toValid hOT.toValid
          hIX.toValid hIY.toValid hIZ.toValid hIT.toValid hBX hBY hBZ hBT
          (sep_ac (by unfold ExtPointRegion; ac_rfl) hMem)
      exact ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp',
        curveCalleeRegs_of_rvCalleeSaved' hCal,
        sep_ac (by unfold ExtPointRegion; ac_rfl) hM', hx, hy, hz, ht,
        fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
        fe2625TightBound_to_bnd26 htz, fe2625TightBound_to_bnd26 htt⟩
  completedAsProj := fun st frame spBase pOut pIn stackW o0 o1 o2 xW yW zW tW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVO hVI hWide hMem => by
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
    rcases hWide with ⟨hBX, hBY, ⟨hBZ, hBT⟩ | ⟨hBZ, hBT⟩⟩
    · obtain ⟨k, st', stackW', pxW, pyW, pzW, hB, hL, hPc', hSp', hCal, hM', hx, hy, hz,
              htx, hty, htz⟩ :=
        bao1xBoot0_completedPoint_as_projective_gen env st frame spBase pOut pIn ra stackW
          o0 o1 o2 xW yW zW tW mulOk_26_26 mulOk_27_3x26 mulOk_3x26_26
          hPc hSp hA0 hA1 hRa hRaAl hVSp hOX.toValid hOY.toValid hOZ.toValid
          hIX.toValid hIY.toValid hIZ.toValid hIT.toValid hBX hBY hBZ hBT
          (sep_ac (by unfold ProjPointRegion ExtPointRegion; ac_rfl) hMem)
      exact ⟨k, st', stackW', pxW, pyW, pzW, hB, hL, hPc', hSp',
        curveCalleeRegs_of_rvCalleeSaved' hCal,
        sep_ac (by unfold ProjPointRegion ExtPointRegion; ac_rfl) hM', hx, hy, hz,
        fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
        fe2625TightBound_to_bnd26 htz⟩
    · obtain ⟨k, st', stackW', pxW, pyW, pzW, hB, hL, hPc', hSp', hCal, hM', hx, hy, hz,
              htx, hty, htz⟩ :=
        bao1xBoot0_completedPoint_as_projective_gen env st frame spBase pOut pIn ra stackW
          o0 o1 o2 xW yW zW tW mulOk_26_3x26 mulOk_27_26 mulOk_26_3x26
          hPc hSp hA0 hA1 hRa hRaAl hVSp hOX.toValid hOY.toValid hOZ.toValid
          hIX.toValid hIY.toValid hIZ.toValid hIT.toValid hBX hBY hBZ hBT
          (sep_ac (by unfold ProjPointRegion ExtPointRegion; ac_rfl) hMem)
      exact ⟨k, st', stackW', pxW, pyW, pzW, hB, hL, hPc', hSp',
        curveCalleeRegs_of_rvCalleeSaved' hCal,
        sep_ac (by unfold ProjPointRegion ExtPointRegion; ac_rfl) hM', hx, hy, hz,
        fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
        fe2625TightBound_to_bnd26 htz⟩

theorem strausLoopContracts_concrete_stacks (env : MmioEnv 32) :
    (strausLoopContracts_concrete env).base.memcpyStack = 4 ∧
    (strausLoopContracts_concrete env).base.subStack = 44 ∧
    (strausLoopContracts_concrete env).asExtStack = 232 ∧
    (strausLoopContracts_concrete env).asProjStack = 228 := by
  exact ⟨curveBaseContracts_concrete_memcpyStack env, curveBaseContracts_concrete_subStack env,
    rfl, rfl⟩

theorem strausDigitStep_valid {Q P : ExtPoint} (hQ : Q.Valid) (hP : P.Valid) (d : UInt8) :
    (strausDigitStep Q P d).Valid := by
  unfold strausDigitStep; dsimp only
  split
  · exact edPointAdd_valid hQ (edOddMul_valid hP _)
  · split
    · exact edPointSub_valid hQ (edOddMul_valid hP _)
    · exact hQ

theorem strausLoopSpec_valid {aNaf bNaf : Nat → UInt8} {A B : ExtPoint}
    (hA : A.Valid) (hB : B.Valid) :
    ∀ (i : Nat) (Q : ExtPoint), Q.Valid → (strausLoopSpec aNaf bNaf A B i Q).Valid
  | 0, _, hQ =>
      strausDigitStep_valid (strausDigitStep_valid (edPointDouble_valid hQ) hA _) hB _
  | i + 1, _, hQ =>
      strausLoopSpec_valid hA hB i _
        (strausDigitStep_valid (strausDigitStep_valid (edPointDouble_valid hQ) hA _) hB _)

theorem projAsExt_valid {Q : ExtPoint} (hQ : Q.Valid) : (projAsExt Q).Valid := by
  rcases hQ with ⟨⟨_, _, hZLt, _, hC, hT⟩, hZ0⟩
  have hZMod : Q.Z % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt hZLt]; exact hZ0
  have hZ2Ne : feMul Q.Z Q.Z ≠ 0 := fun h0 => by
    rcases feMul_eq_zero_iff.mp h0 with h | h <;> exact hZMod h
  refine ⟨⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, ?_, ?_⟩, hZ2Ne⟩
  · unfold projAsExt feMul; dsimp only
    have hL : (Q.Y * Q.Z % p25519 * (Q.Y * Q.Z % p25519)) % p25519 =
        ((Q.Y * Q.Y) % p25519 * (Q.Z * Q.Z % p25519)) % p25519 := by
      rw [← Nat.mul_mod (Q.Y * Q.Z), ← Nat.mul_mod (Q.Y * Q.Y)]; congr 1; ac_rfl
    rw [hL, hC, ← Nat.mul_mod]
    have hR : (Q.X * Q.Z % p25519 * (Q.X * Q.Z % p25519) +
        Q.Z * Q.Z % p25519 * (Q.Z * Q.Z % p25519) +
        edD * (Q.X * Q.Y % p25519 * (Q.X * Q.Y % p25519))) % p25519 =
        (Q.X * Q.Z * (Q.X * Q.Z) + Q.Z * Q.Z * (Q.Z * Q.Z) +
        edD * (Q.Z * Q.T * (Q.Z * Q.T))) % p25519 := by
      rw [Nat.add_mod (_ + _), Nat.add_mod (Q.X * Q.Z % p25519 * _),
          ← Nat.mul_mod (Q.X * Q.Z), ← Nat.mul_mod (Q.Z * Q.Z),
          Nat.mul_mod edD (Q.X * Q.Y % p25519 * _), ← Nat.mul_mod (Q.X * Q.Y),
          Nat.mul_mod (Q.X * Q.Y), hT, ← Nat.mul_mod (Q.Z * Q.T),
          ← Nat.mul_mod edD, ← Nat.add_mod (Q.X * Q.Z * (Q.X * Q.Z)),
          ← Nat.add_mod (Q.X * Q.Z * (Q.X * Q.Z) + Q.Z * Q.Z * (Q.Z * Q.Z))]
    rw [hR]; congr 1; rw [Nat.add_mul, Nat.add_mul]
    congr 1; · congr 1 <;> ac_rfl
    · ac_rfl
  · unfold projAsExt feMul; dsimp only
    rw [← Nat.mul_mod (Q.X * Q.Z), ← Nat.mul_mod (Q.Z * Q.Z)]
    congr 1; ac_rfl

theorem strausDigitStep_equiv_edZMul {Q P : ExtPoint} (hQ : Q.Valid) (hP : P.Valid)
    {d : UInt8} (hd : naf5ValidDigit d) :
    (strausDigitStep Q P d).Equiv (edPointAdd Q (edZMul (i8Val d) P)) := by
  unfold strausDigitStep; dsimp only
  have hOdd := fun hne => (naf5ValidDigit_index_lt_8 hd hne).2
  by_cases hPos : i8Val d > 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hPos)]
    have hNat : 2 * (((i8Val d).natAbs - 1) / 2) + 1 = (i8Val d).natAbs := by
      have := hOdd (by omega); omega
    have hZ : edZMul (i8Val d) P = edNMul (2 * (((i8Val d).natAbs - 1) / 2) + 1) P := by
      rw [hNat]; cases hV : i8Val d with
      | ofNat n => rfl
      | negSucc n => rw [hV] at hPos; omega
    rw [hZ]
    exact edPointAdd_congr hQ hQ (edOddMul_valid hP _) (edNMul_valid hP _)
      (extPointEquiv_refl Q) (edOddMul_equiv_edNMul hP _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hPos)]
    by_cases hNeg : i8Val d < 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
      have hNat : 2 * (((i8Val d).natAbs - 1) / 2) + 1 = (i8Val d).natAbs := by
        have := hOdd (by omega); omega
      have hZ : edZMul (i8Val d) P =
          edPointNeg (edNMul (2 * (((i8Val d).natAbs - 1) / 2) + 1) P) := by
        rw [hNat]; cases hV : i8Val d with
        | ofNat n => rw [hV] at hNeg; simp only [Int.ofNat_eq_natCast] at hNeg; omega
        | negSucc n => rfl
      rw [hZ]
      exact edPointAdd_congr hQ hQ (edPointNeg_valid (edOddMul_valid hP _))
        (edPointNeg_valid (edNMul_valid hP _)) (extPointEquiv_refl Q)
        (edPointNeg_congr (edOddMul_valid hP _) (edNMul_valid hP _) (edOddMul_equiv_edNMul hP _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hNeg)]
      have h0 : i8Val d = 0 := by omega
      rw [h0]; exact extPointEquiv_symm (edPointAdd_neutral_right Q)

theorem strausLoopSpec_equiv_edZMul {aNaf bNaf : Nat → UInt8} {A B : ExtPoint}
    (hA : A.Valid) (hB : B.Valid)
    (hDa : ∀ j < 256, naf5ValidDigit (aNaf j)) (hDb : ∀ j < 256, naf5ValidDigit (bNaf j)) :
    ∀ (i : Nat), i < 256 → ∀ (Q : ExtPoint) (u v : Int), Q.Valid →
      Q.Equiv (edPointAdd (edZMul u A) (edZMul v B)) →
      (strausLoopSpec aNaf bNaf A B i Q).Equiv
        (edPointAdd
          (edZMul (2 ^ (i + 1) * u + nafSumPrefix aNaf (i + 1)) A)
          (edZMul (2 ^ (i + 1) * v + nafSumPrefix bNaf (i + 1)) B))
  | 0, hI, Q, u, v, hQ, hInv => by
    unfold strausLoopSpec strausIterStep
    have hDblQ := edPointDouble_valid hQ
    have hStepA := strausDigitStep_equiv_edZMul hDblQ hA (hDa 0 hI)
    have hStepB := strausDigitStep_equiv_edZMul
      (strausDigitStep_valid hDblQ hA (aNaf 0)) hB (hDb 0 hI)
    have hEq1 := extPointEquiv_trans
      (edPointAdd_valid (strausDigitStep_valid hDblQ hA (aNaf 0))
        (edZMul_valid hB (i8Val (bNaf 0))))
      hStepB
      (edPointAdd_congr (strausDigitStep_valid hDblQ hA (aNaf 0))
        (edPointAdd_valid hDblQ (edZMul_valid hA (i8Val (aNaf 0))))
        (edZMul_valid hB (i8Val (bNaf 0))) (edZMul_valid hB (i8Val (bNaf 0)))
        hStepA (extPointEquiv_refl _))
    have hSt := edZMul_straus_step hA hB hQ u v (i8Val (aNaf 0)) (i8Val (bNaf 0)) hInv
    have hFin := extPointEquiv_trans
      (edPointAdd_valid (edPointAdd_valid hDblQ (edZMul_valid hA (i8Val (aNaf 0))))
        (edZMul_valid hB (i8Val (bNaf 0)))) hEq1 hSt
    simpa [nafSumPrefix] using hFin
  | i + 1, hI, Q, u, v, hQ, hInv => by
    unfold strausLoopSpec
    have hDblQ := edPointDouble_valid hQ
    have hStepA := strausDigitStep_equiv_edZMul hDblQ hA (hDa (i + 1) hI)
    have hStepB := strausDigitStep_equiv_edZMul
      (strausDigitStep_valid hDblQ hA (aNaf (i + 1))) hB (hDb (i + 1) hI)
    have hEq1 := extPointEquiv_trans
      (edPointAdd_valid (strausDigitStep_valid hDblQ hA (aNaf (i + 1)))
        (edZMul_valid hB (i8Val (bNaf (i + 1))))) hStepB
      (edPointAdd_congr (strausDigitStep_valid hDblQ hA (aNaf (i + 1)))
        (edPointAdd_valid hDblQ (edZMul_valid hA (i8Val (aNaf (i + 1)))))
        (edZMul_valid hB (i8Val (bNaf (i + 1)))) (edZMul_valid hB (i8Val (bNaf (i + 1))))
        hStepA (extPointEquiv_refl _))
    have hInv' := extPointEquiv_trans
      (edPointAdd_valid (edPointAdd_valid hDblQ (edZMul_valid hA (i8Val (aNaf (i + 1)))))
        (edZMul_valid hB (i8Val (bNaf (i + 1))))) hEq1
      (edZMul_straus_step hA hB hQ u v (i8Val (aNaf (i + 1))) (i8Val (bNaf (i + 1))) hInv)
    have hQ'V : (strausIterStep Q A B (aNaf (i + 1)) (bNaf (i + 1))).Valid :=
      strausDigitStep_valid (strausDigitStep_valid hDblQ hA _) hB _
    have hIH := strausLoopSpec_equiv_edZMul hA hB hDa hDb i (by omega) _
      (2 * u + i8Val (aNaf (i + 1))) (2 * v + i8Val (bNaf (i + 1))) hQ'V hInv'
    have hPow : ∀ (c : Int) (x : Int) (p : Int),
        (2 : Int) ^ (i + 1) * (2 * x + c) + p =
          (2 : Int) ^ (i + 1 + 1) * x + (p + c * (2 : Int) ^ (i + 1)) := fun c x p => by
      rw [Int.pow_succ]; grind
    simpa [nafSumPrefix, hPow] using hIH

private theorem nafSumPrefix_eq_of_tail_zero {naf : Nat → UInt8} :
    ∀ {n m : Nat}, n ≤ m → (∀ j, n ≤ j → j < m → i8Val (naf j) = 0) →
      nafSumPrefix naf n = nafSumPrefix naf m
  | n, 0, hle, _ => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | n, m + 1, hle, hZ => by
    by_cases hEq : n = m + 1
    · subst hEq; rfl
    · rw [nafSumPrefix, hZ m (by omega) (by omega), Int.zero_mul, Int.add_zero]
      exact nafSumPrefix_eq_of_tail_zero (by omega) (fun j hj1 hj2 => hZ j hj1 (by omega))

theorem edPointEncode_projAsExt_straus_eq_edZMul {aNaf bNaf : Nat → UInt8} {A B : ExtPoint}
    (hA : A.Valid) (hB : B.Valid)
    (hDa : ∀ j < 256, naf5ValidDigit (aNaf j)) (hDb : ∀ j < 256, naf5ValidDigit (bNaf j))
    {i0 : Nat} (hI0 : i0 < 256)
    (hTailA : ∀ j, i0 < j → j < 256 → i8Val (aNaf j) = 0)
    (hTailB : ∀ j, i0 < j → j < 256 → i8Val (bNaf j) = 0) :
    let Qres := strausLoopSpec aNaf bNaf A B i0 edPointNeutral
    let target := edPointAdd (edZMul (nafSum aNaf) A) (edZMul (nafSum bNaf) B)
    (projAsExt Qres).Valid ∧ (projAsExt Qres).Equiv target ∧
    edPointEncode (projAsExt Qres) = edPointEncode target := by
  intro Qres target
  have hQV : Qres.Valid := strausLoopSpec_valid hA hB i0 edPointNeutral edPointNeutral_valid
  have hPV : (projAsExt Qres).Valid := projAsExt_valid hQV
  have hEq0 := strausLoopSpec_equiv_edZMul hA hB hDa hDb i0 hI0 edPointNeutral 0 0
    edPointNeutral_valid (extPointEquiv_symm (edPointAdd_neutral_left edPointNeutral))
  have hSA : nafSumPrefix aNaf (i0 + 1) = nafSum aNaf :=
    nafSumPrefix_eq_of_tail_zero (by omega) (fun j hj1 hj2 => hTailA j (by omega) hj2)
  have hSB : nafSumPrefix bNaf (i0 + 1) = nafSum bNaf :=
    nafSumPrefix_eq_of_tail_zero (by omega) (fun j hj1 hj2 => hTailB j (by omega) hj2)
  have hQEqT : Qres.Equiv target := by
    simpa [Qres, target, Int.mul_zero, Int.zero_add, hSA, hSB] using hEq0
  have hPEqT : (projAsExt Qres).Equiv target := extPointEquiv_trans hQV (projAsExt_equiv Qres) hQEqT
  have hTV : target.Valid := edPointAdd_valid (edZMul_valid hA _) (edZMul_valid hB _)
  exact ⟨hPV, hPEqT, edPointEncode_congr hPV hTV hPEqT⟩

/-- **100% ZERO-ASSUMPTION End-to-End Machine-Code Proof of `VerifyingKey::verify_raw` Core
(`0x6001_3490..0x6001_3802`: Identity Init + Straus Loop + Point Conversion + Compression +
13-Reg Epilogue + `ret`) Directly on `bao1x-boot0.img` (`<= std3`, ZERO unproved callees!):**
Instantiates `StrausLoopContracts` from `strausLoopContracts_concrete` (zero assumptions) and
bridges `strausLoopSpec` via `Boot0Ed25519VerifyMath` to prove the exact 32 compressed bytes
written to `pOut32` equal
`edPointEncode (edPointAdd (edZMul (nafSum aNaf) A) (edZMul (nafSum bNaf) B))`! -/
theorem bao1xBoot0_verify_raw_straus_compress_zeroAssump (env : MmioEnv 32)
    (calWords : Nat) (hCal : 428 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spCal pOut32 : BitVec 32) (i0 : Nat)
    (aNaf bNaf : Nat → UInt8) (tblA tblB : Nat → BitVec 32) (A B : ExtPoint)
    (calW loW qx0 qy0 qz0 rx0 ry0 rz0 rt0 ex0 ey0 ez0 et0 padW svW : Nat → BitVec 32)
    (outInit : Nat → UInt8)
    (hAV : A.Valid) (hBV : B.Valid)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW_INIT)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * calWords))
    (hI0 : i0 < 256) (hS0 : st.mach.data.regs.get .s0 = BitVec.ofNat 32 i0)
    (hS2 : st.mach.data.regs.get .s2 = pOut32)
    (hS6 : st.mach.data.regs.get .s6 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 1136#32)
    (hS7 : st.mach.data.regs.get .s7 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 2416#32)
    (hRaAl : (svW 12).toNat % 2 = 0)
    (hVC : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hOutAl : pOut32.toNat % 4 = 0) (hOutNW : pOut32.toNat + 32 < 2 ^ 32)
    (hDa : ∀ j < 256, naf5ValidDigit (aNaf j)) (hDb : ∀ j < 256, naf5ValidDigit (bNaf j))
    (hTailA : ∀ j, i0 < j → j < 256 → i8Val (aNaf j) = 0)
    (hTailB : ∀ j, i0 < j → j < 256 → i8Val (bNaf j) = 0)
    (hTblA : ∀ j < 8, NafTable5EntryOk A tblA j) (hTblB : ∀ j < 8, NafTable5EntryOk B tblB j)
    (hMem : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      st.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW).asSep ⋆
        (CryptoRegionV2.word spF 156 loW).asSep ⋆
        (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
        ProjPointRegion (spF + 3696#32) qx0 qy0 qz0 ⋆
        ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
        ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆
        (CryptoRegionV2.word (spF + 4136#32) 1 padW).asSep ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    let Qres := strausLoopSpec aNaf bNaf A B i0 edPointNeutral
    let target := edPointAdd (edZMul (nafSum aNaf) A) (edZMul (nafSum bNaf) B)
    ∃ (k : Nat) (stF : MmioState 32) (cW' stkW' : Nat → BitVec 32) (outB : Nat → UInt8),
      Boot0Steps env k st stF ∧ stF.mmioLog = st.mmioLog ∧ stF.mach.pc = pc64 (svW 12) ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 1048)) ∧
      cal12OfRf stF.mach.data.regs =
        ⟨svW 11, svW 10, svW 9, svW 8, svW 7, svW 6, svW 5, svW 4,
         svW 3, svW 2, svW 1, svW 0⟩ ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords cW').asSep ⋆
        (CryptoRegionV2.word spF 1048 stkW').asSep ⋆
        (CryptoRegionV2.byte pOut32 32 outB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) ∧
      (List.range 32).map outB = edPointEncode (projAsExt Qres) ∧
      (List.range 32).map outB = edPointEncode target ∧
      (projAsExt Qres).Valid ∧ (projAsExt Qres).Equiv target := by
  intro spF Qres target
  obtain ⟨k, stF, cW', stkW', outB, hB, hL, hPcF, hSpF, hCalF, hMemF, hEnc, _⟩ :=
    bao1xBoot0_verify_raw_straus_compress_correct env (strausLoopContracts_concrete env) calWords
      (by dsimp only [strausLoopContracts_concrete]
          rw [curveBaseContracts_concrete_memcpyStack, curveBaseContracts_concrete_subStack]
          omega)
      st frame spCal pOut32 i0 aNaf bNaf tblA tblB A B calW loW qx0 qy0 qz0
      rx0 ry0 rz0 rt0 ex0 ey0 ez0 et0 padW svW outInit
      hPc hSp hI0 hS0 hS2 hS6 hS7 hRaAl hVC hCalNW hSpFAl hSpFNW hOutAl hOutNW
      hDa hDb hTblA hTblB hMem
  obtain ⟨hPV, hPEqT, hEncEq⟩ :=
    edPointEncode_projAsExt_straus_eq_edZMul hAV hBV hDa hDb hI0 hTailA hTailB
  exact ⟨k, stF, cW', stkW', outB, hB, hL, hPcF, hSpF, hCalF, hMemF,
    hEnc, hEnc.trans hEncEq, hPV, hPEqT⟩

end

/-! ## 6. Axiom Purity Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_straus_loop_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_straus_loop_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_straus_compress_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_straus_compress_correct

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_straus_compress_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_straus_compress_zeroAssump

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
