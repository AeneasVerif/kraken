/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripKit

/-!
# Core 3 Block-Op Kernel Certificates (`Ecdh4Bio.Core3OpsCerts`)

Pre-compiled `decide +kernel` identities for `(blk.ops 3)` across all 12 epoch blocks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem c3_fin3_split (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

theorem c3_ops_stage12Z0 :
    blkStage12Z0.ops 3 =
      [.evWait evInitBit] ++ tokPop8 2 8 ++ tokMul2Master 3 2 0 16 ++ tokPush8 3 12 ++
      [.evSet (evB 0), .evSet (evM2 0), .evWait (evD 0), .evClr (bankMask 2), .evSet (evA 1)] ++
      tokPush8 2 28 ++ tokPush8 3 20 ++
      [.evSet (evB 1), .evSet (evM2 1), .evWait (evD 1), .evClr (bankMask 0), .evSet (evA 2)] ++
      tokPop8 2 36 ++ tokPop8 2 44 ++ tokMul2Master 3 2 28 52 ++ [.evSet (evB 2)] ++
      tokPop8 2 64 ++ tokMul2Master 3 2 40 72 ++ tokPush8 3 52 ++ [.evSet (evC 2)] ++
      tokPop8 2 84 ++ [.evSet (evX 2)] ++ tokPop8 2 92 ++ [.evSet (evY4 2)] ++
      tokMul2Master 3 2 60 100 ++ tokPush8 2 112 ++ tokPush8 3 72 ++
      [.evSet (evM2 2), .evWait (evD 2), .evClr (bankMask 1), .evSet (evA 0)] := by decide +kernel

theorem c3_ops_zaddu (b : Fin 3) :
    (blkZaddu b).ops 3 =
      tokPop8 2 0 ++ tokPop8 2 8 ++ tokMul2Master 3 2 0 16 ++ [.evSet (evB b)] ++
      tokPop8 2 28 ++ tokMul2Master 3 2 12 36 ++ tokPush8 3 24 ++ [.evSet (evC b)] ++
      tokPop8 2 48 ++ [.evSet (evX b)] ++ tokPop8 2 56 ++ [.evSet (evY4 b)] ++
      tokMul2Master 3 2 32 64 ++ tokPush8 2 76 ++ tokPush8 3 44 ++
      [.evSet (evM2 b), .evWait (evD b), .evClr (bankMask (next2Bank3 b)),
       .evSet (evA (nextBank3 b))] := by
  rcases c3_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c3_ops_sg1Bwd0 :
    blkSafeGcd1Bwd0.ops 3 =
      tokPush8 0 0 ++ tokPop8 1 0 ++
      [.evSet (evM2 2), .evWait (evD 2), .evClr (bankMask 1), .evSet (evA 0)] ++
      tokPush8 1 8 ++ [.evSet (evB 0)] ++ tokMul2Master 3 2 78 40 ++
      [.evSet (evC 0), .evWait (evY4 0)] ++ tokPush8 0 20 ++ [.evSet (evM2 0)] ++
      tokMul2Master 3 2 90 52 ++
      [.evWait (evD 0), .evClr (bankMask 2), .evSet (evA 1)] := by decide +kernel

theorem c3_ops_bwdMid (b : Fin 3) :
    (blkBwdMid b).ops 3 =
      tokPush8 1 0 ++ [.evSet (evB b)] ++ tokMul2Master 3 2 0 0 ++
      [.evSet (evC b), .evWait (evY4 b)] ++ tokPush8 0 12 ++ [.evSet (evM2 b)] ++
      tokMul2Master 3 2 12 12 ++
      [.evWait (evD b), .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))] := by
  rcases c3_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c3_ops_bwdLast :
    blkBwdLast.ops 3 =
      tokPush8 1 0 ++ [.evSet (evB 0)] ++ tokMul2Master 3 2 0 0 ++
      [.evSet (evC 0), .evWait (evY4 0)] ++ tokPush8 0 12 ++
      [.evSet (evM2 0), .evWait (evD 0), .evClr (bankMask 2), .evSet (evA 1)] := by decide +kernel

theorem c3_ops_win64DblPre :
    blkWin64DblPre.ops 3 =
      [.pop 2 0, .evSet (evM2 1), .evWait (evD 1), .evClr (bankMask 0), .evSet (evA 2)] ++
      tokPop8 2 1 ++ tokPop8 1 0 ++ tokMul2Master 3 2 0 9 ++ tokPush8 1 8 ++
      [.evClr (bankMask 1), .evSet (evA 0)] := by decide +kernel

theorem c3_ops_dblPreScan (b : Fin 3) :
    (blkDblPreScan b).ops 3 =
      tokPop8 2 0 ++ tokPop8 1 0 ++ tokMul2Master 3 2 0 8 ++ tokPush8 1 8 ++
      [.evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))] := by
  rcases c3_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c3_ops_dblIterMid (b : Fin 3) :
    (blkDblIterMid b).ops 3 =
      tokMul2Master 3 2 0 0 ++ tokPush8 3 12 ++ [.evSet (evB b)] ++ tokPop8 2 12 ++
      [.evSet (evC b)] ++ tokPop8 2 20 ++ tokPush8 3 20 ++ [.evSet (evX b)] ++ tokPop8 2 28 ++
      [.evWait (evY4 b)] ++ tokMul2Master 3 2 28 36 ++ [.evSet (evM2 b), .evWait (evD b)] ++
      tokPop8 2 48 ++ tokPush8 1 40 ++
      [.evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))] := by
  rcases c3_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c3_ops_dblIterLast (b : Fin 3) :
    (blkDblIterLast b).ops 3 =
      tokMul2Master 3 2 0 0 ++ tokPush8 3 12 ++ [.evSet (evB b)] ++ tokPop8 2 12 ++
      [.evSet (evC b)] ++ tokPop8 2 20 ++ tokPush8 3 20 ++ [.evSet (evX b)] ++ tokPop8 2 28 ++
      [.evWait (evY4 b), .evSet (evM2 b), .evWait (evD b), .evClr (bankMask (next2Bank3 b)),
       .evSet (evA (nextBank3 b))] := by
  rcases c3_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c3_ops_madd12 (b : Fin 3) :
    (blkMadd12 b).ops 3 =
      [.pop 2 0, .push 1 0 false] ++ tokPush8 1 1 ++ tokMul2Master 3 2 0 1 ++ tokPush8 3 12 ++
      [.evSet (evB b)] ++ tokPop8 2 13 ++ [.evSet (evC b)] ++ tokMul2Master 3 2 20 21 ++
      tokPush8 3 32 ++ tokPop8 2 33 ++
      [.evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))] ++
      tokPop8 2 41 ++ tokPop8 2 49 ++ tokMul2Master 3 2 40 57 ++ tokPush8 3 52 ++
      [.evSet (evB (nextBank3 b))] ++ tokPop8 2 69 ++ tokPop8 2 77 ++
      [.evSet (evC (nextBank3 b))] ++ tokMul2Master 3 2 60 85 ++ tokPush8 2 97 ++
      [.evSet (evP2 (nextBank3 b)), .evWait (evD (nextBank3 b)), .evClr (bankMask b),
       .evSet (evA (next2Bank3 b))] := by
  rcases c3_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c3_ops_stage8EqDblPre :
    blkStage8EqDblPre.ops 3 =
      [.pop 2 0, .push 1 0 false, .evSet (evM2 0), .evWait (evD 0), .evClr (bankMask 2),
       .evSet (evA 1)] ++ tokPop8 2 1 ++ tokPop8 1 1 ++ tokMul2Master 3 2 0 9 ++ tokPush8 1 9 ++
      [.evClr (bankMask 0), .evSet (evA 2)] := by decide +kernel

theorem c3_ops_sg2Stage10 :
    blkSafeGcd2Stage10.ops 3 =
      tokPush8 0 0 ++ tokPop8 1 0 ++
      [.evSet (evM2 0), .evWait (evD 0), .evClr (bankMask 2), .evSet (evA 1)] ++
      tokPush8 1 8 ++ [.evSet (evB 1)] := by decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
