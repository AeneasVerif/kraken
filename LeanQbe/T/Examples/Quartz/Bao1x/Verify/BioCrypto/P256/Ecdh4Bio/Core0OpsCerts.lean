/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripKit

/-!
# Core 0 Block-Op Kernel Certificates (`Ecdh4Bio.Core0OpsCerts`)

Pre-compiled `decide +kernel` identities for `(blk.ops 0)` across all 12 epoch blocks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem c0_fin3_split (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

theorem c0_ops_stage12Z0 :
    blkStage12Z0.ops 0 =
      tokPop8 0 0 ++ tokPop8 1 0 ++ tokPop8 2 0 ++ [.evSet evInitBit] ++ tokPush8 2 8 ++
      tokMul2Master 0 1 8 8 ++ [.evWait (evA 1), .evWait (evB 1)] ++ tokPop8 2 28 ++
      tokMul2Master 0 1 20 20 ++ tokMul2Master 0 1 32 32 ++ tokPush8 0 44 ++
      [.evWait (evA 2)] ++ tokPush8 2 36 ++ tokPush8 2 44 ++ [.evWait (evB 2)] ++
      tokPush8 2 64 ++ tokMul2Master 0 1 52 44 ++ [.evWait (evC 2)] ++ tokPop8 3 52 ++
      tokPush8 2 84 ++ tokPop8 1 56 ++ tokPop8 1 64 ++ tokMul2Master 0 1 64 72 ++
      tokPush8 0 76 := by decide +kernel

theorem c0_ops_zaddu (b : Fin 3) :
    (blkZaddu b).ops 0 =
      [.evWait (evA b)] ++ tokPush8 2 0 ++ tokPush8 2 8 ++ [.evWait (evB b)] ++
      tokPush8 2 28 ++ tokMul2Master 0 1 0 0 ++ [.evWait (evC b)] ++ tokPop8 3 24 ++
      tokPush8 2 48 ++ tokPop8 1 12 ++ tokPop8 1 20 ++ tokMul2Master 0 1 12 28 ++
      tokPush8 0 24 := by
  rcases c0_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c0_ops_sg1Bwd0 :
    blkSafeGcd1Bwd0.ops 0 =
      [.evWait (evA 2), .evWait (evA 0), .evWait (evB 0)] ++ tokPop8 1 8 ++
      tokMul2Master 0 1 8 16 ++ [.evWait (evM2 0)] ++ tokPop8 1 28 ++ tokPop8 1 36 ++
      tokMul2Master 0 1 28 44 ++ tokPush8 0 40 := by decide +kernel

theorem c0_ops_bwdMid (b : Fin 3) :
    (blkBwdMid b).ops 0 =
      [.evWait (evA b), .evWait (evB b)] ++ tokPop8 1 0 ++ tokMul2Master 0 1 0 8 ++
      [.evWait (evM2 b)] ++ tokPop8 1 20 ++ tokPop8 1 28 ++ tokMul2Master 0 1 20 36 ++
      tokPush8 0 32 := by
  rcases c0_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c0_ops_bwdLast :
    blkBwdLast.ops 0 =
      [.evWait (evA 0), .evWait (evB 0)] ++ tokPop8 1 0 ++ tokMul2Master 0 1 0 8 ++
      [.evWait (evM2 0)] ++ tokPop8 1 20 ++ tokPop8 1 28 ++ tokMul2Master 0 1 20 36 ++
      tokPush8 0 32 := by decide +kernel

theorem c0_ops_win64DblPre :
    blkWin64DblPre.ops 0 =
      [.evWait (evA 1), .push 0 0 false, .push 2 0 false, .evWait (evA 2),
       .push 0 1 false, .push 0 2 false, .push 0 3 false] ++ tokPush8 2 1 := by decide +kernel

theorem c0_ops_dblPreScan (b : Fin 3) :
    (blkDblPreScan b).ops 0 =
      [.evWait (evA b), .push 0 0 false, .push 0 1 false, .push 0 2 false] ++
      tokPush8 2 0 := by
  rcases c0_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c0_ops_dblIterMid (b : Fin 3) :
    (blkDblIterMid b).ops 0 =
      [.evWait (evA b)] ++ tokPop8 1 0 ++ tokPop8 1 8 ++ tokMul2Master 0 1 0 16 ++
      [.evWait (evX b)] ++ tokPush8 2 28 ++ tokMul2Master 0 1 12 28 ++
      tokPush8 0 24 := by
  rcases c0_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c0_ops_dblIterLast (b : Fin 3) :
    (blkDblIterLast b).ops 0 =
      [.evWait (evA b)] ++ tokPop8 1 0 ++ tokPop8 1 8 ++ tokMul2Master 0 1 0 16 ++
      [.evWait (evX b)] ++ tokPush8 2 28 ++ tokMul2Master 0 1 12 28 ++
      tokPush8 0 24 := by
  rcases c0_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c0_ops_madd12 (b : Fin 3) :
    (blkMadd12 b).ops 0 =
      [.evWait (evA b), .push 2 0 false, .pop 1 0, .push 0 0 false] ++ tokPop8 1 1 ++
      tokMul2Master 0 1 1 9 ++ [.evWait (evB b)] ++ tokPop8 3 12 ++ tokPush8 2 13 ++
      tokPop8 1 21 ++ tokMul2Master 0 1 13 29 ++ tokPush8 0 25 ++
      [.evWait (evA (nextBank3 b))] ++ tokPush8 2 41 ++ tokPush8 2 49 ++
      tokMul2Master 0 1 33 41 ++ [.evWait (evB (nextBank3 b))] ++ tokPop8 3 52 ++
      tokPop8 1 53 ++ tokPop8 1 61 ++ tokPop8 1 69 ++ tokPush8 2 69 ++ tokPush8 2 77 ++
      tokMul2Master 0 1 45 77 ++ tokPush8 0 57 := by
  rcases c0_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c0_ops_stage8EqDblPre :
    blkStage8EqDblPre.ops 0 =
      [.evWait (evA 0), .pop 1 0, .evWait (evA 1)] ++ tokPush8 2 1 := by decide +kernel

theorem c0_ops_sg2Stage10 :
    blkSafeGcd2Stage10.ops 0 =
      [.evWait (evA 0), .evWait (evA 1), .evWait (evB 1)] ++ tokPop8 1 8 ++
      tokMul2Master 0 1 8 16 ++ tokPush8 2 40 ++
      [.pop 1 28, .push 3 78 true, .halt] := by decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
