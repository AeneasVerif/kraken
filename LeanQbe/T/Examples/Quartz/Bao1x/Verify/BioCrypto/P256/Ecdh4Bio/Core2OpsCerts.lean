/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripKit

/-!
# Core 2 Block-Op Kernel Certificates (`Ecdh4Bio.Core2OpsCerts`)

Pre-compiled `decide +kernel` identities for `(blk.ops 2)` across all 12 epoch blocks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem fin3_split (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

def tokC2SgBatches : Nat → Nat → Nat → List BlockOp
  | 0, _, _ => []
  | r + 1, t3, t2 =>
    [.push 3 t3 false, .push 3 (t3 + 1) false, .push 3 (t3 + 2) false, .push 3 (t3 + 3) false,
     .pop 2 t2, .pop 2 (t2 + 1)] ++ tokC2SgBatches r (t3 + 4) (t2 + 2)

def tokC2SafeGcd (b : Fin 3) : List BlockOp :=
  [.evWait (evA b), .pop 2 0] ++ tokC2SgBatches 19 0 1 ++
  [.push 3 76 false, .push 3 77 false, .pop 2 39] ++ tokPush8 1 0

theorem c2_ops_stage12Z0 :
    blkStage12Z0.ops 2 =
      [.evWait evInitBit] ++ tokMul2Helper 3 2 0 16 ++ [.evWait (evA 1), .evWait (evA 2)] ++
      tokMul2Helper 3 2 28 52 ++ [.evWait (evB 2)] ++ tokMul2Helper 3 2 40 72 ++
      [.evWait (evY4 2)] ++ tokMul2Helper 3 2 60 100 := by decide +kernel

theorem c2_ops_zaddu (b : Fin 3) :
    (blkZaddu b).ops 2 =
      [.evWait (evA b)] ++ tokMul2Helper 3 2 0 16 ++ [.evWait (evB b)] ++
      tokMul2Helper 3 2 12 36 ++ [.evWait (evY4 b)] ++ tokMul2Helper 3 2 32 64 := by
  rcases fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c2_ops_sg1Bwd0 :
    blkSafeGcd1Bwd0.ops 2 =
      tokC2SafeGcd 2 ++ [.evWait (evA 0)] ++ tokMul2Helper 3 2 78 40 ++
      tokMul2Helper 3 2 90 52 := by decide +kernel

theorem c2_ops_bwdMid (b : Fin 3) :
    (blkBwdMid b).ops 2 =
      [.evWait (evA b)] ++ tokMul2Helper 3 2 0 0 ++ tokMul2Helper 3 2 12 12 := by
  rcases fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c2_ops_bwdLast :
    blkBwdLast.ops 2 = [.evWait (evA 0)] ++ tokMul2Helper 3 2 0 0 := by decide +kernel

theorem c2_ops_win64DblPre :
    blkWin64DblPre.ops 2 =
      [.evWait (evA 1), .evWait (evA 2)] ++ tokMul2Helper 3 2 0 9 := by decide +kernel

theorem c2_ops_dblPreScan (b : Fin 3) :
    (blkDblPreScan b).ops 2 = [.evWait (evA b)] ++ tokMul2Helper 3 2 0 8 := by
  rcases fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c2_ops_dblIterMid (b : Fin 3) :
    (blkDblIterMid b).ops 2 =
      [.evWait (evA b)] ++ tokMul2Helper 3 2 0 0 ++ tokPop8 3 12 ++ [.evWait (evC b)] ++
      tokPush8 2 20 ++ [.evWait (evY4 b)] ++ tokMul2Helper 3 2 28 36 := by
  rcases fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c2_ops_dblIterLast (b : Fin 3) :
    (blkDblIterLast b).ops 2 =
      [.evWait (evA b)] ++ tokMul2Helper 3 2 0 0 ++ tokPop8 3 12 ++ [.evWait (evC b)] ++
      tokPush8 2 20 := by
  rcases fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c2_ops_madd12 (b : Fin 3) :
    (blkMadd12 b).ops 2 =
      [.evWait (evA b)] ++ tokMul2Helper 3 2 0 1 ++ [.evWait (evC b)] ++
      tokMul2Helper 3 2 20 21 ++ tokPop8 3 32 ++ tokPush8 2 33 ++
      [.evWait (evA (nextBank3 b))] ++ tokMul2Helper 3 2 40 57 ++
      [.evWait (evC (nextBank3 b))] ++ tokMul2Helper 3 2 60 85 := by
  rcases fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c2_ops_stage8EqDblPre :
    blkStage8EqDblPre.ops 2 =
      [.evWait (evA 0), .evWait (evA 1)] ++ tokMul2Helper 3 2 0 9 := by decide +kernel

theorem c2_ops_sg2Stage10 :
    blkSafeGcd2Stage10.ops 2 =
      tokC2SafeGcd 0 ++ [.evWait (evA 1), .evWait (evB 1)] ++
      tokPop8 2 40 ++ tokPush8 2 48 ++ [.push 1 28 false] := by decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
