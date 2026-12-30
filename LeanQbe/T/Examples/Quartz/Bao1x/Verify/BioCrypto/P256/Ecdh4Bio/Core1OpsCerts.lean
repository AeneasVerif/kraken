/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripKit

/-!
# Core 1 Block-Op Kernel Certificates (`Ecdh4Bio.Core1OpsCerts`)

Pre-compiled `decide +kernel` identities for `(blk.ops 1)` across all 12 epoch blocks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem c1_fin3_split (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

def tokC1SgBatches : Nat → Nat → Nat → List BlockOp
  | 0, _, _ => []
  | r + 1, t3, t2 =>
    [.pop 3 t3, .pop 3 (t3 + 1), .pop 3 (t3 + 2), .pop 3 (t3 + 3),
     .push 2 t2 false, .push 2 (t2 + 1) false] ++ tokC1SgBatches r (t3 + 4) (t2 + 2)

def tokC1SafeGcd (b : Fin 3) : List BlockOp :=
  [.evWait (evA b)] ++ tokPop8 0 0 ++ [.push 2 0 false] ++ tokC1SgBatches 19 0 1 ++
  [.pop 3 76, .pop 3 77, .push 2 39 false, .evWait (evM2 b), .evSet (evD b)]

theorem c1_ops_stage12Z0 :
    blkStage12Z0.ops 1 =
      [.evWait evInitBit] ++ tokMul2Helper 0 1 8 8 ++ [.evWait (evB 0)] ++ tokPop8 3 12 ++
      [.evWait (evM2 0), .evSet (evD 0), .evWait (evA 1), .evWait (evB 1)] ++
      tokMul2Helper 0 1 20 20 ++ tokPop8 3 20 ++ tokMul2Helper 0 1 32 32 ++ tokPop8 0 44 ++
      [.evWait (evM2 1), .evSet (evD 1), .evWait (evA 2), .evWait (evB 2)] ++
      tokMul2Helper 0 1 52 44 ++ [.evWait (evC 2)] ++ tokPush8 1 56 ++ tokPush8 1 64 ++
      [.evWait (evX 2)] ++ tokPush8 2 92 ++ tokMul2Helper 0 1 64 72 ++ tokPop8 0 76 ++
      [.evWait (evM2 2)] ++ tokPop8 2 112 ++ tokPop8 3 72 ++ [.evSet (evD 2)] := by decide +kernel

theorem c1_ops_zaddu (b : Fin 3) :
    (blkZaddu b).ops 1 =
      [.evWait (evA b), .evWait (evB b)] ++ tokMul2Helper 0 1 0 0 ++ [.evWait (evC b)] ++
      tokPush8 1 12 ++ tokPush8 1 20 ++ [.evWait (evX b)] ++ tokPush8 2 56 ++
      tokMul2Helper 0 1 12 28 ++ tokPop8 0 24 ++ [.evWait (evM2 b)] ++
      tokPop8 2 76 ++ tokPop8 3 44 ++ [.evSet (evD b)] := by
  rcases c1_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c1_ops_sg1Bwd0 :
    blkSafeGcd1Bwd0.ops 1 =
      tokC1SafeGcd 2 ++ [.evWait (evA 0), .evWait (evB 0)] ++ tokMul2Helper 0 1 8 16 ++
      [.evWait (evC 0), .evSet (evY4 0), .evWait (evM2 0)] ++ tokPop8 0 20 ++
      tokPush8 1 28 ++ tokPush8 1 36 ++ tokMul2Helper 0 1 28 44 ++ tokPop8 0 40 ++
      [.evSet (evD 0)] := by decide +kernel

theorem c1_ops_bwdMid (b : Fin 3) :
    (blkBwdMid b).ops 1 =
      [.evWait (evA b), .evWait (evB b)] ++ tokMul2Helper 0 1 0 8 ++
      [.evWait (evC b), .evSet (evY4 b), .evWait (evM2 b)] ++ tokPop8 0 12 ++
      tokPush8 1 20 ++ tokPush8 1 28 ++ tokMul2Helper 0 1 20 36 ++ tokPop8 0 32 ++
      [.evSet (evD b)] := by
  rcases c1_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c1_ops_bwdLast :
    blkBwdLast.ops 1 =
      [.evWait (evA 0), .evWait (evB 0)] ++ tokMul2Helper 0 1 0 8 ++
      [.evWait (evC 0), .evSet (evY4 0), .evWait (evM2 0)] ++ tokPop8 0 12 ++
      tokPush8 1 20 ++ tokPush8 1 28 ++ tokMul2Helper 0 1 20 36 ++ tokPop8 0 32 ++
      [.evSet (evD 0)] := by decide +kernel

theorem c1_ops_win64DblPre :
    blkWin64DblPre.ops 1 =
      [.evWait (evA 1), .pop 0 0, .evWait (evM2 1), .evSet (evD 1),
       .evWait (evA 2), .pop 0 1, .pop 0 2, .pop 0 3] ++ tokPush8 1 0 := by decide +kernel

theorem c1_ops_dblPreScan (b : Fin 3) :
    (blkDblPreScan b).ops 1 =
      [.evWait (evA b), .pop 0 0, .pop 0 1, .pop 0 2] ++ tokPush8 1 0 := by
  rcases c1_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c1_ops_dblIterMid (b : Fin 3) :
    (blkDblIterMid b).ops 1 =
      [.evWait (evA b), .evWait (evB b)] ++ tokPush8 2 12 ++ tokPush8 1 8 ++
      tokMul2Helper 0 1 0 16 ++ [.evWait (evX b)] ++ tokPop8 3 20 ++ [.evSet (evY4 b)] ++
      tokMul2Helper 0 1 12 28 ++ tokPop8 0 24 ++ [.evWait (evM2 b)] ++ tokPush8 2 48 ++
      [.evSet (evD b)] := by
  rcases c1_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c1_ops_dblIterLast (b : Fin 3) :
    (blkDblIterLast b).ops 1 =
      [.evWait (evA b), .evWait (evB b)] ++ tokPush8 2 12 ++ tokPush8 1 8 ++
      tokMul2Helper 0 1 0 16 ++ [.evWait (evX b)] ++ tokPop8 3 20 ++ [.evSet (evY4 b)] ++
      tokMul2Helper 0 1 12 28 ++ tokPop8 0 24 ++ [.evWait (evM2 b), .evSet (evD b)] := by
  rcases c1_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c1_ops_madd12 (b : Fin 3) :
    (blkMadd12 b).ops 1 =
      [.evWait (evA b), .pop 0 0] ++ tokMul2Helper 0 1 1 9 ++ [.evWait (evB b)] ++
      tokPush8 1 21 ++ tokMul2Helper 0 1 13 29 ++ tokPop8 0 25 ++
      [.evWait (evA (nextBank3 b))] ++ tokMul2Helper 0 1 33 41 ++
      [.evWait (evB (nextBank3 b))] ++ tokPush8 1 53 ++ tokPush8 1 61 ++ tokPush8 1 69 ++
      tokMul2Helper 0 1 45 77 ++ tokPop8 0 57 ++ [.evWait (evP2 (nextBank3 b))] ++
      tokPop8 2 97 ++ [.evSet (evD (nextBank3 b))] := by
  rcases c1_fin3_split b with rfl | rfl | rfl <;> decide +kernel

theorem c1_ops_stage8EqDblPre :
    blkStage8EqDblPre.ops 1 =
      [.evWait (evA 0), .push 2 0 false, .evWait (evM2 0), .evSet (evD 0),
       .evWait (evA 1)] ++ tokPush8 1 1 := by decide +kernel

theorem c1_ops_sg2Stage10 :
    blkSafeGcd2Stage10.ops 1 =
      tokC1SafeGcd 0 ++ [.evWait (evA 1), .evWait (evB 1)] ++
      tokMul2Helper 0 1 8 16 := by decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
