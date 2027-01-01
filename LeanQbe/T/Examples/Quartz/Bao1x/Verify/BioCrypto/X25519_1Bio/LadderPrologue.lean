/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldBasic
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldFreeze
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldAddSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldET2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldSqr
public import LeanQbe.T.Examples.Crypto.X25519.Spec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# X25519 1-Core Prologue, Scalar Clamping & 255-Step Montgomery Ladder

Proves `BioExecPCs` for `_start` + `main` prologue part 1 (`0x0000..0x0702`, up to `mv a0, x31`):
reads `u` from FIFO1, masks bit 255, stashes `x1` in FIFO3, reads & clamps `k` from FIFO0, stashes
`k[6..0]` in FIFO1. Purely stated over `BioIsa.stepCore`
  (zero Kraken types in any public signature).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. Pure Clamping, U-Decoding, Bit-Streaming & Ladder Arithmetic Helpers -/

/-- Mask bit 255 of an 8-word u-coordinate. -/
def maskUWords : List (BitVec 32) → List (BitVec 32)
  | [u0, u1, u2, u3, u4, u5, u6, u7] => [u0, u1, u2, u3, u4, u5, u6, (u7 <<< 1).ushiftRight 1]
  | ws => ws

theorem maskUWords_length {ws : List (BitVec 32)} (h : ws.length = 8) :
    (maskUWords ws).length = 8 := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h
  rfl

theorem limbs32Val_maskUWords {ws : List (BitVec 32)} (h : ws.length = 8) :
    limbs32Val (maskUWords ws) = limbs32Val ws % 2 ^ 255 := by
  rcases ws with _ | ⟨u0,
    _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h
  have := u0.isLt
  have := u1.isLt
  have := u2.isLt
  have := u3.isLt
  have := u4.isLt
  have := u5.isLt
  have := u6.isLt
  have := u7.isLt
  have hm : ((u7 <<< 1).ushiftRight 1).toNat = u7.toNat % 2 ^ 31 := by
    change ((u7 <<< 1) >>> 1).toNat = u7.toNat % 2 ^ 31
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    omega
  simp only [maskUWords, limbs32Val, hm]
  omega

/-- Active `k_word` in FIFO0 when `cnt` (`1..255`) ladder iterations remain. -/
def kWordFor (kNat cnt : Nat) : BitVec 32 :=
  let w := (cnt - 1) / 32
  let sh := 31 - ((cnt - 1) % 32)
  BitVec.ofNat 32 ((kNat / 2 ^ (32 * w)) % 2 ^ 32) <<< sh

/-- Remaining words in FIFO1 (`[k_{w-1}, ..., k_0, startCyc]`) when `cnt` iterations remain. -/
def kFifo1For (kNat cnt : Nat) (startCyc : BitVec 32) : List (BitVec 32) :=
  ((List.range ((cnt - 1) / 32)).reverse.map fun j =>
    BitVec.ofNat 32 ((kNat / 2 ^ (32 * j)) % 2 ^ 32)) ++ [startCyc]

theorem kWordFor_bit {kNat cnt : Nat} :
    (kWordFor kNat cnt).ushiftRight 31 = BitVec.ofNat 32 ((kNat / 2 ^ (cnt - 1)) % 2) := by
  unfold kWordFor
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 32 (kNat / 2 ^ (32 * ((cnt - 1) / 32)) % 2 ^ 32) <<<
      (31 - (cnt - 1) % 32)) >>> 31).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  let w := (cnt - 1) / 32
  let r := (cnt - 1) % 32
  have hpow : (2 ^ 32 : Nat) = 2 ^ (r + 1) * 2 ^ (31 - r) := by
    rw [← Nat.pow_add, show r + 1 + (31 - r) = 32 by omega]
  have hdiv : kNat / 2 ^ (cnt - 1) = (kNat / 2 ^ (32 * w)) / 2 ^ r := by
    rw [show cnt - 1 = 32 * w + r by omega, Nat.pow_add, Nat.div_div_eq_div_mul]
  let x := (kNat / 2 ^ (32 * w)) % 2 ^ 32
  have hmod : (kNat / 2 ^ (32 * w)) / 2 ^ r % 2 = x / 2 ^ r % 2 := by
    have hx : kNat / 2 ^ (32 * w) = x + 2 ^ 32 * ((kNat / 2 ^ (32 * w)) / 2 ^ 32) := by
      have := Nat.div_add_mod (kNat / 2 ^ (32 * w)) (2 ^ 32)
      omega
    rw [hx, show (2 ^ 32 : Nat) = 2 ^ r * (2 * 2 ^ (31 - r)) by
      rw [← Nat.mul_assoc, show 2 ^ r * 2 = 2 ^ (r + 1) by rw [Nat.pow_succ], ← Nat.pow_add,
        show r + 1 + (31 - r) = 32 by omega],
      Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r),
      Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have hmulEq : x * 2 ^ (31 - r) = (x % 2 ^ (r + 1)) * 2 ^ (31 - r) +
      2 ^ 32 * (x / 2 ^ (r + 1)) := by
    have hsplit := Nat.div_add_mod x (2 ^ (r + 1))
    calc x * 2 ^ (31 - r)
        = (x % 2 ^ (r + 1) + 2 ^ (r + 1) * (x / 2 ^ (r + 1))) * 2 ^ (31 - r) := by
            rw [Nat.add_comm, hsplit]
      _ = (x % 2 ^ (r + 1)) * 2 ^ (31 - r) + 2 ^ 32 * (x / 2 ^ (r + 1)) := by
            rw [Nat.add_mul, Nat.mul_right_comm, ← hpow]
  have hm1 : (x * 2 ^ (31 - r)) % 2 ^ 32 = (x % 2 ^ (r + 1)) * 2 ^ (31 - r) := by
    rw [hmulEq, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt x (Nat.two_pow_pos (r +
        1))) (Nat.two_pow_pos _))
  rw [hdiv, Nat.mod_mod, show ((kNat / 2 ^ (32 * w)) / 2 ^ r % 2) % 2 ^ 32 =
      (kNat / 2 ^ (32 * w)) / 2 ^ r % 2 by omega, hmod]
  change (x * 2 ^ (31 - r)) % 2 ^ 32 / 2 ^ 31 = _
  rw [hm1, show (2 ^ 31 : Nat) = 2 ^ r * 2 ^ (31 - r) by
    rw [← Nat.pow_add, show r + (31 - r) = 31 by omega],
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _), Nat.pow_succ, Nat.mod_mul_right_div_self]

theorem kWordFor_shift {kNat cnt : Nat} (hc : 1 < cnt) (hmod : (cnt - 1) % 32 ≠ 0) :
    kWordFor kNat cnt <<< 1 = kWordFor kNat (cnt - 1) := by
  unfold kWordFor
  rw [show (cnt - 1 - 1) / 32 = (cnt - 1) / 32 by omega,
    show 31 - ((cnt - 1 - 1) % 32) = (31 - ((cnt - 1) % 32)) + 1 by omega, ← BitVec.shiftLeft_add]

private theorem kWordFor_init {ws : List (BitVec 32)} (h : ws.length = 8) :
    let k7 := ws[7]'(by omega)
    (k7 <<< 1) ||| 0x80000000#32 = kWordFor (clampScalarNat (limbs32Val ws)) 255 := by
  rcases ws with _ | ⟨k0,
    _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h
  dsimp only [kWordFor, clampScalarNat, limbs32Val, List.getElem_cons_succ, List.getElem_cons_zero]
  have := k0.isLt
  have := k1.isLt
  have := k2.isLt
  have := k3.isLt
  have := k4.isLt
  have := k5.isLt
  have := k6.isLt
  have := k7.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [show 32 * ((255 - 1) / 32) = 224 from rfl, show 31 - (255 - 1) % 32 = 1 from rfl,
    Nat.shiftLeft_eq]
  have h2p : 2 ^ 31 + k7.toNat % 2 ^ 30 * 2 = 2 ^ 31 ||| (k7.toNat % 2 ^ 30 * 2) := by
    simpa using Nat.two_pow_add_eq_or_of_lt (show k7.toNat % 2 ^ 30 * 2 < 2 ^ 31 by omega) 1
  have hor : (k7.toNat * 2 ^ 1 % 2 ^ 32) ||| (0x80000000 % 2 ^ 32) =
      (k7.toNat % 2 ^ 30) * 2 + 2 ^ 31 := by
    rw [show (k7.toNat * 2 ^ 1 % 2 ^ 32) = (k7.toNat % 2 ^ 30) * 2 +
        (k7.toNat / 2 ^ 30 % 2) * 2 ^ 31 by omega,
      show (0x80000000 % 2 ^ 32 : Nat) = 2 ^ 31 from rfl]
    by_cases hb : k7.toNat / 2 ^ 30 % 2 = 0
    · rw [hb, Nat.zero_mul, Nat.add_zero, Nat.or_comm, ← h2p]
      omega
    · rw [show k7.toNat / 2 ^ 30 % 2 = 1 by omega, Nat.one_mul,
      Nat.add_comm (k7.toNat % 2 ^ 30 * 2),
        h2p, Nat.or_comm, ← Nat.or_assoc, Nat.or_self, ← h2p]
  rw [hor]
  omega

private theorem kFifo1_init {ws : List (BitVec 32)} (h : ws.length = 8) (startCyc : BitVec 32) :
    let k0' := (ws[0]'(by omega)) &&& 0xfffffff8#32
    [ws[6]'(by omega), ws[5]'(by omega), ws[4]'(by omega), ws[3]'(by omega),
     ws[2]'(by omega), ws[1]'(by omega), k0', startCyc] =
      kFifo1For (clampScalarNat (limbs32Val ws)) 255 startCyc := by
  rcases ws with _ | ⟨k0,
    _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h
  have := k0.isLt
  have := k1.isLt
  have := k2.isLt
  have := k3.isLt
  have := k4.isLt
  have := k5.isLt
  have := k6.isLt
  have := k7.isLt
  have hk0 : (k0 &&& 0xfffffff8#32).toNat = (k0.toNat / 8) * 8 := by
    rw [show k0 &&& 0xfffffff8#32 = (k0 >>> 3) <<< 3 by grind,
      BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  change [k6, k5, k4, k3, k2, k1, k0 &&& 0xfffffff8#32, startCyc] =
    [BitVec.ofNat 32 _, BitVec.ofNat 32 _, BitVec.ofNat 32 _, BitVec.ofNat 32 _,
     BitVec.ofNat 32 _, BitVec.ofNat 32 _, BitVec.ofNat 32 _, startCyc]
  dsimp only [clampScalarNat, limbs32Val]
  simp only [List.cons.injEq]
  refine ⟨BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by rw [hk0, BitVec.toNat_ofNat]; omega), trivial⟩

theorem kFifo1_pop_step {kNat cnt : Nat} (startCyc : BitVec 32)
    (hc : 1 < cnt) (hmod : (cnt - 1) % 32 = 0) :
    kFifo1For kNat cnt startCyc = kWordFor kNat (cnt - 1) :: kFifo1For kNat (cnt - 1) startCyc := by
  unfold kFifo1For kWordFor
  rw [show (cnt - 1) / 32 = (cnt - 1 - 1) / 32 + 1 by omega,
    show 31 - (cnt - 1 - 1) % 32 = 0 by omega, BitVec.shiftLeft_zero, List.range_succ,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    List.cons_append]

theorem kFifo1_keep_step {kNat cnt : Nat} (startCyc : BitVec 32)
    (hc : 1 < cnt) (hmod : (cnt - 1) % 32 ≠ 0) :
    kFifo1For kNat cnt startCyc = kFifo1For kNat (cnt - 1) startCyc := by
  unfold kFifo1For
  rw [show (cnt - 1) / 32 = (cnt - 1 - 1) / 32 by omega]

/-! ## 2. Exact Constant-Time PC Traces -/

def readULoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 =>
    match k with
    | 0 => [0x06c0#32, 0x06c2#32, 0x06c4#32, 0x06c6#32, 0x06c8#32,
            0x06ca#32, 0x06cc#32, 0x06ce#32, 0x06d0#32]
    | _ => [0x06c0#32, 0x06c2#32, 0x06c4#32, 0x06ca#32, 0x06cc#32,
            0x06ce#32, 0x06d0#32] ++ readULoopPCs k

def readKLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x06d6#32, 0x06d8#32, 0x06da#32, 0x06dc#32, 0x06de#32] ++ readKLoopPCs k

def pushKLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x06f8#32, 0x06fa#32, 0x06fc#32, 0x06fe#32, 0x0700#32] ++ pushKLoopPCs k

def startProloguePart1PCs : List (BitVec 32) :=
  [0x0000#32, 0x0004#32, 0x06b2#32, 0x06b4#32, 0x06b6#32, 0x06ba#32] ++ zeroWPCs 32 ++
  [0x06bc#32, 0x06be#32] ++ readULoopPCs 8 ++
  [0x06d2#32, 0x06d4#32] ++ readKLoopPCs 7 ++
  [0x06e0#32, 0x06e2#32, 0x06e4#32, 0x06e8#32, 0x06ea#32, 0x06ec#32,
   0x06ee#32, 0x06f0#32, 0x06f2#32, 0x06f4#32, 0x06f6#32] ++ pushKLoopPCs 7

def ladderInitPart2PCs : List (BitVec 32) :=
  [0x0704#32, 0x0706#32, 0x0708#32, 0x070a#32, 0x070c#32]

def rotX1LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x0774#32, 0x0776#32, 0x0778#32, 0x077a#32, 0x077c#32,
              0x077e#32, 0x0780#32, 0x0782#32, 0x0784#32] ++ rotX1LoopPCs k

def ladderIterPCs (cnt : Nat) : List (BitVec 32) :=
  let popBranch :=
    if (cnt - 1) % 32 != 0 then [0x0724#32]
    else if cnt - 1 == 0 then [0x0724#32, 0x0726#32]
    else [0x0724#32, 0x0726#32, 0x0728#32]
  [0x0710#32, 0x0712#32, 0x0714#32, 0x0718#32, 0x071a#32, 0x071e#32, 0x0720#32] ++ popBranch ++
  [0x072a#32, 0x072c#32, 0x072e#32, 0x0730#32, 0x0732#32, 0x0734#32] ++ feCswapPCs ++
  [0x0736#32, 0x0738#32, 0x073a#32] ++ feAddsubPCs ++
  [0x073c#32, 0x073e#32, 0x0740#32] ++ feAddsubPCs ++
  [0x0742#32, 0x0744#32, 0x0746#32, 0x0748#32] ++ feMulPCs ++
  [0x074a#32, 0x074c#32, 0x074e#32, 0x0750#32] ++ feMulPCs ++
  [0x0752#32, 0x0754#32, 0x0756#32] ++ feSqrPCs ++
  [0x0758#32, 0x075a#32, 0x075c#32] ++ feSqrPCs ++
  [0x075e#32, 0x0760#32, 0x0762#32] ++ feAddsubPCs ++
  [0x0764#32, 0x0766#32, 0x0768#32] ++ feSqrPCs ++
  [0x076a#32, 0x076c#32, 0x076e#32] ++ feSqrPCs ++
  [0x0770#32, 0x0772#32] ++ rotX1LoopPCs 4 ++
  [0x0786#32, 0x0788#32, 0x078a#32, 0x078c#32] ++ feMulPCs ++
  [0x078e#32, 0x0790#32, 0x0792#32] ++ feET2PCs ++
  [0x0794#32, 0x0796#32, 0x0798#32, 0x079a#32] ++ feMulPCs ++
  [0x079c#32, 0x079e#32, 0x07a0#32, 0x07a2#32] ++ feMulPCs ++
  [0x07a4#32, 0x07a6#32]

def ladderLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => ladderIterPCs (k + 1) ++ ladderLoopPCs k

def stashX2LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x07be#32, 0x07c0#32, 0x07c2#32, 0x07c4#32, 0x07c6#32, 0x07c8#32] ++
      stashX2LoopPCs k

def ladderFinishPCs : List (BitVec 32) :=
  [0x07a8#32, 0x07aa#32, 0x07ac#32, 0x07ae#32, 0x07b0#32, 0x07b2#32, 0x07b4#32] ++ feCswapPCs ++
  [0x07b6#32, 0x07b8#32] ++ feFreezePCs ++
  [0x07ba#32, 0x07bc#32] ++ stashX2LoopPCs 8

def ladderPart2PCsN (n : Nat) : List (BitVec 32) :=
  ladderInitPart2PCs ++ ladderLoopPCs n ++ ladderFinishPCs

def ladderPart2PCs : List (BitVec 32) :=
  ladderPart2PCsN 255

/-! ## 3. Prologue Part 1 Specification -/

private noncomputable def proStartOps : List (Nat × MiniOp × Nat) :=
  [(0x0000, .imm .lui .x2 .x0 1, 4)]
private noncomputable def proZeroOps : List (Nat × MiniOp × Nat) :=
  [(0x06b2, .imm .addi .x2 .x2 (-192), 2), (0x06b4, .bin .add .x10 .x0 .x2, 2),
   (0x06b6, .imm .addi .x11 .x0 32, 4)]
private noncomputable def proUInitOps : List (Nat × MiniOp × Nat) :=
  [(0x06bc, .imm .addi .x11 .x2 64, 2), (0x06be, .imm .addi .x13 .x0 8, 2)]
private noncomputable def proUPopOps : List (Nat × MiniOp × Nat) :=
  [(0x06c0, .fifoPop .x10 1, 2), (0x06c2, .imm .addi .x13 .x13 (-1), 2)]
private noncomputable def proUMaskOps : List (Nat × MiniOp × Nat) :=
  [(0x06c6, .imm .slli .x10 .x10 1, 2), (0x06c8, .imm .srli .x10 .x10 1, 2)]
private noncomputable def proUStoreOps : List (Nat × MiniOp × Nat) :=
  [(0x06ca, .sw .x10 .x11 0, 2), (0x06cc, .fifoPush 3 .x10, 2),
   (0x06ce, .imm .addi .x11 .x11 4, 2)]
private noncomputable def proKInitOps : List (Nat × MiniOp × Nat) :=
  [(0x06d2, .imm .addi .x11 .x2 128, 2), (0x06d4, .imm .addi .x13 .x0 7, 2)]
private noncomputable def proKReadOps : List (Nat × MiniOp × Nat) :=
  [(0x06d6, .fifoPop .x10 0, 2), (0x06d8, .sw .x10 .x11 0, 2),
   (0x06da, .imm .addi .x11 .x11 4, 2), (0x06dc, .imm .addi .x13 .x13 (-1), 2)]
private noncomputable def proClampAOps : List (Nat × MiniOp × Nat) :=
  [(0x06e0, .fifoPop .x14 0, 2), (0x06e2, .imm .slli .x14 .x14 1, 2),
   (0x06e4, .imm .lui .x11 .x0 524288, 4), (0x06e8, .bin .or .x14 .x14 .x11, 2),
   (0x06ea, .fifoPush 0 .x14, 2), (0x06ec, .fifoPushZero 0, 2)]
private noncomputable def proClampBOps : List (Nat × MiniOp × Nat) :=
  [(0x06ee, .lw .x10 .x2 128, 2), (0x06f0, .imm .andi .x10 .x10 (-8), 2),
   (0x06f2, .sw .x10 .x2 128, 2), (0x06f4, .imm .addi .x11 .x2 152, 2),
   (0x06f6, .imm .addi .x13 .x0 7, 2)]
private noncomputable def proKPushOps : List (Nat × MiniOp × Nat) :=
  [(0x06f8, .lw .x10 .x11 0, 2), (0x06fa, .fifoPush 1 .x10, 2),
   (0x06fc, .imm .addi .x11 .x11 (-4), 2), (0x06fe, .imm .addi .x13 .x13 (-1), 2)]

private theorem proStart_dec : decodeSLBlock 0x0000 1 = some proStartOps := by decide
private theorem proZero_dec : decodeSLBlock 0x06b2 3 = some proZeroOps := by decide
private theorem proUInit_dec : decodeSLBlock 0x06bc 2 = some proUInitOps := by decide
private theorem proUPop_dec : decodeSLBlock 0x06c0 2 = some proUPopOps := by decide
private theorem proUMask_dec : decodeSLBlock 0x06c6 2 = some proUMaskOps := by decide
private theorem proUStore_dec : decodeSLBlock 0x06ca 3 = some proUStoreOps := by decide
private theorem proKInit_dec : decodeSLBlock 0x06d2 2 = some proKInitOps := by decide
private theorem proKRead_dec : decodeSLBlock 0x06d6 4 = some proKReadOps := by decide
private theorem proClampA_dec : decodeSLBlock 0x06e0 6 = some proClampAOps := by decide
private theorem proClampB_dec : decodeSLBlock 0x06ee 5 = some proClampBOps := by decide
private theorem proKPush_dec : decodeSLBlock 0x06f8 4 = some proKPushOps := by decide

private theorem read_u_loop_spec :
    ∀ (k : Nat) (dst : BitVec 32) (ws : List (BitVec 32)) (f3pre : List (BitVec 32))
      (c : BioCoreState) (sh : BioSharedState)
      (hk : 0 < k) (hlen : ws.length = k), f3pre.length + k ≤ bioFifoDepth →
      x25519Loaded sh → c.trapped = false → c.pendingWb = none →
      c.pc = 0x06c0#32 → c.regs.X11 = dst → c.regs.X13 = BitVec.ofNat 32 k →
      0x0F10 ≤ dst.toNat → dst.toNat + 4 * k ≤ 0x1000 → dst.toNat % 4 = 0 →
      (sh.fifos.get 1).entries = ws → (sh.fifos.get 3).entries = f3pre →
      let out := ws.dropLast ++
        [(ws.getLast (by intro h; rw [h] at hlen; simp at hlen; omega) <<< 1).ushiftRight 1]
      ∃ c' sh',
        BioExecPCs (readULoopPCs k) c sh c' sh' ∧
        x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
        sh'.fifos.get 0 = sh.fifos.get 0 ∧ (sh'.fifos.get 1).entries = [] ∧
        sh'.fifos.get 2 = sh.fifos.get 2 ∧ (sh'.fifos.get 3).entries = f3pre ++ out ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x06d2#32 ∧ c'.regs.X2 = c.regs.X2 ∧
        imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + k) ∧
        readWords (sh'.imems.get 0) dst k = out := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ hk
    omega
  | succ m ih =>
    intro dst ws f3pre c sh _ hlen hf3Cap hld hnt hnp hpc ha1 ha3 hlo hhi hal hf1 hf3
    rcases ws with _ | ⟨w, wt⟩
    · cases hlen
    rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc ha1 ha3
    subst tr pw pc0 x11 x13
    let c0 : BioCoreState :=
      ⟨0x06c0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, dst, x12, BitVec.ofNat 32 (m + 1),
        x14, x15⟩, gm, em, false, none⟩
    obtain ⟨hexP, hldP, hfrP, _, _⟩ := bioExecPCs_of_slBlock 2 0x06c0 proUPopOps c0 sh proUPop_dec
      hld rfl rfl rfl (by
        sl_dsimp [c0, proUPopOps]
        simp only [BioFifo.readable, hf1]
        exact ⟨rfl, trivial, trivial⟩)
    sl_dsimp [c0, proUPopOps] at hexP hldP hfrP
    simp only [hf1, bv32_dec] at hexP hldP hfrP
    rw [show ((0x06c0#32 : BitVec 32) + 2#32 + 2#32) = 0x06c4#32 from rfl] at hexP
    let sh1 : BioSharedState := { sh with fifos := sh.fifos.set 1 ⟨wt, w⟩ }
    let c1 : BioCoreState :=
      ⟨0x06c4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, w, dst, x12, BitVec.ofNat 32 m,
        x14, x15⟩, gm, em, false, none⟩
    have hbr1 := bioExecPCs_br (c := c1) (sh := sh1) 0x06c4 1 .x13 .x0 6 2
      0x06ca#32 0x06c6#32 hldP rfl rfl rfl
    dsimp only [c1, getSReg, BioRegs.get] at hbr1
    have hf3_1 : (sh1.fifos.get 3).entries = f3pre := by
      dsimp only [sh1]
      rw [Vec4.get_set_of_ne _ (by decide), hf3]
    have hstStep : ∀ (wv : BitVec 32) (isZero : Bool),
        (if isZero then m = 0 else 0 < m) →
        let cS : BioCoreState :=
          ⟨0x06ca#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, wv, dst, x12, BitVec.ofNat 32 m,
            x14, x15⟩, gm, em, false, none⟩
        let sh2 : BioSharedState :=
          { sh1 with
            imems := sh1.imems.set 0 ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10) wv),
            fifos := sh1.fifos.set 3 ⟨f3pre ++ [wv], (sh1.fifos.get 3).lastRead⟩ }
        BioExecPCs [0x06ca#32, 0x06cc#32, 0x06ce#32, 0x06d0#32] cS sh1
          ⟨if isZero then 0x06d2#32 else 0x06c0#32,
            ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, wv, dst + 4#32, x12, BitVec.ofNat 32 m,
              x14, x15⟩, gm, em, false, none⟩ sh2 ∧
        x25519Loaded sh2 ∧ BioNonFifoFrame sh1 sh2 := fun wv isZero hmC => by
      obtain ⟨hexS, hldS, hfrS, _, _⟩ := bioExecPCs_of_slBlock 3 0x06ca proUStoreOps
        ⟨0x06ca#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, wv, dst, x12, BitVec.ofNat 32 m,
          x14, x15⟩, gm, em, false, none⟩ sh1 proUStore_dec hldP rfl rfl rfl (by
          sl_dsimp [proUStoreOps]
          rw [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
          exact ⟨⟨hlo, by omega, hal⟩, by simp [BioFifo.writable, hf3_1]; omega, trivial, trivial⟩)
      sl_dsimp [proUStoreOps] at hexS hldS hfrS
      simp only [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
        show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl, BitVec.add_zero,
        BioFifo.push, BioFifo.writable, hf3_1, show f3pre.length < bioFifoDepth by omega,
        decide_true, ↓reduceIte] at hexS hldS hfrS
      rw [show ((0x06ca#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x06d0#32 from rfl] at hexS
      have hbr2 := bioExecPCs_br
        (c := ⟨0x06d0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, wv, dst + 4#32, x12,
          BitVec.ofNat 32 m, x14, x15⟩, gm, em, false, none⟩)
        0x06d0 1 .x13 .x0 (-16) 2 0x06c0#32 0x06d2#32 hldS rfl rfl rfl
      dsimp only [getSReg, BioRegs.get] at hbr2
      have hcond : (BitVec.ofNat 32 m != 0#32) = !isZero := by
        cases isZero
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmC
          simp only [Bool.not_false, bne_iff_ne]
          exact bv32_ne_zero (by omega) (by omega)
        · simp only [↓reduceIte] at hmC
          subst hmC
          rfl
      have hbr2' := hexS.trans hbr2
      cases isZero <;> simp only [hcond, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hbr2' ⊢
      · exact ⟨hbr2', hldS, hfrS⟩
      · exact ⟨hbr2', hldS, hfrS⟩
    cases m with
    | zero =>
      cases wt with
      | cons _ _ => cases hlen
      | nil =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hbr1
      obtain ⟨hexM, hldM, hfrM, _, _⟩ := bioExecPCs_of_slBlock 2 0x06c6 proUMaskOps
        { c1 with pc := 0x06c6#32 } sh1 proUMask_dec hldP rfl rfl rfl ⟨trivial, trivial, trivial⟩
      sl_dsimp [c1, proUMaskOps] at hexM hldM hfrM
      rw [show ((0x06c6#32 : BitVec 32) + 2#32 + 2#32) = 0x06ca#32 from rfl] at hexM
      obtain ⟨hexS, hldS, hfrS⟩ := hstStep ((w <<< 1).ushiftRight 1) true rfl
      refine ⟨_, _, (((hexP.trans hbr1).trans hexM).trans hexS), hldS, hfrP.trans (hfrM.trans hfrS),
        by dsimp only [sh1]
           rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)],
        by dsimp only [sh1]
           rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same],
        by dsimp only [sh1]
           rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)],
        by dsimp only
           rw [Vec4.get_set_same]
           rfl,
        rfl, rfl, rfl, rfl,
        by dsimp only
           rw [Vec4.get_set_same]
           exact imemAgree_write_at (by omega) (by omega) (by omega),
        by simp only [readWords, Vec4.get_set_same, WordMem.readWord_writeWord_same]
           rfl⟩
    | succ m' =>
      simp only [bne_iff_ne, ne_eq, bv32_ne_zero (m := m' + 1) (by omega) (by omega),
        not_false_eq_true,
        ↓reduceIte] at hbr1
      obtain ⟨hexS, hldS, hfrS⟩ := hstStep w false (Nat.succ_pos m')
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      have hwtLen : wt.length = m' + 1 := by
        simp at hlen
        omega
      obtain ⟨c4, sh4, hex4, hld4, hfr4, h4f0, h4f1, h4f2, h4f3, hnt4, hnp4, hpc4, hsp4, hag4,
        hrw4⟩ := ih (dst + 4#32) wt (f3pre ++ [w])
        ⟨0x06c0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, w, dst + 4#32, x12,
          BitVec.ofNat 32 (m' + 1), x14, x15⟩, gm, em, false, none⟩
        _ (by omega) hwtLen (by simp; omega)
        hldS rfl rfl rfl rfl rfl (by omega) (by omega) (by omega)
        (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same])
        (by dsimp only; rw [Vec4.get_set_same])
      have houtEq : (w :: wt).dropLast ++
          [((w :: wt).getLast (by simp) <<< 1).ushiftRight 1] =
          w :: (wt.dropLast ++
            [(wt.getLast (by intro h; rw [h] at hwtLen; simp at hwtLen) <<< 1).ushiftRight 1]) := by
        cases wt with
        | nil => simp at hwtLen
        | cons _ _ => simp [List.dropLast, List.getLast]
      have hagS : imemAgreeOutside (sh.imems.get 0)
          ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w)
          (dst.toNat / 4) (dst.toNat / 4 + (m' + 2)) :=
        imemAgree_write_at (by omega) (by omega) (by omega)
      have hw0 : (sh4.imems.get 0).readWord (dst.extractLsb' 2 10) = w := by
        have hidx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
          simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          omega
        rw [hag4 _ (Or.inl (by omega)), Vec4.get_set_same, WordMem.readWord_writeWord_same]
      refine ⟨c4, sh4, ?_, hld4, hfrP.trans (hfrS.trans hfr4),
        by rw [h4f0]
           dsimp only [sh1]
           rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)],
        h4f1,
        by rw [h4f2]
           dsimp only [sh1]
           rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)],
        by rw [h4f3, houtEq]
           simp [List.append_assoc],
        hnt4, hnp4, hpc4, hsp4,
        hagS.trans (by simpa [Vec4.get_set_same] using hag4.widen),
        by rw [houtEq, readWords, hw0, hrw4]⟩
      simpa only [readULoopPCs, List.append_assoc, List.cons_append, List.nil_append] using
        ((hexP.trans hbr1).trans hexS).trans hex4

private theorem read_k_loop_spec :
    ∀ (k : Nat) (dst : BitVec 32) (ws rest : List (BitVec 32)) (c : BioCoreState)
      (sh : BioSharedState),
      0 < k → ws.length = k → x25519Loaded sh → c.trapped = false → c.pendingWb = none →
      c.pc = 0x06d6#32 → c.regs.X11 = dst → c.regs.X13 = BitVec.ofNat 32 k →
      0x0F10 ≤ dst.toNat → dst.toNat + 4 * k ≤ 0x1000 → dst.toNat % 4 = 0 →
      (sh.fifos.get 0).entries = ws ++ rest →
      ∃ c' sh',
        BioExecPCs (readKLoopPCs k) c sh c' sh' ∧
        x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
        (sh'.fifos.get 0).entries = rest ∧
        (∀ fid : FifoId, fid ≠ 0 → sh'.fifos.get fid = sh.fifos.get fid) ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x06e0#32 ∧ c'.regs.X2 = c.regs.X2 ∧
        imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + k) ∧
        readWords (sh'.imems.get 0) dst k = ws := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ hk
    omega
  | succ m ih =>
    intro dst ws rest c sh _ hlen hld hnt hnp hpc ha1 ha3 hlo hhi hal hf0
    rcases ws with _ | ⟨w, wt⟩
    · cases hlen
    rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc ha1 ha3
    subst tr pw pc0 x11 x13
    have hf0' : (sh.fifos.get 0).entries = w :: (wt ++ rest) := by simpa using hf0
    obtain ⟨hex1, hld1, hfr1, _, _⟩ := bioExecPCs_of_slBlock 4 0x06d6 proKReadOps
      ⟨0x06d6#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, dst, x12, BitVec.ofNat 32 (m + 1),
        x14, x15⟩, gm, em, false, none⟩ sh proKRead_dec hld rfl rfl rfl (by
        sl_dsimp [proKReadOps]
        rw [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨by simp [BioFifo.readable, hf0'], ⟨hlo, by omega, hal⟩, trivial, trivial, trivial⟩)
    sl_dsimp [proKReadOps] at hex1 hld1 hfr1
    simp only [hf0', show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
      show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl, BitVec.add_zero,
        bv32_dec] at hex1 hld1 hfr1
    rw [show ((0x06d6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32) = 0x06de#32 from rfl] at hex1
    let sh1 : BioSharedState :=
      { sh with
        imems := sh.imems.set 0 ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w),
        fifos := sh.fifos.set 0 ⟨wt ++ rest, w⟩ }
    have hbr := bioExecPCs_br
      (c := ⟨0x06de#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, w, dst + 4#32, x12,
        BitVec.ofNat 32 m, x14, x15⟩, gm, em, false, none⟩)
      (sh := sh1) 0x06de 1 .x13 .x0 (-8) 2 0x06d6#32 0x06e0#32 hld1 rfl rfl rfl
    dsimp only [getSReg, BioRegs.get] at hbr
    have hexStep := hex1.trans hbr
    have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0)
        (dst.toNat / 4) (dst.toNat / 4 + (m + 1)) := by
      dsimp only [sh1]
      rw [Vec4.get_set_same]
      exact imemAgree_write_at (by omega) (by omega) (by omega)
    cases m with
    | zero =>
      cases wt with
      | cons _ _ => cases hlen
      | nil =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexStep
      exact ⟨_, sh1, hexStep, hld1, hfr1, by dsimp only [sh1]; rw [Vec4.get_set_same]; rfl,
        fun fid hne => by
          dsimp only [sh1]
          rw [Vec4.get_set_of_ne _ (Ne.symm hne)],
        rfl, rfl, rfl, rfl, hag1,
        by dsimp only [sh1, readWords]
           rw [Vec4.get_set_same, WordMem.readWord_writeWord_same]⟩
    | succ m' =>
      simp only [bne_iff_ne, ne_eq, bv32_ne_zero (m := m' + 1) (by omega) (by omega),
        not_false_eq_true,
        ↓reduceIte] at hexStep
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hf02, hfo2, hnt2, hnp2, hpc2, hsp2, hag2, hrw2⟩ :=
        ih (dst + 4#32) wt rest
          ⟨0x06d6#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, w, dst + 4#32, x12,
            BitVec.ofNat 32 (m' + 1), x14, x15⟩, gm, em, false, none⟩
          sh1 (by omega) (by simp at hlen; omega) hld1 rfl rfl rfl rfl rfl
          (by omega) (by omega) (by omega) (by dsimp only [sh1]; rw [Vec4.get_set_same])
      have hw0 : (sh2.imems.get 0).readWord (dst.extractLsb' 2 10) = w := by
        have hidx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
          simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          omega
        rw [hag2 _ (Or.inl (by omega))]
        dsimp only [sh1]
        rw [Vec4.get_set_same, WordMem.readWord_writeWord_same]
      exact ⟨c2, sh2, hexStep.trans hex2, hld2, hfr1.trans hfr2, hf02,
        fun fid hne =>
          (hfo2 fid hne).trans (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (Ne.symm hne)]),
        hnt2, hnp2, hpc2, hsp2, hag1.trans hag2.widen,
        by rw [readWords, hw0, hrw2]⟩

private theorem push_k_loop_spec :
    ∀ (k : Nat) (src : BitVec 32) (f1pre : List (BitVec 32)) (c : BioCoreState)
      (sh : BioSharedState),
      0 < k → f1pre.length + k ≤ bioFifoDepth →
      x25519Loaded sh → c.trapped = false → c.pendingWb = none →
      c.pc = 0x06f8#32 → c.regs.X11 = src → c.regs.X13 = BitVec.ofNat 32 k →
      4 * (k - 1) ≤ src.toNat → src.toNat + 4 ≤ 0x1000 → src.toNat % 4 = 0 →
      (sh.fifos.get 1).entries = f1pre →
      ∃ c' sh',
        BioExecPCs (pushKLoopPCs k) c sh c' sh' ∧
        x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧ sh'.imems = sh.imems ∧
        (sh'.fifos.get 1).entries =
          f1pre ++ (readWords (sh.imems.get 0) (src - BitVec.ofNat 32 (4 * (k - 1))) k).reverse ∧
        (∀ fid : FifoId, fid ≠ 1 → sh'.fifos.get fid = sh.fifos.get fid) ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x0702#32 ∧ c'.regs.X2 = c.regs.X2 := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ hk
    omega
  | succ m ih =>
    intro src f1pre c sh _ hf1Cap hld hnt hnp hpc ha1 ha3 hlo hhi hal hf1
    rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc ha1 ha3
    subst tr pw pc0 x11 x13
    obtain ⟨hex1, hld1, hfr1, _, _⟩ := bioExecPCs_of_slBlock 4 0x06f8 proKPushOps
      ⟨0x06f8#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, src, x12, BitVec.ofNat 32 (m + 1),
        x14, x15⟩, gm, em, false, none⟩ sh proKPush_dec hld rfl rfl rfl (by
        sl_dsimp [proKPushOps]
        rw [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨⟨by omega, hal⟩, by simp [BioFifo.writable, hf1]; omega, trivial, trivial, trivial⟩)
    sl_dsimp [proKPushOps] at hex1 hld1 hfr1
    simp only [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
      show (Int64.toBitVec (-4)).setWidth 32 = 0xfffffffc#32 from rfl, BitVec.add_zero,
      BioFifo.push, BioFifo.writable, hf1, show f1pre.length < bioFifoDepth by omega,
      decide_true, ↓reduceIte, bv32_dec] at hex1 hld1 hfr1
    rw [show ((0x06f8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32) = 0x0700#32 from rfl] at hex1
    let w := (sh.imems.get 0).readWord (src.extractLsb' 2 10)
    let sh1 : BioSharedState :=
      { sh with fifos := sh.fifos.set 1 ⟨f1pre ++ [w], (sh.fifos.get 1).lastRead⟩ }
    have hbr := bioExecPCs_br
      (c := ⟨0x0700#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, w, src + 0xfffffffc#32, x12,
        BitVec.ofNat 32 m, x14, x15⟩, gm, em, false, none⟩)
      (sh := sh1) 0x0700 1 .x13 .x0 (-8) 2 0x06f8#32 0x0702#32 hld1 rfl rfl rfl
    dsimp only [getSReg, BioRegs.get] at hbr
    have hexStep := hex1.trans hbr
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexStep
      exact ⟨_, sh1, hexStep, hld1, hfr1, rfl,
        by dsimp only [sh1, w]
           rw [Vec4.get_set_same]
           simp [readWords],
        fun fid hne => by
          dsimp only [sh1]
          rw [Vec4.get_set_of_ne _ (Ne.symm hne)],
        rfl, rfl, rfl, rfl⟩
    | succ m' =>
      simp only [bne_iff_ne, ne_eq, bv32_ne_zero (m := m' + 1) (by omega) (by omega),
        not_false_eq_true,
        ↓reduceIte] at hexStep
      have hsrc4 : (src + 0xfffffffc#32).toNat = src.toNat - 4 := by
        rw [BitVec.toNat_add, show (0xfffffffc#32 : BitVec 32).toNat = 2 ^ 32 - 4 from rfl,
          show src.toNat + (2 ^ 32 - 4) = (src.toNat - 4) + 2 ^ 32 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      obtain ⟨c2, sh2, hex2, hld2, hfr2, him2, hf12, hfo2, hnt2, hnp2, hpc2, hsp2⟩ :=
        ih (src + 0xfffffffc#32) (f1pre ++ [w])
          ⟨0x06f8#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, w, src + 0xfffffffc#32, x12,
            BitVec.ofNat 32 (m' + 1), x14, x15⟩, gm, em, false, none⟩
          sh1 (by omega) (by simp; omega)
          hld1 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega)
          (by dsimp only [sh1]; rw [Vec4.get_set_same])
      have hbaseEq : src + 0xfffffffc#32 - BitVec.ofNat 32 (4 * m') =
          src - BitVec.ofNat 32 (4 * (m' + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_sub, hsrc4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hrev : (readWords (sh.imems.get 0) (src - BitVec.ofNat 32 (4 * (m' + 1))) (m' +
        2)).reverse =
          w :: (readWords (sh.imems.get 0) (src - BitVec.ofNat 32 (4 * (m' + 1))) (m' +
            1)).reverse := by
        have happ := readWords_append (sh.imems.get 0) (src - BitVec.ofNat 32 (4 * (m' + 1)))
          (m' + 1) 1 (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
        have htop : (src - BitVec.ofNat 32 (4 * (m' + 1))) + BitVec.ofNat 32 (4 * (m' + 1)) = src :=
          by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        rw [happ, htop, List.reverse_append]
        simp [readWords, w]
      exact ⟨c2, sh2, hexStep.trans hex2, hld2, hfr1.trans hfr2, him2,
        by rw [hf12, show m' + 1 - 1 = m' from rfl, hbaseEq, show m' + 1 + 1 - 1 = m' + 1 from rfl,
          hrev]; simp [sh1, List.append_assoc],
        fun fid hne =>
          (hfo2 fid hne).trans (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (Ne.symm hne)]),
        hnt2, hnp2, hpc2, hsp2⟩

/-- **`_start` + `main` Prologue Part 1 (`0x0000..0x0702`, up to `mv a0, x31`):**
Reads `u` (FIFO1) and `k` (FIFO0), masks bit 255 of `u` into `x3` (`0x0f80`) and FIFO3,
clamps `k`, stashes `[kWordFor kNat 255, 0]` in FIFO0 and `[k6..k0']` in FIFO1, and zeroes
`x2, z2, z3`. Pure `BioExecPCs` over `BioIsa.stepCore`. -/
theorem start_prologue_part1_spec {kWords uWords : List (BitVec 32)}
    {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0000#32)
    (hkLen : kWords.length = 8) (huLen : uWords.length = 8)
    (hf0 : (sh.fifos.get 0).entries = kWords) (hf1 : (sh.fifos.get 1).entries = uWords)
    (hf2 : (sh.fifos.get 2).entries = []) (hf3 : (sh.fifos.get 3).entries = []) :
    let kNat := clampScalarNat (limbs32Val kWords)
    let x1Words := maskUWords uWords
    ∃ c' sh',
      BioExecPCs startProloguePart1PCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      (sh'.fifos.get 0).entries = [kWordFor kNat 255, 0#32] ∧
      (sh'.fifos.get 1).entries =
        ((List.range 7).reverse.map fun j => BitVec.ofNat 32 ((kNat / 2 ^ (32 * j)) % 2 ^ 32)) ∧
      (sh'.fifos.get 2).entries = [] ∧
      (sh'.fifos.get 3).entries = x1Words ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0702#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      readWords (sh'.imems.get 0) 0x0f40#32 8 = List.replicate 8 0#32 ∧
      readWords (sh'.imems.get 0) 0x0f60#32 8 = List.replicate 8 0#32 ∧
      readWords (sh'.imems.get 0) 0x0f80#32 8 = x1Words ∧
      readWords (sh'.imems.get 0) 0x0fa0#32 8 = List.replicate 8 0#32 := by
  intro kNat x1Words
  obtain ⟨hex0, hld0, _, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock 1 0x0000 proStartOps c sh proStart_dec hload hnt hnp hpc ⟨trivial,
      trivial⟩
  let c0 := (evalSLBlock proStartOps c sh).1
  have hpc0 : c0.pc = 0x0004#32 := by
    sl_dsimp [c0, proStartOps]
    rw [hpc]
    decide
  have hsp0 : c0.regs.X2 = 0x1000#32 := by
    sl_dsimp [c0, proStartOps]
    decide
  have hexJ0 :=
    bioExecPCs_jal0 (c := c0) (sh := sh) 0x0004 .x0 1710 2 0x0006#32 0x06b2#32 hld0 hnt0 hnp0 hpc0
  let c0b : BioCoreState := { c0 with pc := 0x06b2#32 }
  obtain ⟨c1a, sh1a, hex1j, hld1a, _, hnt1a, hnp1a, hpc1a, hra1a, hc1a, hsh1a⟩ :=
    bioExecPCs_sl_call (c := c0b) 3 0x06b2 0x06ba proZeroOps 506 2 0x06bc#32 0x08b4#32 proZero_dec
      hld0 hnt0 hnp0 rfl ⟨trivial, trivial, trivial, trivial⟩
  rw [show (evalSLBlock proZeroOps c0b sh).2 = sh from rfl] at hsh1a
  subst sh1a
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, _, hsp1, _, _, _, hrw1⟩ :=
    zero_w_spec (dst := 0x0f40#32) (n := 32) hld1a hnt1a hnp1a hpc1a
      (by rw [hc1a]; sl_dsimp [c0b, proZeroOps]; rw [hsp0]; decide)
      (by rw [hc1a]; sl_dsimp [c0b, proZeroOps]; decide)
      (by decide) (by decide) (by decide) (by decide)
  have hpc1' : c1.pc = 0x06bc#32 := by
    rw [hpc1, hra1a]
    decide
  have hsp1' : c1.regs.X2 = 0x0f40#32 := by
    rw [hsp1, hc1a]
    sl_dsimp [c0b, proZeroOps]
    rw [hsp0]
    decide
  obtain ⟨hex2a, hld2a, _, hnt2a, hnp2a⟩ :=
    bioExecPCs_of_slBlock 2 0x06bc proUInitOps c1 sh1 proUInit_dec hld1 hnt1 hnp1 hpc1'
      ⟨trivial, trivial, trivial⟩
  obtain ⟨c2, sh2, hex2, hld2, hfr2, h2f0, h2f1, h2f2, h2f3, hnt2, hnp2, hpc2, hsp2, hag2, hrw2⟩ :=
    read_u_loop_spec 8 0x0f80#32 uWords [] (evalSLBlock proUInitOps c1 sh1).1 sh1
      (by decide) huLen (by decide) hld2a hnt2a hnp2a
      (by sl_dsimp [proUInitOps]; rw [hpc1']; decide)
      (by sl_dsimp [proUInitOps]; rw [hsp1']; decide)
      (by sl_dsimp [proUInitOps]; decide)
      (by decide) (by decide) (by decide) (by rw [hfr1.1, hf1]) (by rw [hfr1.1, hf3])
  have hsp2' : c2.regs.X2 = 0x0f40#32 := by
    rw [hsp2]
    sl_dsimp [proUInitOps]
    exact hsp1'
  have hx1Eq : uWords.dropLast ++
      [(uWords.getLast (by intro h; rw [h] at huLen; cases huLen) <<< 1).ushiftRight 1] = x1Words :=
        by
    rcases uWords with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try cases huLen
    rfl
  rw [hx1Eq] at h2f3 hrw2
  obtain ⟨hex3a, hld3a, _, hnt3a, hnp3a⟩ :=
    bioExecPCs_of_slBlock 2 0x06d2 proKInitOps c2 sh2 proKInit_dec hld2 hnt2 hnp2 hpc2
      ⟨trivial, trivial, trivial⟩
  have hkSplit : kWords = kWords.take 7 ++ [kWords[7]'(by omega)] := by
    rcases kWords with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try cases hkLen
    rfl
  obtain ⟨c3, sh3, hex3, hld3, hfr3, h3f0, h3fo, hnt3, hnp3, hpc3, hsp3, hag3, hrw3⟩ :=
    read_k_loop_spec 7 0x0fc0#32 (kWords.take 7) [kWords[7]'(by omega)]
      (evalSLBlock proKInitOps c2 sh2).1 sh2 (by decide) (by simp [hkLen]) hld3a hnt3a hnp3a
      (by sl_dsimp [proKInitOps]; rw [hpc2]; decide)
      (by sl_dsimp [proKInitOps]; rw [hsp2']; decide)
      (by sl_dsimp [proKInitOps]; decide)
      (by decide) (by decide) (by decide) (by rw [h2f0, hfr1.1, hf0]; exact hkSplit)
  have hsp3' : c3.regs.X2 = 0x0f40#32 := by
    rw [hsp3]
    sl_dsimp [proKInitOps]
    exact hsp2'
  obtain ⟨hex4, hld4, hfr4, hnt4, hnp4⟩ :=
    bioExecPCs_of_slBlock 6 0x06e0 proClampAOps c3 sh3 proClampA_dec hld3 hnt3 hnp3 hpc3 (by
      sl_dsimp [proClampAOps]
      simp only [BioFifo.readable, BioFifo.writable, BioFifo.pop, BioFifo.push, bioFifoDepth,
        Vec4.get_set_same, h3f0]
      exact ⟨rfl, trivial, trivial, trivial, by decide, by simp, trivial⟩)
  let c4 := (evalSLBlock proClampAOps c3 sh3).1
  let sh4 := (evalSLBlock proClampAOps c3 sh3).2
  have hpc4 : c4.pc = 0x06ee#32 := by
    sl_dsimp [c4, proClampAOps]
    rw [hpc3]
    decide
  have hsp4 : c4.regs.X2 = 0x0f40#32 := by
    sl_dsimp [c4, proClampAOps]
    exact hsp3'
  have h4f0 : (sh4.fifos.get 0).entries = [kWordFor kNat 255, 0#32] := by
    sl_dsimp [sh4, proClampAOps]
    simp only [BioFifo.pop, BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, h3f0,
      show (Int64.toBitVec 1).toNat = 1 from rfl,
      show (Int64.toBitVec 524288).setWidth 32 <<< 12 = (0x80000000#32 : BitVec 32) from by decide]
    simpa [kNat] using congrArg (fun x => [x, 0#32]) (kWordFor_init hkLen)
  have h4fo : ∀ fid : FifoId, fid ≠ 0 → sh4.fifos.get fid = sh3.fifos.get fid := fun fid hne => by
    dsimp only [sh4, proClampAOps, evalSLBlock, execMini]
    rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne),
      Vec4.get_set_of_ne _ (Ne.symm hne)]
  obtain ⟨hex5, hld5, hfr5, hnt5, hnp5⟩ :=
    bioExecPCs_of_slBlock 5 0x06ee proClampBOps c4 sh4 proClampB_dec hld4 hnt4 hnp4 hpc4 (by
      sl_dsimp [proClampBOps]
      rw [hsp4]
      exact ⟨⟨by decide, by decide⟩, trivial, ⟨by decide, by decide, by decide⟩, trivial, trivial,
        trivial⟩)
  let c5 := (evalSLBlock proClampBOps c4 sh4).1
  let sh5 := (evalSLBlock proClampBOps c4 sh4).2
  have hk0rd : (sh3.imems.get 0).readWord 1008#10 = kWords[0]'(by omega) := by
    have h0 := readWords_getElem (sh3.imems.get 0) 0x0fc0#32 7 0 (by decide) (by decide)
    simp only [hrw3, List.getElem_take] at h0
    exact h0.symm
  have him5 : sh5.imems.get 0 =
      (sh3.imems.get 0).writeWord 1008#10 ((kWords[0]'(by omega)) &&& 0xfffffff8#32) := by
    sl_dsimp [sh5, proClampBOps]
    rw [hsp4, Vec4.get_set_same, show sh4.imems = sh3.imems from rfl,
      show ((0x0f40#32 + (Int64.toBitVec 128).setWidth 32).extractLsb' 2 10) =
        1008#10 from by decide,
      hk0rd, show (Int64.toBitVec (-8)).setWidth 32 = 0xfffffff8#32 from rfl]
  have hag5 : imemAgreeOutside (sh3.imems.get 0) (sh5.imems.get 0) 1008 1009 := by
    rw [him5]
    exact imemAgreeOutside_writeWord (by decide) (by decide) _
  obtain ⟨c6, sh6, hex6, hld6, hfr6, him6, h6f1, h6fo, hnt6, hnp6, hpc6, hsp6⟩ :=
    push_k_loop_spec 7 0x0fd8#32 [] c5 sh5 (by decide) (by decide) hld5 hnt5 hnp5
      (by sl_dsimp [c5, proClampBOps]; rw [hpc4]; decide)
      (by sl_dsimp [c5, proClampBOps]; rw [hsp4]; decide)
      (by sl_dsimp [c5, proClampBOps]; decide)
      (by decide) (by decide) (by decide) (by rw [show sh5.fifos = sh4.fifos from rfl,
        h4fo 1 (by decide), h3fo 1 (by decide), h2f1])
  have hsp6' : c6.regs.X2 = 0x0f40#32 := by
    rw [hsp6]
    sl_dsimp [c5, proClampBOps]
    exact hsp4
  have hrwK5 : (readWords (sh5.imems.get 0) (0x0fd8#32 - BitVec.ofNat 32 (4 * (7 - 1))) 7).reverse =
      ((List.range 7).reverse.map fun j => BitVec.ofNat 32 ((kNat / 2 ^ (32 * j)) % 2 ^ 32)) := by
    rw [show (0x0fd8#32 : BitVec 32) - BitVec.ofNat 32 (4 * (7 - 1)) = 0x0fc0#32 from by decide]
    have hrwTail : readWords (sh5.imems.get 0) 0x0fc4#32 6 = (kWords.take 7).drop 1 := by
      rw [readWords_agree hag5]
      have hs :=
        congrArg (List.drop 1) (readWords_append (sh3.imems.get 0) 0x0fc0#32 1 6 (by decide))
      rw [hrw3] at hs
      simp only [List.drop_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
        show (0x0fc0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 1) = 0x0fc4#32 from rfl] at hs
      exact hs.symm
    have h7eq : readWords (sh5.imems.get 0) 0x0fc0#32 7 =
        ((kWords[0]'(by omega)) &&& 0xfffffff8#32) :: (kWords.take 7).drop 1 := by
      rw [readWords.eq_def]
      dsimp only
      rw [show (0x0fc0#32 : BitVec 32) + 4#32 = 0x0fc4#32 from rfl,
        show (0x0fc0#32 : BitVec 32).extractLsb' 2 10 = 1008#10 from rfl, him5,
        WordMem.readWord_writeWord_same, ← him5, hrwTail]
    rw [h7eq]
    have hinit := congrArg List.dropLast (kFifo1_init hkLen 0#32)
    rw [kFifo1For, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hinit
    simp only [List.dropLast_singleton, List.append_nil] at hinit
    rcases kWords with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try cases hkLen
    simpa [kNat] using hinit
  have hexAll := hex0.trans hexJ0 |>.trans hex1j |>.trans hex1 |>.trans hex2a |>.trans hex2
    |>.trans hex3a |>.trans hex3 |>.trans hex4 |>.trans hex5 |>.trans hex6
  rw [show (List.map (fun t => BitVec.ofNat 32 t.1) proStartOps ++ [0x0004#32] ++
      (List.map (fun t => BitVec.ofNat 32 t.1) proZeroOps ++ [0x06ba#32]) ++ zeroWPCs 32 ++
      List.map (fun t => BitVec.ofNat 32 t.1) proUInitOps ++ readULoopPCs 8 ++
      List.map (fun t => BitVec.ofNat 32 t.1) proKInitOps ++ readKLoopPCs 7 ++
      List.map (fun t => BitVec.ofNat 32 t.1) proClampAOps ++
      List.map (fun t => BitVec.ofNat 32 t.1) proClampBOps ++ pushKLoopPCs 7) =
      startProloguePart1PCs by
    simp only [startProloguePart1PCs, proStartOps, proZeroOps, proUInitOps, proKInitOps,
      proClampAOps, proClampBOps, List.map, List.cons_append, List.nil_append, List.append_assoc]]
    at hexAll
  have hsplit32 : ∀ (base : BitVec 32) (off : Nat), base = 0x0f40#32 + BitVec.ofNat 32 (4 * off) →
      off + 8 ≤ 32 → readWords (sh1.imems.get 0) base 8 = List.replicate 8 0#32 := by
    intro base off hb hoff
    have hs1 := readWords_append (sh1.imems.get 0) 0x0f40#32 off (32 - off) (by
      rw [show (0x0f40#32 : BitVec 32).toNat = 0x0f40 from rfl]; omega)
    have hs2 := readWords_append (sh1.imems.get 0) base 8 (32 - off - 8) (by
      subst hb; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    rw [show off + (32 - off) = 32 by omega, hrw1] at hs1
    have hd1 := congrArg (List.drop off) hs1
    simp only [List.drop_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq (readWords_length _ _ _)), List.nil_append] at hd1
    rw [← hb, show 32 - off = 8 + (32 - off - 8) by omega, hs2] at hd1
    have ht := congrArg (List.take 8) hd1
    rw [List.take_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
      List.take_of_length_le (Nat.le_of_eq (readWords_length _ _ _)),
      List.drop_replicate, List.take_replicate, show min 8 (32 - off) = 8 by omega] at ht
    exact ht.symm
  refine ⟨c6, sh6, hexAll, hld6,
    hfr1.2.trans (hfr2.trans (hfr3.trans (hfr4.trans (hfr5.trans hfr6)))),
    by rw [h6fo 0 (by decide), show sh5.fifos = sh4.fifos from rfl, h4f0],
    by rw [h6f1, List.nil_append, hrwK5],
    by rw [h6fo 2 (by decide), show sh5.fifos = sh4.fifos from rfl, h4fo 2 (by decide),
      h3fo 2 (by decide), h2f2, hfr1.1, hf2],
    by rw [h6fo 3 (by decide), show sh5.fifos = sh4.fifos from rfl, h4fo 3 (by decide),
      h3fo 3 (by decide), h2f3]; simp,
    hnt6, hnp6, hpc6, hsp6', ?_, ?_, ?_, ?_⟩
  · rw [him6, readWords_agree hag5,
      readWords_agree hag3,
      readWords_agree hag2]
    exact hsplit32 0x0f40#32 0 rfl (by decide)
  · rw [him6, readWords_agree hag5,
      readWords_agree hag3,
      readWords_agree hag2]
    exact hsplit32 0x0f60#32 8 rfl (by decide)
  · rw [him6, readWords_agree hag5,
      readWords_agree hag3, hrw2]
  · rw [him6, readWords_agree hag5,
      readWords_agree hag3,
      readWords_agree hag2]
    exact hsplit32 0x0fa0#32 24 rfl (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
