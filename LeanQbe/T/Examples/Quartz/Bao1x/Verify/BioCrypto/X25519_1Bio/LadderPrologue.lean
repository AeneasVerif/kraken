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

Proves `BioExecPCs` for:
1. `_start` + `main` prologue part 1 (`0x0000..0x0702`, up to `mv a0, x31`): reads `u` from FIFO1,
   masks bit 255, stashes `x1` in FIFO3, reads & clamps `k` from FIFO0, stashes `k[6..0]` in FIFO1.
2. `main` prologue part 2 + 255-step Montgomery ladder + final `fe_cswap_xz` + `fe_freeze` +
   `.Lstash_x2` (`0x0704..0x07ca`): proves exact modular refinement to `X25519.ladderLoop`.

Purely stated over `BioIsa.stepCore` (zero Kraken types in any public signature).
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
  rcases ws with _ | ⟨u0,
    _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h
  rfl

theorem limbs32Val_maskUWords {ws : List (BitVec 32)} (h : ws.length = 8) :
    limbs32Val (maskUWords ws) = limbs32Val ws % 2 ^ 255 := by
  rcases ws with _ | ⟨u0,
    _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h
  have h0 := u0.isLt
  have h1 := u1.isLt
  have h2 := u2.isLt
  have h3 := u3.isLt
  have h4 := u4.isLt
  have h5 := u5.isLt
  have h6 := u6.isLt
  have h7 := u7.isLt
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
  have hwr : cnt - 1 = 32 * w + r := by omega
  have hr : r < 32 := by omega
  have hpow : (2 ^ 32 : Nat) = 2 ^ (r + 1) * 2 ^ (31 - r) := by
    rw [← Nat.pow_add, show r + 1 + (31 - r) = 32 by omega]
  have hdiv : kNat / 2 ^ (cnt - 1) = (kNat / 2 ^ (32 * w)) / 2 ^ r := by
    rw [hwr, Nat.pow_add, Nat.div_div_eq_div_mul]
  have h1 : ((kNat / 2 ^ (32 * w)) % 2 ^ 32 * 2 ^ (31 - r)) % 2 ^ 32 / 2 ^ 31 =
      ((kNat / 2 ^ (32 * w)) / 2 ^ r) % 2 := by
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
    rw [hmod]
    have hsplit : x = x % 2 ^ (r + 1) + 2 ^ (r + 1) * (x / 2 ^ (r + 1)) := by
      have := Nat.div_add_mod x (2 ^ (r + 1))
      omega
    have hmulEq : x * 2 ^ (31 - r) = (x % 2 ^ (r + 1)) * 2 ^ (31 - r) +
        2 ^ 32 * (x / 2 ^ (r + 1)) := by
      calc x * 2 ^ (31 - r)
          = (x % 2 ^ (r + 1) + 2 ^ (r + 1) * (x / 2 ^ (r + 1))) * 2 ^ (31 - r) := by
              rw [← hsplit]
        _ = (x % 2 ^ (r + 1)) * 2 ^ (31 - r) + 2 ^ (r + 1) * 2 ^ (31 - r) * (x / 2 ^ (r + 1)) := by
              rw [Nat.add_mul, Nat.mul_right_comm]
        _ = (x % 2 ^ (r + 1)) * 2 ^ (31 - r) + 2 ^ 32 * (x / 2 ^ (r + 1)) := by rw [← hpow]
    have hm1 : (x * 2 ^ (31 - r)) % 2 ^ 32 = (x % 2 ^ (r + 1)) * 2 ^ (31 - r) := by
      rw [hmulEq, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        have hlt := Nat.mod_lt x (Nat.two_pow_pos (r + 1))
        calc x % 2 ^ (r + 1) * 2 ^ (31 - r) < 2 ^ (r + 1) * 2 ^ (31 - r) :=
              Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
          _ = 2 ^ 32 := hpow.symm)
    rw [hm1, show (2 ^ 31 : Nat) = 2 ^ r * 2 ^ (31 - r) by
      rw [← Nat.pow_add, show r + (31 - r) = 31 by omega],
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  rw [hdiv, Nat.mod_mod, show ((kNat / 2 ^ (32 * w)) / 2 ^ r % 2) % 2 ^ 32 =
      (kNat / 2 ^ (32 * w)) / 2 ^ r % 2 by omega]
  exact h1

theorem kWordFor_shift {kNat cnt : Nat} (hc : 1 < cnt) (hmod : (cnt - 1) % 32 ≠ 0) :
    kWordFor kNat cnt <<< 1 = kWordFor kNat (cnt - 1) := by
  unfold kWordFor
  have hw : (cnt - 1 - 1) / 32 = (cnt - 1) / 32 := by omega
  have hr : 31 - ((cnt - 1 - 1) % 32) = (31 - ((cnt - 1) % 32)) + 1 := by omega
  rw [hw, hr, ← BitVec.shiftLeft_add]

private theorem kWordFor_init {ws : List (BitVec 32)} (h : ws.length = 8) :
    let k7 := ws[7]'(by omega)
    (k7 <<< 1) ||| 0x80000000#32 = kWordFor (clampScalarNat (limbs32Val ws)) 255 := by
  rcases ws with _ | ⟨k0,
    _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h
  dsimp only [kWordFor, clampScalarNat, limbs32Val, List.getElem_cons_succ, List.getElem_cons_zero]
  have h0 := k0.isLt
  have h1 := k1.isLt
  have h2 := k2.isLt
  have h3 := k3.isLt
  have h4 := k4.isLt
  have h5 := k5.isLt
  have h6 := k6.isLt
  have h7 := k7.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [show 32 * ((255 - 1) / 32) = 224 from rfl, show 31 - (255 - 1) % 32 = 1 from rfl,
    Nat.shiftLeft_eq]
  have hor : (k7.toNat * 2 ^ 1 % 2 ^ 32) ||| (0x80000000 % 2 ^ 32) =
      (k7.toNat % 2 ^ 30) * 2 + 2 ^ 31 := by
    have hdisj : (k7.toNat * 2 ^ 1 % 2 ^ 32) = (k7.toNat % 2 ^ 30) * 2 +
        (k7.toNat / 2 ^ 30 % 2) * 2 ^ 31 := by omega
    have hlt : k7.toNat % 2 ^ 30 * 2 < 2 ^ 31 := by omega
    have h2p : 2 ^ 31 + k7.toNat % 2 ^ 30 * 2 = 2 ^ 31 ||| (k7.toNat % 2 ^ 30 * 2) := by
      simpa using Nat.two_pow_add_eq_or_of_lt hlt 1
    rw [hdisj, show (0x80000000 % 2 ^ 32 : Nat) = 2 ^ 31 from rfl]
    by_cases hb : k7.toNat / 2 ^ 30 % 2 = 0
    · rw [hb, Nat.zero_mul, Nat.add_zero, Nat.or_comm, ← h2p]
      omega
    · have hb1 : k7.toNat / 2 ^ 30 % 2 = 1 := by omega
      rw [hb1, Nat.one_mul, Nat.add_comm (k7.toNat % 2 ^ 30 * 2), h2p, Nat.or_comm,
        ← Nat.or_assoc, Nat.or_self, ← h2p]
  rw [hor]
  omega

private theorem mask_f8_bit (i : Fin 32) :
    (0xfffffff8#32 : BitVec 32)[i.val] = decide (3 ≤ i.val) := by
  revert i
  decide

private theorem kFifo1_init {ws : List (BitVec 32)} (h : ws.length = 8) (startCyc : BitVec 32) :
    let k0' := (ws[0]'(by omega)) &&& 0xfffffff8#32
    [ws[6]'(by omega), ws[5]'(by omega), ws[4]'(by omega), ws[3]'(by omega),
     ws[2]'(by omega), ws[1]'(by omega), k0', startCyc] =
      kFifo1For (clampScalarNat (limbs32Val ws)) 255 startCyc := by
  rcases ws with _ | ⟨k0,
    _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h
  have h0 := k0.isLt
  have h1 := k1.isLt
  have h2 := k2.isLt
  have h3 := k3.isLt
  have h4 := k4.isLt
  have h5 := k5.isLt
  have h6 := k6.isLt
  have h7 := k7.isLt
  have hk0 : (k0 &&& 0xfffffff8#32).toNat = (k0.toNat / 8) * 8 := by
    have heq : k0 &&& 0xfffffff8#32 = (k0 >>> 3) <<< 3 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
        mask_f8_bit ⟨i, hi⟩]
      by_cases hi3 : i < 3
      · simp [hi3, show ¬ (3 ≤ i) by omega]
      · simp only [hi3, decide_false, Bool.not_false, Bool.true_and, show 3 ≤ i by omega,
          decide_true, Bool.and_true, show 3 + (i - 3) = i by omega, BitVec.getLsbD_eq_getElem hi]
    rw [heq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    omega
  have hrf : kFifo1For (clampScalarNat (limbs32Val [k0, k1, k2, k3, k4, k5, k6, k7])) 255 startCyc =
      [BitVec.ofNat 32 ((clampScalarNat (limbs32Val [k0, k1, k2, k3, k4, k5, k6,
        k7]) / 2 ^ 192) % 2 ^ 32),
       BitVec.ofNat 32 ((clampScalarNat (limbs32Val [k0, k1, k2, k3, k4, k5, k6,
         k7]) / 2 ^ 160) % 2 ^ 32),
       BitVec.ofNat 32 ((clampScalarNat (limbs32Val [k0, k1, k2, k3, k4, k5, k6,
         k7]) / 2 ^ 128) % 2 ^ 32),
       BitVec.ofNat 32 ((clampScalarNat (limbs32Val [k0, k1, k2, k3, k4, k5, k6,
         k7]) / 2 ^ 96) % 2 ^ 32),
       BitVec.ofNat 32 ((clampScalarNat (limbs32Val [k0, k1, k2, k3, k4, k5, k6,
         k7]) / 2 ^ 64) % 2 ^ 32),
       BitVec.ofNat 32 ((clampScalarNat (limbs32Val [k0, k1, k2, k3, k4, k5, k6,
         k7]) / 2 ^ 32) % 2 ^ 32),
       BitVec.ofNat 32 ((clampScalarNat (limbs32Val [k0, k1, k2, k3, k4, k5, k6,
         k7]) / 2 ^ 0) % 2 ^ 32),
       startCyc] := rfl
  rw [hrf]
  dsimp only [clampScalarNat, limbs32Val, List.getElem_cons_succ, List.getElem_cons_zero]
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
  have hw : (cnt - 1) / 32 = (cnt - 1 - 1) / 32 + 1 := by omega
  have hr : 31 - (cnt - 1 - 1) % 32 = 0 := by omega
  rw [hw, hr, BitVec.shiftLeft_zero, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.cons_append]

theorem kFifo1_keep_step {kNat cnt : Nat} (startCyc : BitVec 32)
    (hc : 1 < cnt) (hmod : (cnt - 1) % 32 ≠ 0) :
    kFifo1For kNat cnt startCyc = kFifo1For kNat (cnt - 1) startCyc := by
  unfold kFifo1For
  have hw : (cnt - 1) / 32 = (cnt - 1 - 1) / 32 := by omega
  rw [hw]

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

/-! ## 3. Shared Compact Straight-Line + Call/Branch Combinators & Prologue Part 1 -/

private def ladBrCond (kind : Nat) (a b : BitVec 32) : Bool :=
  match kind with
  | 0 => a == b
  | 1 => a != b
  | _ => a.slt b

private theorem setSReg_x1_regs (c : BioCoreState) (v : BitVec 32) :
    (setSReg c .x1 v).regs.X2 = c.regs.X2 ∧ (setSReg c .x1 v).regs.X10 = c.regs.X10 ∧
    (setSReg c .x1 v).regs.X11 = c.regs.X11 ∧ (setSReg c .x1 v).regs.X12 = c.regs.X12 := by
  rcases c with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem lad_sl_call {c : BioCoreState} {sh : BioSharedState}
    (n pc pcJ : Nat) (ops : List (Nat × MiniOp × Nat))
    (ofs : Int64) (sz : Nat) (link tgt : BitVec 32)
    (hdec : decodeSLBlock pc n = some ops)
    (hchk : checkJalAt pcJ .x1 ofs sz = true)
    (hlink : BitVec.ofNat 32 pcJ + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pcJ + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh)
    (hpcJ : (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 pcJ) :
    ∃ c2 sh1,
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 pcJ]) c sh c2 sh1 ∧
      x25519Loaded sh1 ∧ BioNonFifoFrame sh sh1 ∧
      c2.trapped = false ∧ c2.pendingWb = none ∧ c2.pc = tgt ∧ c2.regs.X1 = link ∧
      c2 = { setSReg (evalSLBlock ops c sh).1 .x1 link with pc := tgt } ∧
      sh1 = (evalSLBlock ops c sh).2 := by
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hload hnt hnp hpc hpre
  rcases hev : evalSLBlock ops c sh with ⟨c1, sh1⟩
  rw [hev] at hex0 hld0 hfr0 hnt0 hnp0 hpcJ
  have hexJ := bioExecPCs_jal_tgt pcJ .x1 ofs sz link tgt hchk hlink htgt hld0 hnt0 hnp0 hpcJ
  refine ⟨_, sh1, hex0.trans hexJ, hld0, hfr0, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simpa [setSReg] using hnt0
  · simpa [setSReg] using hnp0

private theorem lad_sl_branch {c : BioCoreState} {sh : BioSharedState}
    (n pc pcB kind : Nat) (ops : List (Nat × MiniOp × Nat)) (rs1 rs2 : Kraken.RISCV.Reg)
    (ofs : Int64) (sz : Nat) (tgt fall : BitVec 32) (taken : Bool)
    (hdec : decodeSLBlock pc n = some ops)
    (hchk : checkBranchAt pcB kind rs1 rs2 ofs sz = true)
    (htgt : (BitVec.ofNat 32 pcB + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pcB + BitVec.ofNat 32 sz = fall)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh)
    (hpcB : (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 pcB)
    (htk : ladBrCond kind (getSReg (evalSLBlock ops c sh).1 rs1)
        (getSReg (evalSLBlock ops c sh).1 rs2) = taken) :
    ∃ c2 sh1,
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 pcB]) c sh c2 sh1 ∧
      x25519Loaded sh1 ∧ BioNonFifoFrame sh sh1 ∧
      c2.trapped = false ∧ c2.pendingWb = none ∧
      c2.pc = (if taken then tgt else fall) ∧
      c2 = { (evalSLBlock ops c sh).1 with pc := if taken then tgt else fall } ∧
      sh1 = (evalSLBlock ops c sh).2 := by
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hload hnt hnp hpc hpre
  rcases hev : evalSLBlock ops c sh with ⟨c1, sh1⟩
  rw [hev] at hex0 hld0 hfr0 hnt0 hnp0 hpcB htk
  rcases kind with _ | _ | k
  · have hexB := bioExecPCs_branch_tgt pcB 0 rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [ladBrCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩
  · have hexB := bioExecPCs_branch_tgt pcB 1 rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [ladBrCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩
  · have hexB := bioExecPCs_branch_tgt pcB (k + 2) rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [ladBrCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩

private theorem lad_sl {c : BioCoreState} {sh : BioSharedState}
    (n pc : Nat) (ops : List (Nat × MiniOp × Nat))
    (hdec : decodeSLBlock pc n = some ops)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh) :
    ∃ c1 sh1,
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1)) c sh c1 sh1 ∧
      x25519Loaded sh1 ∧ BioNonFifoFrame sh sh1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1 = (evalSLBlock ops c sh).1 ∧ sh1 = (evalSLBlock ops c sh).2 := by
  obtain ⟨hex, hld, hfr, hnt', hnp'⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hload hnt hnp hpc hpre
  exact ⟨_, _, hex, hld, hfr, hnt', hnp', rfl, rfl⟩

theorem bv32_dec (m : Nat) :
    BitVec.ofNat 32 (m + 1) + (Int64.toBitVec (-1)).setWidth 32 = BitVec.ofNat 32 m := by
  rw [show (Int64.toBitVec (-1)).setWidth 32 = 0xffffffff#32 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem bv32_ne_zero {m : Nat} (h0 : 0 < m) (hhi : m < 2 ^ 32) :
    BitVec.ofNat 32 m ≠ 0#32 := by
  intro heq
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat] at this
  simp at this
  omega

private noncomputable def proStartOps : List (Nat × MiniOp × Nat) := [(0x0000, .imm .lui .x2 .x0 1,
  4)]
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

private theorem evalSL_proUPop (c : BioCoreState) (sh : BioSharedState) {w : BitVec 32}
    {rest : List (BitVec 32)} (hf1 : (sh.fifos.get 1).entries = w :: rest) :
    let r := evalSLBlock proUPopOps c sh
    r.1.pc = c.pc + 2#32 + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧ r.1.regs.X10 = w ∧
    r.1.regs.X11 = c.regs.X11 ∧ r.1.regs.X13 = c.regs.X13 + (Int64.toBitVec (-1)).setWidth 32 ∧
    r.2.imems = sh.imems ∧ (r.2.fifos.get 1).entries = rest ∧
    (∀ fid : FifoId, fid ≠ 1 → r.2.fifos.get fid = sh.fifos.get fid) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [proUPopOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  refine ⟨rfl, rfl, by simp only [BioFifo.pop, hf1], rfl, rfl, rfl,
    by simp only [BioFifo.pop, Vec4.get_set_same, hf1],
    fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne)]⟩

private theorem evalSL_proUMask (c : BioCoreState) (sh : BioSharedState) :
    let r := evalSLBlock proUMaskOps c sh
    r.1.pc = c.pc + 2#32 + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧
    r.1.regs.X10 = (c.regs.X10 <<< 1).ushiftRight 1 ∧
    r.1.regs.X11 = c.regs.X11 ∧ r.1.regs.X13 = c.regs.X13 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [proUMaskOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalSL_proUStore (c : BioCoreState) (sh : BioSharedState)
    (hf3 : (sh.fifos.get 3).entries.length < bioFifoDepth) :
    let r := evalSLBlock proUStoreOps c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧
    r.1.regs.X11 = c.regs.X11 + 4#32 ∧ r.1.regs.X13 = c.regs.X13 ∧
    r.2.imems.get 0 = (sh.imems.get 0).writeWord (c.regs.X11.extractLsb' 2 10) c.regs.X10 ∧
    (r.2.fifos.get 3).entries = (sh.fifos.get 3).entries ++ [c.regs.X10] ∧
    (∀ fid : FifoId, fid ≠ 3 → r.2.fifos.get fid = sh.fifos.get fid) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [proUStoreOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  refine ⟨rfl, rfl, by rw [show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl], rfl, ?_, ?_, ?_⟩
  · simp only [Vec4.get_set_same, show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
      BitVec.add_zero]
  · simp only [BioFifo.push, BioFifo.writable, Vec4.get_set_same, hf3, decide_true, ↓reduceIte]
  · intro fid hne
    rw [Vec4.get_set_of_ne _ (Ne.symm hne)]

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
    obtain ⟨hpPc, hpSp, hpA0, hpA1, hpA3, hpIm, hpF1, hpFo⟩ := evalSL_proUPop c sh hf1
    have hpreP : SLBlockPre proUPopOps c sh := by
      dsimp only [proUPopOps, SLBlockPre, MiniPre, execMini]
      simp only [BioFifo.readable, hf1]
      exact ⟨rfl, trivial, trivial⟩
    have hm_dec : (evalSLBlock proUPopOps c sh).1.regs.X13 = BitVec.ofNat 32 m := by
      rw [hpA3, ha3]
      exact bv32_dec m
    by_cases hm0 : m = 0
    · subst hm0
      cases wt with
      | cons _ _ => cases hlen
      | nil =>
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 2 0x06c0 0x06c4 1 proUPopOps .x13 .x0 6 2 0x06ca#32 0x06c6#32 false
          proUPop_dec (by decide) rfl rfl hld hnt hnp hpc hpreP (by rw [hpPc, hpc]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock proUPopOps c sh).1.regs.X13 != 0#32) =
            false
              rw [hm_dec]
              decide)
      have hsp1 : c1.regs.X2 = c.regs.X2 := by
        rw [hc1]
        exact hpSp
      have ha01 : c1.regs.X10 = w := by
        rw [hc1]
        exact hpA0
      have ha11 : c1.regs.X11 = dst := by
        rw [hc1]
        exact hpA1.trans ha1
      have ha31 : c1.regs.X13 = 0#32 := by
        rw [hc1]
        exact hm_dec
      have him1 : sh1.imems = sh.imems := by
        rw [hsh1]
        exact hpIm
      have hf11 : (sh1.fifos.get 1).entries = [] := by
        rw [hsh1]
        exact hpF1
      have hfo1 : ∀ fid : FifoId, fid ≠ 1 → sh1.fifos.get fid = sh.fifos.get fid := by
        intro fid hne
        rw [hsh1]
        exact hpFo fid hne
      obtain ⟨hmPc, hmSp, hmA0, hmA1, hmA3, hmSh⟩ := evalSL_proUMask c1 sh1
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hc2, hsh2⟩ :=
        lad_sl 2 0x06c6 proUMaskOps proUMask_dec hld1 hnt1 hnp1 hpc1 ⟨trivial, trivial, trivial⟩
      rw [hmSh] at hsh2
      subst sh2
      have hpc2 : c2.pc = 0x06ca#32 := by
        rw [hc2, hmPc, hpc1]
        decide
      have hsp2 : c2.regs.X2 = c.regs.X2 := by rw [hc2, hmSp, hsp1]
      have ha02 : c2.regs.X10 = (w <<< 1).ushiftRight 1 := by rw [hc2, hmA0, ha01]
      have ha12 : c2.regs.X11 = dst := by rw [hc2, hmA1, ha11]
      have ha32 : c2.regs.X13 = 0#32 := by rw [hc2, hmA3, ha31]
      have hf31 : (sh1.fifos.get 3).entries = f3pre := by rw [hfo1 3 (by decide), hf3]
      obtain ⟨hsPc, hsSp, _, hsA3, hsIm, hsF3, hsFo⟩ :=
        evalSL_proUStore c2 sh1 (by rw [hf31]; omega)
      have hpreS : SLBlockPre proUStoreOps c2 sh1 := by
        dsimp only [proUStoreOps, SLBlockPre, MiniPre, execMini, getSReg, BioRegs.get]
        rw [ha12, show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨⟨hlo, by omega, hal⟩, by simp [BioFifo.writable, hf31]; omega, trivial, trivial⟩
      obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hc3, hsh3⟩ :=
        lad_sl_branch 3 0x06ca 0x06d0 1 proUStoreOps .x13 .x0 (-16) 2 0x06c0#32 0x06d2#32 false
          proUStore_dec (by decide) rfl rfl hld2 hnt2 hnp2 hpc2 hpreS (by rw [hsPc, hpc2]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock proUStoreOps c2 sh1).1.regs.X13 != 0#32)
            = false
              rw [hsA3, ha32]
              decide)
      have hidx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
        simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        omega
      have him3 : sh3.imems.get 0 =
          (sh.imems.get 0).writeWord (dst.extractLsb' 2 10) ((w <<< 1).ushiftRight 1) := by
        rw [hsh3, hsIm, ha12, ha02, him1]
      refine ⟨c3, sh3, ?_, hld3, hfr1.trans (hfr2.trans hfr3),
        by rw [hsh3, hsFo 0 (by decide), hfo1 0 (by decide)],
        by rw [hsh3, hsFo 1 (by decide), hf11],
        by rw [hsh3, hsFo 2 (by decide), hfo1 2 (by decide)],
        (by
          rw [hsh3, hsF3, hf31, ha02]
          rfl),
        hnt3, hnp3, hpc3, by rw [hc3, hsSp, hsp2],
        (by
          rw [him3]
          exact imemAgreeOutside_writeWord (by omega) (by omega) _),
        (by
          simp only [readWords, him3, WordMem.readWord_writeWord_same]
          rfl)⟩
      simpa [readULoopPCs, proUPopOps, proUMaskOps, proUStoreOps, List.append_assoc] using
        (hex1.trans hex2).trans hex3
    · have hmPos : 0 < m := by omega
      have hmLt : m < 2 ^ 32 := by omega
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 2 0x06c0 0x06c4 1 proUPopOps .x13 .x0 6 2 0x06ca#32 0x06c6#32 true
          proUPop_dec (by decide) rfl rfl hld hnt hnp hpc hpreP (by rw [hpPc, hpc]; decide)
          (by
            dsimp only [ladBrCond]
            change ((evalSLBlock proUPopOps c sh).1.regs.X13 != 0#32) = true
            rw [hm_dec, bne_iff_ne]
            exact bv32_ne_zero hmPos hmLt)
      have hsp1 : c1.regs.X2 = c.regs.X2 := by
        rw [hc1]
        exact hpSp
      have ha01 : c1.regs.X10 = w := by
        rw [hc1]
        exact hpA0
      have ha11 : c1.regs.X11 = dst := by
        rw [hc1]
        exact hpA1.trans ha1
      have ha31 : c1.regs.X13 = BitVec.ofNat 32 m := by
        rw [hc1]
        exact hm_dec
      have him1 : sh1.imems = sh.imems := by
        rw [hsh1]
        exact hpIm
      have hf11 : (sh1.fifos.get 1).entries = wt := by
        rw [hsh1]
        exact hpF1
      have hfo1 : ∀ fid : FifoId, fid ≠ 1 → sh1.fifos.get fid = sh.fifos.get fid := by
        intro fid hne
        rw [hsh1]
        exact hpFo fid hne
      have hf31 : (sh1.fifos.get 3).entries = f3pre := by rw [hfo1 3 (by decide), hf3]
      obtain ⟨hsPc, hsSp, hsA1, hsA3, hsIm, hsF3, hsFo⟩ :=
        evalSL_proUStore c1 sh1 (by rw [hf31]; omega)
      have hpreS : SLBlockPre proUStoreOps c1 sh1 := by
        dsimp only [proUStoreOps, SLBlockPre, MiniPre, execMini, getSReg, BioRegs.get]
        rw [ha11, show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨⟨hlo, by omega, hal⟩, by simp [BioFifo.writable, hf31]; omega, trivial, trivial⟩
      obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hc3, hsh3⟩ :=
        lad_sl_branch 3 0x06ca 0x06d0 1 proUStoreOps .x13 .x0 (-16) 2 0x06c0#32 0x06d2#32 true
          proUStore_dec (by decide) rfl rfl hld1 hnt1 hnp1 hpc1 hpreS (by rw [hsPc, hpc1]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock proUStoreOps c1 sh1).1.regs.X13 != 0#32)
            = true
              rw [hsA3, ha31, bne_iff_ne]
              exact bv32_ne_zero hmPos hmLt)
      have him3 : sh3.imems.get 0 = (sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w := by
        rw [hsh3, hsIm, ha11, ha01, him1]
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      have hidx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
        simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        omega
      have hag3 : imemAgreeOutside (sh.imems.get 0) (sh3.imems.get 0) (dst.toNat / 4)
          (dst.toNat / 4 + (m + 1)) := by
        rw [him3]
        exact imemAgreeOutside_writeWord (by omega) (by omega) w
      have hwtLen : wt.length = m := by
        simp at hlen
        omega
      have hwtNe : wt ≠ [] := by
        intro h
        rw [h] at hwtLen
        simp at hwtLen
        omega
      obtain ⟨c4, sh4, hex4, hld4, hfr4, h4f0, h4f1, h4f2, h4f3, hnt4, hnp4, hpc4, hsp4, hag4,
        hrw4⟩ :=
        ih (dst + 4#32) wt (f3pre ++ [w]) c3 sh3 hmPos hwtLen (by simp; omega) hld3 hnt3 hnp3 hpc3
          (by rw [hc3, hsA1, ha11]) (by rw [hc3, hsA3, ha31]) (by omega) (by omega) (by omega)
          (by rw [hsh3, hsFo 1 (by decide), hf11]) (by rw [hsh3, hsF3, hf31, ha01])
      have houtEq : (w :: wt).dropLast ++
          [((w :: wt).getLast (by simp) <<< 1).ushiftRight 1] =
          w :: (wt.dropLast ++ [(wt.getLast hwtNe <<< 1).ushiftRight 1]) := by
        cases wt with
        | nil => cases hwtNe rfl
        | cons _ _ => simp [List.dropLast, List.getLast]
      have hw0 : (sh4.imems.get 0).readWord (dst.extractLsb' 2 10) = w := by
        rw [hag4 _ (Or.inl (by omega)), him3, WordMem.readWord_writeWord_same]
      have hpcEq : readULoopPCs (m + 1) =
          [0x06c0#32, 0x06c2#32, 0x06c4#32, 0x06ca#32, 0x06cc#32, 0x06ce#32, 0x06d0#32] ++
          readULoopPCs m := by
        cases m with | zero => omega | succ _ => rfl
      refine ⟨c4, sh4, ?_, hld4, hfr1.trans (hfr3.trans hfr4),
        by rw [h4f0, hsh3, hsFo 0 (by decide), hfo1 0 (by decide)], h4f1,
        by rw [h4f2, hsh3, hsFo 2 (by decide), hfo1 2 (by decide)],
        (by
          rw [h4f3, houtEq]
          simp [List.append_assoc]),
        hnt4, hnp4, hpc4, by rw [hsp4, hc3, hsSp, hsp1],
        hag3.trans (hag4.mono (by omega) (by omega)),
        (by
          rw [houtEq]
          simp only [readWords, hw0, hrw4])⟩
      rw [hpcEq]
      simpa [proUPopOps, proUStoreOps, List.append_assoc] using (hex1.trans hex3).trans hex4

private theorem evalSL_proKRead (c : BioCoreState) (sh : BioSharedState) {w : BitVec 32}
    {rest : List (BitVec 32)} (hf0 : (sh.fifos.get 0).entries = w :: rest) :
    let r := evalSLBlock proKReadOps c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧
    r.1.regs.X11 = c.regs.X11 + 4#32 ∧
    r.1.regs.X13 = c.regs.X13 + (Int64.toBitVec (-1)).setWidth 32 ∧
    r.2.imems.get 0 = (sh.imems.get 0).writeWord (c.regs.X11.extractLsb' 2 10) w ∧
    (r.2.fifos.get 0).entries = rest ∧
    (∀ fid : FifoId, fid ≠ 0 → r.2.fifos.get fid = sh.fifos.get fid) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [proKReadOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  refine ⟨rfl, rfl, by rw [show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl], rfl, ?_, ?_, ?_⟩
  · simp only [BioFifo.pop, hf0, Vec4.get_set_same,
      show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  · simp only [BioFifo.pop, Vec4.get_set_same, hf0]
  · intro fid hne
    rw [Vec4.get_set_of_ne _ (Ne.symm hne)]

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
    have hf0' : (sh.fifos.get 0).entries = w :: (wt ++ rest) := by simpa using hf0
    obtain ⟨hrPc, hrSp, hrA1, hrA3, hrIm, hrF0, hrFo⟩ := evalSL_proKRead c sh hf0'
    have hpre : SLBlockPre proKReadOps c sh := by
      dsimp only [proKReadOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg, BioRegs.set,
        BioRegs.get]
      rw [ha1, show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by simp [BioFifo.readable, hf0'], ⟨hlo, by omega, hal⟩, trivial, trivial, trivial⟩
    have hm_dec : (evalSLBlock proKReadOps c sh).1.regs.X13 = BitVec.ofNat 32 m := by
      rw [hrA3, ha3]
      exact bv32_dec m
    have hidx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
      simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    by_cases hm0 : m = 0
    · subst hm0
      cases wt with
      | cons _ _ => cases hlen
      | nil =>
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 4 0x06d6 0x06de 1 proKReadOps .x13 .x0 (-8) 2 0x06d6#32 0x06e0#32 false
          proKRead_dec (by decide) rfl rfl hld hnt hnp hpc hpre (by rw [hrPc, hpc]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock proKReadOps c sh).1.regs.X13 != 0#32) =
            false
              rw [hm_dec]
              decide)
      have him1 : sh1.imems.get 0 = (sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w := by
        rw [hsh1, hrIm, ha1]
      exact ⟨c1, sh1, by simpa [readKLoopPCs, proKReadOps] using hex1, hld1, hfr1,
        (by
          rw [hsh1]
          simpa using hrF0),
        fun fid hne => (by
          rw [hsh1]
          exact hrFo fid hne),
        hnt1, hnp1, hpc1, (by
          rw [hc1]
          exact hrSp),
        (by
          rw [him1]
          exact imemAgreeOutside_writeWord (by omega) (by omega) w),
        by simp only [readWords, him1, WordMem.readWord_writeWord_same]⟩
    · have hmPos : 0 < m := by omega
      have hmLt : m < 2 ^ 32 := by omega
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 4 0x06d6 0x06de 1 proKReadOps .x13 .x0 (-8) 2 0x06d6#32 0x06e0#32 true
          proKRead_dec (by decide) rfl rfl hld hnt hnp hpc hpre (by rw [hrPc, hpc]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock proKReadOps c sh).1.regs.X13 != 0#32) =
            true
              rw [hm_dec, bne_iff_ne]
              exact bv32_ne_zero hmPos hmLt)
      have him1 : sh1.imems.get 0 = (sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w := by
        rw [hsh1, hrIm, ha1]
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0) (dst.toNat / 4)
          (dst.toNat / 4 + (m + 1)) := by
        rw [him1]
        exact imemAgreeOutside_writeWord (by omega) (by omega) w
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hf02, hfo2, hnt2, hnp2, hpc2, hsp2, hag2, hrw2⟩ :=
        ih (dst + 4#32) wt rest c1 sh1 hmPos (by simp at hlen; omega) hld1 hnt1 hnp1 hpc1
          (by rw [hc1, hrA1, ha1]) (by rw [hc1, hm_dec]) (by omega) (by omega) (by omega)
          (by rw [hsh1]; exact hrF0)
      have hw0 : (sh2.imems.get 0).readWord (dst.extractLsb' 2 10) = w := by
        rw [hag2 _ (Or.inl (by omega)), him1, WordMem.readWord_writeWord_same]
      exact ⟨c2, sh2, by simpa [readKLoopPCs, proKReadOps, List.append_assoc] using hex1.trans hex2,
        hld2, hfr1.trans hfr2, hf02,
          fun fid hne => (hfo2 fid hne).trans (by rw [hsh1]; exact hrFo fid hne),
        hnt2, hnp2, hpc2, hsp2.trans (by rw [hc1]; exact hrSp),
        hag1.trans (hag2.mono (by omega) (by omega)), by simp only [readWords, hw0, hrw2]⟩

private theorem evalSL_proKPush (c : BioCoreState) (sh : BioSharedState)
    (hf1 : (sh.fifos.get 1).entries.length < bioFifoDepth) :
    let r := evalSLBlock proKPushOps c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧
    r.1.regs.X11 = c.regs.X11 + 0xfffffffc#32 ∧
    r.1.regs.X13 = c.regs.X13 + (Int64.toBitVec (-1)).setWidth 32 ∧
    r.2.imems = sh.imems ∧
    (r.2.fifos.get 1).entries =
      (sh.fifos.get 1).entries ++ [(sh.imems.get 0).readWord (c.regs.X11.extractLsb' 2 10)] ∧
    (∀ fid : FifoId, fid ≠ 1 → r.2.fifos.get fid = sh.fifos.get fid) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [proKPushOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  refine ⟨rfl, rfl, by rw [show (Int64.toBitVec (-4)).setWidth 32 = 0xfffffffc#32 from rfl], rfl,
    rfl, ?_, fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  simp only [BioFifo.push, BioFifo.writable, Vec4.get_set_same, hf1, decide_true, ↓reduceIte,
    show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]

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
    obtain ⟨hpPc, hpSp, hpA1, hpA3, hpIm, hpF1, hpFo⟩ :=
      evalSL_proKPush c sh (by rw [hf1]; omega)
    have hpre : SLBlockPre proKPushOps c sh := by
      dsimp only [proKPushOps, SLBlockPre, MiniPre, execMini, getSReg, BioRegs.get]
      rw [ha1, show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨⟨by omega, hal⟩, by simp [BioFifo.writable, hf1]; omega, trivial, trivial, trivial⟩
    have hm_dec : (evalSLBlock proKPushOps c sh).1.regs.X13 = BitVec.ofNat 32 m := by
      rw [hpA3, ha3]
      exact bv32_dec m
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 4 0x06f8 0x0700 1 proKPushOps .x13 .x0 (-8) 2 0x06f8#32 0x0702#32 false
          proKPush_dec (by decide) rfl rfl hld hnt hnp hpc hpre (by rw [hpPc, hpc]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock proKPushOps c sh).1.regs.X13 != 0#32) =
            false
              rw [hm_dec]
              decide)
      exact ⟨c1, sh1, by simpa [pushKLoopPCs, proKPushOps] using hex1, hld1, hfr1,
        (by
          rw [hsh1]
          exact hpIm),
        (by
          rw [hsh1, hpF1, hf1, ha1]
          simp [readWords]),
        fun fid hne => (by
          rw [hsh1]
          exact hpFo fid hne),
        hnt1, hnp1, hpc1, (by
          rw [hc1]
          exact hpSp)⟩
    · have hmPos : 0 < m := by omega
      have hmLt : m < 2 ^ 32 := by omega
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 4 0x06f8 0x0700 1 proKPushOps .x13 .x0 (-8) 2 0x06f8#32 0x0702#32 true
          proKPush_dec (by decide) rfl rfl hld hnt hnp hpc hpre (by rw [hpPc, hpc]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock proKPushOps c sh).1.regs.X13 != 0#32) =
            true
              rw [hm_dec, bne_iff_ne]
              exact bv32_ne_zero hmPos hmLt)
      have hsrc4 : (src + 0xfffffffc#32).toNat = src.toNat - 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      have him1 : sh1.imems = sh.imems := by
        rw [hsh1]
        exact hpIm
      obtain ⟨c2, sh2, hex2, hld2, hfr2, him2, hf12, hfo2, hnt2, hnp2, hpc2, hsp2⟩ :=
        ih (src + 0xfffffffc#32) (f1pre ++ [(sh.imems.get 0).readWord (src.extractLsb' 2 10)])
          c1 sh1 hmPos (by simp; omega) hld1 hnt1 hnp1 hpc1
          (by rw [hc1, hpA1, ha1]) (by rw [hc1, hm_dec]) (by omega) (by omega) (by omega)
          (by rw [hsh1, hpF1, hf1, ha1])
      have hbaseEq : src + 0xfffffffc#32 - BitVec.ofNat 32 (4 * (m - 1)) =
          src - BitVec.ofNat 32 (4 * m) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_sub, hsrc4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have htopEq : (src - BitVec.ofNat 32 (4 * m)) + BitVec.ofNat 32 (4 * m) = src := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hrev : (readWords (sh.imems.get 0) (src - BitVec.ofNat 32 (4 * m)) (m + 1)).reverse =
          (sh.imems.get 0).readWord (src.extractLsb' 2 10) ::
            (readWords (sh.imems.get 0) (src - BitVec.ofNat 32 (4 * m)) m).reverse := by
        have happ := readWords_append (sh.imems.get 0) (src - BitVec.ofNat 32 (4 * m)) m 1 (by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega)
        rw [happ, htopEq, List.reverse_append]
        simp [readWords]
      exact ⟨c2, sh2, by simpa [pushKLoopPCs, proKPushOps, List.append_assoc] using hex1.trans hex2,
        hld2, hfr1.trans hfr2, him2.trans him1,
        (by
          rw [hf12, him1, hbaseEq, Nat.add_sub_cancel, hrev]
          simp [List.append_assoc]),
        fun fid hne => (hfo2 fid hne).trans (by rw [hsh1]; exact hpFo fid hne),
        hnt2, hnp2, hpc2, hsp2.trans (by rw [hc1]; exact hpSp)⟩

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
  -- 1. 0x0000 (lui sp, 1) + 0x0004 (j 0x06b2)
  obtain ⟨c0, sh0, hex0, hld0, _, hnt0, hnp0, hc0, hsh0⟩ :=
    lad_sl 1 0x0000 proStartOps proStart_dec hload hnt hnp hpc ⟨trivial, trivial⟩
  rw [show (evalSLBlock proStartOps c sh).2 = sh from rfl] at hsh0
  subst sh0
  have hpc0 : c0.pc = 0x0004#32 := by
    rw [hc0]
    dsimp only [proStartOps, evalSLBlock, execMini, setSReg]
    rw [hpc]
    decide
  have hsp0 : c0.regs.X2 = 0x1000#32 := by
    rw [hc0]
    dsimp only [proStartOps, evalSLBlock, execMini, setSReg, evalImmOp, BioRegs.set]
    decide
  have hexJ0 := bioExecPCs_jal_tgt (c := c0) (sh := sh) 0x0004 .x0 1710 2 0x0006#32 0x06b2#32
    (by decide) rfl rfl hld0 hnt0 hnp0 hpc0
  let c0b : BioCoreState := { c0 with pc := 0x06b2#32 }
  -- 2. 0x06b2..0x06ba -> zero_w(0x0f40, 32)
  obtain ⟨c1a, sh1a, hex1j, hld1a, _, hnt1a, hnp1a, hpc1a, hra1a, hc1a, hsh1a⟩ :=
    lad_sl_call (c := c0b) 3 0x06b2 0x06ba proZeroOps 506 2 0x06bc#32 0x08b4#32 proZero_dec
      (by decide) rfl rfl hld0 hnt0 hnp0 rfl ⟨trivial, trivial, trivial, trivial⟩
      (by dsimp only [c0b, proZeroOps, evalSLBlock, execMini, setSReg]; decide)
  rw [show (evalSLBlock proZeroOps c0b sh).2 = sh from rfl] at hsh1a
  subst sh1a
  have hsp1a : c1a.regs.X2 = 0x0f40#32 := by
    rw [hc1a]
    dsimp only [c0b, proZeroOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [hsp0]
    decide
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, _, hsp1, _, _, _, hrw1⟩ :=
    zero_w_spec (dst := 0x0f40#32) (n := 32) hld1a hnt1a hnp1a hpc1a
      (by
        rw [hc1a]
        dsimp only [c0b, proZeroOps, evalSLBlock, execMini, setSReg, getSReg,
          evalBinOp, evalImmOp, BioRegs.set, BioRegs.get]
        rw [hsp0]
        decide)
      (by
        rw [hc1a]
        dsimp only [c0b, proZeroOps, evalSLBlock, execMini, setSReg, getSReg,
          evalImmOp, BioRegs.set, BioRegs.get]
        decide)
      (by decide) (by decide) (by decide) (by decide)
  have hpc1' : c1.pc = 0x06bc#32 := by
    rw [hpc1, hra1a]
    decide
  rw [hsp1a] at hsp1
  -- 3. 0x06bc..0x06be + .Lread_u (8w from FIFO1 -> 0x0f80 & FIFO3)
  obtain ⟨c2a, sh2a, hex2a, hld2a, _, hnt2a, hnp2a, hc2a, hsh2a⟩ :=
    lad_sl 2 0x06bc proUInitOps proUInit_dec hld1 hnt1 hnp1 hpc1' ⟨trivial, trivial, trivial⟩
  rw [show (evalSLBlock proUInitOps c1 sh1).2 = sh1 from rfl] at hsh2a
  subst sh2a
  have hsp2a : c2a.regs.X2 = 0x0f40#32 := by
    rw [hc2a]
    dsimp only [proUInitOps, evalSLBlock, execMini, setSReg, BioRegs.set]
    exact hsp1
  obtain ⟨c2, sh2, hex2, hld2, hfr2, h2f0, h2f1, h2f2, h2f3, hnt2, hnp2, hpc2, hsp2, hag2, hrw2⟩ :=
    read_u_loop_spec 8 0x0f80#32 uWords [] c2a sh1 (by decide) huLen (by decide)
      hld2a hnt2a hnp2a
      (by
        rw [hc2a]
        dsimp only [proUInitOps, evalSLBlock, execMini, setSReg]
        rw [hpc1']
        decide)
      (by
        rw [hc2a]
        dsimp only [proUInitOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        rw [hsp1]
        decide)
      (by
        rw [hc2a]
        dsimp only [proUInitOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        decide)
      (by decide) (by decide) (by decide) (by rw [hfr1.1, hf1]) (by rw [hfr1.1, hf3])
  rw [hsp2a] at hsp2
  have hx1Eq : uWords.dropLast ++
      [(uWords.getLast (by intro h; rw [h] at huLen; cases huLen) <<< 1).ushiftRight 1] = x1Words :=
        by
    rcases uWords with _ | ⟨u0,
      _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try cases huLen
    rfl
  rw [hx1Eq] at h2f3 hrw2
  -- 4. 0x06d2..0x06d4 + .Lread_k (7w from FIFO0 -> 0x0fc0)
  obtain ⟨c3a, sh3a, hex3a, hld3a, _, hnt3a, hnp3a, hc3a, hsh3a⟩ :=
    lad_sl 2 0x06d2 proKInitOps proKInit_dec hld2 hnt2 hnp2 hpc2 ⟨trivial, trivial, trivial⟩
  rw [show (evalSLBlock proKInitOps c2 sh2).2 = sh2 from rfl] at hsh3a
  subst sh3a
  have hsp3a : c3a.regs.X2 = 0x0f40#32 := by
    rw [hc3a]
    dsimp only [proKInitOps, evalSLBlock, execMini, setSReg, BioRegs.set]
    exact hsp2
  have hkSplit : kWords = kWords.take 7 ++ [kWords[7]'(by omega)] := by
    rcases kWords with _ | ⟨k0,
      _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try cases hkLen
    rfl
  obtain ⟨c3, sh3, hex3, hld3, hfr3, h3f0, h3fo, hnt3, hnp3, hpc3, hsp3, hag3, hrw3⟩ :=
    read_k_loop_spec 7 0x0fc0#32 (kWords.take 7) [kWords[7]'(by omega)] c3a sh2
      (by decide) (by simp [hkLen]) hld3a hnt3a hnp3a
      (by
        rw [hc3a]
        dsimp only [proKInitOps, evalSLBlock, execMini, setSReg]
        rw [hpc2]
        decide)
      (by
        rw [hc3a]
        dsimp only [proKInitOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        rw [hsp2]
        decide)
      (by
        rw [hc3a]
        dsimp only [proKInitOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        decide)
      (by decide) (by decide) (by decide) (by rw [h2f0, hfr1.1, hf0]; exact hkSplit)
  rw [hsp3a] at hsp3
  -- 5. 0x06e0..0x06ec (pop k7, clamp & shift, push [kWord, 0] -> FIFO0)
  have hpreCA : SLBlockPre proClampAOps c3 sh3 := by
    dsimp only [proClampAOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg, evalBinOp,
      evalImmOp, BioRegs.set, BioRegs.get]
    simp only [BioFifo.readable, BioFifo.writable, BioFifo.pop, BioFifo.push, bioFifoDepth,
      Vec4.get_set_same, h3f0]
    exact ⟨rfl, trivial, trivial, trivial, by decide, by simp, trivial⟩
  obtain ⟨c4, sh4, hex4, hld4, hfr4, hnt4, hnp4, hc4, hsh4⟩ :=
    lad_sl 6 0x06e0 proClampAOps proClampA_dec hld3 hnt3 hnp3 hpc3 hpreCA
  have hpc4 : c4.pc = 0x06ee#32 := by
    rw [hc4]
    dsimp only [proClampAOps, evalSLBlock, execMini, setSReg]
    rw [hpc3]
    decide
  have hsp4 : c4.regs.X2 = 0x0f40#32 := by
    rw [hc4]
    dsimp only [proClampAOps, evalSLBlock, execMini, setSReg, BioRegs.set]
    exact hsp3
  have him4 : sh4.imems = sh3.imems := by
    rw [hsh4]
    rfl
  have h4f0 : (sh4.fifos.get 0).entries = [kWordFor kNat 255, 0#32] := by
    rw [hsh4]
    dsimp only [proClampAOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
      evalImmOp, BioRegs.set, BioRegs.get]
    simp only [BioFifo.pop, BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, h3f0,
      show (Int64.toBitVec 1).toNat = 1 from rfl,
      show (Int64.toBitVec 524288).setWidth 32 <<< 12 = (0x80000000#32 : BitVec 32) from by decide]
    simpa [kNat] using congrArg (fun x => [x, 0#32]) (kWordFor_init hkLen)
  have h4fo : ∀ fid : FifoId, fid ≠ 0 → sh4.fifos.get fid = sh3.fifos.get fid := by
    intro fid hne
    rw [hsh4]
    dsimp only [proClampAOps, evalSLBlock, execMini]
    rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne),
      Vec4.get_set_of_ne _ (Ne.symm hne)]
  -- 6. 0x06ee..0x06f6 (clamp k[0] &= -8, a1 = 0x0fd8, a3 = 7)
  have hpreCB : SLBlockPre proClampBOps c4 sh4 := by
    dsimp only [proClampBOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [hsp4]
    exact ⟨⟨by decide, by decide⟩, trivial, ⟨by decide, by decide, by decide⟩, trivial, trivial,
      trivial⟩
  obtain ⟨c5, sh5, hex5, hld5, hfr5, hnt5, hnp5, hc5, hsh5⟩ :=
    lad_sl 5 0x06ee proClampBOps proClampB_dec hld4 hnt4 hnp4 hpc4 hpreCB
  have hpc5 : c5.pc = 0x06f8#32 := by
    rw [hc5]
    dsimp only [proClampBOps, evalSLBlock, execMini, setSReg]
    rw [hpc4]
    decide
  have hsp5 : c5.regs.X2 = 0x0f40#32 := by
    rw [hc5]
    dsimp only [proClampBOps, evalSLBlock, execMini, setSReg, BioRegs.set]
    exact hsp4
  have ha15 : c5.regs.X11 = 0x0fd8#32 := by
    rw [hc5]
    dsimp only [proClampBOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [hsp4]
    decide
  have ha35 : c5.regs.X13 = 7#32 := by
    rw [hc5]
    dsimp only [proClampBOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    decide
  have h5f : sh5.fifos = sh4.fifos := by
    rw [hsh5]
    rfl
  have hk0rd : (sh3.imems.get 0).readWord 1008#10 = kWords[0]'(by omega) := by
    have h0 := readWords_getElem (sh3.imems.get 0) 0x0fc0#32 7 0 (by decide) (by decide)
    simp only [hrw3, List.getElem_take] at h0
    exact h0.symm
  have him5 : sh5.imems.get 0 =
      (sh3.imems.get 0).writeWord 1008#10 ((kWords[0]'(by omega)) &&& 0xfffffff8#32) := by
    rw [hsh5]
    dsimp only [proClampBOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [hsp4, Vec4.get_set_same, him4,
      show ((0x0f40#32 + (Int64.toBitVec 128).setWidth 32).extractLsb' 2 10) =
        1008#10 from by decide,
      hk0rd, show (Int64.toBitVec (-8)).setWidth 32 = 0xfffffff8#32 from rfl]
  have hag5 : imemAgreeOutside (sh3.imems.get 0) (sh5.imems.get 0) 1008 1009 := by
    rw [him5]
    exact imemAgreeOutside_writeWord (by decide) (by decide) _
  -- 7. .Lpush_k (7w backwards from 0x0fd8 down to 0x0fc0 -> FIFO1)
  obtain ⟨c6, sh6, hex6, hld6, hfr6, him6, h6f1, h6fo, hnt6, hnp6, hpc6, hsp6⟩ :=
    push_k_loop_spec 7 0x0fd8#32 [] c5 sh5 (by decide) (by decide) hld5 hnt5 hnp5 hpc5
      ha15 ha35 (by decide) (by decide) (by decide)
      (by rw [h5f, h4fo 1 (by decide), h3fo 1 (by decide), h2f1])
  rw [hsp5] at hsp6
  have hrwK5 : (readWords (sh5.imems.get 0) (0x0fd8#32 - BitVec.ofNat 32 (4 * (7 - 1))) 7).reverse =
      ((List.range 7).reverse.map fun j => BitVec.ofNat 32 ((kNat / 2 ^ (32 * j)) % 2 ^ 32)) := by
    have hbase : (0x0fd8#32 : BitVec 32) - BitVec.ofNat 32 (4 * (7 - 1)) = 0x0fc0#32 := by decide
    rw [hbase]
    have hrwTail : readWords (sh5.imems.get 0) 0x0fc4#32 6 = (kWords.take 7).drop 1 := by
      rw [readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide)]
      have hs := readWords_append (sh3.imems.get 0) 0x0fc0#32 1 6 (by decide)
      rw [hrw3] at hs
      have := congrArg (List.drop 1) hs
      simp only [List.drop_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
        show (0x0fc0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 1) = 0x0fc4#32 from rfl] at this
      exact this.symm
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
    rcases kWords with _ | ⟨k0,
      _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try cases hkLen
    simpa [kNat] using hinit
  have hexAll :=
    hex0.trans hexJ0 |>.trans hex1j |>.trans hex1 |>.trans hex2a |>.trans hex2 |>.trans
      hex3a |>.trans hex3 |>.trans hex4 |>.trans hex5 |>.trans hex6
  have hpcList : (List.map (fun t => BitVec.ofNat 32 t.1) proStartOps ++ [0x0004#32] ++
      (List.map (fun t => BitVec.ofNat 32 t.1) proZeroOps ++ [0x06ba#32]) ++ zeroWPCs 32 ++
      List.map (fun t => BitVec.ofNat 32 t.1) proUInitOps ++ readULoopPCs 8 ++
      List.map (fun t => BitVec.ofNat 32 t.1) proKInitOps ++ readKLoopPCs 7 ++
      List.map (fun t => BitVec.ofNat 32 t.1) proClampAOps ++
      List.map (fun t => BitVec.ofNat 32 t.1) proClampBOps ++ pushKLoopPCs 7) =
      startProloguePart1PCs := by
    simp only [startProloguePart1PCs, proStartOps, proZeroOps, proUInitOps, proKInitOps,
      proClampAOps, proClampBOps, List.map, List.cons_append, List.nil_append, List.append_assoc]
  rw [hpcList] at hexAll
  have hsplit32 : ∀ (base : BitVec 32) (off : Nat), base = 0x0f40#32 + BitVec.ofNat 32 (4 * off) →
      off + 8 ≤ 32 → readWords (sh1.imems.get 0) base 8 = List.replicate 8 0#32 := by
    intro base off hb hoff
    have hs1 := readWords_append (sh1.imems.get 0) 0x0f40#32 off (32 - off) (by
      rw [show (0x0f40#32 : BitVec 32).toNat = 0x0f40 from rfl]
      omega)
    have hs2 := readWords_append (sh1.imems.get 0) base 8 (32 - off - 8) (by
      subst hb
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega)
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
    by rw [h6fo 0 (by decide), h5f, h4f0],
    by rw [h6f1, List.nil_append, hrwK5],
    by rw [h6fo 2 (by decide), h5f, h4fo 2 (by decide), h3fo 2 (by decide), h2f2, hfr1.1, hf2],
    (by
      rw [h6fo 3 (by decide), h5f, h4fo 3 (by decide), h3fo 3 (by decide), h2f3]
      simp),
    hnt6, hnp6, hpc6, hsp6, ?_, ?_, ?_, ?_⟩
  · rw [him6, readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)]
    exact hsplit32 0x0f40#32 0 rfl (by decide)
  · rw [him6, readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)]
    exact hsplit32 0x0f60#32 8 rfl (by decide)
  · rw [him6, readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide), hrw2]
  · rw [him6, readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)]
    exact hsplit32 0x0fa0#32 24 rfl (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
