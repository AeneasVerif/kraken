/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519MulPhase1

/-!
# Phase-2B Tier 2B (Part 2): Formal Verification of `FieldElement2625::mul` (`0x6000_f630`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519MulProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom universal RV32IMAC machine-code proof
directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. **Generic 10-Term Right-Carry Recombination (`sum10_right_chain`):**
   Collapses all `10` limbs × `9` `SLTU` carries (`90` carries total) in Phase 2 (`0x6000_fc78..
   0x6001_03b4`) to `dalekMulRawSpec a b k` via `Boot0CryptoSymV2.u64_add_{lo,hi}_v2`.
2. **Phase 2 (`625` insns) + Unconditional `fe2625_reduce` (`178` insns) + Epilogue (`15` insns):**
   Composes with `Boot0Ed25519MulPhase1.fe2625_mul_phase1_correct` (`437` insns) for the exact
   `1,255`-step execution of `FieldElement2625::mul` (`0x6000_f630`, `47` callers in boot0!).
3. **Headline Theorems (`dalekMulSpec_mod_p25519`, `bao1xBoot0_fe2625_mul_mod_p25519`,
   `fe2625MulCallSpec`):**
   For ALL valid `224`-word (`896`-byte) stacks and inputs `< 2 ^ 27` per limb, proves exact
   `fe2625Val out % p25519 = (fe2625Val a * fe2625Val b) % p25519`, reduced `< 2 ^ 26` output
   limbs, zero MMIO, and full RV32I callee-saved (`s0..s11`) & `sp` preservation!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. 64-Bit Carry-Pair Recombination & `fe2625_reduce` BitVec Helpers -/

private theorem u64_add_lo_m2 (x y : BitVec 64) : u64Lo x + u64Lo y = u64Lo (x + y) :=
  u64_add_lo_v2 x y

private theorem u64_add_hi_r2 (x y : BitVec 64) :
    u64Hi x + u64Hi y + (if (u64Lo x + u64Lo y).ult (u64Lo y) then 1#32 else 0#32) =
      u64Hi (x + y) := by
  have h := u64_add_hi_v2 y x
  change (if (u64Lo y + u64Lo x).ult (u64Lo y) then 1#32 else 0#32) +
    (u64Hi y + u64Hi x) = u64Hi (y + x) at h
  rw [BitVec.add_comm y x, BitVec.add_comm (u64Lo y) (u64Lo x),
      BitVec.add_comm (u64Hi y) (u64Hi x), BitVec.add_comm] at h
  exact h

private theorem sum10_right_chain (P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : BitVec 64) :
    let s8 := u64Lo P8 + u64Lo P9
    let s7 := u64Lo P7 + s8
    let s6 := u64Lo P6 + s7
    let s5 := u64Lo P5 + s6
    let s4 := u64Lo P4 + s5
    let s3 := u64Lo P3 + s4
    let s2 := u64Lo P2 + s3
    let s1 := u64Lo P1 + s2
    let s0 := u64Lo P0 + s1
    s0 = u64Lo (P0 + P1 + P2 + P3 + P4 + P5 + P6 + P7 + P8 + P9) ∧
    (u64Hi P0 + u64Hi P1 + u64Hi P2 + u64Hi P3 + u64Hi P4 +
     u64Hi P5 + u64Hi P6 + u64Hi P7 + u64Hi P8 + u64Hi P9 +
     (if s8.ult (u64Lo P9) then 1#32 else 0#32) +
     (if s7.ult s8 then 1#32 else 0#32) + (if s6.ult s7 then 1#32 else 0#32) +
     (if s5.ult s6 then 1#32 else 0#32) + (if s4.ult s5 then 1#32 else 0#32) +
     (if s3.ult s4 then 1#32 else 0#32) + (if s2.ult s3 then 1#32 else 0#32) +
     (if s1.ult s2 then 1#32 else 0#32) + (if s0.ult s1 then 1#32 else 0#32)) =
      u64Hi (P0 + P1 + P2 + P3 + P4 + P5 + P6 + P7 + P8 + P9) := by
  intro s8 s7 s6 s5 s4 s3 s2 s1 s0
  let Q8 := P8 + P9; let Q7 := P7 + Q8; let Q6 := P6 + Q7; let Q5 := P5 + Q6
  let Q4 := P4 + Q5; let Q3 := P3 + Q4; let Q2 := P2 + Q3; let Q1 := P1 + Q2; let Q0 := P0 + Q1
  have e8 : s8 = u64Lo Q8 := u64_add_lo_m2 P8 P9
  have e7 : s7 = u64Lo Q7 := by dsimp only [s7]; rw [e8]; exact u64_add_lo_m2 P7 Q8
  have e6 : s6 = u64Lo Q6 := by dsimp only [s6]; rw [e7]; exact u64_add_lo_m2 P6 Q7
  have e5 : s5 = u64Lo Q5 := by dsimp only [s5]; rw [e6]; exact u64_add_lo_m2 P5 Q6
  have e4 : s4 = u64Lo Q4 := by dsimp only [s4]; rw [e5]; exact u64_add_lo_m2 P4 Q5
  have e3 : s3 = u64Lo Q3 := by dsimp only [s3]; rw [e4]; exact u64_add_lo_m2 P3 Q4
  have e2 : s2 = u64Lo Q2 := by dsimp only [s2]; rw [e3]; exact u64_add_lo_m2 P2 Q3
  have e1 : s1 = u64Lo Q1 := by dsimp only [s1]; rw [e2]; exact u64_add_lo_m2 P1 Q2
  have e0 : s0 = u64Lo Q0 := by dsimp only [s0]; rw [e1]; exact u64_add_lo_m2 P0 Q1
  have hQ0 : Q0 = P0 + P1 + P2 + P3 + P4 + P5 + P6 + P7 + P8 + P9 := by
    dsimp only [Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8]; ac_rfl
  refine ⟨e0.trans (congrArg u64Lo hQ0), ?_⟩
  have h8 : u64Hi P8 + u64Hi P9 + (if s8.ult (u64Lo P9) then 1#32 else 0#32) = u64Hi Q8 :=
    u64_add_hi_r2 P8 P9
  have h7 : u64Hi P7 + u64Hi Q8 + (if s7.ult s8 then 1#32 else 0#32) = u64Hi Q7 := by
    dsimp only [s7]; simp only [e8]; exact u64_add_hi_r2 P7 Q8
  have h6 : u64Hi P6 + u64Hi Q7 + (if s6.ult s7 then 1#32 else 0#32) = u64Hi Q6 := by
    dsimp only [s6]; simp only [e7]; exact u64_add_hi_r2 P6 Q7
  have h5 : u64Hi P5 + u64Hi Q6 + (if s5.ult s6 then 1#32 else 0#32) = u64Hi Q5 := by
    dsimp only [s5]; simp only [e6]; exact u64_add_hi_r2 P5 Q6
  have h4 : u64Hi P4 + u64Hi Q5 + (if s4.ult s5 then 1#32 else 0#32) = u64Hi Q4 := by
    dsimp only [s4]; simp only [e5]; exact u64_add_hi_r2 P4 Q5
  have h3 : u64Hi P3 + u64Hi Q4 + (if s3.ult s4 then 1#32 else 0#32) = u64Hi Q3 := by
    dsimp only [s3]; simp only [e4]; exact u64_add_hi_r2 P3 Q4
  have h2 : u64Hi P2 + u64Hi Q3 + (if s2.ult s3 then 1#32 else 0#32) = u64Hi Q2 := by
    dsimp only [s2]; simp only [e3]; exact u64_add_hi_r2 P2 Q3
  have h1 : u64Hi P1 + u64Hi Q2 + (if s1.ult s2 then 1#32 else 0#32) = u64Hi Q1 := by
    dsimp only [s1]; simp only [e2]; exact u64_add_hi_r2 P1 Q2
  have h0 : u64Hi P0 + u64Hi Q1 + (if s0.ult s1 then 1#32 else 0#32) = u64Hi Q0 := by
    dsimp only [s0]; simp only [e1]; exact u64_add_hi_r2 P0 Q1
  rw [← hQ0, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]; ac_rfl

/-! ## 2. Phase 2 (`0x6000_fc78..0x6001_03b4`, 625 insns via `cryptoSymRunV2`) -/

private structure MulLimbs10 where
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  w8 : BitVec 32
  w9 : BitVec 32

private structure MulSaved13 where
  s11 : BitVec 32
  s10 : BitVec 32
  s9  : BitVec 32
  s8  : BitVec 32
  s7  : BitVec 32
  s6  : BitVec 32
  s5  : BitVec 32
  s4  : BitVec 32
  s3  : BitVec 32
  s2  : BitVec 32
  s1  : BitVec 32
  s0  : BitVec 32
  ra  : BitVec 32

private structure MulP2Ckpt where
  pc      : BitVec 32
  sp      : BitVec 32
  a0      : BitVec 32
  a1      : BitVec 32
  ra      : BitVec 32
  outLo   : MulLimbs10
  outHi   : MulLimbs10
  saved   : MulSaved13
  r0Base  : BitVec 32
  r0Sz    : Nat
  r0Depth : Nat
  r1      : CryptoRegionV2
  r2      : CryptoRegionV2
  r3      : CryptoRegionV2
  r4      : CryptoRegionV2
  r5      : CryptoRegionV2

private noncomputable def mulP2Limb0 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 9) + lo (f10 3) (f10 7)
  let s7 := lo (f10 5) (f10 5) + s8; let s6 := lo (f10 7) (f10 3) + s7
  let s5 := lo (f10 9) (f10 1) + s6; let s4 := lo (f10 0) (f10 0) + s5
  let s3 := lo (f10 2) (f10 8) + s4; let s2 := lo (f10 4) (f10 6) + s3
  let s1 := lo (f10 6) (f10 4) + s2; let s0 := lo (f10 8) (f10 2) + s1
  (s0,
   (((hi (f10 8) (f10 2) + (if (s1).ult (s2) then 1#32 else 0#32)) + (((hi (f10 4) (f10 6) + (if
   (s3).ult (s4) then 1#32 else 0#32)) + ((hi (f10 2) (f10 8) + (if (s4).ult (s5) then 1#32 else
   0#32)) + (((hi (f10 7) (f10 3) + ((((hi (f10 3) (f10 7) + hi (f10 1) (f10 9)) + hi (f10 5) (f10
   5)) + (if (s8).ult (lo (f10 3) (f10 7)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32 else
   0#32))) + (hi (f10 9) (f10 1) + (if (s6).ult (s7) then 1#32 else 0#32))) + (hi (f10 0) (f10 0) +
   (if (s5).ult (s6) then 1#32 else 0#32))))) + (hi (f10 6) (f10 4) + (if (s2).ult (s3) then 1#32
   else 0#32)))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb1 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 3) (f10 8) + lo (f10 5) (f10 6)
  let s7 := lo (f10 7) (f10 4) + s8; let s6 := lo (f10 9) (f10 2) + s7
  let s5 := lo (f10 0) (f10 1) + s6; let s4 := lo (f10 1) (f10 0) + s5
  let s3 := lo (f10 2) (f10 9) + s4; let s2 := lo (f10 4) (f10 7) + s3
  let s1 := lo (f10 6) (f10 5) + s2; let s0 := lo (f10 8) (f10 3) + s1
  (s0,
   (((hi (f10 8) (f10 3) + (if (s1).ult (s2) then 1#32 else 0#32)) + ((hi (f10 6) (f10 5) + (if
   (s2).ult (s3) then 1#32 else 0#32)) + (((((((((hi (f10 3) (f10 8) + hi (f10 5) (f10 6)) + hi (f10
   7) (f10 4)) + (if (s8).ult (lo (f10 5) (f10 6)) then 1#32 else 0#32)) + (if (s7).ult (s8) then
   1#32 else 0#32)) + hi (f10 9) (f10 2)) + (hi (f10 0) (f10 1) + (if (s6).ult (s7) then 1#32 else
   0#32))) + (hi (f10 1) (f10 0) + (if (s5).ult (s6) then 1#32 else 0#32))) + (hi (f10 2) (f10 9) +
   (if (s4).ult (s5) then 1#32 else 0#32))) + (hi (f10 4) (f10 7) + (if (s3).ult (s4) then 1#32 else
   0#32))))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb2 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 1) + lo (f10 3) (f10 9)
  let s7 := lo (f10 5) (f10 7) + s8; let s6 := lo (f10 7) (f10 5) + s7
  let s5 := lo (f10 0) (f10 2) + s6; let s4 := lo (f10 9) (f10 3) + s5
  let s3 := lo (f10 2) (f10 0) + s4; let s2 := lo (f10 4) (f10 8) + s3
  let s1 := lo (f10 6) (f10 6) + s2; let s0 := lo (f10 8) (f10 4) + s1
  (s0,
   ((((hi (f10 6) (f10 6) + (if (s2).ult (s3) then 1#32 else 0#32)) + ((hi (f10 4) (f10 8) + (if
   (s3).ult (s4) then 1#32 else 0#32)) + ((hi (f10 2) (f10 0) + (if (s4).ult (s5) then 1#32 else
   0#32)) + ((hi (f10 9) (f10 3) + (if (s5).ult (s6) then 1#32 else 0#32)) + ((hi (f10 0) (f10 2) +
   (if (s6).ult (s7) then 1#32 else 0#32)) + (hi (f10 7) (f10 5) + ((((hi (f10 3) (f10 9) + hi (f10
   1) (f10 1)) + hi (f10 5) (f10 7)) + (if (s8).ult (lo (f10 3) (f10 9)) then 1#32 else 0#32)) + (if
   (s7).ult (s8) then 1#32 else 0#32)))))))) + (hi (f10 8) (f10 4) + (if (s1).ult (s2) then 1#32
   else 0#32))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb3 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 2) + lo (f10 5) (f10 8)
  let s7 := lo (f10 7) (f10 6) + s8; let s6 := lo (f10 9) (f10 4) + s7
  let s5 := lo (f10 0) (f10 3) + s6; let s4 := lo (f10 3) (f10 0) + s5
  let s3 := lo (f10 2) (f10 1) + s4; let s2 := lo (f10 4) (f10 9) + s3
  let s1 := lo (f10 6) (f10 7) + s2; let s0 := lo (f10 8) (f10 5) + s1
  (s0,
   (((hi (f10 8) (f10 5) + (if (s1).ult (s2) then 1#32 else 0#32)) + ((hi (f10 6) (f10 7) + (if
   (s2).ult (s3) then 1#32 else 0#32)) + (((((hi (f10 0) (f10 3) + (if (s6).ult (s7) then 1#32 else
   0#32)) + ((((hi (f10 7) (f10 6) + (hi (f10 1) (f10 2) + hi (f10 5) (f10 8))) + (if (s8).ult (lo
   (f10 5) (f10 8)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32 else 0#32)) + hi (f10 9)
   (f10 4))) + (hi (f10 3) (f10 0) + (if (s5).ult (s6) then 1#32 else 0#32))) + (hi (f10 2) (f10 1)
   + (if (s4).ult (s5) then 1#32 else 0#32))) + (hi (f10 4) (f10 9) + (if (s3).ult (s4) then 1#32
   else 0#32))))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb4 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 3) + lo (f10 3) (f10 1)
  let s7 := lo (f10 5) (f10 9) + s8; let s6 := lo (f10 7) (f10 7) + s7
  let s5 := lo (f10 0) (f10 4) + s6; let s4 := lo (f10 9) (f10 5) + s5
  let s3 := lo (f10 2) (f10 2) + s4; let s2 := lo (f10 4) (f10 0) + s3
  let s1 := lo (f10 6) (f10 8) + s2; let s0 := lo (f10 8) (f10 6) + s1
  (s0,
   (((hi (f10 8) (f10 6) + (if (s1).ult (s2) then 1#32 else 0#32)) + ((((((hi (f10 0) (f10 4) + (if
   (s6).ult (s7) then 1#32 else 0#32)) + ((((hi (f10 5) (f10 9) + (hi (f10 3) (f10 1) + hi (f10 1)
   (f10 3))) + (if (s8).ult (lo (f10 3) (f10 1)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32
   else 0#32)) + hi (f10 7) (f10 7))) + (hi (f10 9) (f10 5) + (if (s5).ult (s6) then 1#32 else
   0#32))) + (hi (f10 2) (f10 2) + (if (s4).ult (s5) then 1#32 else 0#32))) + (hi (f10 4) (f10 0) +
   (if (s3).ult (s4) then 1#32 else 0#32))) + (hi (f10 6) (f10 8) + (if (s2).ult (s3) then 1#32 else
   0#32)))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb5 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 4) + lo (f10 3) (f10 2)
  let s7 := lo (f10 7) (f10 8) + s8; let s6 := lo (f10 9) (f10 6) + s7
  let s5 := lo (f10 0) (f10 5) + s6; let s4 := lo (f10 5) (f10 0) + s5
  let s3 := lo (f10 2) (f10 3) + s4; let s2 := lo (f10 4) (f10 1) + s3
  let s1 := lo (f10 6) (f10 9) + s2; let s0 := lo (f10 8) (f10 7) + s1
  (s0,
   (((((((hi (f10 5) (f10 0) + (if (s5).ult (s6) then 1#32 else 0#32)) + ((hi (f10 0) (f10 5) + (if
   (s6).ult (s7) then 1#32 else 0#32)) + ((((hi (f10 7) (f10 8) + (hi (f10 1) (f10 4) + hi (f10 3)
   (f10 2))) + (if (s8).ult (lo (f10 3) (f10 2)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32
   else 0#32)) + hi (f10 9) (f10 6)))) + (hi (f10 2) (f10 3) + (if (s4).ult (s5) then 1#32 else
   0#32))) + (hi (f10 4) (f10 1) + (if (s3).ult (s4) then 1#32 else 0#32))) + (hi (f10 6) (f10 9) +
   (if (s2).ult (s3) then 1#32 else 0#32))) + (hi (f10 8) (f10 7) + (if (s1).ult (s2) then 1#32 else
   0#32))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb6 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 5) + lo (f10 3) (f10 3)
  let s7 := lo (f10 5) (f10 1) + s8; let s6 := lo (f10 7) (f10 9) + s7
  let s5 := lo (f10 0) (f10 6) + s6; let s4 := lo (f10 9) (f10 7) + s5
  let s3 := lo (f10 2) (f10 4) + s4; let s2 := lo (f10 4) (f10 2) + s3
  let s1 := lo (f10 6) (f10 0) + s2; let s0 := lo (f10 8) (f10 8) + s1
  (s0,
   ((((hi (f10 6) (f10 0) + (if (s2).ult (s3) then 1#32 else 0#32)) + (((hi (f10 2) (f10 4) + (if
   (s4).ult (s5) then 1#32 else 0#32)) + ((hi (f10 9) (f10 7) + (if (s5).ult (s6) then 1#32 else
   0#32)) + ((hi (f10 7) (f10 9) + ((((hi (f10 3) (f10 3) + hi (f10 1) (f10 5)) + hi (f10 5) (f10
   1)) + (if (s8).ult (lo (f10 3) (f10 3)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32 else
   0#32))) + (hi (f10 0) (f10 6) + (if (s6).ult (s7) then 1#32 else 0#32))))) + (hi (f10 4) (f10 2)
   + (if (s3).ult (s4) then 1#32 else 0#32)))) + (hi (f10 8) (f10 8) + (if (s1).ult (s2) then 1#32
   else 0#32))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb7 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 6) + lo (f10 3) (f10 4)
  let s7 := lo (f10 5) (f10 2) + s8; let s6 := lo (f10 9) (f10 8) + s7
  let s5 := lo (f10 0) (f10 7) + s6; let s4 := lo (f10 7) (f10 0) + s5
  let s3 := lo (f10 2) (f10 5) + s4; let s2 := lo (f10 4) (f10 3) + s3
  let s1 := lo (f10 6) (f10 1) + s2; let s0 := lo (f10 8) (f10 9) + s1
  (s0,
   (((hi (f10 8) (f10 9) + (if (s1).ult (s2) then 1#32 else 0#32)) + (((((hi (f10 7) (f10 0) + (if
   (s5).ult (s6) then 1#32 else 0#32)) + ((hi (f10 0) (f10 7) + (if (s6).ult (s7) then 1#32 else
   0#32)) + (((((hi (f10 3) (f10 4) + hi (f10 1) (f10 6)) + hi (f10 5) (f10 2)) + (if (s8).ult (lo
   (f10 3) (f10 4)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32 else 0#32)) + hi (f10 9)
   (f10 8)))) + (hi (f10 2) (f10 5) + (if (s4).ult (s5) then 1#32 else 0#32))) + ((if (s3).ult (s4)
   then 1#32 else 0#32) + hi (f10 4) (f10 3))) + (hi (f10 6) (f10 1) + (if (s2).ult (s3) then 1#32
   else 0#32)))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb8 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 7) + lo (f10 3) (f10 5)
  let s7 := lo (f10 5) (f10 3) + s8; let s6 := lo (f10 7) (f10 1) + s7
  let s5 := lo (f10 0) (f10 8) + s6; let s4 := lo (f10 9) (f10 9) + s5
  let s3 := lo (f10 2) (f10 6) + s4; let s2 := lo (f10 4) (f10 4) + s3
  let s1 := lo (f10 6) (f10 2) + s2; let s0 := lo (f10 8) (f10 0) + s1
  (s0,
   ((if (s0).ult (s1) then 1#32 else 0#32) + (((hi (f10 6) (f10 2) + (if (s2).ult (s3) then 1#32
   else 0#32)) + (((hi (f10 2) (f10 6) + (if (s4).ult (s5) then 1#32 else 0#32)) + (((hi (f10 0)
   (f10 8) + (if (s6).ult (s7) then 1#32 else 0#32)) + (((((hi (f10 3) (f10 5) + hi (f10 1) (f10 7))
   + hi (f10 5) (f10 3)) + (if (s8).ult (lo (f10 3) (f10 5)) then 1#32 else 0#32)) + (if (s7).ult
   (s8) then 1#32 else 0#32)) + hi (f10 7) (f10 1))) + (hi (f10 9) (f10 9) + (if (s5).ult (s6) then
   1#32 else 0#32)))) + (hi (f10 4) (f10 4) + (if (s3).ult (s4) then 1#32 else 0#32)))) + ((if
   (s1).ult (s2) then 1#32 else 0#32) + hi (f10 8) (f10 0)))))

private noncomputable def mulP2Limb9 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 8) + lo (f10 3) (f10 6)
  let s7 := lo (f10 5) (f10 4) + s8; let s6 := lo (f10 7) (f10 2) + s7
  let s5 := lo (f10 0) (f10 9) + s6; let s4 := lo (f10 9) (f10 0) + s5
  let s3 := lo (f10 2) (f10 7) + s4; let s2 := lo (f10 4) (f10 5) + s3
  let s1 := lo (f10 6) (f10 3) + s2; let s0 := lo (f10 8) (f10 1) + s1
  (s0,
   (((hi (f10 8) (f10 1) + (if (s1).ult (s2) then 1#32 else 0#32)) + ((hi (f10 6) (f10 3) + (if
   (s2).ult (s3) then 1#32 else 0#32)) + ((hi (f10 4) (f10 5) + (if (s3).ult (s4) then 1#32 else
   0#32)) + ((hi (f10 2) (f10 7) + (if (s4).ult (s5) then 1#32 else 0#32)) + ((hi (f10 9) (f10 0) +
   (if (s5).ult (s6) then 1#32 else 0#32)) + ((hi (f10 7) (f10 2) + ((((hi (f10 1) (f10 8) + hi (f10
   3) (f10 6)) + hi (f10 5) (f10 4)) + (if (s8).ult (lo (f10 3) (f10 6)) then 1#32 else 0#32)) + (if
   (s7).ult (s8) then 1#32 else 0#32))) + (hi (f10 0) (f10 9) + (if (s6).ult (s7) then 1#32 else
   0#32)))))))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private theorem mulP2Limb0_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + (((h2 + c3) + ((h3 + c4) + (((h6 + ((((h9 + h8) + h7) + c8) + c7)) + (h5 + c6)) +
    (h4 + c5)))) + (h1 + c2))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb0_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb0 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 0)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 0)) := by
  dsimp only [mulP2Limb0, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 2)) (P (f10 6) (f10 4)) (P (f10 4) (f10 6)) (P (f10 2) (f10 8))
    (P (f10 0) (f10 0)) (P (f10 9) (f10 1)) (P (f10 7) (f10 3)) (P (f10 5) (f10 5))
    (P (f10 1) (f10 9)) (P (f10 3) (f10 7))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 2)) + (P (f10 6) (f10 4)) + (P (f10 4) (f10 6)) +
      (P (f10 2) (f10 8)) + (P (f10 0) (f10 0)) + (P (f10 9) (f10 1)) + (P (f10 7) (f10 3)) +
      (P (f10 5) (f10 5)) + (P (f10 1) (f10 9)) + (P (f10 3) (f10 7)) =
      (P (f10 0) (f10 0)) + (P (f10 1) (f10 9)) + (P (f10 2) (f10 8)) + (P (f10 3) (f10 7)) +
      (P (f10 4) (f10 6)) + (P (f10 5) (f10 5)) + (P (f10 6) (f10 4)) + (P (f10 7) (f10 3)) +
      (P (f10 8) (f10 2)) + (P (f10 9) (f10 1)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb0_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb1_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + ((h1 + c2) + (((((((((h8 + h9) + h7) + c8) + c7) + h6) + (h5 + c6)) + (h4 + c5)) +
    (h3 + c4)) + (h2 + c3)))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb1_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb1 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 1)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 1)) := by
  dsimp only [mulP2Limb1, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 3)) (P (f10 6) (f10 5)) (P (f10 4) (f10 7)) (P (f10 2) (f10 9))
    (P (f10 1) (f10 0)) (P (f10 0) (f10 1)) (P (f10 9) (f10 2)) (P (f10 7) (f10 4))
    (P (f10 3) (f10 8)) (P (f10 5) (f10 6))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 3)) + (P (f10 6) (f10 5)) + (P (f10 4) (f10 7)) +
      (P (f10 2) (f10 9)) + (P (f10 1) (f10 0)) + (P (f10 0) (f10 1)) + (P (f10 9) (f10 2)) +
      (P (f10 7) (f10 4)) + (P (f10 3) (f10 8)) + (P (f10 5) (f10 6)) =
      (P (f10 0) (f10 1)) + (P (f10 1) (f10 0)) + (P (f10 2) (f10 9)) + (P (f10 3) (f10 8)) +
      (P (f10 4) (f10 7)) + (P (f10 5) (f10 6)) + (P (f10 6) (f10 5)) + (P (f10 7) (f10 4)) +
      (P (f10 8) (f10 3)) + (P (f10 9) (f10 2)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb1_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb2_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    ((((h1 + c2) + ((h2 + c3) + ((h3 + c4) + ((h4 + c5) + ((h5 + c6) + (h6 + ((((h9 + h8) + h7) +
    c8) + c7))))))) + (h0 + c1)) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb2_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb2 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 2)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 2)) := by
  dsimp only [mulP2Limb2, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 4)) (P (f10 6) (f10 6)) (P (f10 4) (f10 8)) (P (f10 2) (f10 0))
    (P (f10 9) (f10 3)) (P (f10 0) (f10 2)) (P (f10 7) (f10 5)) (P (f10 5) (f10 7))
    (P (f10 1) (f10 1)) (P (f10 3) (f10 9))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 4)) + (P (f10 6) (f10 6)) + (P (f10 4) (f10 8)) +
      (P (f10 2) (f10 0)) + (P (f10 9) (f10 3)) + (P (f10 0) (f10 2)) + (P (f10 7) (f10 5)) +
      (P (f10 5) (f10 7)) + (P (f10 1) (f10 1)) + (P (f10 3) (f10 9)) =
      (P (f10 0) (f10 2)) + (P (f10 1) (f10 1)) + (P (f10 2) (f10 0)) + (P (f10 3) (f10 9)) +
      (P (f10 4) (f10 8)) + (P (f10 5) (f10 7)) + (P (f10 6) (f10 6)) + (P (f10 7) (f10 5)) +
      (P (f10 8) (f10 4)) + (P (f10 9) (f10 3)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb2_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb3_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + ((h1 + c2) + (((((h5 + c6) + ((((h7 + (h8 + h9)) + c8) + c7) + h6)) + (h4 + c5)) +
    (h3 + c4)) + (h2 + c3)))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb3_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb3 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 3)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 3)) := by
  dsimp only [mulP2Limb3, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 5)) (P (f10 6) (f10 7)) (P (f10 4) (f10 9)) (P (f10 2) (f10 1))
    (P (f10 3) (f10 0)) (P (f10 0) (f10 3)) (P (f10 9) (f10 4)) (P (f10 7) (f10 6))
    (P (f10 1) (f10 2)) (P (f10 5) (f10 8))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 5)) + (P (f10 6) (f10 7)) + (P (f10 4) (f10 9)) +
      (P (f10 2) (f10 1)) + (P (f10 3) (f10 0)) + (P (f10 0) (f10 3)) + (P (f10 9) (f10 4)) +
      (P (f10 7) (f10 6)) + (P (f10 1) (f10 2)) + (P (f10 5) (f10 8)) =
      (P (f10 0) (f10 3)) + (P (f10 1) (f10 2)) + (P (f10 2) (f10 1)) + (P (f10 3) (f10 0)) +
      (P (f10 4) (f10 9)) + (P (f10 5) (f10 8)) + (P (f10 6) (f10 7)) + (P (f10 7) (f10 6)) +
      (P (f10 8) (f10 5)) + (P (f10 9) (f10 4)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb3_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb4_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + ((((((h5 + c6) + ((((h7 + (h9 + h8)) + c8) + c7) + h6)) + (h4 + c5)) + (h3 + c4))
    + (h2 + c3)) + (h1 + c2))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb4_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb4 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 4)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 4)) := by
  dsimp only [mulP2Limb4, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 6)) (P (f10 6) (f10 8)) (P (f10 4) (f10 0)) (P (f10 2) (f10 2))
    (P (f10 9) (f10 5)) (P (f10 0) (f10 4)) (P (f10 7) (f10 7)) (P (f10 5) (f10 9))
    (P (f10 1) (f10 3)) (P (f10 3) (f10 1))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 6)) + (P (f10 6) (f10 8)) + (P (f10 4) (f10 0)) +
      (P (f10 2) (f10 2)) + (P (f10 9) (f10 5)) + (P (f10 0) (f10 4)) + (P (f10 7) (f10 7)) +
      (P (f10 5) (f10 9)) + (P (f10 1) (f10 3)) + (P (f10 3) (f10 1)) =
      (P (f10 0) (f10 4)) + (P (f10 1) (f10 3)) + (P (f10 2) (f10 2)) + (P (f10 3) (f10 1)) +
      (P (f10 4) (f10 0)) + (P (f10 5) (f10 9)) + (P (f10 6) (f10 8)) + (P (f10 7) (f10 7)) +
      (P (f10 8) (f10 6)) + (P (f10 9) (f10 5)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb4_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb5_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((((((h4 + c5) + ((h5 + c6) + ((((h7 + (h8 + h9)) + c8) + c7) + h6))) + (h3 + c4)) + (h2 + c3))
    + (h1 + c2)) + (h0 + c1)) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb5_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb5 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 5)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 5)) := by
  dsimp only [mulP2Limb5, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 7)) (P (f10 6) (f10 9)) (P (f10 4) (f10 1)) (P (f10 2) (f10 3))
    (P (f10 5) (f10 0)) (P (f10 0) (f10 5)) (P (f10 9) (f10 6)) (P (f10 7) (f10 8))
    (P (f10 1) (f10 4)) (P (f10 3) (f10 2))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 7)) + (P (f10 6) (f10 9)) + (P (f10 4) (f10 1)) +
      (P (f10 2) (f10 3)) + (P (f10 5) (f10 0)) + (P (f10 0) (f10 5)) + (P (f10 9) (f10 6)) +
      (P (f10 7) (f10 8)) + (P (f10 1) (f10 4)) + (P (f10 3) (f10 2)) =
      (P (f10 0) (f10 5)) + (P (f10 1) (f10 4)) + (P (f10 2) (f10 3)) + (P (f10 3) (f10 2)) +
      (P (f10 4) (f10 1)) + (P (f10 5) (f10 0)) + (P (f10 6) (f10 9)) + (P (f10 7) (f10 8)) +
      (P (f10 8) (f10 7)) + (P (f10 9) (f10 6)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb5_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb6_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    ((((h1 + c2) + (((h3 + c4) + ((h4 + c5) + ((h6 + ((((h9 + h8) + h7) + c8) + c7)) + (h5 + c6))))
    + (h2 + c3))) + (h0 + c1)) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb6_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb6 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 6)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 6)) := by
  dsimp only [mulP2Limb6, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 8)) (P (f10 6) (f10 0)) (P (f10 4) (f10 2)) (P (f10 2) (f10 4))
    (P (f10 9) (f10 7)) (P (f10 0) (f10 6)) (P (f10 7) (f10 9)) (P (f10 5) (f10 1))
    (P (f10 1) (f10 5)) (P (f10 3) (f10 3))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 8)) + (P (f10 6) (f10 0)) + (P (f10 4) (f10 2)) +
      (P (f10 2) (f10 4)) + (P (f10 9) (f10 7)) + (P (f10 0) (f10 6)) + (P (f10 7) (f10 9)) +
      (P (f10 5) (f10 1)) + (P (f10 1) (f10 5)) + (P (f10 3) (f10 3)) =
      (P (f10 0) (f10 6)) + (P (f10 1) (f10 5)) + (P (f10 2) (f10 4)) + (P (f10 3) (f10 3)) +
      (P (f10 4) (f10 2)) + (P (f10 5) (f10 1)) + (P (f10 6) (f10 0)) + (P (f10 7) (f10 9)) +
      (P (f10 8) (f10 8)) + (P (f10 9) (f10 7)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb6_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb7_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + (((((h4 + c5) + ((h5 + c6) + (((((h9 + h8) + h7) + c8) + c7) + h6))) + (h3 + c4))
    + (c3 + h2)) + (h1 + c2))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb7_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb7 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 7)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 7)) := by
  dsimp only [mulP2Limb7, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 9)) (P (f10 6) (f10 1)) (P (f10 4) (f10 3)) (P (f10 2) (f10 5))
    (P (f10 7) (f10 0)) (P (f10 0) (f10 7)) (P (f10 9) (f10 8)) (P (f10 5) (f10 2))
    (P (f10 1) (f10 6)) (P (f10 3) (f10 4))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 9)) + (P (f10 6) (f10 1)) + (P (f10 4) (f10 3)) +
      (P (f10 2) (f10 5)) + (P (f10 7) (f10 0)) + (P (f10 0) (f10 7)) + (P (f10 9) (f10 8)) +
      (P (f10 5) (f10 2)) + (P (f10 1) (f10 6)) + (P (f10 3) (f10 4)) =
      (P (f10 0) (f10 7)) + (P (f10 1) (f10 6)) + (P (f10 2) (f10 5)) + (P (f10 3) (f10 4)) +
      (P (f10 4) (f10 3)) + (P (f10 5) (f10 2)) + (P (f10 6) (f10 1)) + (P (f10 7) (f10 0)) +
      (P (f10 8) (f10 9)) + (P (f10 9) (f10 8)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb7_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb8_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (c0 + (((h1 + c2) + (((h3 + c4) + (((h5 + c6) + (((((h9 + h8) + h7) + c8) + c7) + h6)) + (h4 +
    c5))) + (h2 + c3))) + (c1 + h0))) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb8_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb8 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 8)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 8)) := by
  dsimp only [mulP2Limb8, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 0)) (P (f10 6) (f10 2)) (P (f10 4) (f10 4)) (P (f10 2) (f10 6))
    (P (f10 9) (f10 9)) (P (f10 0) (f10 8)) (P (f10 7) (f10 1)) (P (f10 5) (f10 3))
    (P (f10 1) (f10 7)) (P (f10 3) (f10 5))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 0)) + (P (f10 6) (f10 2)) + (P (f10 4) (f10 4)) +
      (P (f10 2) (f10 6)) + (P (f10 9) (f10 9)) + (P (f10 0) (f10 8)) + (P (f10 7) (f10 1)) +
      (P (f10 5) (f10 3)) + (P (f10 1) (f10 7)) + (P (f10 3) (f10 5)) =
      (P (f10 0) (f10 8)) + (P (f10 1) (f10 7)) + (P (f10 2) (f10 6)) + (P (f10 3) (f10 5)) +
      (P (f10 4) (f10 4)) + (P (f10 5) (f10 3)) + (P (f10 6) (f10 2)) + (P (f10 7) (f10 1)) +
      (P (f10 8) (f10 0)) + (P (f10 9) (f10 9)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb8_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb9_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + ((h1 + c2) + ((h2 + c3) + ((h3 + c4) + ((h4 + c5) + ((h6 + ((((h8 + h9) + h7) +
    c8) + c7)) + (h5 + c6))))))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb9_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb9 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 9)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 9)) := by
  dsimp only [mulP2Limb9, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 1)) (P (f10 6) (f10 3)) (P (f10 4) (f10 5)) (P (f10 2) (f10 7))
    (P (f10 9) (f10 0)) (P (f10 0) (f10 9)) (P (f10 7) (f10 2)) (P (f10 5) (f10 4))
    (P (f10 1) (f10 8)) (P (f10 3) (f10 6))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 1)) + (P (f10 6) (f10 3)) + (P (f10 4) (f10 5)) +
      (P (f10 2) (f10 7)) + (P (f10 9) (f10 0)) + (P (f10 0) (f10 9)) + (P (f10 7) (f10 2)) +
      (P (f10 5) (f10 4)) + (P (f10 1) (f10 8)) + (P (f10 3) (f10 6)) =
      (P (f10 0) (f10 9)) + (P (f10 1) (f10 8)) + (P (f10 2) (f10 7)) + (P (f10 3) (f10 6)) +
      (P (f10 4) (f10 5)) + (P (f10 5) (f10 4)) + (P (f10 6) (f10 3)) + (P (f10 7) (f10 2)) +
      (P (f10 8) (f10 1)) + (P (f10 9) (f10 0)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb9_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private noncomputable def mulP2Summary (cs : CryptoSymStateV2) : MulP2Ckpt :=
  let g : Nat → BitVec 32 := match cs.mem.r0 with
    | .wordTree _ d _ t => t.get d
    | _ => fun _ => 0#32
  { pc := cs.pc,
    sp := (cs.regs.get .sp).eval,
    a0 := (cs.regs.get .a0).eval,
    a1 := (cs.regs.get .a1).eval,
    ra := (cs.regs.get .ra).eval,
    outLo := { w0 := g 182, w1 := g 184, w2 := g 186, w3 := g 188, w4 := g 190,
               w5 := g 192, w6 := g 194, w7 := g 196, w8 := g 198, w9 := g 200 },
    outHi := { w0 := g 183, w1 := g 185, w2 := g 187, w3 := g 189, w4 := g 191,
               w5 := g 193, w6 := g 195, w7 := g 197, w8 := g 199, w9 := g 201 },
    saved := { s11 := g 203, s10 := g 204, s9 := g 205, s8 := g 206, s7 := g 207, s6 := g 208,
               s5 := g 209, s4 := g 210, s3 := g 211, s2 := g 212, s1 := g 213, s0 := g 214,
               ra := g 215 },
    r0Base := cs.mem.r0.base,
    r0Sz := cs.mem.r0.size,
    r0Depth := match cs.mem.r0 with | .wordTree _ d _ _ => d | _ => 0,
    r1 := cs.mem.r1, r2 := cs.mem.r2, r3 := cs.mem.r3, r4 := cs.mem.r4, r5 := cs.mem.r5 }

private noncomputable def mulP2Exp (mulSp pOut ra : BitVec 32) (rf : RegFile 32)
    (lo hi : Fin 10 → Fin 10 → BitVec 32) : MulP2Ckpt :=
  let l0 := mulP2Limb0 lo hi; let l1 := mulP2Limb1 lo hi; let l2 := mulP2Limb2 lo hi
  let l3 := mulP2Limb3 lo hi; let l4 := mulP2Limb4 lo hi; let l5 := mulP2Limb5 lo hi
  let l6 := mulP2Limb6 lo hi; let l7 := mulP2Limb7 lo hi; let l8 := mulP2Limb8 lo hi
  let l9 := mulP2Limb9 lo hi
  { pc := 0x6000_f326#32,
    sp := mulSp + 0#32,
    a0 := pOut,
    a1 := mulSp + (0#32 + 728#32),
    ra := 0x6001_03b4#32,
    outLo := { w0 := l0.1, w1 := l1.1, w2 := l2.1, w3 := l3.1, w4 := l4.1,
               w5 := l5.1, w6 := l6.1, w7 := l7.1, w8 := l8.1, w9 := l9.1 },
    outHi := { w0 := l0.2, w1 := l1.2, w2 := l2.2, w3 := l3.2, w4 := l4.2,
               w5 := l5.2, w6 := l6.2, w7 := l7.2, w8 := l8.2, w9 := l9.2 },
    saved := { s11 := rf.X27, s10 := rf.X26, s9 := rf.X25, s8 := rf.X24, s7 := rf.X23,
               s6 := rf.X22, s5 := rf.X21, s4 := rf.X20, s3 := rf.X19, s2 := rf.X18,
               s1 := rf.X9, s0 := rf.X8, ra := ra },
    r0Base := mulSp, r0Sz := 864, r0Depth := 4,
    r1 := .empty, r2 := .empty, r3 := .empty, r4 := .empty, r5 := .empty }

private theorem fe2625_mul_phase2_correct (env : MmioEnv 32) (st437 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp pOut ra : BitVec 32) (stackW : Nat → BitVec 32)
    (rf : RegFile 32) (a b : Fin 10 → BitVec 32)
    (hM437 :
      let lo : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Lo (fe2625MulProd a b i j)
      let hi : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Hi (fe2625MulProd a b i j)
      (CryptoSymStateV2.mk 0x6000_fc78#32
        (mkCryptoRegsV2 st437.mach.data.regs (mulRegsOvs437 mulSp lo hi))
        (CryptoMemV2.mk
          (.wordTree mulSp 4 216 (mulTree437 stackW pOut ra rf lo hi))
          .empty .empty .empty .empty .empty)).Matches frame st437) :
    ∃ (st1062 : MmioState 32) (sw : Nat → BitVec 32),
      Boot0Steps env 625 st437 st1062 ∧ st1062.mmioLog = st437.mmioLog ∧
      st1062.mach.pc = pc64 0x6000_f326#32 ∧
      st1062.mach.data.regs.get .sp = mulSp ∧
      st1062.mach.data.regs.get .a0 = pOut ∧
      st1062.mach.data.regs.get .a1 = mulSp + 728#32 ∧
      st1062.mach.data.regs.get .ra = 0x6001_03b4#32 ∧
      (CryptoRegionV2.word mulSp 216 sw).Valid ∧
      (st1062.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame) ∧
      (∀ k : Fin 10, sw (182 + 2 * k.val) = u64Lo (dalekMulRawSpec a b k)) ∧
      (∀ k : Fin 10, sw (182 + 2 * k.val + 1) = u64Hi (dalekMulRawSpec a b k)) ∧
      sw 203 = rf.X27 ∧ sw 204 = rf.X26 ∧ sw 205 = rf.X25 ∧ sw 206 = rf.X24 ∧
      sw 207 = rf.X23 ∧ sw 208 = rf.X22 ∧ sw 209 = rf.X21 ∧ sw 210 = rf.X20 ∧
      sw 211 = rf.X19 ∧ sw 212 = rf.X18 ∧ sw 213 = rf.X9 ∧ sw 214 = rf.X8 ∧ sw 215 = ra := by
  let lo : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Lo (fe2625MulProd a b i j)
  let hi : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Hi (fe2625MulProd a b i j)
  have hRun : (cryptoSymRunV2 625
      ⟨0x6000_fc78#32, mkCryptoRegsV2 st437.mach.data.regs (mulRegsOvs437 mulSp lo hi),
       CryptoMemV2.mk (.wordTree mulSp 4 216 (mulTree437 stackW pOut ra rf lo hi))
         .empty .empty .empty .empty .empty⟩).map mulP2Summary =
      some (mulP2Exp mulSp pOut ra rf lo hi) := rfl
  obtain ⟨cs7, st7, hB7, hL7, ⟨hPc7, hAg7, hMem7⟩, hEq⟩ :=
    cryptoSymRunV2_checkpoint env 625 _ frame st437 mulP2Summary _ hM437 hRun
  rcases hMem7 with ⟨hR0V, _, _, _, _, _, hSep7⟩
  have hR1 : cs7.mem.r1 = .empty := congrArg MulP2Ckpt.r1 hEq
  have hR2 : cs7.mem.r2 = .empty := congrArg MulP2Ckpt.r2 hEq
  have hR3 : cs7.mem.r3 = .empty := congrArg MulP2Ckpt.r3 hEq
  have hR4 : cs7.mem.r4 = .empty := congrArg MulP2Ckpt.r4 hEq
  have hR5 : cs7.mem.r5 = .empty := congrArg MulP2Ckpt.r5 hEq
  have hR0B : cs7.mem.r0.base = mulSp := congrArg MulP2Ckpt.r0Base hEq
  have hR0S : cs7.mem.r0.size = 864 := congrArg MulP2Ckpt.r0Sz hEq
  have hR0D : (match cs7.mem.r0 with | .wordTree _ d _ _ => d | _ => 0) = 4 :=
    congrArg MulP2Ckpt.r0Depth hEq
  cases hR0 : cs7.mem.r0 with
  | empty | word _ _ _ | byte _ _ _ | rodata _ _ => rw [hR0] at hR0D; cases hR0D
  | wordTree b0 d0 n0 t0 =>
    rw [hR0] at hR0B hR0S hR0D hR0V
    dsimp only [CryptoRegionV2.base, CryptoRegionV2.size] at hR0B hR0S hR0D
    subst b0; subst d0
    have hn0 : n0 = 216 := by omega
    subst n0
    let sw : Nat → BitVec 32 := t0.get 4
    have hG : (match cs7.mem.r0 with | .wordTree _ d _ t => t.get d | _ => fun _ => 0#32) = sw := by
      rw [hR0]
    have hSepW : st7.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame := by
      unfold CryptoMemV2.asSep at hSep7
      rw [hR0, hR1, hR2, hR3, hR4, hR5] at hSep7
      unfold CryptoRegionV2.asSep at hSep7
      simp only [Std.ExtHashMap.sep_emp] at hSep7
      exact hSep7
    have c0 := mulP2Limb0_eq a b; have c1 := mulP2Limb1_eq a b; have c2 := mulP2Limb2_eq a b
    have c3 := mulP2Limb3_eq a b; have c4 := mulP2Limb4_eq a b; have c5 := mulP2Limb5_eq a b
    have c6 := mulP2Limb6_eq a b; have c7 := mulP2Limb7_eq a b; have c8 := mulP2Limb8_eq a b
    have c9 := mulP2Limb9_eq a b
    have hSw : ∀ idx,
        (match cs7.mem.r0 with | .wordTree _ d _ t => t.get d | _ => fun _ => 0#32) idx =
        sw idx := fun idx => congrFun hG idx
    refine ⟨st7, sw, hB7, hL7,
      hPc7.trans (congrArg pc64 (congrArg MulP2Ckpt.pc hEq)),
      ((hAg7 .sp).1.trans (congrArg MulP2Ckpt.sp hEq)).trans (BitVec.add_zero mulSp),
      (hAg7 .a0).1.trans (congrArg MulP2Ckpt.a0 hEq),
      ((hAg7 .a1).1.trans (congrArg MulP2Ckpt.a1 hEq)).trans
        (by dsimp only [mulP2Exp]; rw [BitVec.zero_add]),
      (hAg7 .ra).1.trans (congrArg MulP2Ckpt.ra hEq),
      ⟨hR0V.1, hR0V.2.1⟩, hSepW, ?_, ?_,
      (hSw 203).symm.trans (congrArg (fun x => x.saved.s11) hEq),
      (hSw 204).symm.trans (congrArg (fun x => x.saved.s10) hEq),
      (hSw 205).symm.trans (congrArg (fun x => x.saved.s9) hEq),
      (hSw 206).symm.trans (congrArg (fun x => x.saved.s8) hEq),
      (hSw 207).symm.trans (congrArg (fun x => x.saved.s7) hEq),
      (hSw 208).symm.trans (congrArg (fun x => x.saved.s6) hEq),
      (hSw 209).symm.trans (congrArg (fun x => x.saved.s5) hEq),
      (hSw 210).symm.trans (congrArg (fun x => x.saved.s4) hEq),
      (hSw 211).symm.trans (congrArg (fun x => x.saved.s3) hEq),
      (hSw 212).symm.trans (congrArg (fun x => x.saved.s2) hEq),
      (hSw 213).symm.trans (congrArg (fun x => x.saved.s1) hEq),
      (hSw 214).symm.trans (congrArg (fun x => x.saved.s0) hEq),
      (hSw 215).symm.trans (congrArg (fun x => x.saved.ra) hEq)⟩
    · intro ⟨kv, hkv⟩
      match kv with
      | 0 => exact ((hSw 182).symm.trans (congrArg (fun x => x.outLo.w0) hEq)).trans c0.1
      | 1 => exact ((hSw 184).symm.trans (congrArg (fun x => x.outLo.w1) hEq)).trans c1.1
      | 2 => exact ((hSw 186).symm.trans (congrArg (fun x => x.outLo.w2) hEq)).trans c2.1
      | 3 => exact ((hSw 188).symm.trans (congrArg (fun x => x.outLo.w3) hEq)).trans c3.1
      | 4 => exact ((hSw 190).symm.trans (congrArg (fun x => x.outLo.w4) hEq)).trans c4.1
      | 5 => exact ((hSw 192).symm.trans (congrArg (fun x => x.outLo.w5) hEq)).trans c5.1
      | 6 => exact ((hSw 194).symm.trans (congrArg (fun x => x.outLo.w6) hEq)).trans c6.1
      | 7 => exact ((hSw 196).symm.trans (congrArg (fun x => x.outLo.w7) hEq)).trans c7.1
      | 8 => exact ((hSw 198).symm.trans (congrArg (fun x => x.outLo.w8) hEq)).trans c8.1
      | 9 => exact ((hSw 200).symm.trans (congrArg (fun x => x.outLo.w9) hEq)).trans c9.1
    · intro ⟨kv, hkv⟩
      match kv with
      | 0 => exact ((hSw 183).symm.trans (congrArg (fun x => x.outHi.w0) hEq)).trans c0.2
      | 1 => exact ((hSw 185).symm.trans (congrArg (fun x => x.outHi.w1) hEq)).trans c1.2
      | 2 => exact ((hSw 187).symm.trans (congrArg (fun x => x.outHi.w2) hEq)).trans c2.2
      | 3 => exact ((hSw 189).symm.trans (congrArg (fun x => x.outHi.w3) hEq)).trans c3.2
      | 4 => exact ((hSw 191).symm.trans (congrArg (fun x => x.outHi.w4) hEq)).trans c4.2
      | 5 => exact ((hSw 193).symm.trans (congrArg (fun x => x.outHi.w5) hEq)).trans c5.2
      | 6 => exact ((hSw 195).symm.trans (congrArg (fun x => x.outHi.w6) hEq)).trans c6.2
      | 7 => exact ((hSw 197).symm.trans (congrArg (fun x => x.outHi.w7) hEq)).trans c7.2
      | 8 => exact ((hSw 199).symm.trans (congrArg (fun x => x.outHi.w8) hEq)).trans c8.2
      | 9 => exact ((hSw 201).symm.trans (congrArg (fun x => x.outHi.w9) hEq)).trans c9.2

/-! ## 3. Shared `fe2625_reduce` (`0x6000_f326`, 178 insns) & 15-Insn Epilogue -/

private theorem fe2625_reduce_exact_v2 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
    (stackW outInit inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hPc : st.mach.pc = pc64 0x6000_f326#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 8 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pIn 20 inW).Valid)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 20 inW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 178 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pIn 20 inW').asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW i.val = dalekReduceSpec63 L i) := by
  obtain ⟨st', sw', ow', iw', hB, hL, hPc', hSp', _, hM1, hSpec⟩ :=
    bao1xBoot0_fe2625_reduce_raw env st frame spBase pOut pIn stackW outInit inW L ra
      hPc hSp hA0 hA1 hRa hRaAl hInLo hInHi
      (cryptoMemV2_eq_v1_word3.mpr (cryptoMemV2_mk3_matches hV0 hV1 hV2 hMem))
  exact ⟨st', sw', ow', iw', hB, hL, hPc', hSp',
    (cryptoMemV2_mk3_unmatch (cryptoMemV2_eq_v1_word3.mp hM1)).2.2.2, hSpec⟩

private theorem boot0_mul_ret :
    boot0FetchDecode 0x6001_03ec#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private structure MulEpilCkpt where
  pc  : BitVec 32
  sp  : BitVec 32
  cal : MulSaved13
  mem : CryptoMemV2

private theorem fe2625_mul_epilogue (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp ra : BitVec 32) (sw : Nat → BitVec 32) (rf : RegFile 32)
    (hPc : st.mach.pc = pc64 0x6001_03b4#32)
    (hSp : st.mach.data.regs.get .sp = mulSp)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word mulSp 216 sw).Valid)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame)
    (h203 : sw 203 = rf.X27) (h204 : sw 204 = rf.X26) (h205 : sw 205 = rf.X25)
    (h206 : sw 206 = rf.X24) (h207 : sw 207 = rf.X23) (h208 : sw 208 = rf.X22)
    (h209 : sw 209 = rf.X21) (h210 : sw 210 = rf.X20) (h211 : sw 211 = rf.X19)
    (h212 : sw 212 = rf.X18) (h213 : sw 213 = rf.X9) (h214 : sw 214 = rf.X8)
    (h215 : sw 215 = ra) :
    ∃ st', Boot0Steps env 15 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = mulSp + 864#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = rf.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame) := by
  let m0 : CryptoMemV2 := ⟨.word mulSp 216 sw, .empty, .empty, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 st.mach.data.regs [(.sp, .ptr 0 mulSp 0#32)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
  let summary (s : CryptoSymStateV2) : MulEpilCkpt :=
    { pc := s.pc, sp := (s.regs.get .sp).eval,
      cal := { s11 := (s.regs.get .s11).eval, s10 := (s.regs.get .s10).eval,
               s9 := (s.regs.get .s9).eval, s8 := (s.regs.get .s8).eval,
               s7 := (s.regs.get .s7).eval, s6 := (s.regs.get .s6).eval,
               s5 := (s.regs.get .s5).eval, s4 := (s.regs.get .s4).eval,
               s3 := (s.regs.get .s3).eval, s2 := (s.regs.get .s2).eval,
               s1 := (s.regs.get .s1).eval, s0 := (s.regs.get .s0).eval,
               ra := (s.regs.get .ra).eval },
      mem := s.mem }
  let exp : MulEpilCkpt :=
    { pc := 0x6001_03ec#32, sp := mulSp + (0#32 + 864#32),
      cal := { s11 := sw 203, s10 := sw 204, s9 := sw 205, s8 := sw 206, s7 := sw 207,
               s6 := sw 208, s5 := sw 209, s4 := sw 210, s3 := sw 211, s2 := sw 212,
               s1 := sw 213, s0 := sw 214, ra := sw 215 },
      mem := m0 }
  have hRun : (cryptoSymRunV2 14 ⟨0x6001_03b4#32, r0, m0⟩).map summary = some exp := rfl
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk⟩ :=
    cryptoSymRunV2_checkpoint env 14 _ frame st summary exp
      ⟨hPc, hAg0, cryptoMemV2_mk1_matches hV0 hMem⟩ hRun
  have hPc1Eq : st1.mach.pc = pc64 0x6001_03ec#32 :=
    hPc1.trans (congrArg pc64 (congrArg MulEpilCkpt.pc hCk))
  have hRa1Eq : st1.mach.data.regs.get .ra = ra :=
    ((hAg1 .ra).1.trans (congrArg (fun x => x.cal.ra) hCk)).trans h215
  obtain ⟨st2, hRet, hL2, hPc2, hRegs2, hDmem2⟩ :=
    boot0Step_ret env hPc1Eq hRa1Eq hRaAl boot0_mul_ret
  have hMemEq : cs1.mem = m0 := congrArg MulEpilCkpt.mem hCk
  rw [hMemEq] at hMem1
  have hSep2 : st2.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame := by
    rw [hDmem2]; exact (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st2, hB1.trans (.step hRet (.refl (cfg := bao1xCfg) st2)), hL2.trans hL1, hPc2,
    ?_, ?_, hSep2⟩
  · rw [hRegs2]
    exact ((hAg1 .sp).1.trans (congrArg MulEpilCkpt.sp hCk)).trans
      (by dsimp only [exp]; rw [BitVec.zero_add])
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hRegs2]; exact ((hAg1 .s0).1.trans (congrArg (fun x => x.cal.s0) hCk)).trans h214
    · rw [hRegs2]; exact ((hAg1 .s1).1.trans (congrArg (fun x => x.cal.s1) hCk)).trans h213
    · rw [hRegs2]; exact ((hAg1 .s2).1.trans (congrArg (fun x => x.cal.s2) hCk)).trans h212
    · rw [hRegs2]; exact ((hAg1 .s3).1.trans (congrArg (fun x => x.cal.s3) hCk)).trans h211
    · rw [hRegs2]; exact ((hAg1 .s4).1.trans (congrArg (fun x => x.cal.s4) hCk)).trans h210
    · rw [hRegs2]; exact ((hAg1 .s5).1.trans (congrArg (fun x => x.cal.s5) hCk)).trans h209
    · rw [hRegs2]; exact ((hAg1 .s6).1.trans (congrArg (fun x => x.cal.s6) hCk)).trans h208
    · rw [hRegs2]; exact ((hAg1 .s7).1.trans (congrArg (fun x => x.cal.s7) hCk)).trans h207
    · rw [hRegs2]; exact ((hAg1 .s8).1.trans (congrArg (fun x => x.cal.s8) hCk)).trans h206
    · rw [hRegs2]; exact ((hAg1 .s9).1.trans (congrArg (fun x => x.cal.s9) hCk)).trans h205
    · rw [hRegs2]; exact ((hAg1 .s10).1.trans (congrArg (fun x => x.cal.s10) hCk)).trans h204
    · rw [hRegs2]; exact ((hAg1 .s11).1.trans (congrArg (fun x => x.cal.s11) hCk)).trans h203

/-! ## 4. Full 1,255-Step Composition & Public Headline Theorems -/

/-- Pure end-to-end specification of `FieldElement2625::mul`:
`dalekReduceSpec63 (dalekMulRawSpec a b)`. -/
@[expose] def dalekMulSpec (a b : Fin 10 → BitVec 32) : Fin 10 → BitVec 32 :=
  dalekReduceSpec63 (dalekMulRawSpec a b)

/-- **Generalized Algebraic Soundness (`dalekMulSpec_mod_p25519_gen`, `<= std3`):**
For ALL 10-limb inputs satisfying `Fe2625MulBoundsOk Ba Bb` (including `(2^27, 3 * 2^26)` and
`(3 * 2^26, 2^27)`), `dalekMulSpec a b` is exact mod `p25519` with `< 2 ^ 26` output limbs! -/
theorem dalekMulSpec_mod_p25519_gen (a b : Fin 10 → BitVec 32) {Ba Bb : Nat}
    (hOk : Fe2625MulBoundsOk Ba Bb)
    (hA : ∀ i : Fin 10, (a i).toNat < Ba) (hB : ∀ i : Fin 10, (b i).toNat < Bb) :
    fe2625Val (dalekMulSpec a b) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
    ∀ i : Fin 10, (dalekMulSpec a b i).toNat < 2 ^ 26 := by
  have hBnd := dalekMulRawSpec_lt_2_63_gen a b hOk hA hB
  have hRed := dalekReduceSpec63_mod_p25519 (dalekMulRawSpec a b) hBnd
  exact ⟨hRed.1.trans (dalekMulRawSpec_mod_p25519_gen a b hOk hA hB), hRed.2⟩

/-- **Pure Algebraic Soundness (`dalekMulSpec_mod_p25519`, `<= std3`):**
For ALL 10-limb inputs with `< 2 ^ 27` per limb, `dalekMulSpec a b` is exact modulo
`p25519 = 2 ^ 255 - 19` and every output limb fits strictly below `2 ^ 26`! -/
theorem dalekMulSpec_mod_p25519 (a b : Fin 10 → BitVec 32)
    (hA : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) (hB : ∀ i : Fin 10, (b i).toNat < 2 ^ 27) :
    fe2625Val (dalekMulSpec a b) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
    ∀ i : Fin 10, (dalekMulSpec a b i).toNat < 2 ^ 26 :=
  dalekMulSpec_mod_p25519_gen a b ⟨by decide, by decide, by decide⟩ hA hB

private theorem wordRegionV2_valid_split {base : BitVec 32} {n1 n2 : Nat} {w : Nat → BitVec 32}
    (hN2 : 0 < n2) (hV : (CryptoRegionV2.word base (n1 + n2) w).Valid) :
    (CryptoRegionV2.word base n1 w).Valid ∧
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).Valid := by
  rcases hV with ⟨hAl, hFit⟩
  have h4n1 : (BitVec.ofNat 32 (4 * n1)).toNat = 4 * n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAdd : (base + BitVec.ofNat 32 (4 * n1)).toNat = base.toNat + 4 * n1 := by
    rw [BitVec.toNat_add, h4n1, Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨hAl, by omega⟩, by rw [hAdd]; omega, by rw [hAdd]; omega⟩

private theorem flatMap_congr_m2 {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem wordRegionV2_merge (base : BitVec 32) (n1 n2 : Nat)
    (w1 w2 : Nat → BitVec 32) (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
    (CryptoRegionV2.word base n1 w1).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
    (CryptoRegionV2.word base (n1 + n2) w).asSep := by
  intro w
  rw [wordRegionV2_split_at base n1 n2 w hSz]
  congr 1
  · unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
    congr 2; apply flatMap_congr_m2; intro i hi; rw [List.mem_range] at hi
    dsimp only [w]; rw [ite_eq_left hi]
  · unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
    congr 2; apply flatMap_congr_m2; intro i _
    dsimp only [w]; rw [ite_eq_right (by omega : ¬(n1 + i < n1)), Nat.add_sub_cancel_left]

local instance : Std.Associative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_assoc⟩

local instance : Std.Commutative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_comm⟩

private theorem sep_ac {m : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : m =⋆ P) : m =⋆ Q :=
  h ▸ hm

/-- **Generalized 1,255-Step Machine-Code Correctness of `FieldElement2625::mul`
(`0x6000_f630`, `<= std3`, arbitrary `Fe2625MulBoundsOk Ba Bb`):**
Covers `(2^27, 2^27)`, `(2^27, 3 * 2^26)`, `(3 * 2^26, 2^27)` for direct Wave-2 composition! -/
theorem bao1xBoot0_fe2625_mul_mod_p25519_gen (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    {Ba Bb : Nat} (hOk : Fe2625MulBoundsOk Ba Bb)
    (hPc : st.mach.pc = pc64 0x6000_f630#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hStV : (CryptoRegionV2.word spBase 224 stackW).Valid)
    (hOutV : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hAV : (CryptoRegionV2.word pA 10 aW).Valid) (hBV : (CryptoRegionV2.word pB 10 bW).Valid)
    (hABnd : ∀ i < 10, (aW i).toNat < Ba) (hBBnd : ∀ i < 10, (bW i).toNat < Bb)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    let a : Fin 10 → BitVec 32 := fun i => aW i.val
    let b : Fin 10 → BitVec 32 := fun i => bW i.val
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 896#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW i.val = dalekMulSpec a b i) ∧
      fe2625Val (fun i => outW i.val) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) := by
  intro a b
  let mulSp : BitVec 32 := spBase + 32#32
  have hSpEq : spBase + 896#32 = mulSp + 864#32 := by
    dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  have hStSplitV := wordRegionV2_valid_split (n1 := 8) (n2 := 216) (by decide) hStV
  have hV8 : (CryptoRegionV2.word spBase 8 stackW).Valid := hStSplitV.1
  have hV216 : (CryptoRegionV2.word mulSp 216 (fun i => stackW (8 + i))).Valid := hStSplitV.2
  have hMem1 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 216 (fun i => stackW (8 + i))).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆
      ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ frame) := by
    rw [wordRegionV2_split_at spBase 8 216 stackW (by decide)] at hMem
    exact sep_ac (by ac_rfl) hMem
  obtain ⟨st437, hB1, hL1, hM437⟩ := fe2625_mul_phase1_correct env st
    ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ frame)
    mulSp pOut pA pB ra (fun i => stackW (8 + i)) aW bW
    hPc (hSp.trans hSpEq) hA0 hA1 hA2 hRa hV216 hAV hBV hMem1
  obtain ⟨st1062, sw, hB2, hL2, hPc2, hSp2, hA0_2, hA1_2, hRa2, hSwV, hMem2,
          hSwLo, hSwHi, h203, h204, h205, h206, h207, h208, h209, h210,
          h211, h212, h213, h214, h215⟩ :=
    fe2625_mul_phase2_correct env st437
      ((CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆
        ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆
          (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ frame))
      mulSp pOut ra (fun i => stackW (8 + i)) st.mach.data.regs a b hM437
  have hSwSplitA := wordRegionV2_valid_split (n1 := 182) (n2 := 34) (by decide) hSwV
  have hSwSplitB := wordRegionV2_valid_split (n1 := 20) (n2 := 14) (by decide) hSwSplitA.2
  have hInV : (CryptoRegionV2.word (mulSp + 728#32) 20 (fun i => sw (182 + i))).Valid :=
    hSwSplitB.1
  have hSwEq : (CryptoRegionV2.word mulSp 216 sw).asSep =
      (CryptoRegionV2.word mulSp 182 sw).asSep ⋆
      ((CryptoRegionV2.word (mulSp + 728#32) 20 (fun i => sw (182 + i))).asSep ⋆
       (CryptoRegionV2.word ((mulSp + 728#32) + 80#32) 14
         (fun i => sw (182 + (20 + i)))).asSep) := by
    rw [wordRegionV2_split_at mulSp 182 34 sw (by decide)]
    rw [wordRegionV2_split_at (mulSp + 728#32) 20 14 (fun i => sw (182 + i)) (by decide)]
  have hMemRed : st1062.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word (mulSp + 728#32) 20 (fun i => sw (182 + i))).asSep ⋆
      ((CryptoRegionV2.word mulSp 182 sw).asSep ⋆
       (CryptoRegionV2.word ((mulSp + 728#32) + 80#32) 14 (fun i => sw (182 + (20 + i)))).asSep ⋆
       (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) := by
    rw [hSwEq] at hMem2
    exact sep_ac (by ac_rfl) hMem2
  obtain ⟨st1240, stackW8', outW, inW', hB3, hL3, hPc3, hSp3, hMem3, hOutSpec⟩ :=
    fe2625_reduce_exact_v2 env st1062
      ((CryptoRegionV2.word mulSp 182 sw).asSep ⋆
       (CryptoRegionV2.word ((mulSp + 728#32) + 80#32) 14 (fun i => sw (182 + (20 + i)))).asSep ⋆
       (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame)
      spBase pOut (mulSp + 728#32) 0x6001_03b4#32 stackW outInit (fun i => sw (182 + i))
      (dalekMulRawSpec a b) hPc2 hSp2 hA0_2 hA1_2 hRa2 (by decide) hV8 hOutV hInV
      hSwLo hSwHi hMemRed
  let sw34 : Nat → BitVec 32 := fun i => if i < 20 then inW' i else sw (182 + (20 + (i - 20)))
  let sw216 : Nat → BitVec 32 := fun i => if i < 182 then sw i else sw34 (i - 182)
  have hSw216Eq : (CryptoRegionV2.word mulSp 182 sw).asSep ⋆
      ((CryptoRegionV2.word (mulSp + 728#32) 20 inW').asSep ⋆
       (CryptoRegionV2.word ((mulSp + 728#32) + 80#32) 14
         (fun i => sw (182 + (20 + i)))).asSep) =
      (CryptoRegionV2.word mulSp 216 sw216).asSep := by
    rw [wordRegionV2_merge (mulSp + 728#32) 20 14 inW' (fun i => sw (182 + (20 + i))) (by decide)]
    exact wordRegionV2_merge mulSp 182 34 sw sw34 (by decide)
  have hMemEpil : st1240.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 216 sw216).asSep ⋆
      ((CryptoRegionV2.word spBase 8 stackW8').asSep ⋆
       (CryptoRegionV2.word pOut 10 outW).asSep ⋆
       (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) := by
    rw [← hSw216Eq]
    exact sep_ac (by ac_rfl) hMem3
  obtain ⟨st1255, hB4, hL4, hPc4, hSp4, hCal4, hMem4⟩ :=
    fe2625_mul_epilogue env st1240
      ((CryptoRegionV2.word spBase 8 stackW8').asSep ⋆
       (CryptoRegionV2.word pOut 10 outW).asSep ⋆
       (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame)
      mulSp ra sw216 st.mach.data.regs hPc3 hSp3 hRaAl hSwV hMemEpil
      h203 h204 h205 h206 h207 h208 h209 h210 h211 h212 h213 h214 h215
  let stackW' : Nat → BitVec 32 := fun i => if i < 8 then stackW8' i else sw216 (i - 8)
  have hMemFinal : st1255.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 10 outW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame := by
    rw [← wordRegionV2_merge spBase 8 216 stackW8' sw216 (by decide)]
    exact sep_ac (by ac_rfl) hMem4
  have hAlg := dalekMulSpec_mod_p25519_gen a b hOk
    (fun i => hABnd i.val i.isLt) (fun i => hBBnd i.val i.isLt)
  have hOutFn : (fun i : Fin 10 => outW i.val) = dalekMulSpec a b := funext hOutSpec
  refine ⟨st1255, stackW', outW, ((hB1.trans hB2).trans hB3).trans hB4,
    by rw [hL4, hL3, hL2, hL1], hPc4, hSp4.trans hSpEq.symm, hCal4, hMemFinal, hOutSpec,
    by rw [hOutFn]; exact hAlg.1, fun i hi => by rw [hOutSpec ⟨i, hi⟩]; exact hAlg.2 ⟨i, hi⟩⟩

/-- **Universal 1,255-Step Machine-Code Correctness of `FieldElement2625::mul`
(`0x6000_f630`, `47` callers in `bao1x-boot0.img`, `< 2 ^ 27` symmetric corollary, `<= std3`).** -/
theorem bao1xBoot0_fe2625_mul_mod_p25519 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_f630#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hStV : (CryptoRegionV2.word spBase 224 stackW).Valid)
    (hOutV : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hAV : (CryptoRegionV2.word pA 10 aW).Valid) (hBV : (CryptoRegionV2.word pB 10 bW).Valid)
    (hABnd : ∀ i < 10, (aW i).toNat < 2 ^ 27) (hBBnd : ∀ i < 10, (bW i).toNat < 2 ^ 27)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW).asSep ⋆ (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    let a : Fin 10 → BitVec 32 := fun i => aW i.val
    let b : Fin 10 → BitVec 32 := fun i => bW i.val
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 896#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW').asSep ⋆ (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW i.val = dalekMulSpec a b i) ∧
      fe2625Val (fun i => outW i.val) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) :=
  bao1xBoot0_fe2625_mul_mod_p25519_gen env st frame spBase pOut pA pB stackW outInit aW bW ra
    ⟨by decide, by decide, by decide⟩ hPc hSp hA0 hA1 hA2 hRa hRaAl hStV hOutV hAV hBV
    hABnd hBBnd hMem

/-- **Compositional `CryptoCallSpec` wrapper for `FieldElement2625::mul` (`0x6000_f630`, `224` w):**
Because `CryptoCallSpec` carries no ghost heap variable, `Post` existentially quantifies input
limbs; Boot0 callers compose `bao1xBoot0_fe2625_mul_mod_p25519{_gen}` directly for limb binding. -/
@[expose] def fe2625MulCallSpec (env : MmioEnv 32) : CryptoCallSpec env 0x6000_f630#32 where
  Pre rf P := ∃ (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32),
    rf.get .sp = spBase + 896#32 ∧ rf.get .a0 = pOut ∧ rf.get .a1 = pA ∧ rf.get .a2 = pB ∧
    (CryptoRegionV2.word spBase 224 stackW).Valid ∧
    (CryptoRegionV2.word pOut 10 outInit).Valid ∧
    (CryptoRegionV2.word pA 10 aW).Valid ∧ (CryptoRegionV2.word pB 10 bW).Valid ∧
    (∀ i < 10, (aW i).toNat < 2 ^ 27) ∧ (∀ i < 10, (bW i).toNat < 2 ^ 27) ∧
    P = ((CryptoRegionV2.word spBase 224 stackW).asSep ⋆
         (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
         (CryptoRegionV2.word pA 10 aW).asSep ⋆
         (CryptoRegionV2.word pB 10 bW).asSep)
  Post rf rf' Q :=
    rf'.get .sp = rf.get .sp ∧
    (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      rf'.get r = rf.get r) ∧
    ∃ (spBase : BitVec 32) (stackW' outW aW bW : Nat → BitVec 32),
      rf.get .sp = spBase + 896#32 ∧
      Q = ((CryptoRegionV2.word spBase 224 stackW').asSep ⋆
           (CryptoRegionV2.word (rf.get .a0) 10 outW).asSep ⋆
           (CryptoRegionV2.word (rf.get .a1) 10 aW).asSep ⋆
           (CryptoRegionV2.word (rf.get .a2) 10 bW).asSep) ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => aW i.val) * fe2625Val (fun i => bW i.val)) % p25519
  sound st P frame ra hPc hRa hAl hMem hPre := by
    rcases hPre with ⟨spBase, pOut, pA, pB, stackW, outInit, aW, bW,
      hSp, hA0, hA1, hA2, hStV, hOutV, hAV, hBV, hABnd, hBBnd, hPEq⟩
    rw [hPEq] at hMem
    have hMemA : st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame := by
      simpa only [Std.ExtHashMap.sep_assoc] using hMem
    obtain ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', _, hMod, hOutBnd⟩ :=
      bao1xBoot0_fe2625_mul_mod_p25519 env st frame spBase pOut pA pB stackW outInit aW bW ra
        hPc hSp hA0 hA1 hA2 hRa hAl hStV hOutV hAV hBV hABnd hBBnd hMemA
    refine ⟨1255, st',
      (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 10 outW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep,
      hB, hLog, hPc', by simpa only [Std.ExtHashMap.sep_assoc] using hMem',
      hSp'.trans hSp.symm, hCal, spBase, stackW', outW, aW, bW, hSp,
      by rw [hA0, hA1, hA2], hOutBnd, hMod⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.dalekMulSpec_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dalekMulSpec_mod_p25519

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_mul_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_mul_mod_p25519

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
