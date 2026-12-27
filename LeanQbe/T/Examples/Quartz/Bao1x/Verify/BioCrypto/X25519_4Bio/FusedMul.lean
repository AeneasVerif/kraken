/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedSqr
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Complete 4-Core `fe_mul` Specifications (`X25519_4Bio.FusedMul`)

Zero-Kraken-TCB `CoreIoExec` proofs composing `SharedMul` + `SharedSubs.reduce512_exec` /
`FusedSqr.c3_reduce512_exec` into complete `fe_mul` specs for all 4 cores:
- `fe_mul_c0_exec` (`0x00e4`, `MUL_A_FIFO x16`, shared `MUL_WIN4_SH_PP_FAST_J0`),
- `fe_mul_c1_exec` (`0x0218`, memory-resident `a, b`, `MUL_WIN4_B`),
- `fe_mul_c2_exec` (`0x01a8`, `MUL_A_FIFO x18`, `MUL_WIN4_B_FAST_J0_P2`, returns `a2 = res[7]`),
- `fe_mul_c3_exec` (`0x01a8`, `MUL_A_FIFO x19`, fixed `dst = sp + 32`, returns `a2 = res[7]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg bv32_even_and_not1 bv32_add_carry_eq)

@[expose] public section

/-! ## 1. Pure IO Trace Builders & Uniform-PC Theorems -/

/-- Pure IO trace of Core 1 `fe_mul` (`0x0218`). -/
def c1FeMulTr : List (BitVec 32 × BioIoOp) :=
  purePcs ([0x0218, 0x021c, 0x021e, 0x0220, 0x0222, 0x0224, 0x0226, 0x0228, 0x022c, 0x0230,
    0x0232, 0x0234, 0x0236, 0x0238, 0x023a].map (BitVec.ofNat 32)) ++
  p1Loop8Tr 0x023c ++
  purePcs ([0x03c8, 0x03ca, 0x03cc, 0x03ce, 0x03d0, 0x03d2, 0x03d4, 0x03d6, 0x03d8, 0x03dc,
    0x03e0, 0x03e2, 0x03e4, 0x03e6, 0x03e8, 0x03ea].map (BitVec.ofNat 32)) ++
  p2Loop8Tr 0x03ec ++
  purePcs ([0x0598, 0x059a, 0x059c, 0x059e, 0x05a0, 0x05a2, 0x05a4].map (BitVec.ofNat 32)) ++
  reduce512Tr (red512Cfg 1).1

/-- Pure IO trace of Core 0 `fe_mul` (`0x00e4`, pops `a[0..7]` from FIFO 0). -/
def c0FeMulTr (a : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let j0 := purePcs ([0x0108, 0x010c, 0x0110, 0x0114, 0x0116, 0x0118, 0x011c, 0x011e, 0x0120,
      0x0124, 0x0128, 0x012a, 0x012c, 0x0130, 0x0134, 0x0138, 0x013a, 0x013c, 0x0140, 0x0144,
      0x0148, 0x014a, 0x014c, 0x0150].map (BitVec.ofNat 32))
    purePcs ([0x00e4, 0x00e8, 0x00ea, 0x00ec, 0x00ee, 0x00f0, 0x00f2, 0x00f4, 0x00f6, 0x00f8,
      0x00fa].map (BitVec.ofNat 32)) ++
    [(0x00fc#32, .fifoPop 0 a0), (0x00fe#32, .fifoPop 0 a1),
     (0x0100#32, .fifoPop 0 a2), (0x0102#32, .fifoPop 0 a3)] ++
    purePcs [0x0104#32, 0x0106#32] ++
    j0 ++ p2Loop7Tr 0x0154 ++
    purePcs ([0x02fe, 0x0300, 0x0304, 0x0306, 0x0308, 0x030a, 0x030c].map (BitVec.ofNat 32)) ++
    [(0x030e#32, .fifoPop 0 a4), (0x0310#32, .fifoPop 0 a5),
     (0x0312#32, .fifoPop 0 a6), (0x0314#32, .fifoPop 0 a7), (0x0316#32, .pure)] ++
    j0 ++ p2Loop7Tr 0x0154 ++
    purePcs ([0x02fe, 0x0300, 0x0318, 0x031a, 0x031c, 0x031e, 0x0320, 0x0322, 0x0324].map
      (BitVec.ofNat 32)) ++
    reduce512Tr (red512Cfg 0).1
  | _ => []

/-- Pure IO trace of Core 2 `fe_mul` (`0x01a8`, pops `a[0..7]` from FIFO 2). -/
def c2FeMulTr (a : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let jt := j0TailOffsets.map (fun d => (BitVec.ofNat 32 (0x0540 + d), BioIoOp.pure))
    purePcs [0x01a8#32, 0x01ac#32, 0x01ae#32] ++
    [(0x01b0#32, .fifoPop 2 a0), (0x01b2#32, .fifoPop 2 a1),
     (0x01b4#32, .fifoPop 2 a2), (0x01b6#32, .fifoPop 2 a3)] ++
    purePcs ([0x01b8, 0x01bc, 0x01c0, 0x01c4, 0x01c6, 0x01c8].map (BitVec.ofNat 32)) ++
    jt ++ p1Loop7Tr 0x01cc ++
    purePcs ([0x0356, 0x0358, 0x035a, 0x035c, 0x035e].map (BitVec.ofNat 32)) ++
    [(0x0360#32, .fifoPop 2 a4), (0x0362#32, .fifoPop 2 a5),
     (0x0364#32, .fifoPop 2 a6), (0x0366#32, .fifoPop 2 a7)] ++
    purePcs ([0x0368, 0x036c, 0x0370, 0x0374, 0x0376, 0x0378, 0x037c, 0x037e, 0x0380,
      0x0384].map (BitVec.ofNat 32)) ++
    jt ++ p2Loop7Tr 0x0388 ++
    purePcs ([0x0532, 0x0534, 0x0536, 0x0538, 0x053a, 0x053c, 0x053e].map (BitVec.ofNat 32)) ++
    reduce512Tr (red512Cfg 2).1
  | _ => []

/-- Pure IO trace of Core 3 `fe_mul` (`0x01a8`, pops `a[0..7]` from FIFO 3). -/
def c3FeMulTr (a : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let jt := j0TailOffsets.map (fun d => (BitVec.ofNat 32 (0x0544 + d), BioIoOp.pure))
    purePcs [0x01a8#32, 0x01ac#32] ++
    [(0x01ae#32, .fifoPop 3 a0), (0x01b0#32, .fifoPop 3 a1),
     (0x01b2#32, .fifoPop 3 a2), (0x01b4#32, .fifoPop 3 a3)] ++
    purePcs ([0x01b6, 0x01b8, 0x01bc, 0x01c0, 0x01c4, 0x01c6, 0x01c8].map (BitVec.ofNat 32)) ++
    jt ++ p1Loop7Tr 0x01cc ++
    purePcs ([0x0356, 0x0358, 0x035a, 0x035c, 0x035e].map (BitVec.ofNat 32)) ++
    [(0x0360#32, .fifoPop 3 a4), (0x0362#32, .fifoPop 3 a5),
     (0x0364#32, .fifoPop 3 a6), (0x0366#32, .fifoPop 3 a7)] ++
    purePcs ([0x0368, 0x036c, 0x0370, 0x0374, 0x0376, 0x0378, 0x037c, 0x037e, 0x0380,
      0x0384].map (BitVec.ofNat 32)) ++
    jt ++ p2Loop7Tr 0x0388 ++
    purePcs ([0x0532, 0x0534, 0x0536, 0x0538, 0x053a, 0x053c, 0x053e, 0x0540].map
      (BitVec.ofNat 32)) ++
    c3Reduce512Tr
  | _ => []

theorem c0FeMulTr_pcs (a : List (BitVec 32)) (ha : a.length = 8) :
    (c0FeMulTr a).map Prod.fst = (c0FeMulTr (List.replicate 8 0#32)).map Prod.fst := by
  rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  simp only [c0FeMulTr, List.replicate, List.map_append, List.map_cons, List.map_nil]

theorem c2FeMulTr_pcs (a : List (BitVec 32)) (ha : a.length = 8) :
    (c2FeMulTr a).map Prod.fst = (c2FeMulTr (List.replicate 8 0#32)).map Prod.fst := by
  rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  simp only [c2FeMulTr, List.replicate, List.map_append, List.map_cons, List.map_nil]

theorem c3FeMulTr_pcs (a : List (BitVec 32)) (ha : a.length = 8) :
    (c3FeMulTr a).map Prod.fst = (c3FeMulTr (List.replicate 8 0#32)).map Prod.fst := by
  rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  simp only [c3FeMulTr, List.replicate, List.map_append, List.map_cons, List.map_nil]

end

/-! ## 2. Shared Math & Address Helpers -/

private theorem bv32_add_ofNat_fm (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem isCoreStackAddr_ofs_fm (cid : CoreId) (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem isLocalWordAddr_ofs_fm (base : BitVec 32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

private theorem bv32_idx_ofs_fm (base : BitVec 32) (k : Nat)
    (hhi : base.toNat + 4 * k + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  have htoNat : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (4 * k) % 2 ^ 32 = 4 * k := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.extractLsb'_toNat, htoNat, Nat.shiftRight_eq_div_pow]
  have : (base.toNat + 4 * k) / 4 < 1024 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

private theorem bv32_idx_zero_fm (base : BitVec 32) (hhi : base.toNat + 4 ≤ 0x1000) :
    (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv32_sub_frame_fm (sp : BitVec 32) (fs : Nat) (negFs : BitVec 32)
    (hfs : fs ≤ sp.toNat) (hsp : sp.toNat ≤ 0x1000)
    (hneg : negFs + BitVec.ofNat 32 fs = 0#32) :
    (sp + negFs).toNat = sp.toNat - fs ∧ (sp + negFs) + BitVec.ofNat 32 fs = sp := by
  have hadd : (sp + negFs) + BitVec.ofNat 32 fs = sp := by
    rw [BitVec.add_assoc, hneg, BitVec.add_zero]
  have hsub : sp + negFs = BitVec.ofNat 32 (sp.toNat - fs) := by
    have h1 : BitVec.ofNat 32 (sp.toNat - fs) + BitVec.ofNat 32 fs = sp := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 := congrArg (· + negFs) h1
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 32 fs), hneg, BitVec.add_zero] at h2
    exact h2.symm
  refine ⟨?_, hadd⟩
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem imemAgreeOutside_mono_fm {im0 im1 : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (h : imemAgreeOutside im0 im1 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    imemAgreeOutside im0 im1 lo2 hi2 :=
  fun idx hidx => h idx (by
    rcases hidx with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega))

private theorem bv32WmacPP_zero_w (a0 bj prev : BitVec 32) :
    bv32WmacPP a0 bj prev 0#32 =
      (a0 * bj + prev, bv32Mulhu a0 bj + if (a0 * bj + prev).ult prev then 1#32 else 0#32) := by
  have hm := bv32WmacPP_exact a0 bj prev 0#32
  rcases h : bv32WmacPP a0 bj prev 0#32 with ⟨lo, cout⟩
  rw [h] at hm
  dsimp only at hm
  have hmul := bv32Mulhu_exact a0 bj
  have h1 := bv32_add_carry_eq (a0 * bj) prev
  have hb1 : (if (a0 * bj + prev).ult prev then (1#32 : BitVec 32) else 0#32).toNat =
      if (a0 * bj + prev).ult prev then 1 else 0 := by split <;> rfl
  have hz : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [hz] at hm
  have hloEq : lo = a0 * bj + prev := by
    apply BitVec.eq_of_toNat_eq
    have ha : (a0 * bj).toNat = (a0.toNat * bj.toNat) % 2 ^ 32 := by simp [BitVec.toNat_mul]
    have := lo.isLt
    have := (a0 * bj + prev).isLt
    omega
  have hcoutEq : cout = bv32Mulhu a0 bj +
      if (a0 * bj + prev).ult prev then 1#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have hloNat : lo.toNat = (a0 * bj + prev).toNat := congrArg BitVec.toNat hloEq
    have hcoutLt := cout.isLt
    generalize hq1 : (a0 * bj + prev).ult prev = b1 at h1 hb1 ⊢
    cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 hb1 ⊢
    · have hc : cout.toNat = (bv32Mulhu a0 bj).toNat := by omega
      simp only [BitVec.toNat_add, hb1]
      omega
    · have hc : cout.toNat = (bv32Mulhu a0 bj).toNat + 1 := by omega
      simp only [BitVec.toNat_add, hb1]
      omega
  rw [hloEq, hcoutEq]

private theorem bv32WmacPP_zero_prev_fm (a0 bj cin : BitVec 32) :
    bv32WmacPP a0 bj 0#32 cin =
      (a0 * bj + cin, bv32Mulhu a0 bj + if (a0 * bj + cin).ult cin then 1#32 else 0#32) := by
  unfold bv32WmacPP
  have h1 : (0#32 : BitVec 32) + (a0 * bj + cin) = a0 * bj + cin := BitVec.zero_add _
  have h2 : (a0 * bj + cin).ult (a0 * bj + cin) = false := by simp [BitVec.ult]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]

private theorem bv32WmacPP_z0 (a0 bj : BitVec 32) :
    bv32WmacPP a0 bj 0#32 0#32 = (a0 * bj, bv32Mulhu a0 bj) := by
  rw [bv32WmacPP_zero_prev_fm, BitVec.add_zero]
  have h : (a0 * bj).ult 0#32 = false := by simp [BitVec.ult]
  simp only [h, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]

private theorem readWords_8_fm (im : Imem) (b : BitVec 32) :
    readWords im b 8 =
      [im.readWord (b.extractLsb' 2 10),
       im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10),
       im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10),
       im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10),
       im.readWord ((b + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, BitVec.add_assoc]
  rfl

private theorem readWords_12_split_fm (im : Imem) (b : BitVec 32) :
    readWords im b 12 = readWords im b 4 ++ readWords im (b + 16#32) 8 := by
  simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]
  rfl

private theorem readWords_8_split_fm (im : Imem) (b : BitVec 32) :
    readWords im b 8 = readWords im b 4 ++ readWords im (b + 16#32) 4 := by
  simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]
  rfl

private theorem readWords_8_cons_fm (im : Imem) (b : BitVec 32) :
    readWords im b 8 = im.readWord (b.extractLsb' 2 10) :: readWords im (b + 4#32) 7 := rfl

private theorem bv32Win4Pass_peel_j0 (a0 a1 a2 a3 b0 : BitVec 32) (bs : List (BitVec 32))
    (p0 : BitVec 32) (ps : List (BitVec 32)) :
    let w0 := bv32WmacPP a0 b0 p0 0#32
    let w1 := bv32WmacPP a1 b0 0#32 w0.2
    let w2 := bv32WmacPP a2 b0 0#32 w1.2
    let w3 := bv32WmacPP a3 b0 0#32 w2.2
    bv32Win4Pass a0 a1 a2 a3 (b0 :: bs) (p0 :: ps) 0#32 0#32 0#32 0#32 =
      w0.1 :: bv32Win4Pass a0 a1 a2 a3 bs ps w1.1 w2.1 w3.1 w3.2 := rfl

private theorem bv32Win4Pass_peel_j0_z0 (a0 a1 a2 a3 b0 : BitVec 32) (bs : List (BitVec 32))
    (ps : List (BitVec 32)) :
    let w1 := bv32WmacPP a1 b0 0#32 (bv32Mulhu a0 b0)
    let w2 := bv32WmacPP a2 b0 0#32 w1.2
    let w3 := bv32WmacPP a3 b0 0#32 w2.2
    bv32Win4Pass a0 a1 a2 a3 (b0 :: bs) (0#32 :: ps) 0#32 0#32 0#32 0#32 =
      (a0 * b0) :: bv32Win4Pass a0 a1 a2 a3 bs ps w1.1 w2.1 w3.1 w3.2 := by
  rw [bv32Win4Pass_peel_j0]
  change (bv32WmacPP a0 b0 0#32 0#32).1 ::
      bv32Win4Pass a0 a1 a2 a3 bs ps
        (bv32WmacPP a1 b0 0#32 (bv32WmacPP a0 b0 0#32 0#32).2).1
        (bv32WmacPP a2 b0 0#32 (bv32WmacPP a1 b0 0#32 (bv32WmacPP a0 b0 0#32 0#32).2).2).1
        (bv32WmacPP a3 b0 0#32 (bv32WmacPP a2 b0 0#32 (bv32WmacPP a1 b0 0#32 (bv32WmacPP a0 b0 0#32
          0#32).2).2).2).1
        (bv32WmacPP a3 b0 0#32 (bv32WmacPP a2 b0 0#32 (bv32WmacPP a1 b0 0#32 (bv32WmacPP a0 b0 0#32
          0#32).2).2).2).2 = _
  rw [bv32WmacPP_z0]

private theorem win4Mul16_parts (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) (b : List (BitVec 32)) :
    let p1 := bv32Win4Pass a0 a1 a2 a3 b (List.replicate 8 0#32) 0#32 0#32 0#32 0#32
    let p2 := bv32Win4Pass a4 a5 a6 a7 b (p1.drop 4) 0#32 0#32 0#32 0#32
    win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] b = p1.take 4 ++ p2.take 8 ++ p2.drop 8 := by
  simp only [win4Mul16, List.append_assoc, List.take_append_drop]

private theorem take4_eq_of_eq8 {xs ys : List (BitVec 32)} (h : xs = ys) :
    xs.take 4 = ys.take 4 := congrArg (List.take 4) h

private theorem list_drop4_take8_append_drop8 {α : Type} (xs : List α) :
    (xs.take 8).drop 4 ++ xs.drop 8 = xs.drop 4 := by
  rw [List.drop_take, show 8 - 4 = 4 from rfl, show xs.drop 8 =
    (xs.drop 4).drop 4 by simp [List.drop_drop],
    List.take_append_drop]

/-! ## 3. Core 1 `fe_mul` (`0x0218`) -/

private noncomputable def c1MulProlOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0218, .imm .addi .x2 .x2 (-60), 4), (0x021c, .sw .x1 .x2 48, 2),
   (0x021e, .sw .x10 .x2 52, 2), (0x0220, .sw .x11 .x2 56, 2),
   (0x0222, .lw .x8 .x11 0, 2), (0x0224, .lw .x9 .x11 4, 2), (0x0226, .nop, 2),
   (0x0228, .lw .x3 .x11 8, 4), (0x022c, .lw .x4 .x11 12, 4),
   (0x0230, .imm .addi .x5 .x0 0, 2), (0x0232, .imm .addi .x6 .x0 0, 2),
   (0x0234, .imm .addi .x7 .x0 0, 2), (0x0236, .imm .addi .x26 .x0 0, 2),
   (0x0238, .bin .add .x11 .x0 .x2, 2), (0x023a, .imm .addi .x10 .x0 2, 2)]

private noncomputable def c1MulMidOps : List (Nat × MiniOp4 × Nat) :=
  [(0x03c8, .sw .x5 .x2 32, 2), (0x03ca, .sw .x6 .x2 36, 2),
   (0x03cc, .sw .x7 .x2 40, 2), (0x03ce, .sw .x26 .x2 44, 2),
   (0x03d0, .imm .addi .x12 .x12 (-32), 2), (0x03d2, .lw .x11 .x2 56, 2),
   (0x03d4, .lw .x8 .x11 16, 2), (0x03d6, .lw .x9 .x11 20, 2),
   (0x03d8, .lw .x3 .x11 24, 4), (0x03dc, .lw .x4 .x11 28, 4),
   (0x03e0, .imm .addi .x5 .x0 0, 2), (0x03e2, .imm .addi .x6 .x0 0, 2),
   (0x03e4, .imm .addi .x7 .x0 0, 2), (0x03e6, .imm .addi .x26 .x0 0, 2),
   (0x03e8, .imm .addi .x11 .x2 16, 2), (0x03ea, .imm .addi .x10 .x0 2, 2)]

private noncomputable def c1MulTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0598, .bin .add .x3 .x0 .x5, 2), (0x059a, .bin .add .x27 .x0 .x6, 2),
   (0x059c, .bin .add .x6 .x0 .x7, 2), (0x059e, .bin .add .x13 .x0 .x26, 2),
   (0x05a0, .lw .x10 .x2 52, 2), (0x05a2, .lw .x1 .x2 48, 2)]

private theorem c1Mul_dec :
    decodeSLBlock4 1 0x0218 15 = some c1MulProlOps ∧
    decodeSLBlock4 1 0x03c8 16 = some c1MulMidOps ∧
    decodeSLBlock4 1 0x0598 6 = some c1MulTailOps ∧
    checkJal4At 1 0x05a4 .x0 4 2 = true := ⟨rfl, rfl, rfl, rfl⟩

private theorem c1MulProl_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0218#32)
    (h48 : isCoreStackAddr 1 (c0.regs.X2 + 0xffffffc4#32 + 48#32))
    (h52 : isCoreStackAddr 1 (c0.regs.X2 + 0xffffffc4#32 + 52#32))
    (h56 : isCoreStackAddr 1 (c0.regs.X2 + 0xffffffc4#32 + 56#32))
    (ha0 : isLocalWordAddr c0.regs.X11)
    (ha1 : isLocalWordAddr (c0.regs.X11 + 4#32))
    (ha2 : isLocalWordAddr (c0.regs.X11 + 8#32))
    (ha3 : isLocalWordAddr (c0.regs.X11 + 12#32)) :
    let sp' := c0.regs.X2 + 0xffffffc4#32
    let im1 := ((im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
      ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10).writeWord
      ((sp' + 56#32).extractLsb' 2 10) c0.regs.X11
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (purePcs ([0x0218, 0x021c, 0x021e, 0x0220, 0x0222, 0x0224, 0x0226, 0x0228,
        0x022c, 0x0230, 0x0232, 0x0234, 0x0236, 0x0238, 0x023a].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x023c#32 ∧ c1.regs.X2 = sp' ∧ c1.regs.X10 = 2#32 ∧
      c1.regs.X11 = sp' ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X5 = 0#32 ∧ c1.regs.X6 = 0#32 ∧ c1.regs.X7 = 0#32 ∧ c1.gpioMask = 0#32 ∧
      c1.regs.X8 = im1.readWord (c0.regs.X11.extractLsb' 2 10) ∧
      c1.regs.X9 = im1.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10) ∧
      c1.regs.X3 = im1.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) ∧
      c1.regs.X4 = im1.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 h52 h56 ha0 ha1 ha2 ha3 ⊢
  subst tr; subst pw; subst pc'
  have hm60 : (-60 : Int64).toBitVec.setWidth 32 = 0xffffffc4#32 := by decide
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52' : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  have h56' : (56 : Int64).toBitVec.setWidth 32 = 56#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0218#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 1 c1MulProlOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c1MulProlOps, Mini4Pre, execMini4, evalImmOp4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    rw [hm60, h48', h52', h56', h0, h4, h8, h12, BitVec.add_zero]
    exact ⟨trivial, h48, h52, h56, ha0, ha1, trivial, ha2, ha3,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 1 15 0x0218 c1MulProlOps c0' im0 []
    c1Mul_dec.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c1MulProlOps, execMini4, evalImmOp4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  simp only [hm60, h48', h52', h56', h0, h4, h8, h12, BitVec.add_zero, BitVec.zero_add] at hex hld
  exact ⟨_, hex, hld, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1MulMid_exec (c0 : BioCoreState) (im0 : Imem) (aPtr : BitVec 32)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x03c8#32)
    (h32 : isCoreStackAddr 1 (c0.regs.X2 + 32#32))
    (h36 : isCoreStackAddr 1 (c0.regs.X2 + 36#32))
    (h40 : isCoreStackAddr 1 (c0.regs.X2 + 40#32))
    (h44 : isCoreStackAddr 1 (c0.regs.X2 + 44#32))
    (h56 : isLocalWordAddr (c0.regs.X2 + 56#32))
    (haPtr : im0.readWord ((c0.regs.X2 + 56#32).extractLsb' 2 10) = aPtr)
    (hdisj56 : ∀ k : Nat, k < 4 →
      ((c0.regs.X2 + 56#32).extractLsb' 2 10) ≠
        ((c0.regs.X2 + BitVec.ofNat 32 (32 + 4 * k)).extractLsb' 2 10))
    (ha4 : isLocalWordAddr (aPtr + 16#32)) (ha5 : isLocalWordAddr (aPtr + 20#32))
    (ha6 : isLocalWordAddr (aPtr + 24#32)) (ha7 : isLocalWordAddr (aPtr + 28#32)) :
    let im1 := (((im0.writeWord ((c0.regs.X2 + 32#32).extractLsb' 2 10) c0.regs.X5).writeWord
      ((c0.regs.X2 + 36#32).extractLsb' 2 10) c0.regs.X6).writeWord
      ((c0.regs.X2 + 40#32).extractLsb' 2 10) c0.regs.X7).writeWord
      ((c0.regs.X2 + 44#32).extractLsb' 2 10) c0.gpioMask
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (purePcs ([0x03c8, 0x03ca, 0x03cc, 0x03ce, 0x03d0, 0x03d2, 0x03d4, 0x03d6,
        0x03d8, 0x03dc, 0x03e0, 0x03e2, 0x03e4, 0x03e6, 0x03e8, 0x03ea].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x03ec#32 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = 2#32 ∧
      c1.regs.X11 = c0.regs.X2 + 16#32 ∧ c1.regs.X12 = c0.regs.X12 + 0xffffffe0#32 ∧
      c1.regs.X5 = 0#32 ∧ c1.regs.X6 = 0#32 ∧ c1.regs.X7 = 0#32 ∧ c1.gpioMask = 0#32 ∧
      c1.regs.X8 = im1.readWord ((aPtr + 16#32).extractLsb' 2 10) ∧
      c1.regs.X9 = im1.readWord ((aPtr + 20#32).extractLsb' 2 10) ∧
      c1.regs.X3 = im1.readWord ((aPtr + 24#32).extractLsb' 2 10) ∧
      c1.regs.X4 = im1.readWord ((aPtr + 28#32).extractLsb' 2 10) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h32 h36 h40 h44 h56 haPtr hdisj56 ⊢
  subst tr; subst pw; subst pc'
  have h32' : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h36' : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have h40' : (40 : Int64).toBitVec.setWidth 32 = 40#32 := by decide
  have h44' : (44 : Int64).toBitVec.setWidth 32 = 44#32 := by decide
  have h56' : (56 : Int64).toBitVec.setWidth 32 = 56#32 := by decide
  have h16' : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h20' : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h24' : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hm32 : (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 := by decide
  have hrd56 : ((((im0.writeWord ((x2 + 32#32).extractLsb' 2 10) x5).writeWord
      ((x2 + 36#32).extractLsb' 2 10) x6).writeWord
      ((x2 + 40#32).extractLsb' 2 10) x7).writeWord
      ((x2 + 44#32).extractLsb' 2 10) gm).readWord ((x2 + 56#32).extractLsb' 2 10) = aPtr := by
    rw [readWord_writeWord_ite, beq_false_of_ne (hdisj56 3 (by decide)),
      readWord_writeWord_ite, beq_false_of_ne (hdisj56 2 (by decide)),
      readWord_writeWord_ite, beq_false_of_ne (hdisj56 1 (by decide)),
      readWord_writeWord_ite, beq_false_of_ne (hdisj56 0 (by decide))]
    exact haPtr
  let c0' : BioCoreState :=
    ⟨0x03c8#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 1 c1MulMidOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c1MulMidOps, Mini4Pre, execMini4, evalImmOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    rw [h32', h36', h40', h44', h56', hrd56, h16', h20', h24', h28']
    exact ⟨h32, h36, h40, h44, trivial, h56, ha4, ha5, ha6, ha7,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 1 16 0x03c8 c1MulMidOps c0' im0 []
    c1Mul_dec.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c1MulMidOps, execMini4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  simp only [h32', h36', h40', h44', h56', hrd56, h16', h20', h24', h28', hm32,
    BitVec.zero_add] at hex hld
  exact ⟨_, hex, hld, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1MulTail_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0598#32)
    (h48 : isLocalWordAddr (c0.regs.X2 + 48#32)) (h52 : isLocalWordAddr (c0.regs.X2 + 52#32)) :
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (purePcs ([0x0598, 0x059a, 0x059c, 0x059e, 0x05a0, 0x05a2, 0x05a4].map
        (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (red512Cfg 1).1 ∧
      c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X1 = im0.readWord ((c0.regs.X2 + 48#32).extractLsb' 2 10) ∧
      c1.regs.X10 = im0.readWord ((c0.regs.X2 + 52#32).extractLsb' 2 10) ∧
      [c1.regs.X3, c1.eventMask, c1.regs.X6, c1.regs.X13] =
        [c0.regs.X5, c0.regs.X6, c0.regs.X7, c0.gpioMask] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 h52 ⊢
  subst tr; subst pw; subst pc'
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52' : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0598#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 1 c1MulTailOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c1MulTailOps, Mini4Pre, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    rw [h48', h52']
    exact ⟨trivial, trivial, trivial, trivial, h52, h48, trivial⟩
  have h := coreIoExec_of_slBlock4 1 6 0x0598 c1MulTailOps c0' im0 []
    c1Mul_dec.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c1MulTailOps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex1, hld1, _, hnt1, hnp1⟩
  simp only [h48', h52', BitVec.zero_add] at hex1
  let cMid : BioCoreState :=
    ⟨0x05a4#32,
     ⟨im0.readWord ((x2 + 48#32).extractLsb' 2 10), x2, x5, x4, x5, x7, x7, x8, x9,
      im0.readWord ((x2 + 52#32).extractLsb' 2 10), x11, x12, gm, x14, x15⟩,
     gm, x6, false, none⟩
  have hex2 := coreIoExec_jal4_tgt 1 0x05a4 .x0 4 2 (0x05a4#32 + 2#32)
    (BitVec.ofNat 32 (red512Cfg 1).1) cMid im0 c1Mul_dec.2.2.2 rfl (by decide) hld1 rfl rfl rfl
  exact ⟨_, hex1.trans hex2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Complete Core 1 `fe_mul` (`0x0218`) Specification (Zero-Kraken-TCB).** -/
theorem fe_mul_c1_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0218#32)
    (hspLo : coreStackBase 1 + 60 ≤ c0.regs.X2.toNat)
    (hspHi : c0.regs.X2.toNat ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase 1 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (haHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (haAl : c0.regs.X11.toNat % 4 = 0)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdDisj : c0.regs.X10.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 60) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X10.toNat / 4)
    (haDisj : c0.regs.X11.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 60) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X11.toNat / 4)
    (hbDisj : c0.regs.X12.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 60) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X12.toNat / 4) :
    let a := readWords im0 c0.regs.X11 8
    let b := readWords im0 c0.regs.X12 8
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 c1FeMulTr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0.regs.X2.toNat - 60) / 4 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 c0.regs.X10 8 = reduce512_8 (win4Mul16 a b) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 := by
  have hspF := bv32_sub_frame_fm c0.regs.X2 60 0xffffffc4#32 (by omega) hspHi (by decide)
  let sp' := c0.regs.X2 + 0xffffffc4#32
  have hsp'Nat : sp'.toNat = c0.regs.X2.toNat - 60 := hspF.1
  have hsp'Lo : coreStackBase 1 ≤ sp'.toNat := by omega
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hspIdx : ∀ k : Nat, k < 15 →
      ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = sp'.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs_fm sp' k (by omega) hsp'Al
  have hspS : ∀ k : Nat, k < 15 → isCoreStackAddr 1 (sp' + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs_fm 1 sp' (4 * k) hsp'Lo (by omega) hsp'Al (by omega)
  have haL : ∀ k : Nat, k < 8 → isLocalWordAddr (c0.regs.X11 + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_fm c0.regs.X11 (4 * k) (by omega) haAl (by omega)
  -- Step 1: Prologue
  have he1 := c1MulProl_exec c0 im0 hload hnt hnp hpc
    (hspS 12 (by decide)) (hspS 13 (by decide)) (hspS 14 (by decide))
    (by simpa [BitVec.add_zero] using haL 0 (by decide))
    (haL 1 (by decide)) (haL 2 (by decide)) (haL 3 (by decide))
  rcases he1 with ⟨c1, hex1, hld1, hnt1, hnp1, hc1_pc, hc1_x2, hc1_x10, hc1_x11, hc1_x12,
    hc1_x5, hc1_x6, hc1_x7, hc1_gm, hc1_x8, hc1_x9, hc1_x3, hc1_x4⟩
  let im1 := ((im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
    ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10).writeWord
    ((sp' + 56#32).extractLsb' 2 10) c0.regs.X11
  have hag01 : imemAgreeOutside im0 im1 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) := by
    have h12 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 := hspIdx 12 (by decide)
    have h13 : ((sp' + 52#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 13 := hspIdx 13 (by decide)
    have h14 : ((sp' + 56#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 14 := hspIdx 14 (by decide)
    exact ((imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X1).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X10)).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X11)
  change c1.regs.X2 = sp' at hc1_x2
  change c1.regs.X11 = sp' at hc1_x11
  change CoreIoExec 1 _ _ (fun c im => c = c1 ∧ im = im1) at hex1
  change coreImemLoaded 1 im1 at hld1
  change c1.regs.X8 = im1.readWord _ at hc1_x8
  change c1.regs.X9 = im1.readWord _ at hc1_x9
  change c1.regs.X3 = im1.readWord _ at hc1_x3
  change c1.regs.X4 = im1.readWord _ at hc1_x4
  have haRd : ∀ imX, imemAgreeOutside im0 imX (sp'.toNat / 4) (c0.regs.X2.toNat / 4) →
      ∀ k : Nat, k < 8 →
        imX.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) :=
          fun imX hag k hk =>
    hag _ (by have :=
      bv32_idx_ofs_fm c0.regs.X11 k (by omega) haAl; rcases haDisj with h | h <;> omega)
  have hbRd : ∀ imX, imemAgreeOutside im0 imX (sp'.toNat / 4) (c0.regs.X2.toNat / 4) →
      readWords imX c0.regs.X12 8 = readWords im0 c0.regs.X12 8 := fun imX hag =>
    readWords_eq_of_agreeOutside hag (by omega) hbAl
      (by rcases hbDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have ha0Eq : im1.readWord (c0.regs.X11.extractLsb' 2 10) =
      im0.readWord (c0.regs.X11.extractLsb' 2 10) := by
    simpa [BitVec.add_zero] using haRd im1 hag01 0 (by decide)
  rw [ha0Eq] at hc1_x8
  rw [haRd im1 hag01 1 (by decide)] at hc1_x9
  rw [haRd im1 hag01 2 (by decide)] at hc1_x3
  rw [haRd im1 hag01 3 (by decide)] at hc1_x4
  -- Step 2: Pass 1 loop
  have he2 := p1Loop8_exec_c1 c1 im1 hld1 hnt1 hnp1 hc1_pc hc1_x10
    ⟨hc1_x5, hc1_x6, hc1_x7, hc1_gm⟩
    (by rw [hc1_x12]; exact hbHi) (by rw [hc1_x12]; exact hbAl)
    (by rw [hc1_x11]; exact hsp'Lo) (by rw [hc1_x11]; omega) (by rw [hc1_x11]; exact hsp'Al)
    (by rw [hc1_x11,
      hc1_x12]; rcases hbDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rcases he2 with ⟨c2, im2, hex2, hld2, hag12, hp1Mem, hnt2, hnp2, hc2_pc, hc2_x2, hc2_x11, hc2_x12,
    _, hp1Regs⟩
  rw [hc1_x11] at hp1Mem
  rw [hc1_x12] at hp1Mem hp1Regs
  rw [hbRd im1 hag01, hc1_x8, hc1_x9, hc1_x3, hc1_x4] at hp1Mem hp1Regs
  rw [hc1_x2] at hc2_x2
  rw [hc1_x11] at hag12
  rw [hc1_x12] at hc2_x12
  have hag02 : imemAgreeOutside im0 im2 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag01.trans (imemAgreeOutside_mono_fm hag12 (Nat.le_refl _) (by omega))
  have h56_2 : im2.readWord ((sp' + 56#32).extractLsb' 2 10) = c0.regs.X11 := by
    have h14 : ((sp' + 56#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 14 := hspIdx 14 (by decide)
    rw [hag12 _ (Or.inr (by omega))]
    simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  -- Step 3: Mid block
  have hdisj56 : ∀ k : Nat, k < 4 →
      ((sp' + 56#32).extractLsb' 2 10) ≠
        ((sp' + BitVec.ofNat 32 (32 + 4 * k)).extractLsb' 2 10) := by
    intro k hk heq
    have h1 : ((sp' + 56#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 14 := hspIdx 14 (by decide)
    have h2 : ((sp' + BitVec.ofNat 32 (32 + 4 * k)).extractLsb' 2 10).toNat =
        sp'.toNat / 4 + (8 + k) := by
      have := hspIdx (8 + k) (by omega)
      simpa only [show 4 * (8 + k) = 32 + 4 * k by omega] using this
    have := congrArg BitVec.toNat heq
    omega
  have he3 := c1MulMid_exec c2 im2 c0.regs.X11 hld2 hnt2 hnp2 hc2_pc
    (by rw [hc2_x2]; exact hspS 8 (by decide)) (by rw [hc2_x2]; exact hspS 9 (by decide))
    (by rw [hc2_x2]; exact hspS 10 (by decide)) (by rw [hc2_x2]; exact hspS 11 (by decide))
    (by rw [hc2_x2]; exact ⟨(hspS 14 (by decide)).2.1, (hspS 14 (by decide)).2.2⟩)
    (by rw [hc2_x2]; exact h56_2)
    (by rw [hc2_x2]; exact hdisj56)
    (haL 4 (by decide)) (haL 5 (by decide)) (haL 6 (by decide)) (haL 7 (by decide))
  rcases he3 with ⟨c3, hex3, hld3, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x10, hc3_x11, hc3_x12,
    hc3_x5, hc3_x6, hc3_x7, hc3_gm, hc3_x8, hc3_x9, hc3_x3, hc3_x4⟩
  rw [hc2_x2] at hex3 hld3 hc3_x2 hc3_x11 hc3_x8 hc3_x9 hc3_x3 hc3_x4
  rw [hc2_x12, BitVec.add_assoc, show (32#32 : BitVec 32) + 0xffffffe0#32 = 0#32 by decide,
    BitVec.add_zero] at hc3_x12
  let im3 := (((im2.writeWord ((sp' + 32#32).extractLsb' 2 10) c2.regs.X5).writeWord
    ((sp' + 36#32).extractLsb' 2 10) c2.regs.X6).writeWord
    ((sp' + 40#32).extractLsb' 2 10) c2.regs.X7).writeWord
    ((sp' + 44#32).extractLsb' 2 10) c2.gpioMask
  change CoreIoExec 1 _ _ (fun c im => c = c3 ∧ im = im3) at hex3
  change coreImemLoaded 1 im3 at hld3
  change c3.regs.X8 = im3.readWord _ at hc3_x8
  change c3.regs.X9 = im3.readWord _ at hc3_x9
  change c3.regs.X3 = im3.readWord _ at hc3_x3
  change c3.regs.X4 = im3.readWord _ at hc3_x4
  have hag23 : imemAgreeOutside im2 im3 (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) := by
    have h8 : ((sp' + 32#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 8 := hspIdx 8 (by decide)
    have h9 : ((sp' + 36#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 9 := hspIdx 9 (by decide)
    have h10 : ((sp' + 40#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 10 := hspIdx 10 (by decide)
    have h11 : ((sp' + 44#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 11 := hspIdx 11 (by decide)
    exact (((imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X5).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X6)).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X7)).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.gpioMask)
  have hag03 : imemAgreeOutside im0 im3 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag02.trans (imemAgreeOutside_mono_fm hag23 (by omega) (by omega))
  rw [haRd im3 hag03 4 (by decide)] at hc3_x8
  rw [haRd im3 hag03 5 (by decide)] at hc3_x9
  rw [haRd im3 hag03 6 (by decide)] at hc3_x3
  rw [haRd im3 hag03 7 (by decide)] at hc3_x4
  -- Step 4: Pass 2 loop
  have hsp16Nat : (sp' + 16#32).toNat = sp'.toNat + 16 := by
    rw [BitVec.toNat_add]
    have : (16#32 : BitVec 32).toNat = 16 := rfl
    omega
  have he4 := p2Loop8_exec_c1 c3 im3 hld3 hnt3 hnp3 hc3_pc hc3_x10
    ⟨hc3_x5, hc3_x6, hc3_x7, hc3_gm⟩
    (by rw [hc3_x12]; exact hbHi) (by rw [hc3_x12]; exact hbAl)
    (by rw [hc3_x11, hsp16Nat]; omega) (by rw [hc3_x11, hsp16Nat]; omega)
    (by rw [hc3_x11, hsp16Nat]; omega)
    (by rw [hc3_x11, hc3_x12,
      hsp16Nat]; rcases hbDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rcases he4 with ⟨c4, im4, hex4, hld4, hag34, hp2Mem, hnt4, hnp4, hc4_pc, hc4_x2, _, _, _, hp2Regs⟩
  rw [hc3_x2] at hc4_x2
  rw [hc3_x11] at hag34 hp2Mem hp2Regs
  rw [hc3_x12] at hp2Mem hp2Regs
  rw [hbRd im3 hag03, hc3_x8, hc3_x9, hc3_x3, hc3_x4] at hp2Mem hp2Regs
  rw [hsp16Nat] at hag34
  have hag04 : imemAgreeOutside im0 im4 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag03.trans (imemAgreeOutside_mono_fm hag34 (by omega) (by omega))
  -- Step 5: Tail + `reduce512`
  have hne_sp : ∀ (j k : Nat), j < 15 → k < 15 → j ≠ k →
      ((sp' + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) ≠
        ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
    intro j k hj hk hne heq
    have h1 := hspIdx j hj
    have h2 := hspIdx k hk
    have := congrArg BitVec.toNat heq
    omega
  have he5 := c1MulTail_exec c4 im4 hld4 hnt4 hnp4 hc4_pc
    (by rw [hc4_x2]; exact ⟨(hspS 12 (by decide)).2.1, (hspS 12 (by decide)).2.2⟩)
    (by rw [hc4_x2]; exact ⟨(hspS 13 (by decide)).2.1, (hspS 13 (by decide)).2.2⟩)
  rcases he5 with ⟨c5, hex5, hnt5, hnp5, hc5_pc, hc5_x2, hc5_x1, hc5_x10, hc5_hi⟩
  rw [hc4_x2] at hc5_x2 hc5_x1 hc5_x10
  have h48_4 : im4.readWord ((sp' + 48#32).extractLsb' 2 10) = c0.regs.X1 := by
    have h12 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 := hspIdx 12 (by decide)
    rw [hag34 _ (Or.inr (by omega)), hag23 _ (Or.inr (by omega)), hag12 _ (Or.inr (by omega))]
    simp only [im1, readWord_writeWord_ite,
      beq_false_of_ne (hne_sp 12 14 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hne_sp 12 13 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have h52_4 : im4.readWord ((sp' + 52#32).extractLsb' 2 10) = c0.regs.X10 := by
    have h13 : ((sp' + 52#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 13 := hspIdx 13 (by decide)
    rw [hag34 _ (Or.inr (by omega)), hag23 _ (Or.inr (by omega)), hag12 _ (Or.inr (by omega))]
    simp only [im1, readWord_writeWord_ite,
      beq_false_of_ne (hne_sp 13 14 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rw [h48_4] at hc5_x1
  rw [h52_4] at hc5_x10
  have he6 := reduce512_exec 1 (Or.inr (Or.inl rfl)) c5 im4 hld4 hnt5 hnp5 hc5_pc
    (by rw [hc5_x2]; exact hsp'Lo) (by rw [hc5_x2]; omega) (by rw [hc5_x2]; exact hsp'Al)
    (by rw [hc5_x10]; exact hdLo) (by rw [hc5_x10]; exact hdHi) (by rw [hc5_x10]; exact hdAl)
    (by rw [hc5_x2, hc5_x10,
      hsp'Nat]; rcases hdDisj with h | h; exact Or.inl h; exact Or.inr (by omega))
  rcases he6 with ⟨c6, im6, hex6, hld6, hag46, hred6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2,
    _, _, _, hc6_x10, _, _, _, _⟩
  rw [hc5_x10] at hag46 hred6 hc6_x10
  rw [hc5_x1] at hc6_pc hc6_x1
  rw [hc5_x2] at hred6 hc6_x2
  rw [hc5_hi, hp2Regs] at hred6
  have hc6_x2' : c6.regs.X2 = c0.regs.X2 := hc6_x2.trans hspF.2
  -- Show `readWords im3 (sp' + 16) 8 = p1.drop 4` and `readWords im4 sp' 12 ++ p2.drop 8 =
  -- win4Mul16 a b`
  have him3_lo4 : readWords im3 (sp' + 16#32) 4 = readWords im2 (sp' + 16#32) 4 :=
    readWords_eq_of_agreeOutside hag23 (by rw [hsp16Nat]; omega) (by rw [hsp16Nat]; omega)
      (Or.inl (by rw [hsp16Nat]; omega))
  have him3_hi4 : readWords im3 (sp' + 32#32) 4 = [c2.regs.X5, c2.regs.X6, c2.regs.X7,
    c2.gpioMask] := by
    simp only [readWords, BitVec.add_assoc, im3, readWord_writeWord_ite,
      show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
      show (36#32 : BitVec 32) + 4#32 = 40#32 from rfl,
      show (40#32 : BitVec 32) + 4#32 = 44#32 from rfl,
      beq_false_of_ne (hne_sp 8 11 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hne_sp 8 10 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hne_sp 8 9 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hne_sp 9 11 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hne_sp 9 10 (by decide) (by decide) (by decide)),
      beq_false_of_ne (hne_sp 10 11 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have him3_8 : readWords im3 (sp' + 16#32) 8 =
      (bv32Win4Pass (im0.readWord (c0.regs.X11.extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10))
        (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32) 0#32 0#32 0#32 0#32).drop 4 := by
    rw [readWords_8_split_fm, show sp' + 16#32 + 16#32 = sp' + 32#32 by rw [BitVec.add_assoc]; rfl,
      him3_lo4, him3_hi4, hp1Regs]
    have hdrop : readWords im2 (sp' + 16#32) 4 = (readWords im2 sp' 8).drop 4 := by
      rw [readWords_8_split_fm, List.drop_append_of_le_length (by simp [readWords])]
      simp [readWords]
    rw [hdrop, hp1Mem]
    exact list_drop4_take8_append_drop8 _
  have him4_lo4 : readWords im4 sp' 4 =
      (bv32Win4Pass (im0.readWord (c0.regs.X11.extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10))
        (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32) 0#32 0#32 0#32 0#32).take 4 := by
    have h43 : readWords im4 sp' 4 = readWords im3 sp' 4 :=
      readWords_eq_of_agreeOutside hag34 (by omega) hsp'Al (Or.inl (by omega))
    have h32 : readWords im3 sp' 4 = readWords im2 sp' 4 :=
      readWords_eq_of_agreeOutside hag23 (by omega) hsp'Al (Or.inl (by omega))
    have htk : readWords im2 sp' 4 = (readWords im2 sp' 8).take 4 := by
      rw [readWords_8_split_fm, List.take_append_of_le_length (by simp [readWords])]
      simp [readWords]
    rw [h43, h32, htk, hp1Mem, List.take_take]
    rfl
  have h16Eq : readWords im4 sp' 12 ++
      (bv32Win4Pass (im0.readWord ((c0.regs.X11 + 16#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 20#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 24#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X11 + 28#32).extractLsb' 2 10))
        (readWords im0 c0.regs.X12 8) (readWords im3 (sp' + 16#32) 8) 0#32 0#32 0#32 0#32).drop 8 =
      win4Mul16 (readWords im0 c0.regs.X11 8) (readWords im0 c0.regs.X12 8) := by
    rw [readWords_12_split_fm, him4_lo4, hp2Mem, him3_8, readWords_8_fm im0 c0.regs.X11,
      win4Mul16_parts]
  rw [h16Eq] at hred6
  have hcomp := ((((hex1.trans hex2).trans hex3).trans hex4).trans hex5).trans hex6
  have htr : (((((purePcs ([0x0218, 0x021c, 0x021e, 0x0220, 0x0222, 0x0224, 0x0226, 0x0228,
      0x022c, 0x0230, 0x0232, 0x0234, 0x0236, 0x0238, 0x023a].map (BitVec.ofNat 32)) ++
      p1Loop8Tr 0x023c) ++
      purePcs ([0x03c8, 0x03ca, 0x03cc, 0x03ce, 0x03d0, 0x03d2, 0x03d4, 0x03d6, 0x03d8, 0x03dc,
      0x03e0, 0x03e2, 0x03e4, 0x03e6, 0x03e8, 0x03ea].map (BitVec.ofNat 32))) ++
      p2Loop8Tr 0x03ec) ++
      purePcs ([0x0598, 0x059a, 0x059c, 0x059e, 0x05a0, 0x05a2, 0x05a4].map (BitVec.ofNat 32))) ++
      reduce512Tr 0x05a8) = c1FeMulTr := rfl
  rw [htr] at hcomp
  exact ⟨c6, im6, hcomp, hld6,
    fun idx hspOut hdOut => by
      rw [hag46 idx hdOut, hag04 idx (by rw [hsp'Nat]; exact hspOut)],
    hred6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2', hc6_x10⟩

end

/-! ## 4. Core 2 (`0x01a8`) & Core 3 (`0x01a8`) `fe_mul` (Shared Peeled `j = 0` + `j0Tail`) -/

private noncomputable def c2MulProlOps : List (Nat × MiniOp4 × Nat) :=
  [(0x01a8, .imm .addi .x2 .x2 (-56), 4), (0x01ac, .sw .x1 .x2 48, 2),
   (0x01ae, .sw .x10 .x2 52, 2), (0x01b0, .fifoPop .x8 2, 2), (0x01b2, .fifoPop .x9 2, 2),
   (0x01b4, .fifoPop .x3 2, 2), (0x01b6, .fifoPop .x4 2, 2), (0x01b8, .lw .x27 .x12 0, 4),
   (0x01bc, .bin .mul .x13 .x8 .x27, 4), (0x01c0, .bin .mulhu .x1 .x8 .x27, 4),
   (0x01c4, .sw .x13 .x2 0, 2), (0x01c6, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c3MulProlOps : List (Nat × MiniOp4 × Nat) :=
  [(0x01a8, .imm .addi .x2 .x2 (-56), 4), (0x01ac, .sw .x1 .x2 48, 2),
   (0x01ae, .fifoPop .x8 3, 2), (0x01b0, .fifoPop .x9 3, 2), (0x01b2, .fifoPop .x3 3, 2),
   (0x01b4, .fifoPop .x4 3, 2), (0x01b6, .nop, 2), (0x01b8, .lw .x27 .x12 0, 4),
   (0x01bc, .bin .mul .x13 .x8 .x27, 4), (0x01c0, .bin .mulhu .x1 .x8 .x27, 4),
   (0x01c4, .sw .x13 .x2 0, 2), (0x01c6, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c23MulMidAOps (fid : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(0x0356, .sw .x5 .x2 32, 2), (0x0358, .sw .x6 .x2 36, 2),
   (0x035a, .sw .x7 .x2 40, 2), (0x035c, .sw .x26 .x2 44, 2),
   (0x035e, .imm .addi .x12 .x12 (-16), 2), (0x0360, .fifoPop .x8 fid, 2),
   (0x0362, .fifoPop .x9 fid, 2), (0x0364, .fifoPop .x3 fid, 2), (0x0366, .fifoPop .x4 fid, 2)]

private noncomputable def c23MulMidBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0368, .lw .x27 .x12 0, 4), (0x036c, .bin .mul .x13 .x8 .x27, 4),
   (0x0370, .bin .mulhu .x1 .x8 .x27, 4), (0x0374, .lw .x14 .x2 16, 2),
   (0x0376, .bin .add .x13 .x13 .x14, 2), (0x0378, .bin .sltu .x15 .x13 .x14, 4),
   (0x037c, .sw .x13 .x2 16, 2), (0x037e, .bin .add .x1 .x1 .x15, 2),
   (0x0380, .imm .addi .x11 .x2 16, 4)]

private noncomputable def c2MulTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0532, .bin .add .x3 .x0 .x5, 2), (0x0534, .bin .add .x27 .x0 .x6, 2),
   (0x0536, .bin .add .x6 .x0 .x7, 2), (0x0538, .bin .add .x13 .x0 .x26, 2),
   (0x053a, .lw .x10 .x2 52, 2), (0x053c, .lw .x1 .x2 48, 2)]

private noncomputable def c3MulTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0532, .bin .add .x3 .x0 .x5, 2), (0x0534, .bin .add .x27 .x0 .x6, 2),
   (0x0536, .bin .add .x6 .x0 .x7, 2), (0x0538, .bin .add .x13 .x0 .x26, 2),
   (0x053a, .imm .addi .x10 .x2 88, 2), (0x053c, .lw .x1 .x2 48, 2),
   (0x053e, .imm .addi .x11 .x0 0, 2)]

private theorem c2Mul_dec :
    decodeSLBlock4 2 0x01a8 12 = some c2MulProlOps ∧
    checkJal4At 2 0x01c8 .x13 888 4 = true ∧
    decodeSLBlock4 2 0x0356 9 = some (c23MulMidAOps 2) ∧
    decodeSLBlock4 2 0x0368 9 = some c23MulMidBOps ∧
    checkJal4At 2 0x0384 .x13 444 4 = true ∧
    decodeSLBlock4 2 0x0532 6 = some c2MulTailOps ∧
    checkJal4At 2 0x053e .x0 346 2 = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3Mul_dec :
    decodeSLBlock4 3 0x01a8 12 = some c3MulProlOps ∧
    checkJal4At 3 0x01c8 .x13 892 4 = true ∧
    decodeSLBlock4 3 0x0356 9 = some (c23MulMidAOps 3) ∧
    decodeSLBlock4 3 0x0368 9 = some c23MulMidBOps ∧
    checkJal4At 3 0x0384 .x13 448 4 = true ∧
    decodeSLBlock4 3 0x0532 7 = some c3MulTailOps ∧
    checkJal4At 3 0x0540 .x0 676 2 = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem j0Tail_exec_c23_fm (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (if cid = 2 then 0x0540 else 0x0544)) :
    let base := if cid = 2 then 0x0540 else 0x0544
    let w1 := bv32WmacPP c0.regs.X9 c0.eventMask 0#32 c0.regs.X1
    let w2 := bv32WmacPP c0.regs.X3 c0.eventMask 0#32 w1.2
    let w3 := bv32WmacPP c0.regs.X4 c0.eventMask 0#32 w2.2
    ∃ c2s : BioCoreState,
      CoreIoExec cid (j0TailOffsets.map (fun d => (BitVec.ofNat 32 (base + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c2s ∧ im = im0) ∧
      c2s.trapped = false ∧ c2s.pendingWb = none ∧
      c2s.pc = (c0.regs.X13 &&& ~~~1#32) ∧
      c2s.regs.X2 = c0.regs.X2 ∧ c2s.regs.X11 = c0.regs.X11 ∧ c2s.regs.X12 = c0.regs.X12 ∧
      c2s.regs.X10 = 2#32 ∧ c2s.regs.X8 = c0.regs.X8 ∧ c2s.regs.X9 = c0.regs.X9 ∧
      c2s.regs.X3 = c0.regs.X3 ∧ c2s.regs.X4 = c0.regs.X4 ∧
      c2s.regs.X6 = w1.1 ∧ c2s.regs.X7 = w2.1 ∧ c2s.gpioMask = w3.1 ∧ c2s.regs.X5 = w3.2 := by
  have h := j0Tail_exec_c23 cid hcid c0 im0 hload hnt hnp hpc
  dsimp only at h ⊢
  generalize hw1 : bv32WmacPP c0.regs.X9 c0.eventMask 0#32 c0.regs.X1 = p1 at h ⊢
  rcases p1 with ⟨u0, c1⟩
  dsimp only at h ⊢
  generalize hw2 : bv32WmacPP c0.regs.X3 c0.eventMask 0#32 c1 = p2 at h ⊢
  rcases p2 with ⟨u1, c2⟩
  dsimp only at h ⊢
  generalize hw3 : bv32WmacPP c0.regs.X4 c0.eventMask 0#32 c2 = p3 at h ⊢
  rcases p3 with ⟨u2, u3⟩
  exact h

private theorem c2MulProl_exec (c0 : BioCoreState) (im0 : Imem) (a0 a1 a2 a3 : BitVec 32)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01a8#32)
    (h48 : isCoreStackAddr 2 (c0.regs.X2 + 0xffffffc8#32 + 48#32))
    (h52 : isCoreStackAddr 2 (c0.regs.X2 + 0xffffffc8#32 + 52#32))
    (h0s : isCoreStackAddr 2 (c0.regs.X2 + 0xffffffc8#32))
    (hb0 : isLocalWordAddr c0.regs.X12) :
    let sp' := c0.regs.X2 + 0xffffffc8#32
    let imA := (im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
      ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10
    let b0 := imA.readWord (c0.regs.X12.extractLsb' 2 10)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (purePcs [0x01a8#32, 0x01ac#32, 0x01ae#32] ++
        [(0x01b0#32, .fifoPop 2 a0), (0x01b2#32, .fifoPop 2 a1),
         (0x01b4#32, .fifoPop 2 a2), (0x01b6#32, .fifoPop 2 a3)] ++
        purePcs ([0x01b8, 0x01bc, 0x01c0, 0x01c4, 0x01c6, 0x01c8].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = imA.writeWord (sp'.extractLsb' 2 10) (a0 * b0) ∧
      coreImemLoaded 2 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0540#32 ∧ c1.regs.X2 = sp' ∧ c1.regs.X11 = sp' ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X13 = 0x01cc#32 ∧ c1.regs.X8 = a0 ∧ c1.regs.X9 = a1 ∧ c1.regs.X3 = a2 ∧
      c1.regs.X4 = a3 ∧ c1.eventMask = b0 ∧ c1.regs.X1 = bv32Mulhu a0 b0 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 h52 h0s hb0 ⊢
  subst tr; subst pw; subst pc'
  have hm56 : (-56 : Int64).toBitVec.setWidth 32 = 0xffffffc8#32 := by decide
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52' : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x01a8#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 2 c2MulProlOps c0' im0 [a0, a1, a2, a3] := by
    dsimp only [SLBlock4Pre, c2MulProlOps, Mini4Pre, execMini4, evalImmOp4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
    simp only [hm56, h48', h52', h0, BitVec.add_zero]
    exact ⟨trivial, h48, h52, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      List.cons_ne_nil _ _, List.cons_ne_nil _ _, hb0, trivial, trivial, h0s, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 2 12 0x01a8 c2MulProlOps c0' im0 [a0, a1, a2, a3]
    c2Mul_dec.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c2MulProlOps, execMini4, evalImmOp4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h
  rcases h with ⟨hex1, hld1, _, hnt1, hnp1⟩
  simp only [hm56, h48', h52', h0, BitVec.add_zero, BitVec.zero_add] at hex1 hld1
  let sp' := x2 + 0xffffffc8#32
  let imA := (im0.writeWord ((sp' + 48#32).extractLsb' 2 10) x1).writeWord
    ((sp' + 52#32).extractLsb' 2 10) x10
  let b0 := imA.readWord (x12.extractLsb' 2 10)
  let im1 := imA.writeWord (sp'.extractLsb' 2 10) (a0 * b0)
  let cMid : BioCoreState :=
    ⟨0x01c8#32, ⟨bv32Mulhu a0 b0, sp', a2, a3, x5, x6, x7, a0, a1, x10, sp', x12, a0 * b0, x14,
      x15⟩, gm, b0, false, none⟩
  have hex2 := coreIoExec_jal4_tgt 2 0x01c8 .x13 888 4 0x01cc#32 0x0540#32 cMid im1
    c2Mul_dec.2.1 (by decide) (by decide) hld1 rfl rfl rfl
  exact ⟨_, im1, hex1.trans hex2, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

private theorem c3MulProl_exec (c0 : BioCoreState) (im0 : Imem) (a0 a1 a2 a3 : BitVec 32)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01a8#32)
    (h48 : isCoreStackAddr 3 (c0.regs.X2 + 0xffffffc8#32 + 48#32))
    (h0s : isCoreStackAddr 3 (c0.regs.X2 + 0xffffffc8#32))
    (hb0 : isLocalWordAddr c0.regs.X12) :
    let sp' := c0.regs.X2 + 0xffffffc8#32
    let imA := im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1
    let b0 := imA.readWord (c0.regs.X12.extractLsb' 2 10)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (purePcs [0x01a8#32, 0x01ac#32] ++
        [(0x01ae#32, .fifoPop 3 a0), (0x01b0#32, .fifoPop 3 a1),
         (0x01b2#32, .fifoPop 3 a2), (0x01b4#32, .fifoPop 3 a3)] ++
        purePcs ([0x01b6, 0x01b8, 0x01bc, 0x01c0, 0x01c4, 0x01c6, 0x01c8].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = imA.writeWord (sp'.extractLsb' 2 10) (a0 * b0) ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0544#32 ∧ c1.regs.X2 = sp' ∧ c1.regs.X11 = sp' ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X13 = 0x01cc#32 ∧ c1.regs.X8 = a0 ∧ c1.regs.X9 = a1 ∧ c1.regs.X3 = a2 ∧
      c1.regs.X4 = a3 ∧ c1.eventMask = b0 ∧ c1.regs.X1 = bv32Mulhu a0 b0 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 h0s hb0 ⊢
  subst tr; subst pw; subst pc'
  have hm56 : (-56 : Int64).toBitVec.setWidth 32 = 0xffffffc8#32 := by decide
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x01a8#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 c3MulProlOps c0' im0 [a0, a1, a2, a3] := by
    dsimp only [SLBlock4Pre, c3MulProlOps, Mini4Pre, execMini4, evalImmOp4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
    simp only [hm56, h48', h0, BitVec.add_zero]
    exact ⟨trivial, h48, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, hb0, trivial, trivial, h0s,
      trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 12 0x01a8 c3MulProlOps c0' im0 [a0, a1, a2, a3]
    c3Mul_dec.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3MulProlOps, execMini4, evalImmOp4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h
  rcases h with ⟨hex1, hld1, _, hnt1, hnp1⟩
  simp only [hm56, h48', h0, BitVec.add_zero, BitVec.zero_add] at hex1 hld1
  let sp' := x2 + 0xffffffc8#32
  let imA := im0.writeWord ((sp' + 48#32).extractLsb' 2 10) x1
  let b0 := imA.readWord (x12.extractLsb' 2 10)
  let im1 := imA.writeWord (sp'.extractLsb' 2 10) (a0 * b0)
  let cMid : BioCoreState :=
    ⟨0x01c8#32, ⟨bv32Mulhu a0 b0, sp', a2, a3, x5, x6, x7, a0, a1, x10, sp', x12, a0 * b0, x14,
      x15⟩, gm, b0, false, none⟩
  have hex2 := coreIoExec_jal4_tgt 3 0x01c8 .x13 892 4 0x01cc#32 0x0544#32 cMid im1
    c3Mul_dec.2.1 (by decide) (by decide) hld1 rfl rfl rfl
  exact ⟨_, im1, hex1.trans hex2, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

private theorem c23MulMidA_exec (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (c0 : BioCoreState) (im0 : Imem) (a4 a5 a6 a7 : BitVec 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0356#32)
    (h32 : isCoreStackAddr cid (c0.regs.X2 + 32#32))
    (h36 : isCoreStackAddr cid (c0.regs.X2 + 36#32))
    (h40 : isCoreStackAddr cid (c0.regs.X2 + 40#32))
    (h44 : isCoreStackAddr cid (c0.regs.X2 + 44#32)) :
    let fid : FifoId := if cid = 2 then 2 else 3
    let imA := (((im0.writeWord ((c0.regs.X2 + 32#32).extractLsb' 2 10) c0.regs.X5).writeWord
      ((c0.regs.X2 + 36#32).extractLsb' 2 10) c0.regs.X6).writeWord
      ((c0.regs.X2 + 40#32).extractLsb' 2 10) c0.regs.X7).writeWord
      ((c0.regs.X2 + 44#32).extractLsb' 2 10) c0.gpioMask
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0x0356, 0x0358, 0x035a, 0x035c, 0x035e].map (BitVec.ofNat 32)) ++
        [(0x0360#32, .fifoPop fid a4), (0x0362#32, .fifoPop fid a5),
         (0x0364#32, .fifoPop fid a6), (0x0366#32, .fifoPop fid a7)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = imA) ∧
      coreImemLoaded cid imA ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0368#32 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X12 = c0.regs.X12 + 0xfffffff0#32 ∧
      c1.regs.X8 = a4 ∧ c1.regs.X9 = a5 ∧ c1.regs.X3 = a6 ∧ c1.regs.X4 = a7 := by
  have hd : decodeSLBlock4 cid 0x0356 9 = some (c23MulMidAOps (if cid = 2 then 2 else 3)) := by
    rcases hcid with rfl | rfl
    · exact c2Mul_dec.2.2.1
    · exact c3Mul_dec.2.2.1
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h32 h36 h40 h44 ⊢
  subst tr; subst pw; subst pc'
  have h32' : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h36' : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have h40' : (40 : Int64).toBitVec.setWidth 32 = 40#32 := by decide
  have h44' : (44 : Int64).toBitVec.setWidth 32 = 44#32 := by decide
  have hm16 : (-16 : Int64).toBitVec.setWidth 32 = 0xfffffff0#32 := by decide
  let fid : FifoId := if cid = 2 then 2 else 3
  let c0' : BioCoreState :=
    ⟨0x0356#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid (c23MulMidAOps fid) c0' im0 [a4, a5, a6, a7] := by
    dsimp only [SLBlock4Pre, c23MulMidAOps, Mini4Pre, execMini4, evalImmOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
    simp only [h32', h36', h40', h44']
    exact ⟨h32, h36, h40, h44, trivial, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial⟩
  have h := coreIoExec_of_slBlock4 cid 9 0x0356 (c23MulMidAOps fid) c0' im0 [a4, a5, a6, a7]
    hd hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c23MulMidAOps, execMini4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  simp only [h32', h36', h40', h44', hm16] at hex hld
  exact ⟨_, hex, hld, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c23MulMidB_exec (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0368#32)
    (h16 : isCoreStackAddr cid (c0.regs.X2 + 16#32))
    (hb0 : isLocalWordAddr c0.regs.X12) :
    let b0 := im0.readWord (c0.regs.X12.extractLsb' 2 10)
    let p4 := im0.readWord ((c0.regs.X2 + 16#32).extractLsb' 2 10)
    let w0 := bv32WmacPP c0.regs.X8 b0 p4 0#32
    let im1 := im0.writeWord ((c0.regs.X2 + 16#32).extractLsb' 2 10) w0.1
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0x0368, 0x036c, 0x0370, 0x0374, 0x0376, 0x0378, 0x037c, 0x037e,
        0x0380, 0x0384].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if cid = 2 then 0x0540#32 else 0x0544#32) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X2 + 16#32 ∧
      c1.regs.X12 = c0.regs.X12 ∧ c1.regs.X13 = 0x0388#32 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X4 = c0.regs.X4 ∧ c1.eventMask = b0 ∧ c1.regs.X1 = w0.2 := by
  have hd : decodeSLBlock4 cid 0x0368 9 = some c23MulMidBOps ∧
      checkJal4At cid 0x0384 .x13 (if cid = 2 then 444 else 448) 4 = true ∧
      ((0x0384#32 + (if cid = 2 then (444 : Int64) else 448).toBitVec.setWidth 32) &&& ~~~1#32) =
        (if cid = 2 then 0x0540#32 else 0x0544#32) := by
    rcases hcid with rfl | rfl
    · exact ⟨c2Mul_dec.2.2.2.1, c2Mul_dec.2.2.2.2.1, by decide⟩
    · exact ⟨c3Mul_dec.2.2.2.1, c3Mul_dec.2.2.2.2.1, by decide⟩
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h16 hb0 ⊢
  subst tr; subst pw; subst pc'
  have h16' : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0368#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid c23MulMidBOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c23MulMidBOps, Mini4Pre, execMini4, evalImmOp4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    simp only [h0', h16', BitVec.add_zero]
    exact ⟨hb0, trivial, trivial, ⟨h16.2.1, h16.2.2⟩, trivial, trivial, h16, trivial, trivial,
      trivial⟩
  have h := coreIoExec_of_slBlock4 cid 9 0x0368 c23MulMidBOps c0' im0 [] hd.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c23MulMidBOps, execMini4, evalImmOp4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex1, hld1, _, _, _⟩
  simp only [h0', h16', BitVec.add_zero] at hex1 hld1
  let b0 := im0.readWord (x12.extractLsb' 2 10)
  let p4 := im0.readWord ((x2 + 16#32).extractLsb' 2 10)
  let s0 := x8 * b0 + p4
  let k0 : BitVec 32 := if s0.ult p4 then 1#32 else 0#32
  let im1 := im0.writeWord ((x2 + 16#32).extractLsb' 2 10) s0
  let cMid : BioCoreState :=
    ⟨0x0384#32, ⟨bv32Mulhu x8 b0 + k0, x2, x3, x4, x5, x6, x7, x8, x9, x10, x2 + 16#32,
      x12, s0, p4, k0⟩, gm, b0, false, none⟩
  have hex2 := coreIoExec_jal4_tgt cid 0x0384 .x13 (if cid = 2 then 444 else 448) 4 0x0388#32
    (if cid = 2 then 0x0540#32 else 0x0544#32) cMid im1 hd.2.1 (by decide) hd.2.2 hld1 rfl rfl rfl
  rw [bv32WmacPP_zero_w x8 b0 p4]
  exact ⟨_, hex1.trans hex2, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c23MulMid_exec (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (c0 : BioCoreState) (im0 : Imem) (a4 a5 a6 a7 : BitVec 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0356#32)
    (h32 : isCoreStackAddr cid (c0.regs.X2 + 32#32))
    (h36 : isCoreStackAddr cid (c0.regs.X2 + 36#32))
    (h40 : isCoreStackAddr cid (c0.regs.X2 + 40#32))
    (h44 : isCoreStackAddr cid (c0.regs.X2 + 44#32))
    (h16 : isCoreStackAddr cid (c0.regs.X2 + 16#32))
    (hb0 : isLocalWordAddr (c0.regs.X12 + 0xfffffff0#32)) :
    let fid : FifoId := if cid = 2 then 2 else 3
    let imA := (((im0.writeWord ((c0.regs.X2 + 32#32).extractLsb' 2 10) c0.regs.X5).writeWord
      ((c0.regs.X2 + 36#32).extractLsb' 2 10) c0.regs.X6).writeWord
      ((c0.regs.X2 + 40#32).extractLsb' 2 10) c0.regs.X7).writeWord
      ((c0.regs.X2 + 44#32).extractLsb' 2 10) c0.gpioMask
    let b0 := imA.readWord ((c0.regs.X12 + 0xfffffff0#32).extractLsb' 2 10)
    let p4 := imA.readWord ((c0.regs.X2 + 16#32).extractLsb' 2 10)
    let w0 := bv32WmacPP a4 b0 p4 0#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (purePcs ([0x0356, 0x0358, 0x035a, 0x035c, 0x035e].map (BitVec.ofNat 32)) ++
        [(0x0360#32, .fifoPop fid a4), (0x0362#32, .fifoPop fid a5),
         (0x0364#32, .fifoPop fid a6), (0x0366#32, .fifoPop fid a7)] ++
        purePcs ([0x0368, 0x036c, 0x0370, 0x0374, 0x0376, 0x0378, 0x037c, 0x037e, 0x0380,
          0x0384].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = imA.writeWord ((c0.regs.X2 + 16#32).extractLsb' 2 10) w0.1 ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if cid = 2 then 0x0540#32 else 0x0544#32) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X2 + 16#32 ∧
      c1.regs.X12 = c0.regs.X12 + 0xfffffff0#32 ∧ c1.regs.X13 = 0x0388#32 ∧
      c1.regs.X8 = a4 ∧ c1.regs.X9 = a5 ∧ c1.regs.X3 = a6 ∧ c1.regs.X4 = a7 ∧
      c1.eventMask = b0 ∧ c1.regs.X1 = w0.2 := by
  rcases c23MulMidA_exec cid hcid c0 im0 a4 a5 a6 a7 hload hnt hnp hpc h32 h36 h40 h44 with
    ⟨cA, hexA, hldA, hntA, hnpA, hcA_pc, hcA_x2, hcA_x12, hcA_x8, hcA_x9, hcA_x3, hcA_x4⟩
  rcases c23MulMidB_exec cid hcid cA _ hldA hntA hnpA hcA_pc (hcA_x2 ▸ h16) (hcA_x12 ▸ hb0) with
    ⟨cB, hexB, hldB, hntB, hnpB, hcB_pc, hcB_x2, hcB_x11, hcB_x12, hcB_x13, hcB_x8, hcB_x9,
      hcB_x3, hcB_x4, hcB_em, hcB_x1⟩
  simp only [hcA_x2, hcA_x12, hcA_x8] at hexB hldB hcB_x2 hcB_x11 hcB_x12 hcB_x8 hcB_em hcB_x1
  rw [hcA_x9] at hcB_x9
  rw [hcA_x3] at hcB_x3
  rw [hcA_x4] at hcB_x4
  exact ⟨cB, _, by simpa only [List.append_assoc] using hexA.trans hexB, rfl, hldB, hntB, hnpB,
    hcB_pc, hcB_x2, hcB_x11, hcB_x12, hcB_x13, hcB_x8, hcB_x9, hcB_x3, hcB_x4, hcB_em, hcB_x1⟩

private theorem c2MulTail_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0532#32)
    (h48 : isLocalWordAddr (c0.regs.X2 + 48#32)) (h52 : isLocalWordAddr (c0.regs.X2 + 52#32)) :
    ∃ c1 : BioCoreState,
      CoreIoExec 2 (purePcs ([0x0532, 0x0534, 0x0536, 0x0538, 0x053a, 0x053c, 0x053e].map
        (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (red512Cfg 2).1 ∧
      c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X1 = im0.readWord ((c0.regs.X2 + 48#32).extractLsb' 2 10) ∧
      c1.regs.X10 = im0.readWord ((c0.regs.X2 + 52#32).extractLsb' 2 10) ∧
      [c1.regs.X3, c1.eventMask, c1.regs.X6, c1.regs.X13] =
        [c0.regs.X5, c0.regs.X6, c0.regs.X7, c0.gpioMask] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 h52 ⊢
  subst tr; subst pw; subst pc'
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52' : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0532#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 2 c2MulTailOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c2MulTailOps, Mini4Pre, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    rw [h48', h52']
    exact ⟨trivial, trivial, trivial, trivial, h52, h48, trivial⟩
  have h := coreIoExec_of_slBlock4 2 6 0x0532 c2MulTailOps c0' im0 []
    c2Mul_dec.2.2.2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c2MulTailOps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex1, hld1, _, _, _⟩
  simp only [h48', h52', BitVec.zero_add] at hex1
  let cMid : BioCoreState :=
    ⟨0x053e#32,
     ⟨im0.readWord ((x2 + 48#32).extractLsb' 2 10), x2, x5, x4, x5, x7, x7, x8, x9,
      im0.readWord ((x2 + 52#32).extractLsb' 2 10), x11, x12, gm, x14, x15⟩,
     gm, x6, false, none⟩
  have hex2 := coreIoExec_jal4_tgt 2 0x053e .x0 346 2 (0x053e#32 + 2#32)
    (BitVec.ofNat 32 (red512Cfg 2).1) cMid im0 c2Mul_dec.2.2.2.2.2.2 rfl (by decide) hld1 rfl rfl
      rfl
  exact ⟨_, hex1.trans hex2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3MulTail_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0532#32) (h48 : isLocalWordAddr (c0.regs.X2 + 48#32)) :
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (purePcs ([0x0532, 0x0534, 0x0536, 0x0538, 0x053a, 0x053c, 0x053e, 0x0540].map
        (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x07e4#32 ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = 0#32 ∧
      c1.regs.X1 = im0.readWord ((c0.regs.X2 + 48#32).extractLsb' 2 10) ∧
      c1.regs.X10 = c0.regs.X2 + 88#32 ∧
      [c1.regs.X3, c1.eventMask, c1.regs.X6, c1.regs.X13] =
        [c0.regs.X5, c0.regs.X6, c0.regs.X7, c0.gpioMask] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 ⊢
  subst tr; subst pw; subst pc'
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h88' : (88 : Int64).toBitVec.setWidth 32 = 88#32 := by decide
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0532#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 c3MulTailOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c3MulTailOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    rw [h48']
    exact ⟨trivial, trivial, trivial, trivial, trivial, h48, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 7 0x0532 c3MulTailOps c0' im0 []
    c3Mul_dec.2.2.2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3MulTailOps, execMini4, evalBinOp4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex1, hld1, _, _, _⟩
  simp only [h48', h88', h0', BitVec.zero_add] at hex1
  let cMid : BioCoreState :=
    ⟨0x0540#32,
     ⟨im0.readWord ((x2 + 48#32).extractLsb' 2 10), x2, x5, x4, x5, x7, x7, x8, x9,
      x2 + 88#32, 0#32, x12, gm, x14, x15⟩,
     gm, x6, false, none⟩
  have hex2 := coreIoExec_jal4_tgt 3 0x0540 .x0 676 2 (0x0540#32 + 2#32) 0x07e4#32 cMid im0
    c3Mul_dec.2.2.2.2.2.2 rfl (by decide) hld1 rfl rfl rfl
  exact ⟨_, hex1.trans hex2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Complete Core 2 `fe_mul` (`0x01a8`) Specification (Zero-Kraken-TCB).**
Returns `a0 = dst` and `a2 = (reduce512_8 (win4Mul16 a b))[7]` (live for `fe_add_x18`!). -/
theorem fe_mul_c2_exec (c0 : BioCoreState) (im0 : Imem) (a : List (BitVec 32)) (ha : a.length = 8)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01a8#32)
    (hspLo : coreStackBase 2 + 56 ≤ c0.regs.X2.toNat)
    (hspHi : c0.regs.X2.toNat ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdDisj : c0.regs.X10.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 56) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X10.toNat / 4)
    (hbDisj : c0.regs.X12.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 56) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X12.toNat / 4) :
    let b := readWords im0 c0.regs.X12 8
    let res := reduce512_8 (win4Mul16 a b)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (c2FeMulTr a) (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0.regs.X2.toNat - 56) / 4 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 c0.regs.X10 8 = res ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X12 = res.getD 7 0#32 := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  have hspF := bv32_sub_frame_fm c0.regs.X2 56 0xffffffc8#32 (by omega) hspHi (by decide)
  let sp' := c0.regs.X2 + 0xffffffc8#32
  have hsp'Nat : sp'.toNat = c0.regs.X2.toNat - 56 := hspF.1
  have hsp'Lo : coreStackBase 2 ≤ sp'.toNat := by omega
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hspIdx : ∀ k : Nat, k < 14 →
      ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = sp'.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs_fm sp' k (by omega) hsp'Al
  have hspS : ∀ k : Nat, k < 14 → isCoreStackAddr 2 (sp' + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs_fm 2 sp' (4 * k) hsp'Lo (by omega) hsp'Al (by omega)
  have hne_sp : ∀ (j k : Nat), j < 14 → k < 14 → j ≠ k →
      ((sp' + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) ≠
        ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
    intro j k hj hk hne heq
    have h1 := hspIdx j hj
    have h2 := hspIdx k hk
    have := congrArg BitVec.toNat heq
    omega
  have hbRd : ∀ imX, imemAgreeOutside im0 imX (sp'.toNat / 4) (c0.regs.X2.toNat / 4) →
      readWords imX c0.regs.X12 8 = readWords im0 c0.regs.X12 8 := fun imX hag =>
    readWords_eq_of_agreeOutside hag (by omega) hbAl
      (by rcases hbDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hb0Rd : ∀ imX, imemAgreeOutside im0 imX (sp'.toNat / 4) (c0.regs.X2.toNat / 4) →
      imX.readWord (c0.regs.X12.extractLsb' 2 10) = im0.readWord (c0.regs.X12.extractLsb' 2 10) :=
    fun imX hag => hag _ (by
      have := bv32_idx_zero_fm c0.regs.X12 (by omega)
      rcases hbDisj with h | h <;> omega)
  -- Step 1: Prologue + Pass 1 j=0 head
  have he1 := c2MulProl_exec c0 im0 a0 a1 a2 a3 hload hnt hnp hpc
    (hspS 12 (by decide)) (hspS 13 (by decide)) ⟨hsp'Lo, by omega, hsp'Al⟩ ⟨by omega, hbAl⟩
  rcases he1 with ⟨c1, im1, hex1, him1, hld1, hnt1, hnp1, hc1_pc, hc1_x2, hc1_x11, hc1_x12, hc1_x13,
    hc1_x8, hc1_x9, hc1_x3, hc1_x4, hc1_em, hc1_x1⟩
  let imA := (im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
    ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10
  have hag0A : imemAgreeOutside im0 imA (sp'.toNat / 4) (c0.regs.X2.toNat / 4) := by
    have h12 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 := hspIdx 12 (by decide)
    have h13 : ((sp' + 52#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 13 := hspIdx 13 (by decide)
    exact (imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X1).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X10)
  have hb0A := hb0Rd imA hag0A
  let b0 := im0.readWord (c0.regs.X12.extractLsb' 2 10)
  change im1 = imA.writeWord (sp'.extractLsb' 2 10)
    (a0 * imA.readWord (c0.regs.X12.extractLsb' 2 10)) at him1
  change c1.eventMask = imA.readWord (c0.regs.X12.extractLsb' 2 10) at hc1_em
  change c1.regs.X1 = bv32Mulhu a0 (imA.readWord (c0.regs.X12.extractLsb' 2 10)) at hc1_x1
  rw [hb0A] at him1 hc1_em hc1_x1
  change c1.regs.X2 = sp' at hc1_x2
  change c1.regs.X11 = sp' at hc1_x11
  have hagA1 : imemAgreeOutside imA im1 (sp'.toNat / 4) (sp'.toNat / 4 + 1) := by
    rw [him1]
    have h0 : (sp'.extractLsb' 2 10).toNat = sp'.toNat / 4 := bv32_idx_zero_fm sp' (by omega)
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag01 := hag0A.trans (imemAgreeOutside_mono_fm hagA1 (Nat.le_refl _) (by omega))
  -- Step 2: `j0Tail` for Pass 1
  have he1t := j0Tail_exec_c23_fm 2 (Or.inl rfl) c1 im1 hld1 hnt1 hnp1 hc1_pc
  rcases he1t with ⟨c1t, hex1t, hnt1t, hnp1t, hc1t_pc, hc1t_x2, hc1t_x11, hc1t_x12, hc1t_x10,
    hc1t_x8, hc1t_x9, hc1t_x3, hc1t_x4, hc1t_x6, hc1t_x7, hc1t_gm, hc1t_x5⟩
  rw [hc1_x13] at hc1t_pc
  rw [hc1_x2] at hc1t_x2
  rw [hc1_x11] at hc1t_x11
  rw [hc1_x12] at hc1t_x12
  rw [hc1_x8] at hc1t_x8
  rw [hc1_x9, hc1_em, hc1_x1] at hc1t_x6 hc1t_x7 hc1t_gm hc1t_x5
  rw [hc1_x3] at hc1t_x3 hc1t_x7 hc1t_gm hc1t_x5
  rw [hc1_x4] at hc1t_x4 hc1t_gm hc1t_x5
  rw [hc1_x9] at hc1t_x9
  -- Step 3: `p1Loop7`
  have he2 := p1Loop7_exec 2 (Or.inl rfl) c1t im1 hld1 hnt1t hnp1t
    (by rw [hc1t_pc]; decide) hc1t_x10
    (by rw [hc1t_x12]; exact hbHi) (by rw [hc1t_x12]; exact hbAl)
    (by rw [hc1t_x11]; exact hsp'Lo) (by rw [hc1t_x11]; omega) (by rw [hc1t_x11]; exact hsp'Al)
    (by rw [hc1t_x11,
      hc1t_x12]; rcases hbDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rcases he2 with ⟨c2, im2, hex2, hld2, hag12, hp1Mem7, hnt2, hnp2, hc2_pc, hc2_x2, hc2_x11,
    hc2_x12, _, hp1Regs⟩
  rw [hc1t_x2] at hc2_x2
  rw [hc1t_x11] at hag12 hp1Mem7
  rw [hc1t_x12] at hc2_x12 hp1Mem7 hp1Regs
  rw [hbRd im1 hag01, hc1t_x8, hc1t_x9, hc1t_x3, hc1t_x4, hc1t_x6, hc1t_x7, hc1t_gm,
    hc1t_x5] at hp1Mem7 hp1Regs
  have hag02 : imemAgreeOutside im0 im2 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag01.trans (imemAgreeOutside_mono_fm hag12 (by omega) (by omega))
  -- Combine `im2[0]` and `im2[1..7]` into `p1.take 8`
  have hp1Mem : readWords im2 sp' 8 =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).take 8 := by
    have h0_2 : im2.readWord (sp'.extractLsb' 2 10) = a0 * b0 := by
      have h0 : (sp'.extractLsb' 2 10).toNat = sp'.toNat / 4 := bv32_idx_zero_fm sp' (by omega)
      rw [hag12 _ (Or.inl (by omega)), him1]
      simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
      rfl
    rw [readWords_8_cons_fm, h0_2, hp1Mem7, readWords_8_cons_fm im0 c0.regs.X12]
    rw [show List.replicate 8 (0#32 : BitVec 32) = 0#32 :: List.replicate 7 0#32 from rfl,
      bv32Win4Pass_peel_j0_z0]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons]
    rfl
  have hp1Regs' : [c2.regs.X5, c2.regs.X6, c2.regs.X7, c2.gpioMask] =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).drop 8 := by
    rw [hp1Regs, readWords_8_cons_fm im0 c0.regs.X12]
    rw [show List.replicate 8 (0#32 : BitVec 32) = 0#32 :: List.replicate 7 0#32 from rfl,
      bv32Win4Pass_peel_j0_z0]
    simp only [List.drop_succ_cons, List.drop_zero]
  -- Step 4: Mid block (stores `32..44(sp')`, `a2 -= 16`, pops `a4..a7`, peeled Pass 2 `j=0`)
  have h16m : c0.regs.X12 + 16#32 + 0xfffffff0#32 = c0.regs.X12 := by
    rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 0xfffffff0#32 = 0#32 by decide,
      BitVec.add_zero]
  have he3 := c23MulMid_exec 2 (Or.inl rfl) c2 im2 a4 a5 a6 a7 hld2 hnt2 hnp2 hc2_pc
    (by rw [hc2_x2]; exact hspS 8 (by decide)) (by rw [hc2_x2]; exact hspS 9 (by decide))
    (by rw [hc2_x2]; exact hspS 10 (by decide)) (by rw [hc2_x2]; exact hspS 11 (by decide))
    (by rw [hc2_x2]; exact hspS 4 (by decide)) (by rw [hc2_x12, h16m]; exact ⟨by omega, hbAl⟩)
  rcases he3 with ⟨c3, im3, hex3, him3, hld3, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x11, hc3_x12, hc3_x13,
    hc3_x8, hc3_x9, hc3_x3, hc3_x4, hc3_em, hc3_x1⟩
  rw [hc2_x2] at him3 hc3_x2 hc3_x11 hc3_em hc3_x1
  rw [hc2_x12, h16m] at him3 hc3_x12 hc3_em hc3_x1
  let imB := (((im2.writeWord ((sp' + 32#32).extractLsb' 2 10) c2.regs.X5).writeWord
    ((sp' + 36#32).extractLsb' 2 10) c2.regs.X6).writeWord
    ((sp' + 40#32).extractLsb' 2 10) c2.regs.X7).writeWord
    ((sp' + 44#32).extractLsb' 2 10) c2.gpioMask
  have hag2B : imemAgreeOutside im2 imB (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) := by
    have h8 : ((sp' + 32#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 8 := hspIdx 8 (by decide)
    have h9 : ((sp' + 36#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 9 := hspIdx 9 (by decide)
    have h10 : ((sp' + 40#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 10 := hspIdx 10 (by decide)
    have h11 : ((sp' + 44#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 11 := hspIdx 11 (by decide)
    exact (((imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X5).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X6)).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X7)).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.gpioMask)
  have hag0B : imemAgreeOutside im0 imB (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag02.trans (imemAgreeOutside_mono_fm hag2B (by omega) (by omega))
  have hb0B := hb0Rd imB hag0B
  let p4 := imB.readWord ((sp' + 16#32).extractLsb' 2 10)
  change im3 = imB.writeWord ((sp' + 16#32).extractLsb' 2 10)
    (bv32WmacPP a4 (imB.readWord (c0.regs.X12.extractLsb' 2 10)) p4 0#32).1 at him3
  change c3.eventMask = imB.readWord (c0.regs.X12.extractLsb' 2 10) at hc3_em
  change c3.regs.X1 =
    (bv32WmacPP a4 (imB.readWord (c0.regs.X12.extractLsb' 2 10)) p4 0#32).2 at hc3_x1
  rw [hb0B] at him3 hc3_em hc3_x1
  have hagB3 : imemAgreeOutside imB im3 (sp'.toNat / 4 + 4) (sp'.toNat / 4 + 5) := by
    rw [him3]
    have h4 : ((sp' + 16#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 4 := hspIdx 4 (by decide)
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag03 : imemAgreeOutside im0 im3 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag0B.trans (imemAgreeOutside_mono_fm hagB3 (by omega) (by omega))
  -- Step 5: `j0Tail` for Pass 2
  have he3t := j0Tail_exec_c23_fm 2 (Or.inl rfl) c3 im3 hld3 hnt3 hnp3 hc3_pc
  rcases he3t with ⟨c3t, hex3t, hnt3t, hnp3t, hc3t_pc, hc3t_x2, hc3t_x11, hc3t_x12, hc3t_x10,
    hc3t_x8, hc3t_x9, hc3t_x3, hc3t_x4, hc3t_x6, hc3t_x7, hc3t_gm, hc3t_x5⟩
  rw [hc3_x13] at hc3t_pc
  rw [hc3_x2] at hc3t_x2
  rw [hc3_x11] at hc3t_x11
  rw [hc3_x12] at hc3t_x12
  rw [hc3_x8] at hc3t_x8
  rw [hc3_x9, hc3_em, hc3_x1] at hc3t_x6 hc3t_x7 hc3t_gm hc3t_x5
  rw [hc3_x3] at hc3t_x3 hc3t_x7 hc3t_gm hc3t_x5
  rw [hc3_x4] at hc3t_x4 hc3t_gm hc3t_x5
  rw [hc3_x9] at hc3t_x9
  -- Step 6: `p2Loop7`
  have hsp16Nat : (sp' + 16#32).toNat = sp'.toNat + 16 := by
    rw [BitVec.toNat_add]
    have : (16#32 : BitVec 32).toNat = 16 := rfl
    omega
  have he4 := p2Loop7_exec 2 (Or.inr (Or.inl rfl)) c3t im3 hld3 hnt3t hnp3t
    (by rw [hc3t_pc]; decide) hc3t_x10
    (by rw [hc3t_x12]; exact hbHi) (by rw [hc3t_x12]; exact hbAl)
    (by rw [hc3t_x11, hsp16Nat]; omega) (by rw [hc3t_x11, hsp16Nat]; omega)
    (by rw [hc3t_x11, hsp16Nat]; omega)
    (by rw [hc3t_x11, hc3t_x12,
      hsp16Nat]; rcases hbDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rcases he4 with ⟨c4, im4, hex4, hld4, hag34, hp2Mem7, hnt4, hnp4, hc4_pc, hc4_x2, _, _, _,
    hp2Regs⟩
  rw [hc3t_x2] at hc4_x2
  rw [hc3t_x11] at hag34 hp2Mem7 hp2Regs
  rw [hc3t_x12] at hp2Mem7 hp2Regs
  rw [hbRd im3 hag03, hc3t_x8, hc3t_x9, hc3t_x3, hc3t_x4, hc3t_x6, hc3t_x7, hc3t_gm,
    hc3t_x5] at hp2Mem7 hp2Regs
  rw [hsp16Nat] at hag34
  have hag04 : imemAgreeOutside im0 im4 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag03.trans (imemAgreeOutside_mono_fm hag34 (by omega) (by omega))
  -- Step 7: Tail + `reduce512`
  have he5 := c2MulTail_exec c4 im4 hld4 hnt4 hnp4 hc4_pc
    (by rw [hc4_x2]; exact ⟨(hspS 12 (by decide)).2.1, (hspS 12 (by decide)).2.2⟩)
    (by rw [hc4_x2]; exact ⟨(hspS 13 (by decide)).2.1, (hspS 13 (by decide)).2.2⟩)
  rcases he5 with ⟨c5, hex5, hnt5, hnp5, hc5_pc, hc5_x2, hc5_x1, hc5_x10, hc5_hi⟩
  rw [hc4_x2] at hc5_x2 hc5_x1 hc5_x10
  have h48_4 : im4.readWord ((sp' + 48#32).extractLsb' 2 10) = c0.regs.X1 := by
    have h12 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 := hspIdx 12 (by decide)
    rw [hag34 _ (Or.inr (by omega)), hagB3 _ (Or.inr (by omega)), hag2B _ (Or.inr (by omega)),
      hag12 _ (Or.inr (by omega)), hagA1 _ (Or.inr (by omega))]
    simp only [imA, readWord_writeWord_ite,
      beq_false_of_ne (hne_sp 12 13 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have h52_4 : im4.readWord ((sp' + 52#32).extractLsb' 2 10) = c0.regs.X10 := by
    have h13 : ((sp' + 52#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 13 := hspIdx 13 (by decide)
    rw [hag34 _ (Or.inr (by omega)), hagB3 _ (Or.inr (by omega)), hag2B _ (Or.inr (by omega)),
      hag12 _ (Or.inr (by omega)), hagA1 _ (Or.inr (by omega))]
    simp only [imA, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  rw [h48_4] at hc5_x1
  rw [h52_4] at hc5_x10
  have he6 := reduce512_exec 2 (Or.inr (Or.inr rfl)) c5 im4 hld4 hnt5 hnp5 hc5_pc
    (by rw [hc5_x2]; exact hsp'Lo) (by rw [hc5_x2]; omega) (by rw [hc5_x2]; exact hsp'Al)
    (by rw [hc5_x10]; exact hdLo) (by rw [hc5_x10]; exact hdHi) (by rw [hc5_x10]; exact hdAl)
    (by rw [hc5_x2, hc5_x10,
      hsp'Nat]; rcases hdDisj with h | h; exact Or.inl h; exact Or.inr (by omega))
  rcases he6 with ⟨c6, im6, hex6, hld6, hag46, hred6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2,
    _, _, _, hc6_x10, _, hc6_x12, _, _⟩
  rw [hc5_x10] at hag46 hred6 hc6_x10 hc6_x12
  rw [hc5_x1] at hc6_pc hc6_x1
  rw [hc5_x2] at hred6 hc6_x2
  rw [hc5_hi, hp2Regs] at hred6
  have hc6_x2' : c6.regs.X2 = c0.regs.X2 := hc6_x2.trans hspF.2
  -- Show `imB[16..44] = p1.drop 4`, `im3[20..44] = (p1.drop 4).drop 1`, `im4[0..44] ++ p2.drop 8 =
  -- win4Mul16 a b`
  have himB_8 : readWords imB (sp' + 16#32) 8 =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).drop 4 := by
    have hlo4 : readWords imB (sp' + 16#32) 4 = readWords im2 (sp' + 16#32) 4 :=
      readWords_eq_of_agreeOutside hag2B (by rw [hsp16Nat]; omega) (by rw [hsp16Nat]; omega)
        (Or.inl (by rw [hsp16Nat]; omega))
    have hhi4 : readWords imB (sp' + 32#32) 4 = [c2.regs.X5, c2.regs.X6, c2.regs.X7,
      c2.gpioMask] := by
      simp only [readWords, BitVec.add_assoc, imB, readWord_writeWord_ite,
        show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
        show (36#32 : BitVec 32) + 4#32 = 40#32 from rfl,
        show (40#32 : BitVec 32) + 4#32 = 44#32 from rfl,
        beq_false_of_ne (hne_sp 8 11 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 8 10 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 8 9 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 9 11 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 9 10 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 10 11 (by decide) (by decide) (by decide)),
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hdrop : readWords im2 (sp' + 16#32) 4 = (readWords im2 sp' 8).drop 4 := by
      rw [readWords_8_split_fm, List.drop_append_of_le_length (by simp [readWords])]
      simp [readWords]
    rw [readWords_8_split_fm, show sp' + 16#32 + 16#32 = sp' + 32#32 by rw [BitVec.add_assoc]; rfl,
      hlo4, hhi4, hp1Regs', hdrop, hp1Mem]
    exact list_drop4_take8_append_drop8 _
  have him3_drop1 : (readWords im3 (sp' + 16#32) 8).drop 1 = (readWords imB (sp' +
    16#32) 8).drop 1 := by
    rw [readWords_8_cons_fm im3, readWords_8_cons_fm imB, List.drop_succ_cons, List.drop_succ_cons,
      List.drop_zero, List.drop_zero]
    have h20 : (sp' + 16#32 + 4#32).toNat = sp'.toNat + 20 := by
      rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl, BitVec.toNat_add]
      have : (20#32 : BitVec 32).toNat = 20 := rfl
      omega
    exact readWords_eq_of_agreeOutside hagB3 (by omega) (by omega) (Or.inr (by omega))
  have hp2Mem : readWords im4 (sp' + 16#32) 8 =
      (bv32Win4Pass a4 a5 a6 a7 (readWords im0 c0.regs.X12 8) (readWords imB (sp' + 16#32) 8)
        0#32 0#32 0#32 0#32).take 8 := by
    have h4_4 : im4.readWord ((sp' + 16#32).extractLsb' 2 10) = (bv32WmacPP a4 b0 p4 0#32).1 := by
      have h4 : ((sp' + 16#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 4 := hspIdx 4 (by decide)
      rw [hag34 _ (Or.inl (by omega)), him3]
      simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
      rfl
    rw [readWords_8_cons_fm, h4_4, hp2Mem7, him3_drop1, readWords_8_cons_fm im0 c0.regs.X12,
      readWords_8_cons_fm imB (sp' + 16#32), bv32Win4Pass_peel_j0]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons]
    rfl
  have hp2Regs' : [c4.regs.X5, c4.regs.X6, c4.regs.X7, c4.gpioMask] =
      (bv32Win4Pass a4 a5 a6 a7 (readWords im0 c0.regs.X12 8) (readWords imB (sp' + 16#32) 8)
        0#32 0#32 0#32 0#32).drop 8 := by
    rw [hp2Regs, him3_drop1, readWords_8_cons_fm im0 c0.regs.X12,
      readWords_8_cons_fm imB (sp' + 16#32), bv32Win4Pass_peel_j0]
    simp only [List.drop_succ_cons, List.drop_zero]
    rfl
  have him4_lo4 : readWords im4 sp' 4 =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).take 4 := by
    have h43 : readWords im4 sp' 4 = readWords im3 sp' 4 :=
      readWords_eq_of_agreeOutside hag34 (by omega) hsp'Al (Or.inl (by omega))
    have h3B : readWords im3 sp' 4 = readWords imB sp' 4 :=
      readWords_eq_of_agreeOutside hagB3 (by omega) hsp'Al (Or.inl (by omega))
    have hB2 : readWords imB sp' 4 = readWords im2 sp' 4 :=
      readWords_eq_of_agreeOutside hag2B (by omega) hsp'Al (Or.inl (by omega))
    have htk : readWords im2 sp' 4 = (readWords im2 sp' 8).take 4 := by
      rw [readWords_8_split_fm, List.take_append_of_le_length (by simp [readWords])]
      simp [readWords]
    rw [h43, h3B, hB2, htk, hp1Mem, List.take_take]
    rfl
  have h16Eq : readWords im4 sp' 12 ++ [c4.regs.X5, c4.regs.X6, c4.regs.X7, c4.gpioMask] =
      win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] (readWords im0 c0.regs.X12 8) := by
    rw [readWords_12_split_fm, him4_lo4, hp2Mem, hp2Regs', himB_8, win4Mul16_parts]
  rw [← hp2Regs, h16Eq] at hred6
  have ha2Eq : c6.regs.X12 = (reduce512_8 (win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7]
      (readWords im0 c0.regs.X12 8))).getD 7 0#32 := by
    rw [hc6_x12, ← hred6, readWords_8_fm]
    rfl
  have hcomp :=
    ((((((hex1.trans hex1t).trans hex2).trans hex3).trans hex3t).trans hex4).trans hex5).trans hex6
  have htr : (((((((purePcs [0x01a8#32, 0x01ac#32, 0x01ae#32] ++
      [(0x01b0#32, .fifoPop 2 a0), (0x01b2#32, .fifoPop 2 a1),
       (0x01b4#32, .fifoPop 2 a2), (0x01b6#32, .fifoPop 2 a3)] ++
      purePcs ([0x01b8, 0x01bc, 0x01c0, 0x01c4, 0x01c6, 0x01c8].map (BitVec.ofNat 32))) ++
      j0TailOffsets.map (fun d => (BitVec.ofNat 32 (0x0540 + d), BioIoOp.pure))) ++
      p1Loop7Tr 0x01cc) ++
      (purePcs ([0x0356, 0x0358, 0x035a, 0x035c, 0x035e].map (BitVec.ofNat 32)) ++
      [(0x0360#32, .fifoPop 2 a4), (0x0362#32, .fifoPop 2 a5),
       (0x0364#32, .fifoPop 2 a6), (0x0366#32, .fifoPop 2 a7)] ++
      purePcs ([0x0368, 0x036c, 0x0370, 0x0374, 0x0376, 0x0378, 0x037c, 0x037e, 0x0380,
        0x0384].map (BitVec.ofNat 32)))) ++
      j0TailOffsets.map (fun d => (BitVec.ofNat 32 (0x0540 + d), BioIoOp.pure))) ++
      p2Loop7Tr 0x0388) ++
      purePcs ([0x0532, 0x0534, 0x0536, 0x0538, 0x053a, 0x053c, 0x053e].map (BitVec.ofNat 32))) ++
      reduce512Tr 0x0698 = c2FeMulTr [a0, a1, a2, a3, a4, a5, a6, a7] := by
    simp only [c2FeMulTr, red512Cfg, List.append_assoc]
  rw [show (if (2 : CoreId) = 2 then 0x0540 else 0x0544) = 0x0540 from rfl,
    show (if (2 : CoreId) = 2 then (2 : FifoId) else 3) = 2 from rfl,
    show (if (2 : CoreId) = 0 then 0x0154 else 0x0388) = 0x0388 from rfl] at hcomp
  rw [htr] at hcomp
  exact ⟨c6, im6, hcomp, hld6,
    fun idx hspOut hdOut => by
      rw [hag46 idx hdOut, hag04 idx (by rw [hsp'Nat]; exact hspOut)],
    hred6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2', hc6_x10, ha2Eq⟩

/-- **Complete Core 3 `fe_mul` (`0x01a8`) Specification (Zero-Kraken-TCB).**
Fixed output `dst = sp + 32` (`MUL_A0_FIXED_32`), returns `a0 = sp + 32` and `a2 = res[7]`! -/
theorem fe_mul_c3_exec (c0 : BioCoreState) (im0 : Imem) (a : List (BitVec 32)) (ha : a.length = 8)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01a8#32)
    (hspLo : coreStackBase 3 + 56 ≤ c0.regs.X2.toNat)
    (hspHi : c0.regs.X2.toNat + 64 ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hbDisj : c0.regs.X12.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 56) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X12.toNat / 4) :
    let dst := c0.regs.X2 + 32#32
    let b := readWords im0 c0.regs.X12 8
    let res := reduce512_8 (win4Mul16 a b)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (c3FeMulTr a) (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 3 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0.regs.X2.toNat - 56) / 4 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X2.toNat / 4 + 8 ∨ c0.regs.X2.toNat / 4 + 16 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dst 8 = res ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = dst ∧
      c1.regs.X12 = res.getD 7 0#32 := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  have hspF := bv32_sub_frame_fm c0.regs.X2 56 0xffffffc8#32 (by omega) (by omega) (by decide)
  let sp' := c0.regs.X2 + 0xffffffc8#32
  have hsp'Nat : sp'.toNat = c0.regs.X2.toNat - 56 := hspF.1
  have hsp'Lo : coreStackBase 3 ≤ sp'.toNat := by omega
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hsp'88 : sp' + 88#32 = c0.regs.X2 + 32#32 := by
    rw [show (88#32 : BitVec 32) = 56#32 + 32#32 from rfl, ← BitVec.add_assoc, hspF.2]
  have hdToNat : (c0.regs.X2 + 32#32).toNat = c0.regs.X2.toNat + 32 := by
    rw [BitVec.toNat_add]
    have : (32#32 : BitVec 32).toNat = 32 := rfl
    omega
  have hspIdx : ∀ k : Nat, k < 14 →
      ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = sp'.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs_fm sp' k (by omega) hsp'Al
  have hspS : ∀ k : Nat, k < 14 → isCoreStackAddr 3 (sp' + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs_fm 3 sp' (4 * k) hsp'Lo (by omega) hsp'Al (by omega)
  have hne_sp : ∀ (j k : Nat), j < 14 → k < 14 → j ≠ k →
      ((sp' + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) ≠
        ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
    intro j k hj hk hne heq
    have h1 := hspIdx j hj
    have h2 := hspIdx k hk
    have := congrArg BitVec.toNat heq
    omega
  have hbRd : ∀ imX, imemAgreeOutside im0 imX (sp'.toNat / 4) (c0.regs.X2.toNat / 4) →
      readWords imX c0.regs.X12 8 = readWords im0 c0.regs.X12 8 := fun imX hag =>
    readWords_eq_of_agreeOutside hag (by omega) hbAl
      (by rcases hbDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hb0Rd : ∀ imX, imemAgreeOutside im0 imX (sp'.toNat / 4) (c0.regs.X2.toNat / 4) →
      imX.readWord (c0.regs.X12.extractLsb' 2 10) = im0.readWord (c0.regs.X12.extractLsb' 2 10) :=
    fun imX hag => hag _ (by
      have := bv32_idx_zero_fm c0.regs.X12 (by omega)
      rcases hbDisj with h | h <;> omega)
  -- Step 1: Prologue + Pass 1 j=0
  have he1 := c3MulProl_exec c0 im0 a0 a1 a2 a3 hload hnt hnp hpc
    (hspS 12 (by decide)) ⟨hsp'Lo, by omega, hsp'Al⟩ ⟨by omega, hbAl⟩
  rcases he1 with ⟨c1, im1, hex1, him1, hld1, hnt1, hnp1, hc1_pc, hc1_x2, hc1_x11, hc1_x12, hc1_x13,
    hc1_x8, hc1_x9, hc1_x3, hc1_x4, hc1_em, hc1_x1⟩
  let imA := im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1
  have hag0A : imemAgreeOutside im0 imA (sp'.toNat / 4) (c0.regs.X2.toNat / 4) := by
    have h12 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 := hspIdx 12 (by decide)
    exact imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X1
  have hb0A := hb0Rd imA hag0A
  let b0 := im0.readWord (c0.regs.X12.extractLsb' 2 10)
  change im1 = imA.writeWord (sp'.extractLsb' 2 10)
    (a0 * imA.readWord (c0.regs.X12.extractLsb' 2 10)) at him1
  change c1.eventMask = imA.readWord (c0.regs.X12.extractLsb' 2 10) at hc1_em
  change c1.regs.X1 = bv32Mulhu a0 (imA.readWord (c0.regs.X12.extractLsb' 2 10)) at hc1_x1
  rw [hb0A] at him1 hc1_em hc1_x1
  change c1.regs.X2 = sp' at hc1_x2
  change c1.regs.X11 = sp' at hc1_x11
  have hagA1 : imemAgreeOutside imA im1 (sp'.toNat / 4) (sp'.toNat / 4 + 1) := by
    rw [him1]
    have h0 : (sp'.extractLsb' 2 10).toNat = sp'.toNat / 4 := bv32_idx_zero_fm sp' (by omega)
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag01 := hag0A.trans (imemAgreeOutside_mono_fm hagA1 (Nat.le_refl _) (by omega))
  -- Step 2: `j0Tail` + `p1Loop7`
  have he1t := j0Tail_exec_c23_fm 3 (Or.inr rfl) c1 im1 hld1 hnt1 hnp1 hc1_pc
  rcases he1t with ⟨c1t, hex1t, hnt1t, hnp1t, hc1t_pc, hc1t_x2, hc1t_x11, hc1t_x12, hc1t_x10,
    hc1t_x8, hc1t_x9, hc1t_x3, hc1t_x4, hc1t_x6, hc1t_x7, hc1t_gm, hc1t_x5⟩
  rw [hc1_x13] at hc1t_pc
  rw [hc1_x2] at hc1t_x2
  rw [hc1_x11] at hc1t_x11
  rw [hc1_x12] at hc1t_x12
  rw [hc1_x8] at hc1t_x8
  rw [hc1_x9, hc1_em, hc1_x1] at hc1t_x6 hc1t_x7 hc1t_gm hc1t_x5
  rw [hc1_x3] at hc1t_x3 hc1t_x7 hc1t_gm hc1t_x5
  rw [hc1_x4] at hc1t_x4 hc1t_gm hc1t_x5
  rw [hc1_x9] at hc1t_x9
  have he2 := p1Loop7_exec 3 (Or.inr rfl) c1t im1 hld1 hnt1t hnp1t
    (by rw [hc1t_pc]; decide) hc1t_x10
    (by rw [hc1t_x12]; exact hbHi) (by rw [hc1t_x12]; exact hbAl)
    (by rw [hc1t_x11]; exact hsp'Lo) (by rw [hc1t_x11]; omega) (by rw [hc1t_x11]; exact hsp'Al)
    (by rw [hc1t_x11,
      hc1t_x12]; rcases hbDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rcases he2 with ⟨c2, im2, hex2, hld2, hag12, hp1Mem7, hnt2, hnp2, hc2_pc, hc2_x2, _, hc2_x12, _,
    hp1Regs⟩
  rw [hc1t_x2] at hc2_x2
  rw [hc1t_x11] at hag12 hp1Mem7
  rw [hc1t_x12] at hc2_x12 hp1Mem7 hp1Regs
  rw [hbRd im1 hag01, hc1t_x8, hc1t_x9, hc1t_x3, hc1t_x4, hc1t_x6, hc1t_x7, hc1t_gm,
    hc1t_x5] at hp1Mem7 hp1Regs
  have hag02 : imemAgreeOutside im0 im2 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag01.trans (imemAgreeOutside_mono_fm hag12 (by omega) (by omega))
  have hp1Mem : readWords im2 sp' 8 =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).take 8 := by
    have h0_2 : im2.readWord (sp'.extractLsb' 2 10) = a0 * b0 := by
      have h0 : (sp'.extractLsb' 2 10).toNat = sp'.toNat / 4 := bv32_idx_zero_fm sp' (by omega)
      rw [hag12 _ (Or.inl (by omega)), him1]
      simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
      rfl
    rw [readWords_8_cons_fm, h0_2, hp1Mem7, readWords_8_cons_fm im0 c0.regs.X12]
    rw [show List.replicate 8 (0#32 : BitVec 32) = 0#32 :: List.replicate 7 0#32 from rfl,
      bv32Win4Pass_peel_j0_z0]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons]
    rfl
  have hp1Regs' : [c2.regs.X5, c2.regs.X6, c2.regs.X7, c2.gpioMask] =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).drop 8 := by
    rw [hp1Regs, readWords_8_cons_fm im0 c0.regs.X12]
    rw [show List.replicate 8 (0#32 : BitVec 32) = 0#32 :: List.replicate 7 0#32 from rfl,
      bv32Win4Pass_peel_j0_z0]
    simp only [List.drop_succ_cons, List.drop_zero]
  -- Step 3: Mid + `j0Tail` + `p2Loop7`
  have h16m : c0.regs.X12 + 16#32 + 0xfffffff0#32 = c0.regs.X12 := by
    rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 0xfffffff0#32 = 0#32 by decide,
      BitVec.add_zero]
  have he3 := c23MulMid_exec 3 (Or.inr rfl) c2 im2 a4 a5 a6 a7 hld2 hnt2 hnp2 hc2_pc
    (by rw [hc2_x2]; exact hspS 8 (by decide)) (by rw [hc2_x2]; exact hspS 9 (by decide))
    (by rw [hc2_x2]; exact hspS 10 (by decide)) (by rw [hc2_x2]; exact hspS 11 (by decide))
    (by rw [hc2_x2]; exact hspS 4 (by decide)) (by rw [hc2_x12, h16m]; exact ⟨by omega, hbAl⟩)
  rcases he3 with ⟨c3, im3, hex3, him3, hld3, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x11, hc3_x12, hc3_x13,
    hc3_x8, hc3_x9, hc3_x3, hc3_x4, hc3_em, hc3_x1⟩
  rw [hc2_x2] at him3 hc3_x2 hc3_x11 hc3_em hc3_x1
  rw [hc2_x12, h16m] at him3 hc3_x12 hc3_em hc3_x1
  let imB := (((im2.writeWord ((sp' + 32#32).extractLsb' 2 10) c2.regs.X5).writeWord
    ((sp' + 36#32).extractLsb' 2 10) c2.regs.X6).writeWord
    ((sp' + 40#32).extractLsb' 2 10) c2.regs.X7).writeWord
    ((sp' + 44#32).extractLsb' 2 10) c2.gpioMask
  have hag2B : imemAgreeOutside im2 imB (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) := by
    have h8 : ((sp' + 32#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 8 := hspIdx 8 (by decide)
    have h9 : ((sp' + 36#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 9 := hspIdx 9 (by decide)
    have h10 : ((sp' + 40#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 10 := hspIdx 10 (by decide)
    have h11 : ((sp' + 44#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 11 := hspIdx 11 (by decide)
    exact (((imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X5).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X6)).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.regs.X7)).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c2.gpioMask)
  have hag0B : imemAgreeOutside im0 imB (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag02.trans (imemAgreeOutside_mono_fm hag2B (by omega) (by omega))
  have hb0B := hb0Rd imB hag0B
  let p4 := imB.readWord ((sp' + 16#32).extractLsb' 2 10)
  change im3 = imB.writeWord ((sp' + 16#32).extractLsb' 2 10)
    (bv32WmacPP a4 (imB.readWord (c0.regs.X12.extractLsb' 2 10)) p4 0#32).1 at him3
  change c3.eventMask = imB.readWord (c0.regs.X12.extractLsb' 2 10) at hc3_em
  change c3.regs.X1 =
    (bv32WmacPP a4 (imB.readWord (c0.regs.X12.extractLsb' 2 10)) p4 0#32).2 at hc3_x1
  rw [hb0B] at him3 hc3_em hc3_x1
  have hagB3 : imemAgreeOutside imB im3 (sp'.toNat / 4 + 4) (sp'.toNat / 4 + 5) := by
    rw [him3]
    have h4 : ((sp' + 16#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 4 := hspIdx 4 (by decide)
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag03 : imemAgreeOutside im0 im3 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag0B.trans (imemAgreeOutside_mono_fm hagB3 (by omega) (by omega))
  have he3t := j0Tail_exec_c23_fm 3 (Or.inr rfl) c3 im3 hld3 hnt3 hnp3 hc3_pc
  rcases he3t with ⟨c3t, hex3t, hnt3t, hnp3t, hc3t_pc, hc3t_x2, hc3t_x11, hc3t_x12, hc3t_x10,
    hc3t_x8, hc3t_x9, hc3t_x3, hc3t_x4, hc3t_x6, hc3t_x7, hc3t_gm, hc3t_x5⟩
  rw [hc3_x13] at hc3t_pc
  rw [hc3_x2] at hc3t_x2
  rw [hc3_x11] at hc3t_x11
  rw [hc3_x12] at hc3t_x12
  rw [hc3_x8] at hc3t_x8
  rw [hc3_x9, hc3_em, hc3_x1] at hc3t_x6 hc3t_x7 hc3t_gm hc3t_x5
  rw [hc3_x3] at hc3t_x3 hc3t_x7 hc3t_gm hc3t_x5
  rw [hc3_x4] at hc3t_x4 hc3t_gm hc3t_x5
  rw [hc3_x9] at hc3t_x9
  have hsp16Nat : (sp' + 16#32).toNat = sp'.toNat + 16 := by
    rw [BitVec.toNat_add]
    have : (16#32 : BitVec 32).toNat = 16 := rfl
    omega
  have he4 := p2Loop7_exec 3 (Or.inr (Or.inr rfl)) c3t im3 hld3 hnt3t hnp3t
    (by rw [hc3t_pc]; decide) hc3t_x10
    (by rw [hc3t_x12]; exact hbHi) (by rw [hc3t_x12]; exact hbAl)
    (by rw [hc3t_x11, hsp16Nat]; omega) (by rw [hc3t_x11, hsp16Nat]; omega)
    (by rw [hc3t_x11, hsp16Nat]; omega)
    (by rw [hc3t_x11, hc3t_x12,
      hsp16Nat]; rcases hbDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rcases he4 with ⟨c4, im4, hex4, hld4, hag34, hp2Mem7, hnt4, hnp4, hc4_pc, hc4_x2, _, _, _,
    hp2Regs⟩
  rw [hc3t_x2] at hc4_x2
  rw [hc3t_x11] at hag34 hp2Mem7 hp2Regs
  rw [hc3t_x12] at hp2Mem7 hp2Regs
  rw [hbRd im3 hag03, hc3t_x8, hc3t_x9, hc3t_x3, hc3t_x4, hc3t_x6, hc3t_x7, hc3t_gm,
    hc3t_x5] at hp2Mem7 hp2Regs
  rw [hsp16Nat] at hag34
  have hag04 : imemAgreeOutside im0 im4 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag03.trans (imemAgreeOutside_mono_fm hag34 (by omega) (by omega))
  -- Step 4: Tail + `c3_reduce512_exec`
  have he5 := c3MulTail_exec c4 im4 hld4 hnt4 hnp4 hc4_pc
    (by rw [hc4_x2]; exact ⟨(hspS 12 (by decide)).2.1, (hspS 12 (by decide)).2.2⟩)
  rcases he5 with ⟨c5, hex5, hnt5, hnp5, hc5_pc, hc5_x2, hc5_x11, hc5_x1, hc5_x10, hc5_hi⟩
  rw [hc4_x2] at hc5_x2 hc5_x1 hc5_x10
  rw [hsp'88] at hc5_x10
  have h48_4 : im4.readWord ((sp' + 48#32).extractLsb' 2 10) = c0.regs.X1 := by
    have h12 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 := hspIdx 12 (by decide)
    rw [hag34 _ (Or.inr (by omega)), hagB3 _ (Or.inr (by omega)), hag2B _ (Or.inr (by omega)),
      hag12 _ (Or.inr (by omega)), hagA1 _ (Or.inr (by omega))]
    simp only [imA, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  rw [h48_4] at hc5_x1
  have he6 := c3_reduce512_exec c5 im4 hld4 hnt5 hnp5 hc5_pc hc5_x11
    (by rw [hc5_x2]; exact hsp'Lo) (by rw [hc5_x2]; omega) (by rw [hc5_x2]; exact hsp'Al)
    (by rw [hc5_x10, hdToNat]; omega) (by rw [hc5_x10, hdToNat]; omega)
    (by rw [hc5_x10, hdToNat]; omega)
    (Or.inr (by rw [hc5_x2, hc5_x10, hsp'Nat, hdToNat]; omega))
  rcases he6 with ⟨c6, im6, hex6, hld6, hag46, hred6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2,
    hc6_x10, hc6_x12⟩
  rw [hc5_x10] at hag46 hred6 hc6_x10 hc6_x12
  rw [hc5_x1] at hc6_pc hc6_x1
  rw [hc5_x2] at hred6 hc6_x2
  rw [hc5_hi, hp2Regs] at hred6
  have hc6_x2' : c6.regs.X2 = c0.regs.X2 := hc6_x2.trans hspF.2
  have himB_8 : readWords imB (sp' + 16#32) 8 =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).drop 4 := by
    have hlo4 : readWords imB (sp' + 16#32) 4 = readWords im2 (sp' + 16#32) 4 :=
      readWords_eq_of_agreeOutside hag2B (by rw [hsp16Nat]; omega) (by rw [hsp16Nat]; omega)
        (Or.inl (by rw [hsp16Nat]; omega))
    have hhi4 : readWords imB (sp' + 32#32) 4 = [c2.regs.X5, c2.regs.X6, c2.regs.X7,
      c2.gpioMask] := by
      simp only [readWords, BitVec.add_assoc, imB, readWord_writeWord_ite,
        show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
        show (36#32 : BitVec 32) + 4#32 = 40#32 from rfl,
        show (40#32 : BitVec 32) + 4#32 = 44#32 from rfl,
        beq_false_of_ne (hne_sp 8 11 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 8 10 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 8 9 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 9 11 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 9 10 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 10 11 (by decide) (by decide) (by decide)),
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hdrop : readWords im2 (sp' + 16#32) 4 = (readWords im2 sp' 8).drop 4 := by
      rw [readWords_8_split_fm, List.drop_append_of_le_length (by simp [readWords])]
      simp [readWords]
    rw [readWords_8_split_fm, show sp' + 16#32 + 16#32 = sp' + 32#32 by rw [BitVec.add_assoc]; rfl,
      hlo4, hhi4, hp1Regs', hdrop, hp1Mem]
    exact list_drop4_take8_append_drop8 _
  have him3_drop1 : (readWords im3 (sp' + 16#32) 8).drop 1 = (readWords imB (sp' +
    16#32) 8).drop 1 := by
    rw [readWords_8_cons_fm im3, readWords_8_cons_fm imB, List.drop_succ_cons, List.drop_succ_cons,
      List.drop_zero, List.drop_zero]
    have h20 : (sp' + 16#32 + 4#32).toNat = sp'.toNat + 20 := by
      rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl, BitVec.toNat_add]
      have : (20#32 : BitVec 32).toNat = 20 := rfl
      omega
    exact readWords_eq_of_agreeOutside hagB3 (by omega) (by omega) (Or.inr (by omega))
  have hp2Mem : readWords im4 (sp' + 16#32) 8 =
      (bv32Win4Pass a4 a5 a6 a7 (readWords im0 c0.regs.X12 8) (readWords imB (sp' + 16#32) 8)
        0#32 0#32 0#32 0#32).take 8 := by
    have h4_4 : im4.readWord ((sp' + 16#32).extractLsb' 2 10) = (bv32WmacPP a4 b0 p4 0#32).1 := by
      have h4 : ((sp' + 16#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 4 := hspIdx 4 (by decide)
      rw [hag34 _ (Or.inl (by omega)), him3]
      simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
      rfl
    rw [readWords_8_cons_fm, h4_4, hp2Mem7, him3_drop1, readWords_8_cons_fm im0 c0.regs.X12,
      readWords_8_cons_fm imB (sp' + 16#32), bv32Win4Pass_peel_j0]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons]
    rfl
  have hp2Regs' : [c4.regs.X5, c4.regs.X6, c4.regs.X7, c4.gpioMask] =
      (bv32Win4Pass a4 a5 a6 a7 (readWords im0 c0.regs.X12 8) (readWords imB (sp' + 16#32) 8)
        0#32 0#32 0#32 0#32).drop 8 := by
    rw [hp2Regs, him3_drop1, readWords_8_cons_fm im0 c0.regs.X12,
      readWords_8_cons_fm imB (sp' + 16#32), bv32Win4Pass_peel_j0]
    simp only [List.drop_succ_cons, List.drop_zero]
    rfl
  have him4_lo4 : readWords im4 sp' 4 =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).take 4 := by
    have h43 : readWords im4 sp' 4 = readWords im3 sp' 4 :=
      readWords_eq_of_agreeOutside hag34 (by omega) hsp'Al (Or.inl (by omega))
    have h3B : readWords im3 sp' 4 = readWords imB sp' 4 :=
      readWords_eq_of_agreeOutside hagB3 (by omega) hsp'Al (Or.inl (by omega))
    have hB2 : readWords imB sp' 4 = readWords im2 sp' 4 :=
      readWords_eq_of_agreeOutside hag2B (by omega) hsp'Al (Or.inl (by omega))
    have htk : readWords im2 sp' 4 = (readWords im2 sp' 8).take 4 := by
      rw [readWords_8_split_fm, List.take_append_of_le_length (by simp [readWords])]
      simp [readWords]
    rw [h43, h3B, hB2, htk, hp1Mem, List.take_take]
    rfl
  have h16Eq : readWords im4 sp' 12 ++ [c4.regs.X5, c4.regs.X6, c4.regs.X7, c4.gpioMask] =
      win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] (readWords im0 c0.regs.X12 8) := by
    rw [readWords_12_split_fm, him4_lo4, hp2Mem, hp2Regs', himB_8, win4Mul16_parts]
  rw [← hp2Regs, h16Eq] at hred6
  have ha2Eq : c6.regs.X12 = (reduce512_8 (win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7]
      (readWords im0 c0.regs.X12 8))).getD 7 0#32 := by
    rw [hc6_x12, ← hred6, readWords_8_fm]
    rfl
  have hcomp :=
    ((((((hex1.trans hex1t).trans hex2).trans hex3).trans hex3t).trans hex4).trans hex5).trans hex6
  have htr : (((((((purePcs [0x01a8#32, 0x01ac#32] ++
      [(0x01ae#32, .fifoPop 3 a0), (0x01b0#32, .fifoPop 3 a1),
       (0x01b2#32, .fifoPop 3 a2), (0x01b4#32, .fifoPop 3 a3)] ++
      purePcs ([0x01b6, 0x01b8, 0x01bc, 0x01c0, 0x01c4, 0x01c6, 0x01c8].map (BitVec.ofNat 32))) ++
      j0TailOffsets.map (fun d => (BitVec.ofNat 32 (0x0544 + d), BioIoOp.pure))) ++
      p1Loop7Tr 0x01cc) ++
      (purePcs ([0x0356, 0x0358, 0x035a, 0x035c, 0x035e].map (BitVec.ofNat 32)) ++
      [(0x0360#32, .fifoPop 3 a4), (0x0362#32, .fifoPop 3 a5),
       (0x0364#32, .fifoPop 3 a6), (0x0366#32, .fifoPop 3 a7)] ++
      purePcs ([0x0368, 0x036c, 0x0370, 0x0374, 0x0376, 0x0378, 0x037c, 0x037e, 0x0380,
        0x0384].map (BitVec.ofNat 32)))) ++
      j0TailOffsets.map (fun d => (BitVec.ofNat 32 (0x0544 + d), BioIoOp.pure))) ++
      p2Loop7Tr 0x0388) ++
      purePcs ([0x0532, 0x0534, 0x0536, 0x0538, 0x053a, 0x053c, 0x053e, 0x0540].map
        (BitVec.ofNat 32))) ++
      c3Reduce512Tr = c3FeMulTr [a0, a1, a2, a3, a4, a5, a6, a7] := by
    simp only [c3FeMulTr, List.append_assoc]
  rw [show (if (3 : CoreId) = 2 then 0x0540 else 0x0544) = 0x0544 from rfl,
    show (if (3 : CoreId) = 2 then (2 : FifoId) else 3) = 3 from rfl,
    show (if (3 : CoreId) = 0 then 0x0154 else 0x0388) = 0x0388 from rfl] at hcomp
  rw [htr] at hcomp
  exact ⟨c6, im6, hcomp, hld6,
    fun idx hspOut hdOut => by
      rw [hag46 idx (by rw [hdToNat]; omega), hag04 idx (by rw [hsp'Nat]; exact hspOut)],
    hred6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2', hc6_x10, ha2Eq⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
