/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedMul
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 0 `fe_mul` & `(3, 3, 2)` Split-Multiply Specifications (`X25519_4Bio.SplitMul`)

Zero-Kraken-TCB `CoreIoExec` proofs for:
1. `fe_mul_c0_exec`: Core 0 `fe_mul` (`0x00e4`, shared `MUL_WIN4_SH_PP_FAST_J0` + `MUL_A_FIFO x16`).
2. `fe_mul_3rows_push_exec`: parametric 3-row split multiplier (`C0 0x0328` pop `F0`/push `F3`,
   `C2 0x0574` pop `F2`/push `F1`) streaming exact `mul3Rows11 x b0 b1 b2` (11 words).
3. `fe_mul_lo2_3way_exec`: Core 3 `fe_mul_lo2_3way` (`0x0578 -> 0x07e4 -> ret`), merging rows 0..1
   with 11w from `F1` (C2) and 11w from `F3` (C0) and reducing modulo `p` to `z3'`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg bv32_even_and_not1 bv32_add_carry_eq)

@[expose] public section

/-! ## 1. Pure Trace Builders & Uniform-PC Lemmas -/

/-- Exact IO trace of `fe_mul_3rows_push` (parametric in `base`, `popFid`, `pushFid`). -/
def mul3RowsTr (base : Nat) (popFid pushFid : FifoId) (b0 b1 b2 : BitVec 32)
    (outs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match outs with
  | [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10] =>
    let w3 (pc : Nat) (o : BitVec 32) :=
      purePcs ([0, 4, 8, 12].map (fun d => BitVec.ofNat 32 (pc + d))) ++
      [(BitVec.ofNat 32 (pc + 14), .fifoPush pushFid o)] ++
      purePcs ([16, 20, 24, 28, 32, 34, 36, 40, 44, 46, 48, 52, 56, 58, 60, 64, 68, 70].map
        (fun d => BitVec.ofNat 32 (pc + d)))
    let lpHead := base + 60
    [(BitVec.ofNat 32 base, .pure),
     (BitVec.ofNat 32 (base + 2), .fifoPop popFid b0),
     (BitVec.ofNat 32 (base + 4), .fifoPop popFid b1),
     (BitVec.ofNat 32 (base + 6), .fifoPop popFid b2)] ++
    purePcs ([8, 12, 16, 20, 24].map (fun d => BitVec.ofNat 32 (base + d))) ++
    [(BitVec.ofNat 32 (base + 28), .fifoPush pushFid o0)] ++
    purePcs ([30, 32, 36, 40, 44, 48, 50, 52, 56, 58].map (fun d => BitVec.ofNat 32 (base + d))) ++
    w3 lpHead o1 ++
    purePcs [BitVec.ofNat 32 (lpHead + 72), BitVec.ofNat 32 (lpHead + 74)] ++
    w3 (lpHead + 76) o2 ++ w3 (lpHead + 148) o3 ++
    purePcs [BitVec.ofNat 32 (lpHead + 220), BitVec.ofNat 32 (lpHead + 222)] ++
    w3 lpHead o4 ++
    purePcs [BitVec.ofNat 32 (lpHead + 72), BitVec.ofNat 32 (lpHead + 74)] ++
    w3 (lpHead + 76) o5 ++ w3 (lpHead + 148) o6 ++
    purePcs [BitVec.ofNat 32 (lpHead + 220), BitVec.ofNat 32 (lpHead + 222)] ++
    w3 lpHead o7 ++
    purePcs [BitVec.ofNat 32 (lpHead + 72), BitVec.ofNat 32 (lpHead + 74)] ++
    [(BitVec.ofNat 32 (lpHead + 224), .fifoPush pushFid o8),
     (BitVec.ofNat 32 (lpHead + 226), .fifoPush pushFid o9),
     (BitVec.ofNat 32 (lpHead + 228), .fifoPush pushFid o10),
     (BitVec.ofNat 32 (lpHead + 230), .pure)]
  | _ => []

theorem mul3RowsTr_pcs (base : Nat) (popFid pushFid : FifoId) (b0 b1 b2 : BitVec 32)
    (outs : List (BitVec 32)) (h : outs.length = 11) :
    (mul3RowsTr base popFid pushFid b0 b1 b2 outs).map Prod.fst =
      (mul3RowsTr base popFid pushFid 0#32 0#32 0#32 (List.replicate 11 0#32)).map Prod.fst := by
  match outs, h with
  | [_, _, _, _, _, _, _, _, _, _, _], _ =>
    simp only [mul3RowsTr, List.replicate, List.map_append, List.map_cons, List.map_nil]

end

/-! ## 2. Shared Helpers -/

private theorem bv32_add_ofNat_sm (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem isCoreStackAddr_ofs_sm (cid : CoreId) (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem isLocalWordAddr_ofs_sm (base : BitVec 32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

private theorem bv32_idx_ofs_sm (base : BitVec 32) (k : Nat)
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

private theorem bv32_add16_ne (x : BitVec 32) : (x + 16#32 != x) = true := by
  rw [bne_iff_ne]
  intro h
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl] at h1
  have := x.isLt
  omega

private theorem bv32_idx_zero_sm (base : BitVec 32) (hhi : base.toNat + 4 ≤ 0x1000) :
    (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv32_sub_frame_sm (sp : BitVec 32) (fs : Nat) (negFs : BitVec 32)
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

private theorem imemAgreeOutside_mono_sm {im0 im1 : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (h : imemAgreeOutside im0 im1 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    imemAgreeOutside im0 im1 lo2 hi2 :=
  fun idx hidx => h idx (by
    rcases hidx with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega))

private theorem imemAgreeOutside_writeWord4 {im : Imem} {lo hi : Nat} {i0 i1 i2 i3 : BitVec 10}
    (v0 v1 v2 v3 : BitVec 32)
    (h0 : lo ≤ i0.toNat ∧ i0.toNat < hi) (h1 : lo ≤ i1.toNat ∧ i1.toNat < hi)
    (h2 : lo ≤ i2.toNat ∧ i2.toNat < hi) (h3 : lo ≤ i3.toNat ∧ i3.toNat < hi) :
    imemAgreeOutside im
      ((((im.writeWord i0 v0).writeWord i1 v1).writeWord i2 v2).writeWord i3 v3) lo hi :=
  (((imemAgreeOutside_writeWord h0.1 h0.2 v0).trans
    (imemAgreeOutside_writeWord h1.1 h1.2 v1)).trans
    (imemAgreeOutside_writeWord h2.1 h2.2 v2)).trans
    (imemAgreeOutside_writeWord h3.1 h3.2 v3)

private theorem bv32WmacPP_zero_w_sm (a0 bj prev : BitVec 32) :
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

private theorem bv32WmacPP_zero_prev_sm (a0 bj cin : BitVec 32) :
    bv32WmacPP a0 bj 0#32 cin =
      (a0 * bj + cin, bv32Mulhu a0 bj + if (a0 * bj + cin).ult cin then 1#32 else 0#32) := by
  unfold bv32WmacPP
  have h1 : (0#32 : BitVec 32) + (a0 * bj + cin) = a0 * bj + cin := BitVec.zero_add _
  have h2 : (a0 * bj + cin).ult (a0 * bj + cin) = false := by simp [BitVec.ult]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]

private theorem bv32WmacPP_z0_sm (a0 bj : BitVec 32) :
    bv32WmacPP a0 bj 0#32 0#32 = (a0 * bj, bv32Mulhu a0 bj) := by
  rw [bv32WmacPP_zero_prev_sm, BitVec.add_zero]
  have h : (a0 * bj).ult 0#32 = false := by simp [BitVec.ult]
  simp only [h, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]

private theorem bv32WmacPP_comm_sm (a b w c : BitVec 32) :
    let pLo := a * b
    let pHi := bv32Mulhu a b
    let s1 := pLo + c
    let s2 := w + s1
    let k1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
    let k2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
    bv32WmacPP a b w c = (s2, pHi + k1 + k2) := rfl

private theorem list_drop4_take8_append_drop8_sm {α : Type} (xs : List α) :
    (xs.take 8).drop 4 ++ xs.drop 8 = xs.drop 4 := by
  rw [List.drop_take, show 8 - 4 = 4 from rfl, show xs.drop 8 =
    (xs.drop 4).drop 4 by simp [List.drop_drop],
    List.take_append_drop]

private theorem bv32Win4Pass_peel_j0_sm (a0 a1 a2 a3 b0 : BitVec 32) (bs : List (BitVec 32))
    (p0 : BitVec 32) (ps : List (BitVec 32)) :
    let w0 := bv32WmacPP a0 b0 p0 0#32
    let w1 := bv32WmacPP a1 b0 0#32 w0.2
    let w2 := bv32WmacPP a2 b0 0#32 w1.2
    let w3 := bv32WmacPP a3 b0 0#32 w2.2
    bv32Win4Pass a0 a1 a2 a3 (b0 :: bs) (p0 :: ps) 0#32 0#32 0#32 0#32 =
      w0.1 :: bv32Win4Pass a0 a1 a2 a3 bs ps w1.1 w2.1 w3.1 w3.2 := rfl

private theorem win4Mul16_parts_sm (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) (b : List (BitVec 32)) :
    let p1 := bv32Win4Pass a0 a1 a2 a3 b (List.replicate 8 0#32) 0#32 0#32 0#32 0#32
    let p2 := bv32Win4Pass a4 a5 a6 a7 b (p1.drop 4) 0#32 0#32 0#32 0#32
    win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] b = p1.take 4 ++ p2.take 8 ++ p2.drop 8 := by
  simp only [win4Mul16, List.append_assoc, List.take_append_drop]

private theorem readWords_12_split_sm (im : Imem) (b : BitVec 32) :
    readWords im b 12 = readWords im b 4 ++ readWords im (b + 16#32) 8 := by
  simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]
  rfl

private theorem readWords_8_split_sm (im : Imem) (b : BitVec 32) :
    readWords im b 8 = readWords im b 4 ++ readWords im (b + 16#32) 4 := by
  simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]
  rfl

private theorem readWords_8_cons_sm (im : Imem) (b : BitVec 32) :
    readWords im b 8 = im.readWord (b.extractLsb' 2 10) :: readWords im (b + 4#32) 7 := rfl

/-! ## 3. Core 0 `fe_mul` (`0x00e4`, `MUL_WIN4_SH_PP_FAST_J0` + `MUL_A_FIFO x16`) -/

private noncomputable def c0MulProlAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00e4, .imm .addi .x2 .x2 (-56), 4), (0x00e8, .sw .x1 .x2 48, 2),
   (0x00ea, .sw .x10 .x2 52, 2)]

private noncomputable def c0MulZeroOps (pc : Nat) (i0 i1 i2 i3 : Int64) : List (Nat × MiniOp4 ×
    Nat) :=
  [(pc, .sw .x0 .x2 i0, 2), (pc + 2, .sw .x0 .x2 i1, 2),
   (pc + 4, .sw .x0 .x2 i2, 2), (pc + 6, .sw .x0 .x2 i3, 2)]

private noncomputable def c0MulProlPopOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00fc, .fifoPop .x8 0, 2), (0x00fe, .fifoPop .x9 0, 2),
   (0x0100, .fifoPop .x3 0, 2), (0x0102, .fifoPop .x4 0, 2),
   (0x0104, .bin .add .x11 .x0 .x2, 2), (0x0106, .nop, 2)]

private noncomputable def c0MulJ0AOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0108, .lw .x27 .x12 0, 4), (0x010c, .bin .mul .x13 .x8 .x27, 4),
   (0x0110, .bin .mulhu .x1 .x8 .x27, 4), (0x0114, .lw .x14 .x11 0, 2),
   (0x0116, .bin .add .x13 .x13 .x14, 2), (0x0118, .bin .sltu .x15 .x13 .x14, 4),
   (0x011c, .sw .x13 .x11 0, 2), (0x011e, .bin .add .x1 .x1 .x15, 2)]

private noncomputable def c0MulJ0BOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0120, .bin .mul .x6 .x9 .x27, 4), (0x0124, .bin .mulhu .x14 .x9 .x27, 4),
   (0x0128, .bin .add .x6 .x6 .x1, 2), (0x012a, .imm .addi .x10 .x0 2, 2),
   (0x012c, .bin .sltu .x15 .x6 .x1, 4), (0x0130, .bin .mul .x7 .x3 .x27, 4),
   (0x0134, .bin .mulhu .x1 .x3 .x27, 4), (0x0138, .bin .add .x14 .x14 .x15, 2)]

private noncomputable def c0MulJ0COps : List (Nat × MiniOp4 × Nat) :=
  [(0x013a, .bin .add .x7 .x7 .x14, 2), (0x013c, .bin .sltu .x15 .x7 .x14, 4),
   (0x0140, .bin .mul .x26 .x4 .x27, 4), (0x0144, .bin .mulhu .x5 .x4 .x27, 4),
   (0x0148, .bin .add .x1 .x1 .x15, 2), (0x014a, .bin .add .x26 .x26 .x1, 2),
   (0x014c, .bin .sltu .x15 .x26 .x1, 4), (0x0150, .bin .add .x5 .x5 .x15, 4)]

private noncomputable def c0MulEndChkOps : List (Nat × MiniOp4 × Nat) :=
  [(0x02fe, .imm .addi .x13 .x2 16, 2)]

private noncomputable def c0MulMidOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0304, .sw .x5 .x2 32, 2), (0x0306, .sw .x6 .x2 36, 2),
   (0x0308, .sw .x7 .x2 40, 2), (0x030a, .sw .x26 .x2 44, 2),
   (0x030c, .imm .addi .x12 .x12 (-16), 2), (0x030e, .fifoPop .x8 0, 2),
   (0x0310, .fifoPop .x9 0, 2), (0x0312, .fifoPop .x3 0, 2), (0x0314, .fifoPop .x4 0, 2)]

private noncomputable def c0MulTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0318, .bin .add .x3 .x0 .x5, 2), (0x031a, .bin .add .x27 .x0 .x6, 2),
   (0x031c, .bin .add .x6 .x0 .x7, 2), (0x031e, .bin .add .x13 .x0 .x26, 2),
   (0x0320, .lw .x10 .x2 52, 2), (0x0322, .lw .x1 .x2 48, 2)]

private theorem c0Mul_dec_1 :
    decodeSLBlock4 0 0x00e4 3 = some c0MulProlAOps ∧
    decodeSLBlock4 0 0x00ec 4 = some (c0MulZeroOps 0x00ec 0 4 8 12) ∧
    decodeSLBlock4 0 0x00f4 4 = some (c0MulZeroOps 0x00f4 16 20 24 28) ∧
    decodeSLBlock4 0 0x00fc 6 = some c0MulProlPopOps ∧
    decodeSLBlock4 0 0x0108 8 = some c0MulJ0AOps ∧
    decodeSLBlock4 0 0x0120 8 = some c0MulJ0BOps ∧
    decodeSLBlock4 0 0x013a 8 = some c0MulJ0COps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0Mul_dec_2 :
    decodeSLBlock4 0 0x02fe 1 = some c0MulEndChkOps ∧
    checkBranch4At 0 0x0300 1 .x11 .x13 24 4 = true ∧
    decodeSLBlock4 0 0x0304 9 = some c0MulMidOps ∧
    checkJal4At 0 0x0316 .x0 (-526) 2 = true ∧
    decodeSLBlock4 0 0x0318 6 = some c0MulTailOps ∧
    checkJal4At 0 0x0324 .x0 296 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0MulProlA_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00e4#32)
    (h48 : isCoreStackAddr 0 (c0.regs.X2 + 0xffffffc8#32 + 48#32))
    (h52 : isCoreStackAddr 0 (c0.regs.X2 + 0xffffffc8#32 + 52#32)) :
    let sp' := c0.regs.X2 + 0xffffffc8#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (purePcs [0x00e4#32, 0x00e8#32, 0x00ea#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = (im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
        ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10 ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x00ec#32 ∧ c1.regs.X2 = sp' ∧ c1.regs.X12 = c0.regs.X12 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 h52 ⊢
  subst tr; subst pw; subst pc'
  have hm56 : (-56 : Int64).toBitVec.setWidth 32 = 0xffffffc8#32 := by decide
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52' : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x00e4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 0 c0MulProlAOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c0MulProlAOps, Mini4Pre, execMini4, evalImmOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    simp only [hm56, h48', h52']
    exact ⟨trivial, h48, h52, trivial⟩
  have h := coreIoExec_of_slBlock4 0 3 0x00e4 c0MulProlAOps c0' im0 []
    c0Mul_dec_1.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c0MulProlAOps, execMini4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  simp only [hm56, h48', h52'] at hex hld
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, rfl, rfl, rfl⟩

private theorem c0MulZero4_exec (pc : Nat) (i0 i1 i2 i3 : Int64) (o0 o1 o2 o3 : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 0 pc 4 = some (c0MulZeroOps pc i0 i1 i2 i3))
    (ho : i0.toBitVec.setWidth 32 = o0 ∧ i1.toBitVec.setWidth 32 = o1 ∧
      i2.toBitVec.setWidth 32 = o2 ∧ i3.toBitVec.setWidth 32 = o3)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (h0 : isCoreStackAddr 0 (c0.regs.X2 + o0))
    (h1 : isCoreStackAddr 0 (c0.regs.X2 + o1))
    (h2 : isCoreStackAddr 0 (c0.regs.X2 + o2))
    (h3 : isCoreStackAddr 0 (c0.regs.X2 + o3)) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (purePcs ([0, 2, 4, 6].map (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = (((im0.writeWord ((c0.regs.X2 + o0).extractLsb' 2 10) 0#32).writeWord
        ((c0.regs.X2 + o1).extractLsb' 2 10) 0#32).writeWord
        ((c0.regs.X2 + o2).extractLsb' 2 10) 0#32).writeWord
        ((c0.regs.X2 + o3).extractLsb' 2 10) 0#32 ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 8) ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X12 = c0.regs.X12 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h0 h1 h2 h3 ⊢
  subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 0 (c0MulZeroOps pc i0 i1 i2 i3) c0' im0 [] := by
    dsimp only [SLBlock4Pre, c0MulZeroOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
    rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]
    exact ⟨h0, h1, h2, h3, trivial⟩
  have h := coreIoExec_of_slBlock4 0 4 pc (c0MulZeroOps pc i0 i1 i2 i3) c0' im0 [] hdec hload rfl
    rfl rfl hpre
  dsimp only [evalSLBlock4, c0MulZeroOps, execMini4, getSReg, BioRegs.get, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2] at hex hld
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_sm], rfl, rfl⟩

private theorem c0MulProlPop_exec (c0 : BioCoreState) (im0 : Imem) (a0 a1 a2 a3 : BitVec 32)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00fc#32) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 ([(0x00fc#32, .fifoPop 0 a0), (0x00fe#32, .fifoPop 0 a1),
        (0x0100#32, .fifoPop 0 a2), (0x0102#32, .fifoPop 0 a3)] ++ purePcs [0x0104#32, 0x0106#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0108#32 ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X2 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = a0 ∧ c1.regs.X9 = a1 ∧ c1.regs.X3 = a2 ∧ c1.regs.X4 = a3 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨0x00fc#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 0 c0MulProlPopOps c0' im0 [a0, a1, a2, a3] := by
    dsimp only [SLBlock4Pre, c0MulProlPopOps, Mini4Pre, execMini4, List.headD, List.tail, c0']
    exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 0 6 0x00fc c0MulProlPopOps c0' im0 [a0, a1, a2, a3]
    c0Mul_dec_1.2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c0MulProlPopOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h
  rcases h with ⟨hex, _, _, hnt1, hnp1⟩
  simp only [BitVec.zero_add] at hex
  exact ⟨_, hex, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0MulJ0_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0108#32)
    (hb0 : isLocalWordAddr c0.regs.X12) (hd0 : isCoreStackAddr 0 c0.regs.X11) :
    let b0 := im0.readWord (c0.regs.X12.extractLsb' 2 10)
    let p0 := im0.readWord (c0.regs.X11.extractLsb' 2 10)
    let w0 := bv32WmacPP c0.regs.X8 b0 p0 0#32
    let w1 := bv32WmacPP c0.regs.X9 b0 0#32 w0.2
    let w2 := bv32WmacPP c0.regs.X3 b0 0#32 w1.2
    let w3 := bv32WmacPP c0.regs.X4 b0 0#32 w2.2
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (purePcs ([0x0108, 0x010c, 0x0110, 0x0114, 0x0116, 0x0118, 0x011c, 0x011e,
        0x0120, 0x0124, 0x0128, 0x012a, 0x012c, 0x0130, 0x0134, 0x0138, 0x013a, 0x013c, 0x0140,
        0x0144, 0x0148, 0x014a, 0x014c, 0x0150].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X11.extractLsb' 2 10) w0.1 ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0154#32 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = 2#32 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X4 = c0.regs.X4 ∧
      c1.regs.X6 = w1.1 ∧ c1.regs.X7 = w2.1 ∧ c1.gpioMask = w3.1 ∧ c1.regs.X5 = w3.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hb0 hd0 ⊢
  subst tr; subst pw; subst pc'
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0108#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpreA : SLBlock4Pre 0 c0MulJ0AOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c0MulJ0AOps, Mini4Pre, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    simp only [h0', BitVec.add_zero]
    exact ⟨hb0, trivial, trivial, ⟨hd0.2.1, hd0.2.2⟩, trivial, trivial, hd0, trivial, trivial⟩
  have hA := coreIoExec_of_slBlock4 0 8 0x0108 c0MulJ0AOps c0' im0 []
    c0Mul_dec_1.2.2.2.2.1 hload rfl rfl rfl hpreA
  dsimp only [evalSLBlock4, c0MulJ0AOps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [h0', BitVec.add_zero] at hexA hldA
  let b0 := im0.readWord (x12.extractLsb' 2 10)
  let p0 := im0.readWord (x11.extractLsb' 2 10)
  let s0 := x8 * b0 + p0
  let k0 : BitVec 32 := if s0.ult p0 then 1#32 else 0#32
  let c0v := bv32Mulhu x8 b0 + k0
  let im1 := im0.writeWord (x11.extractLsb' 2 10) s0
  let cA : BioCoreState :=
    ⟨0x0120#32, ⟨c0v, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, s0, p0, k0⟩,
     gm, b0, false, none⟩
  have hpreB : SLBlock4Pre 0 c0MulJ0BOps cA im1 [] := by
    dsimp only [SLBlock4Pre, c0MulJ0BOps, Mini4Pre, execMini4]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hB := coreIoExec_of_slBlock4 0 8 0x0120 c0MulJ0BOps cA im1 []
    c0Mul_dec_1.2.2.2.2.2.1 hldA rfl rfl rfl hpreB
  dsimp only [evalSLBlock4, c0MulJ0BOps, execMini4, evalBinOp4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  let u1 := x9 * b0 + c0v
  let k1 : BitVec 32 := if u1.ult c0v then 1#32 else 0#32
  let c1v := bv32Mulhu x9 b0 + k1
  let cB : BioCoreState :=
    ⟨0x013a#32, ⟨bv32Mulhu x3 b0, x2, x3, x4, x5, u1, x3 * b0, x8, x9, 2#32, x11, x12, s0, c1v,
      k1⟩, gm, b0, false, none⟩
  have hpreC : SLBlock4Pre 0 c0MulJ0COps cB im1 [] := by
    dsimp only [SLBlock4Pre, c0MulJ0COps, Mini4Pre, execMini4]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hC := coreIoExec_of_slBlock4 0 8 0x013a c0MulJ0COps cB im1 []
    c0Mul_dec_1.2.2.2.2.2.2 hldB rfl rfl rfl hpreC
  dsimp only [evalSLBlock4, c0MulJ0COps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, cB] at hC
  rcases hC with ⟨hexC, hldC, _, _, _⟩
  rw [bv32WmacPP_zero_w_sm x8 b0 p0, bv32WmacPP_zero_prev_sm x9 b0,
    bv32WmacPP_zero_prev_sm x3 b0, bv32WmacPP_zero_prev_sm x4 b0]
  exact ⟨_, im1, (hexA.trans hexB).trans hexC, rfl, hldC, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0MulEndChk_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x02fe#32) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (purePcs [0x02fe#32, 0x0300#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if (c0.regs.X11 != c0.regs.X2 + 16#32) then 0x0318#32 else 0x0304#32) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      [c1.regs.X5, c1.regs.X6, c1.regs.X7, c1.gpioMask] =
        [c0.regs.X5, c0.regs.X6, c0.regs.X7, c0.gpioMask] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr; subst pw; subst pc'
  have h16' : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x02fe#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 0 c0MulEndChkOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c0MulEndChkOps, Mini4Pre, execMini4]; exact ⟨trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 0 1 0x02fe c0MulEndChkOps c0' im0 []
    c0Mul_dec_2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c0MulEndChkOps, execMini4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex1, hld1, _, _, _⟩
  simp only [h16'] at hex1
  let cMid : BioCoreState :=
    ⟨0x0300#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x2 + 16#32, x14, x15⟩,
     gm, em, false, none⟩
  have hex2 := coreIoExec_branch4_tgt 0 0x0300 1 .x11 .x13 24 4 0x0318#32 0x0304#32 cMid im0
    c0Mul_dec_2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
  exact ⟨_, hex1.trans hex2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0MulMid_exec (c0 : BioCoreState) (im0 : Imem) (a4 a5 a6 a7 : BitVec 32)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0304#32)
    (h32 : isCoreStackAddr 0 (c0.regs.X2 + 32#32))
    (h36 : isCoreStackAddr 0 (c0.regs.X2 + 36#32))
    (h40 : isCoreStackAddr 0 (c0.regs.X2 + 40#32))
    (h44 : isCoreStackAddr 0 (c0.regs.X2 + 44#32)) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (purePcs ([0x0304, 0x0306, 0x0308, 0x030a, 0x030c].map (BitVec.ofNat 32)) ++
        [(0x030e#32, .fifoPop 0 a4), (0x0310#32, .fifoPop 0 a5),
         (0x0312#32, .fifoPop 0 a6), (0x0314#32, .fifoPop 0 a7), (0x0316#32, .pure)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = (((im0.writeWord ((c0.regs.X2 + 32#32).extractLsb' 2 10) c0.regs.X5).writeWord
        ((c0.regs.X2 + 36#32).extractLsb' 2 10) c0.regs.X6).writeWord
        ((c0.regs.X2 + 40#32).extractLsb' 2 10) c0.regs.X7).writeWord
        ((c0.regs.X2 + 44#32).extractLsb' 2 10) c0.gpioMask ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0108#32 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = c0.regs.X12 + 0xfffffff0#32 ∧
      c1.regs.X8 = a4 ∧ c1.regs.X9 = a5 ∧ c1.regs.X3 = a6 ∧ c1.regs.X4 = a7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h32 h36 h40 h44 ⊢
  subst tr; subst pw; subst pc'
  have h32' : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h36' : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have h40' : (40 : Int64).toBitVec.setWidth 32 = 40#32 := by decide
  have h44' : (44 : Int64).toBitVec.setWidth 32 = 44#32 := by decide
  have hm16 : (-16 : Int64).toBitVec.setWidth 32 = 0xfffffff0#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0304#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 0 c0MulMidOps c0' im0 [a4, a5, a6, a7] := by
    dsimp only [SLBlock4Pre, c0MulMidOps, Mini4Pre, execMini4, evalImmOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
    simp only [h32', h36', h40', h44']
    exact ⟨h32, h36, h40, h44, trivial, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial⟩
  have h := coreIoExec_of_slBlock4 0 9 0x0304 c0MulMidOps c0' im0 [a4, a5, a6, a7]
    c0Mul_dec_2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c0MulMidOps, execMini4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h
  rcases h with ⟨hex1, hld1, _, _, _⟩
  simp only [h32', h36', h40', h44', hm16] at hex1 hld1
  let im1 := (((im0.writeWord ((x2 + 32#32).extractLsb' 2 10) x5).writeWord
    ((x2 + 36#32).extractLsb' 2 10) x6).writeWord
    ((x2 + 40#32).extractLsb' 2 10) x7).writeWord
    ((x2 + 44#32).extractLsb' 2 10) gm
  let cMid : BioCoreState :=
    ⟨0x0316#32, ⟨x1, x2, a6, a7, x5, x6, x7, a4, a5, x10, x11, x12 + 0xfffffff0#32, x13, x14,
      x15⟩, gm, em, false, none⟩
  have hex2 := coreIoExec_jal4_tgt 0 0x0316 .x0 (-526) 2 (0x0316#32 + 2#32) 0x0108#32 cMid im1
    c0Mul_dec_2.2.2.2.1 rfl (by decide) hld1 rfl rfl rfl
  exact ⟨_, im1, hex1.trans hex2, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0MulTail_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0318#32)
    (h48 : isLocalWordAddr (c0.regs.X2 + 48#32)) (h52 : isLocalWordAddr (c0.regs.X2 + 52#32)) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (purePcs ([0x0318, 0x031a, 0x031c, 0x031e, 0x0320, 0x0322, 0x0324].map
        (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (red512Cfg 0).1 ∧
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
    ⟨0x0318#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 0 c0MulTailOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c0MulTailOps, Mini4Pre, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    simp only [h48', h52']
    exact ⟨trivial, trivial, trivial, trivial, h52, h48, trivial⟩
  have h := coreIoExec_of_slBlock4 0 6 0x0318 c0MulTailOps c0' im0 []
    c0Mul_dec_2.2.2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c0MulTailOps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex1, hld1, _, _, _⟩
  simp only [h48', h52', BitVec.zero_add] at hex1
  let cMid : BioCoreState :=
    ⟨0x0324#32,
     ⟨im0.readWord ((x2 + 48#32).extractLsb' 2 10), x2, x5, x4, x5, x7, x7, x8, x9,
      im0.readWord ((x2 + 52#32).extractLsb' 2 10), x11, x12, gm, x14, x15⟩,
     gm, x6, false, none⟩
  have hex2 := coreIoExec_jal4_tgt 0 0x0324 .x0 296 2 (0x0324#32 + 2#32)
    (BitVec.ofNat 32 (red512Cfg 0).1) cMid im0 c0Mul_dec_2.2.2.2.2.2 rfl (by decide) hld1 rfl rfl
      rfl
  exact ⟨_, hex1.trans hex2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Complete Core 0 `fe_mul` (`0x00e4`) Specification (Zero-Kraken-TCB).** -/
theorem fe_mul_c0_exec (c0 : BioCoreState) (im0 : Imem) (a : List (BitVec 32)) (ha : a.length = 8)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00e4#32)
    (hspLo : coreStackBase 0 + 56 ≤ c0.regs.X2.toNat)
    (hspHi : c0.regs.X2.toNat ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase 0 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdDisj : c0.regs.X10.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 56) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X10.toNat / 4)
    (hbDisj : c0.regs.X12.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 56) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X12.toNat / 4) :
    let b := readWords im0 c0.regs.X12 8
    let res := reduce512_8 (win4Mul16 a b)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (c0FeMulTr a) (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0.regs.X2.toNat - 56) / 4 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 c0.regs.X10 8 = res ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  have hspF := bv32_sub_frame_sm c0.regs.X2 56 0xffffffc8#32 (by omega) hspHi (by decide)
  let sp' := c0.regs.X2 + 0xffffffc8#32
  have hsp'Nat : sp'.toNat = c0.regs.X2.toNat - 56 := hspF.1
  have hsp'Lo : coreStackBase 0 ≤ sp'.toNat := by omega
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hspIdx : ∀ k : Nat, k < 14 →
      ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = sp'.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs_sm sp' k (by omega) hsp'Al
  have hspS : ∀ k : Nat, k < 14 → isCoreStackAddr 0 (sp' + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs_sm 0 sp' (4 * k) hsp'Lo (by omega) hsp'Al (by omega)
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
      have := bv32_idx_zero_sm c0.regs.X12 (by omega)
      rcases hbDisj with h | h <;> omega)
  -- Step 1: Prologue (save ra/a0, zero 0..28(sp'), pop a0..a3)
  have he1a := c0MulProlA_exec c0 im0 hload hnt hnp hpc (hspS 12 (by decide)) (hspS 13 (by decide))
  rcases he1a with ⟨c1a, imA, hex1a, himA, hld1a, hnt1a, hnp1a, hc1a_pc, hc1a_x2, hc1a_x12⟩
  change imA = (im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
    ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10 at himA
  change c1a.regs.X2 = sp' at hc1a_x2
  have hag0A : imemAgreeOutside im0 imA (sp'.toNat / 4) (c0.regs.X2.toNat / 4) := by
    rw [himA]
    have h12 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 := hspIdx 12 (by decide)
    have h13 : ((sp' + 52#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 13 := hspIdx 13 (by decide)
    exact (imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X1).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X10)
  have he1z0 := c0MulZero4_exec 0x00ec 0 4 8 12 0#32 4#32 8#32 12#32 c1a imA c0Mul_dec_1.2.1
    ⟨by decide, by decide, by decide, by decide⟩ hld1a hnt1a hnp1a hc1a_pc
    (by rw [hc1a_x2]; exact hspS 0 (by decide)) (by rw [hc1a_x2]; exact hspS 1 (by decide))
    (by rw [hc1a_x2]; exact hspS 2 (by decide)) (by rw [hc1a_x2]; exact hspS 3 (by decide))
  rcases he1z0 with ⟨c1z0, imZ0, hex1z0, himZ0, hld1z0, hnt1z0, hnp1z0, hc1z0_pc, hc1z0_x2,
    hc1z0_x12⟩
  rw [hc1a_x2] at himZ0 hc1z0_x2
  rw [hc1a_x12] at hc1z0_x12
  have hagAZ0 : imemAgreeOutside imA imZ0 (sp'.toNat / 4) (sp'.toNat / 4 + 4) := by
    rw [himZ0]
    have h0 : ((sp' + 0#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 0 := hspIdx 0 (by decide)
    have h1 : ((sp' + 4#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 1 := hspIdx 1 (by decide)
    have h2 : ((sp' + 8#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 2 := hspIdx 2 (by decide)
    have h3 : ((sp' + 12#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 3 := hspIdx 3 (by decide)
    exact imemAgreeOutside_writeWord4 0#32 0#32 0#32 0#32
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have he1z1 :=
    c0MulZero4_exec 0x00f4 16 20 24 28 16#32 20#32 24#32 28#32 c1z0 imZ0 c0Mul_dec_1.2.2.1
    ⟨by decide, by decide, by decide, by decide⟩ hld1z0 hnt1z0 hnp1z0 hc1z0_pc
    (by rw [hc1z0_x2]; exact hspS 4 (by decide)) (by rw [hc1z0_x2]; exact hspS 5 (by decide))
    (by rw [hc1z0_x2]; exact hspS 6 (by decide)) (by rw [hc1z0_x2]; exact hspS 7 (by decide))
  rcases he1z1 with ⟨c1z1, imZ, hex1z1, himZ, hld1z1, hnt1z1, hnp1z1, hc1z1_pc, hc1z1_x2, hc1z1_x12⟩
  rw [hc1z0_x2] at himZ hc1z1_x2
  rw [hc1z0_x12] at hc1z1_x12
  have hagZ0Z : imemAgreeOutside imZ0 imZ (sp'.toNat / 4 + 4) (sp'.toNat / 4 + 8) := by
    rw [himZ]
    have h4 : ((sp' + 16#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 4 := hspIdx 4 (by decide)
    have h5 : ((sp' + 20#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 5 := hspIdx 5 (by decide)
    have h6 : ((sp' + 24#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 6 := hspIdx 6 (by decide)
    have h7 : ((sp' + 28#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 7 := hspIdx 7 (by decide)
    exact imemAgreeOutside_writeWord4 0#32 0#32 0#32 0#32
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hagAZ : imemAgreeOutside imA imZ (sp'.toNat / 4) (sp'.toNat / 4 + 8) :=
    (imemAgreeOutside_mono_sm hagAZ0 (Nat.le_refl _) (by omega)).trans
      (imemAgreeOutside_mono_sm hagZ0Z (by omega) (Nat.le_refl _))
  have hag0Z : imemAgreeOutside im0 imZ (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag0A.trans (imemAgreeOutside_mono_sm hagAZ (Nat.le_refl _) (by omega))
  have himZ_zeros : readWords imZ sp' 8 = List.replicate 8 0#32 := by
    have h04 : readWords imZ sp' 4 = List.replicate 4 0#32 := by
      rw [readWords_eq_of_agreeOutside hagZ0Z (by omega) hsp'Al (Or.inl (by omega))]
      simp only [readWords, BitVec.add_assoc, himZ0, readWord_writeWord_ite,
        show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
        show (8#32 : BitVec 32) + 4#32 = 12#32 from rfl,
        BitVec.add_zero, List.replicate]
      have hn01 := hne_sp 0 1 (by decide) (by decide) (by decide)
      have hn02 := hne_sp 0 2 (by decide) (by decide) (by decide)
      have hn03 := hne_sp 0 3 (by decide) (by decide) (by decide)
      have hn12 := hne_sp 1 2 (by decide) (by decide) (by decide)
      have hn13 := hne_sp 1 3 (by decide) (by decide) (by decide)
      have hn23 := hne_sp 2 3 (by decide) (by decide) (by decide)
      simp only [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at hn01 hn02 hn03
      simp only [beq_false_of_ne hn01, beq_false_of_ne hn02, beq_false_of_ne hn03,
        beq_false_of_ne hn12, beq_false_of_ne hn13, beq_false_of_ne hn23,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have h48 : readWords imZ (sp' + 16#32) 4 = List.replicate 4 0#32 := by
      simp only [readWords, BitVec.add_assoc, himZ, readWord_writeWord_ite,
        show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
        show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl,
        show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl, List.replicate,
        beq_false_of_ne (hne_sp 4 7 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 4 6 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 4 5 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 5 7 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 5 6 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne_sp 6 7 (by decide) (by decide) (by decide)),
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [readWords_8_split_sm, h04, h48]
    rfl
  have he1p := c0MulProlPop_exec c1z1 imZ a0 a1 a2 a3 hld1z1 hnt1z1 hnp1z1 hc1z1_pc
  rcases he1p with ⟨c1p, hex1p, hnt1p, hnp1p, hc1p_pc, hc1p_x2, hc1p_x11, hc1p_x12,
    hc1p_x8, hc1p_x9, hc1p_x3, hc1p_x4⟩
  rw [hc1z1_x2] at hc1p_x2 hc1p_x11
  rw [hc1z1_x12] at hc1p_x12
  -- Step 2: Pass 1 `j=0` + `p2Loop7_exec 0`
  have he1j0 := c0MulJ0_exec c1p imZ hld1z1 hnt1p hnp1p hc1p_pc
    (by rw [hc1p_x12]; exact ⟨by omega, hbAl⟩)
    (by rw [hc1p_x11]; exact ⟨hsp'Lo, by omega, hsp'Al⟩)
  rcases he1j0 with ⟨c1j, im1, hex1j, him1, hld1j, hnt1j, hnp1j, hc1j_pc, hc1j_x2, hc1j_x10,
    hc1j_x11,
    hc1j_x12, hc1j_x8, hc1j_x9, hc1j_x3, hc1j_x4, hc1j_x6, hc1j_x7, hc1j_gm, hc1j_x5⟩
  rw [hc1p_x2] at hc1j_x2
  rw [hc1p_x11] at him1 hc1j_x11 hc1j_x6 hc1j_x7 hc1j_gm hc1j_x5
  rw [hc1p_x12] at him1 hc1j_x12 hc1j_x6 hc1j_x7 hc1j_gm hc1j_x5
  rw [hc1p_x8] at him1 hc1j_x8 hc1j_x6 hc1j_x7 hc1j_gm hc1j_x5
  rw [hc1p_x9] at hc1j_x9 hc1j_x6 hc1j_x7 hc1j_gm hc1j_x5
  rw [hc1p_x3] at hc1j_x3 hc1j_x7 hc1j_gm hc1j_x5
  rw [hc1p_x4] at hc1j_x4 hc1j_gm hc1j_x5
  have hz0Rd : imZ.readWord (sp'.extractLsb' 2 10) = 0#32 := by
    have := congrArg (fun l => l.headD 0#32) himZ_zeros
    simpa only [readWords, List.headD_cons, List.replicate] using this
  have hb0Z := hb0Rd imZ hag0Z
  let b0 := im0.readWord (c0.regs.X12.extractLsb' 2 10)
  rw [hb0Z, hz0Rd] at him1 hc1j_x6 hc1j_x7 hc1j_gm hc1j_x5
  have hagZ1 : imemAgreeOutside imZ im1 (sp'.toNat / 4) (sp'.toNat / 4 + 1) := by
    rw [him1]
    have h0 : (sp'.extractLsb' 2 10).toNat = sp'.toNat / 4 := bv32_idx_zero_sm sp' (by omega)
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag01 : imemAgreeOutside im0 im1 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag0Z.trans (imemAgreeOutside_mono_sm hagZ1 (Nat.le_refl _) (by omega))
  have he2 := p2Loop7_exec 0 (Or.inl rfl) c1j im1 hld1j hnt1j hnp1j hc1j_pc hc1j_x10
    (by rw [hc1j_x12]; exact hbHi) (by rw [hc1j_x12]; exact hbAl)
    (by rw [hc1j_x11]; exact hsp'Lo) (by rw [hc1j_x11]; omega) (by rw [hc1j_x11]; exact hsp'Al)
    (by rw [hc1j_x11,
      hc1j_x12]; rcases hbDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rcases he2 with ⟨c2, im2, hex2, hld2, hag12, hp1Mem7, hnt2, hnp2, hc2_pc, hc2_x2, hc2_x11,
    hc2_x12, _, hp1Regs⟩
  rw [hc1j_x2] at hc2_x2
  rw [hc1j_x11] at hag12 hp1Mem7 hp1Regs hc2_x11
  rw [hc1j_x12] at hc2_x12 hp1Mem7 hp1Regs
  rw [hbRd im1 hag01, hc1j_x8, hc1j_x9, hc1j_x3, hc1j_x4, hc1j_x6, hc1j_x7, hc1j_gm,
    hc1j_x5] at hp1Mem7 hp1Regs
  have hag02 : imemAgreeOutside im0 im2 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag01.trans (imemAgreeOutside_mono_sm hag12 (by omega) (by omega))
  have him1_drop1 : (readWords im1 sp' 8).drop 1 = List.replicate 7 0#32 := by
    rw [readWords_8_cons_sm im1, List.drop_succ_cons, List.drop_zero]
    have h4 : (sp' + 4#32).toNat = sp'.toNat + 4 := by
      rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
    have heq := readWords_eq_of_agreeOutside (base := sp' + 4#32) (n := 7) hagZ1
      (by omega) (by omega) (Or.inr (by omega))
    rw [heq]
    have := congrArg (List.drop 1) himZ_zeros
    simpa only [readWords_8_cons_sm, List.drop_succ_cons, List.drop_zero, List.replicate] using this
  have hp1Mem : readWords im2 sp' 8 =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).take 8 := by
    have h0_2 : im2.readWord (sp'.extractLsb' 2 10) = (bv32WmacPP a0 b0 0#32 0#32).1 := by
      have h0 : (sp'.extractLsb' 2 10).toNat = sp'.toNat / 4 := bv32_idx_zero_sm sp' (by omega)
      rw [hag12 _ (Or.inl (by omega)), him1]
      simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
      rfl
    rw [readWords_8_cons_sm, h0_2, hp1Mem7, him1_drop1, readWords_8_cons_sm im0 c0.regs.X12]
    rw [show List.replicate 8 (0#32 : BitVec 32) = 0#32 :: List.replicate 7 0#32 from rfl,
      bv32Win4Pass_peel_j0_sm]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons]
    rfl
  have hp1Regs' : [c2.regs.X5, c2.regs.X6, c2.regs.X7, c2.gpioMask] =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).drop 8 := by
    rw [hp1Regs, him1_drop1, readWords_8_cons_sm im0 c0.regs.X12]
    rw [show List.replicate 8 (0#32 : BitVec 32) = 0#32 :: List.replicate 7 0#32 from rfl,
      bv32Win4Pass_peel_j0_sm]
    simp only [List.drop_succ_cons, List.drop_zero]
  -- Step 3: End check (Pass 1: `a1 = sp' + 16`, branch NOT taken -> `0x0304`) + Mid block
  have he2c := c0MulEndChk_exec c2 im2 hld2 hnt2 hnp2 hc2_pc
  rcases he2c with ⟨c2c, hex2c, hnt2c, hnp2c, hc2c_pc, hc2c_x2, hc2c_x11, hc2c_x12, hc2c_regs⟩
  rw [hc2_x2, hc2_x11, bne_self_eq_false] at hc2c_pc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc2c_pc
  rw [hc2_x2] at hc2c_x2
  rw [hc2_x11] at hc2c_x11
  rw [hc2_x12] at hc2c_x12
  have he3m := c0MulMid_exec c2c im2 a4 a5 a6 a7 hld2 hnt2c hnp2c hc2c_pc
    (by rw [hc2c_x2]; exact hspS 8 (by decide)) (by rw [hc2c_x2]; exact hspS 9 (by decide))
    (by rw [hc2c_x2]; exact hspS 10 (by decide)) (by rw [hc2c_x2]; exact hspS 11 (by decide))
  rcases he3m with ⟨c3, imB, hex3m, himB, hld3m, hnt3m, hnp3m, hc3_pc, hc3_x2, hc3_x11, hc3_x12,
    hc3_x8, hc3_x9, hc3_x3, hc3_x4⟩
  have hr2c : c2c.regs.X5 = c2.regs.X5 ∧ c2c.regs.X6 = c2.regs.X6 ∧ c2c.regs.X7 = c2.regs.X7 ∧
      c2c.gpioMask = c2.gpioMask := by
    simp only [List.cons.injEq, and_true] at hc2c_regs
    exact ⟨hc2c_regs.1, hc2c_regs.2.1, hc2c_regs.2.2.1, hc2c_regs.2.2.2⟩
  rw [hc2c_x2] at himB hc3_x2
  rw [hr2c.1, hr2c.2.1, hr2c.2.2.1, hr2c.2.2.2] at himB
  rw [hc2c_x11] at hc3_x11
  have h16m : c0.regs.X12 + 16#32 + 0xfffffff0#32 = c0.regs.X12 := by
    rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 0xfffffff0#32 = 0#32 by decide,
      BitVec.add_zero]
  rw [hc2c_x12, h16m] at hc3_x12
  have hag2B : imemAgreeOutside im2 imB (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) := by
    rw [himB]
    have h8 : ((sp' + 32#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 8 := hspIdx 8 (by decide)
    have h9 : ((sp' + 36#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 9 := hspIdx 9 (by decide)
    have h10 : ((sp' + 40#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 10 := hspIdx 10 (by decide)
    have h11 : ((sp' + 44#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 11 := hspIdx 11 (by decide)
    exact imemAgreeOutside_writeWord4 c2.regs.X5 c2.regs.X6 c2.regs.X7 c2.gpioMask
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hag0B : imemAgreeOutside im0 imB (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag02.trans (imemAgreeOutside_mono_sm hag2B (by omega) (by omega))
  -- Step 4: Pass 2 `j=0` + `p2Loop7_exec 0`
  have he3j0 := c0MulJ0_exec c3 imB hld3m hnt3m hnp3m hc3_pc
    (by rw [hc3_x12]; exact ⟨by omega, hbAl⟩)
    (by rw [hc3_x11]; exact hspS 4 (by decide))
  rcases he3j0 with ⟨c3j, im3, hex3j, him3, hld3j, hnt3j, hnp3j, hc3j_pc, hc3j_x2, hc3j_x10,
    hc3j_x11,
    hc3j_x12, hc3j_x8, hc3j_x9, hc3j_x3, hc3j_x4, hc3j_x6, hc3j_x7, hc3j_gm, hc3j_x5⟩
  rw [hc3_x2] at hc3j_x2
  rw [hc3_x11] at him3 hc3j_x11 hc3j_x6 hc3j_x7 hc3j_gm hc3j_x5
  rw [hc3_x12] at him3 hc3j_x12 hc3j_x6 hc3j_x7 hc3j_gm hc3j_x5
  rw [hc3_x8] at him3 hc3j_x8 hc3j_x6 hc3j_x7 hc3j_gm hc3j_x5
  rw [hc3_x9] at hc3j_x9 hc3j_x6 hc3j_x7 hc3j_gm hc3j_x5
  rw [hc3_x3] at hc3j_x3 hc3j_x7 hc3j_gm hc3j_x5
  rw [hc3_x4] at hc3j_x4 hc3j_gm hc3j_x5
  have hb0B := hb0Rd imB hag0B
  rw [hb0B] at him3 hc3j_x6 hc3j_x7 hc3j_gm hc3j_x5
  let p4 := imB.readWord ((sp' + 16#32).extractLsb' 2 10)
  have hagB3 : imemAgreeOutside imB im3 (sp'.toNat / 4 + 4) (sp'.toNat / 4 + 5) := by
    rw [him3]
    have h4 : ((sp' + 16#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 4 := hspIdx 4 (by decide)
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag03 : imemAgreeOutside im0 im3 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag0B.trans (imemAgreeOutside_mono_sm hagB3 (by omega) (by omega))
  have hsp16Nat : (sp' + 16#32).toNat = sp'.toNat + 16 := by
    rw [BitVec.toNat_add]; have : (16#32 : BitVec 32).toNat = 16 := rfl; omega
  have he4 := p2Loop7_exec 0 (Or.inl rfl) c3j im3 hld3j hnt3j hnp3j hc3j_pc hc3j_x10
    (by rw [hc3j_x12]; exact hbHi) (by rw [hc3j_x12]; exact hbAl)
    (by rw [hc3j_x11, hsp16Nat]; omega) (by rw [hc3j_x11, hsp16Nat]; omega)
    (by rw [hc3j_x11, hsp16Nat]; omega)
    (by rw [hc3j_x11, hc3j_x12,
      hsp16Nat]; rcases hbDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rcases he4 with ⟨c4, im4, hex4, hld4, hag34, hp2Mem7, hnt4, hnp4, hc4_pc, hc4_x2, hc4_x11,
    _, _, hp2Regs⟩
  rw [hc3j_x2] at hc4_x2
  rw [hc3j_x11] at hag34 hp2Mem7 hp2Regs hc4_x11
  rw [hc3j_x12] at hp2Mem7 hp2Regs
  rw [hbRd im3 hag03, hc3j_x8, hc3j_x9, hc3j_x3, hc3j_x4, hc3j_x6, hc3j_x7, hc3j_gm,
    hc3j_x5] at hp2Mem7 hp2Regs
  rw [hsp16Nat] at hag34
  have hag04 : imemAgreeOutside im0 im4 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag03.trans (imemAgreeOutside_mono_sm hag34 (by omega) (by omega))
  -- Step 5: End check (Pass 2: `a1 = sp' + 32 ≠ sp' + 16`, branch TAKEN -> `0x0318`) + Tail +
  -- `reduce512`
  have he4c := c0MulEndChk_exec c4 im4 hld4 hnt4 hnp4 hc4_pc
  rcases he4c with ⟨c4c, hex4c, hnt4c, hnp4c, hc4c_pc, hc4c_x2, _, _, hc4c_regs⟩
  have hne32 : (sp' + 16#32 + 16#32 != sp' + 16#32) = true := bv32_add16_ne (sp' + 16#32)
  rw [hc4_x2, hc4_x11, hne32] at hc4c_pc
  simp only [↓reduceIte] at hc4c_pc
  rw [hc4_x2] at hc4c_x2
  have he5 := c0MulTail_exec c4c im4 hld4 hnt4c hnp4c hc4c_pc
    (by rw [hc4c_x2]; exact ⟨(hspS 12 (by decide)).2.1, (hspS 12 (by decide)).2.2⟩)
    (by rw [hc4c_x2]; exact ⟨(hspS 13 (by decide)).2.1, (hspS 13 (by decide)).2.2⟩)
  rcases he5 with ⟨c5, hex5, hnt5, hnp5, hc5_pc, hc5_x2, hc5_x1, hc5_x10, hc5_hi⟩
  rw [hc4c_x2] at hc5_x2 hc5_x1 hc5_x10
  rw [hc4c_regs] at hc5_hi
  have h48_4 : im4.readWord ((sp' + 48#32).extractLsb' 2 10) = c0.regs.X1 := by
    have h12 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 := hspIdx 12 (by decide)
    rw [hag34 _ (Or.inr (by omega)), hagB3 _ (Or.inr (by omega)), hag2B _ (Or.inr (by omega)),
      hag12 _ (Or.inr (by omega)), hagZ1 _ (Or.inr (by omega)), hagAZ _ (Or.inr (by omega))]
    simp only [himA, readWord_writeWord_ite,
      beq_false_of_ne (hne_sp 12 13 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have h52_4 : im4.readWord ((sp' + 52#32).extractLsb' 2 10) = c0.regs.X10 := by
    have h13 : ((sp' + 52#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 13 := hspIdx 13 (by decide)
    rw [hag34 _ (Or.inr (by omega)), hagB3 _ (Or.inr (by omega)), hag2B _ (Or.inr (by omega)),
      hag12 _ (Or.inr (by omega)), hagZ1 _ (Or.inr (by omega)), hagAZ _ (Or.inr (by omega))]
    simp only [himA, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  rw [h48_4] at hc5_x1
  rw [h52_4] at hc5_x10
  have he6 := reduce512_exec 0 (Or.inl rfl) c5 im4 hld4 hnt5 hnp5 hc5_pc
    (by rw [hc5_x2]; exact hsp'Lo) (by rw [hc5_x2]; omega) (by rw [hc5_x2]; exact hsp'Al)
    (by rw [hc5_x10]; exact hdLo) (by rw [hc5_x10]; exact hdHi) (by rw [hc5_x10]; exact hdAl)
    (by rw [hc5_x2, hc5_x10,
      hsp'Nat]; rcases hdDisj with h | h; exact Or.inl h; exact Or.inr (by omega))
  rcases he6 with ⟨c6, im6, hex6, hld6, hag46, hred6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2,
    _, _, _, hc6_x10, _, _, _, _⟩
  rw [hc5_x10] at hag46 hred6 hc6_x10
  rw [hc5_x1] at hc6_pc hc6_x1
  rw [hc5_x2] at hred6 hc6_x2
  rw [hc5_hi] at hred6
  have hc6_x2' : c6.regs.X2 = c0.regs.X2 := hc6_x2.trans hspF.2
  have himB_8 : readWords imB (sp' + 16#32) 8 =
      (bv32Win4Pass a0 a1 a2 a3 (readWords im0 c0.regs.X12 8) (List.replicate 8 0#32)
        0#32 0#32 0#32 0#32).drop 4 := by
    have hlo4 : readWords imB (sp' + 16#32) 4 = readWords im2 (sp' + 16#32) 4 :=
      readWords_eq_of_agreeOutside hag2B (by rw [hsp16Nat]; omega) (by rw [hsp16Nat]; omega)
        (Or.inl (by rw [hsp16Nat]; omega))
    have hhi4 : readWords imB (sp' + 32#32) 4 = [c2.regs.X5, c2.regs.X6, c2.regs.X7,
      c2.gpioMask] := by
      simp only [readWords, BitVec.add_assoc, himB, readWord_writeWord_ite,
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
      rw [readWords_8_split_sm, List.drop_append_of_le_length (by simp [readWords])]
      simp [readWords]
    rw [readWords_8_split_sm, show sp' + 16#32 + 16#32 = sp' + 32#32 by rw [BitVec.add_assoc]; rfl,
      hlo4, hhi4, hp1Regs', hdrop, hp1Mem]
    exact list_drop4_take8_append_drop8_sm _
  have him3_drop1 : (readWords im3 (sp' + 16#32) 8).drop 1 = (readWords imB (sp' +
    16#32) 8).drop 1 := by
    rw [readWords_8_cons_sm im3, readWords_8_cons_sm imB, List.drop_succ_cons, List.drop_succ_cons,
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
    rw [readWords_8_cons_sm, h4_4, hp2Mem7, him3_drop1, readWords_8_cons_sm im0 c0.regs.X12,
      readWords_8_cons_sm imB (sp' + 16#32), bv32Win4Pass_peel_j0_sm]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons]
    rfl
  have hp2Regs' : [c4.regs.X5, c4.regs.X6, c4.regs.X7, c4.gpioMask] =
      (bv32Win4Pass a4 a5 a6 a7 (readWords im0 c0.regs.X12 8) (readWords imB (sp' + 16#32) 8)
        0#32 0#32 0#32 0#32).drop 8 := by
    rw [hp2Regs, him3_drop1, readWords_8_cons_sm im0 c0.regs.X12,
      readWords_8_cons_sm imB (sp' + 16#32), bv32Win4Pass_peel_j0_sm]
    simp only [List.drop_succ_cons, List.drop_zero]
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
      rw [readWords_8_split_sm, List.take_append_of_le_length (by simp [readWords])]
      simp [readWords]
    rw [h43, h3B, hB2, htk, hp1Mem, List.take_take]
    rfl
  have h16Eq : readWords im4 sp' 12 ++ [c4.regs.X5, c4.regs.X6, c4.regs.X7, c4.gpioMask] =
      win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] (readWords im0 c0.regs.X12 8) := by
    rw [readWords_12_split_sm, him4_lo4, hp2Mem, hp2Regs', himB_8, win4Mul16_parts_sm]
  rw [h16Eq] at hred6
  have hcomp :=
    (((((((((((hex1a.trans hex1z0).trans hex1z1).trans hex1p).trans hex1j).trans hex2).trans
    hex2c).trans hex3m).trans hex3j).trans hex4).trans hex4c).trans hex5).trans hex6
  have htr : (((((((((((purePcs [0x00e4#32, 0x00e8#32, 0x00ea#32] ++
      purePcs ([0, 2, 4, 6].map (fun d => BitVec.ofNat 32 (0x00ec + d)))) ++
      purePcs ([0, 2, 4, 6].map (fun d => BitVec.ofNat 32 (0x00f4 + d)))) ++
      ([(0x00fc#32, .fifoPop 0 a0), (0x00fe#32, .fifoPop 0 a1),
        (0x0100#32, .fifoPop 0 a2), (0x0102#32, .fifoPop 0 a3)] ++
        purePcs [0x0104#32, 0x0106#32])) ++
      purePcs ([0x0108, 0x010c, 0x0110, 0x0114, 0x0116, 0x0118, 0x011c, 0x011e, 0x0120,
        0x0124, 0x0128, 0x012a, 0x012c, 0x0130, 0x0134, 0x0138, 0x013a, 0x013c, 0x0140, 0x0144,
        0x0148, 0x014a, 0x014c, 0x0150].map (BitVec.ofNat 32))) ++
      p2Loop7Tr 0x0154) ++
      purePcs [0x02fe#32, 0x0300#32]) ++
      (purePcs ([0x0304, 0x0306, 0x0308, 0x030a, 0x030c].map (BitVec.ofNat 32)) ++
       [(0x030e#32, .fifoPop 0 a4), (0x0310#32, .fifoPop 0 a5),
        (0x0312#32, .fifoPop 0 a6), (0x0314#32, .fifoPop 0 a7), (0x0316#32, .pure)])) ++
      purePcs ([0x0108, 0x010c, 0x0110, 0x0114, 0x0116, 0x0118, 0x011c, 0x011e, 0x0120,
        0x0124, 0x0128, 0x012a, 0x012c, 0x0130, 0x0134, 0x0138, 0x013a, 0x013c, 0x0140, 0x0144,
        0x0148, 0x014a, 0x014c, 0x0150].map (BitVec.ofNat 32))) ++
      p2Loop7Tr 0x0154) ++
      purePcs [0x02fe#32, 0x0300#32]) ++
      purePcs ([0x0318, 0x031a, 0x031c, 0x031e, 0x0320, 0x0322, 0x0324].map (BitVec.ofNat 32))) ++
      reduce512Tr 0x044c = c0FeMulTr [a0, a1, a2, a3, a4, a5, a6, a7] := by
    have h0 : ∀ rest : List (BitVec 32 × BioIoOp),
        purePcs [0x00e4#32, 0x00e8#32, 0x00ea#32] ++
        (purePcs ([0, 2, 4, 6].map (fun d => BitVec.ofNat 32 (0x00ec + d))) ++
        (purePcs ([0, 2, 4, 6].map (fun d => BitVec.ofNat 32 (0x00f4 + d))) ++ rest)) =
        purePcs ([0x00e4, 0x00e8, 0x00ea, 0x00ec, 0x00ee, 0x00f0, 0x00f2, 0x00f4, 0x00f6,
          0x00f8, 0x00fa].map (BitVec.ofNat 32)) ++ rest := fun rest => by
      rw [← List.append_assoc, ← List.append_assoc]
      rfl
    have h1 : ∀ rest : List (BitVec 32 × BioIoOp),
        purePcs [0x02fe#32, 0x0300#32] ++
        (purePcs ([0x0304, 0x0306, 0x0308, 0x030a, 0x030c].map (BitVec.ofNat 32)) ++ rest) =
        purePcs ([0x02fe, 0x0300, 0x0304, 0x0306, 0x0308, 0x030a, 0x030c].map (BitVec.ofNat 32)) ++
          rest := fun rest => by
      rw [← List.append_assoc]
      rfl
    have h2 : ∀ rest : List (BitVec 32 × BioIoOp),
        purePcs [0x02fe#32, 0x0300#32] ++
        (purePcs ([0x0318, 0x031a, 0x031c, 0x031e, 0x0320, 0x0322, 0x0324].map (BitVec.ofNat 32)) ++
          rest) =
        purePcs ([0x02fe, 0x0300, 0x0318, 0x031a, 0x031c, 0x031e, 0x0320, 0x0322, 0x0324].map
          (BitVec.ofNat 32)) ++ rest := fun rest => by
      rw [← List.append_assoc]
      rfl
    simp only [c0FeMulTr, List.append_assoc]
    rw [show (red512Cfg 0).1 = 0x044c from rfl, h0, h1, h2]
  rw [show (if (0 : CoreId) = 0 then 0x0154 else 0x0388) = 0x0154 from rfl] at hcomp
  rw [htr] at hcomp
  exact ⟨c6, im6, hcomp, hld6,
    fun idx hspOut hdOut => by
      rw [hag46 idx hdOut, hag04 idx (by rw [hsp'Nat]; exact hspOut)],
    hred6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2', hc6_x10⟩

end

/-! ## 4. Parametric 3-Row Split Multiplier `fe_mul_3rows_push` (C0 `0x0328`, C2 `0x0574`) -/

private noncomputable def mul3K0AOps (base : Nat) (popFid pushFid : FifoId) :
    List (Nat × MiniOp4 × Nat) :=
  [(base, .bin .add .x26 .x0 .x1, 2), (base + 2, .fifoPop .x8 popFid, 2),
   (base + 4, .fifoPop .x9 popFid, 2), (base + 6, .fifoPop .x3 popFid, 2),
   (base + 8, .lw .x27 .x11 0, 4), (base + 12, .bin .mul .x13 .x8 .x27, 4),
   (base + 16, .bin .mulhu .x1 .x8 .x27, 4), (base + 20, .bin .mul .x6 .x9 .x27, 4),
   (base + 24, .bin .mulhu .x14 .x9 .x27, 4), (base + 28, .fifoPush pushFid .x13, 2)]

private noncomputable def mul3K0BOps (base : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(base + 30, .bin .add .x6 .x6 .x1, 2), (base + 32, .bin .sltu .x15 .x6 .x1, 4),
   (base + 36, .bin .mul .x7 .x3 .x27, 4), (base + 40, .bin .mulhu .x5 .x3 .x27, 4),
   (base + 44, .bin .add .x14 .x14 .x15, 4), (base + 48, .bin .add .x7 .x7 .x14, 2),
   (base + 50, .imm .addi .x10 .x0 3, 2), (base + 52, .bin .sltu .x15 .x7 .x14, 4),
   (base + 56, .bin .add .x5 .x5 .x15, 2), (base + 58, .nop, 2)]

private noncomputable def w3HeadOps (pc : Nat) (ofs : Int64) (pushFid : FifoId)
    (w0 : Kraken.RISCV.Reg) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x27 .x11 ofs, 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .bin .add .x13 .x13 w0, 2),
   (pc + 14, .fifoPush pushFid .x13, 2), (pc + 16, .bin .sltu .x15 .x13 w0, 4),
   (pc + 20, .bin .add .x1 .x1 .x15, 4)]

private noncomputable def w3WmacOps (pc : Nat) (ai wDst cIn cOut : Kraken.RISCV.Reg) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .mul .x13 ai .x27, 4), (pc + 4, .bin .mulhu cOut ai .x27, 4),
   (pc + 8, .bin .add .x13 .x13 cIn, 2), (pc + 10, .bin .add wDst wDst .x13, 2),
   (pc + 12, .bin .sltu .x15 .x13 cIn, 4), (pc + 16, .bin .sltu .x13 wDst .x13, 4),
   (pc + 20, .bin .add cOut cOut .x15, 2), (pc + 22, .bin .add cOut cOut .x13, 2)]

private noncomputable def mul3TailPushOps (pc : Nat) (pushFid : FifoId) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .fifoPush pushFid .x7, 2), (pc + 2, .fifoPush pushFid .x5, 2),
   (pc + 4, .fifoPush pushFid .x6, 2)]

private noncomputable def mul3Dec (cid : CoreId) (base : Nat) (popFid pushFid : FifoId) : Bool :=
  let lp := base + 60
  (decodeSLBlock4 cid base 10 == some (mul3K0AOps base popFid pushFid)) &&
  (decodeSLBlock4 cid (base + 30) 10 == some (mul3K0BOps base)) &&
  (decodeSLBlock4 cid lp 7 == some (w3HeadOps lp 4 pushFid .x6)) &&
  (decodeSLBlock4 cid (lp + 24) 8 == some (w3WmacOps (lp + 24) .x9 .x7 .x1 .x14)) &&
  (decodeSLBlock4 cid (lp + 48) 8 == some (w3WmacOps (lp + 48) .x3 .x5 .x14 .x6)) &&
  (decodeSLBlock4 cid (lp + 72) 1 == some [(lp + 72, .imm .addi .x10 .x10 (-1), 2)]) &&
  checkBranch4At cid (lp + 74) 0 .x10 .x0 150 2 &&
  (decodeSLBlock4 cid (lp + 76) 7 == some (w3HeadOps (lp + 76) 8 pushFid .x7)) &&
  (decodeSLBlock4 cid (lp + 100) 8 == some (w3WmacOps (lp + 100) .x9 .x5 .x1 .x14)) &&
  (decodeSLBlock4 cid (lp + 124) 8 == some (w3WmacOps (lp + 124) .x3 .x6 .x14 .x7)) &&
  (decodeSLBlock4 cid (lp + 148) 7 == some (w3HeadOps (lp + 148) 12 pushFid .x5)) &&
  (decodeSLBlock4 cid (lp + 172) 8 == some (w3WmacOps (lp + 172) .x9 .x6 .x1 .x14)) &&
  (decodeSLBlock4 cid (lp + 196) 8 == some (w3WmacOps (lp + 196) .x3 .x7 .x14 .x5)) &&
  (decodeSLBlock4 cid (lp + 220) 1 == some [(lp + 220, .imm .addi .x11 .x11 12, 2)]) &&
  checkJal4At cid (lp + 222) .x0 (-222) 2 &&
  (decodeSLBlock4 cid (lp + 224) 3 == some (mul3TailPushOps (lp + 224) pushFid)) &&
  checkJalr4At cid (lp + 230) .x26

private theorem mul3_dec_c0 : mul3Dec 0 0x0328 0 3 = true := rfl
private theorem mul3_dec_c2 : mul3Dec 2 0x0574 2 1 = true := rfl

private theorem mul3K0_exec (cid : CoreId) (base : Nat) (popFid pushFid : FifoId)
    (c0 : BioCoreState) (im0 : Imem) (b0 b1 b2 : BitVec 32)
    (hdA : decodeSLBlock4 cid base 10 = some (mul3K0AOps base popFid pushFid))
    (hdB : decodeSLBlock4 cid (base + 30) 10 = some (mul3K0BOps base))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 base) (hx0 : isLocalWordAddr c0.regs.X11) :
    let xk := im0.readWord (c0.regs.X11.extractLsb' 2 10)
    let st := bv32W3Step b0 b1 b2 xk 0#32 0#32 0#32
    ∃ c1 : BioCoreState,
      CoreIoExec cid ([(BitVec.ofNat 32 base, .pure),
        (BitVec.ofNat 32 (base + 2), .fifoPop popFid b0),
        (BitVec.ofNat 32 (base + 4), .fifoPop popFid b1),
        (BitVec.ofNat 32 (base + 6), .fifoPop popFid b2)] ++
        purePcs ([8, 12, 16, 20, 24].map (fun d => BitVec.ofNat 32 (base + d))) ++
        [(BitVec.ofNat 32 (base + 28), .fifoPush pushFid st.1)] ++
        purePcs ([30, 32, 36, 40, 44, 48, 50, 52, 56, 58].map (fun d =>
          BitVec.ofNat 32 (base + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (base + 60) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = 3#32 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X8 = b0 ∧ c1.regs.X9 = b1 ∧ c1.regs.X3 = b2 ∧ c1.gpioMask = c0.regs.X1 ∧
      c1.regs.X6 = st.2.1 ∧ c1.regs.X7 = st.2.2.1 ∧ c1.regs.X5 = st.2.2.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx0 ⊢
  subst tr; subst pw; subst pc'
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 base, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpreA : SLBlock4Pre cid (mul3K0AOps base popFid pushFid) c0' im0 [b0, b1, b2] := by
    dsimp only [SLBlock4Pre, mul3K0AOps, Mini4Pre, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
    rw [h0', BitVec.add_zero]
    exact ⟨trivial, List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      hx0, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hA := coreIoExec_of_slBlock4 cid 10 base (mul3K0AOps base popFid pushFid) c0' im0
    [b0, b1, b2] hdA hload rfl rfl rfl hpreA
  dsimp only [evalSLBlock4, mul3K0AOps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [h0', BitVec.add_zero, BitVec.zero_add, bv32_add_ofNat_sm] at hexA
  let xk := im0.readWord (x11.extractLsb' 2 10)
  let cA : BioCoreState :=
    ⟨BitVec.ofNat 32 (base + 30),
     ⟨bv32Mulhu b0 xk, x2, b2, x4, x5, b1 * xk, x7, b0, b1, x10, x11, x12, b0 * xk,
      bv32Mulhu b1 xk, x15⟩, x1, xk, false, none⟩
  have hpreB : SLBlock4Pre cid (mul3K0BOps base) cA im0 [] := by
    dsimp only [SLBlock4Pre, mul3K0BOps, Mini4Pre, execMini4]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
  have hB := coreIoExec_of_slBlock4 cid 10 (base + 30) (mul3K0BOps base) cA im0 []
    hdB hldA rfl rfl rfl hpreB
  dsimp only [evalSLBlock4, mul3K0BOps, execMini4, evalBinOp4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, _, _, _, _⟩
  simp only [BitVec.zero_add, bv32_add_ofNat_sm] at hexB
  have hst : bv32W3Step b0 b1 b2 xk 0#32 0#32 0#32 =
      (b0 * xk,
       b1 * xk + bv32Mulhu b0 xk,
       b2 * xk + (bv32Mulhu b1 xk + if (b1 * xk +
         bv32Mulhu b0 xk).ult (bv32Mulhu b0 xk) then 1#32 else 0#32),
       bv32Mulhu b2 xk +
         if (b2 * xk + (bv32Mulhu b1 xk +
           if (b1 * xk + bv32Mulhu b0 xk).ult (bv32Mulhu b0 xk) then 1#32 else 0#32)).ult
           (bv32Mulhu b1 xk +
             if (b1 * xk + bv32Mulhu b0 xk).ult (bv32Mulhu b0 xk) then 1#32 else 0#32)
         then 1#32 else 0#32) := by
    unfold bv32W3Step
    rw [bv32WmacPP_z0_sm]
    dsimp only
    rw [bv32WmacPP_zero_prev_sm]
    dsimp only
    rw [bv32WmacPP_zero_prev_sm]
  rw [hst]
  have hcomp := hexA.trans hexB
  have htr : [(BitVec.ofNat 32 base, BioIoOp.pure),
      (BitVec.ofNat 32 (base + 2), .fifoPop popFid b0),
      (BitVec.ofNat 32 (base + 4), .fifoPop popFid b1),
      (BitVec.ofNat 32 (base + 6), .fifoPop popFid b2),
      (BitVec.ofNat 32 (base + 8), .pure), (BitVec.ofNat 32 (base + 12), .pure),
      (BitVec.ofNat 32 (base + 16), .pure), (BitVec.ofNat 32 (base + 20), .pure),
      (BitVec.ofNat 32 (base + 24), .pure), (BitVec.ofNat 32 (base + 28), .fifoPush pushFid (b0 *
        xk))] ++
      [(BitVec.ofNat 32 (base + 30), .pure), (BitVec.ofNat 32 (base + 32), .pure),
       (BitVec.ofNat 32 (base + 36), .pure), (BitVec.ofNat 32 (base + 40), .pure),
       (BitVec.ofNat 32 (base + 44), .pure), (BitVec.ofNat 32 (base + 48), .pure),
       (BitVec.ofNat 32 (base + 50), .pure), (BitVec.ofNat 32 (base + 52), .pure),
       (BitVec.ofNat 32 (base + 56), .pure), (BitVec.ofNat 32 (base + 58), .pure)] =
      [(BitVec.ofNat 32 base, .pure),
       (BitVec.ofNat 32 (base + 2), .fifoPop popFid b0),
       (BitVec.ofNat 32 (base + 4), .fifoPop popFid b1),
       (BitVec.ofNat 32 (base + 6), .fifoPop popFid b2)] ++
      purePcs ([8, 12, 16, 20, 24].map (fun d => BitVec.ofNat 32 (base + d))) ++
      [(BitVec.ofNat 32 (base + 28), .fifoPush pushFid (b0 * xk))] ++
      purePcs ([30, 32, 36, 40, 44, 48, 50, 52, 56, 58].map (fun d =>
        BitVec.ofNat 32 (base + d))) := rfl
  exact ⟨_, htr ▸ hcomp, rfl, rfl, by simp only [Nat.add_assoc], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

private theorem w3Head_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (ofsBv : BitVec 32)
    (pushFid : FifoId) (r0 : Kraken.RISCV.Reg) (hr0 : r0 = .x6 ∨ r0 = .x7 ∨ r0 = .x5)
    (c0 : BioCoreState) (im0 : Imem)
    (hofs : ofs.toBitVec.setWidth 32 = ofsBv)
    (hd : decodeSLBlock4 cid pc 7 = some (w3HeadOps pc ofs pushFid r0))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hxk : isLocalWordAddr (c0.regs.X11 + ofsBv)) :
    let xk := im0.readWord ((c0.regs.X11 + ofsBv).extractLsb' 2 10)
    let w0 := getSReg c0 r0
    let o0 := c0.regs.X8 * xk + w0
    let c0v := bv32Mulhu c0.regs.X8 xk + if o0.ult w0 then 1#32 else 0#32
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0, 4, 8, 12].map (fun d => BitVec.ofNat 32 (pc + d))) ++
        [(BitVec.ofNat 32 (pc + 14), .fifoPush pushFid o0)] ++
        purePcs ([16, 20].map (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 24) ∧
      c1.regs.X1 = c0v ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.eventMask = xk ∧ c1.gpioMask = c0.gpioMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hxk ⊢; subst tr; subst pw; subst pc'
  rcases hr0 with rfl | rfl | rfl
  all_goals
    let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have h1 := coreIoExec_of_slBlock4 cid 7 pc _ c0' im0 [] hd hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, w3HeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [hofs]; exact ⟨hxk, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, w3HeadOps, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h1
    rcases h1 with ⟨hex1, _, _, _, _⟩
    simp only [hofs, bv32_add_ofNat_sm] at hex1
    dsimp only [getSReg, BioRegs.get]
    exact ⟨_, by simpa only [purePcs, List.map, List.cons_append, List.nil_append, Nat.add_zero]
      using hex1, rfl, rfl, by simp only [Nat.add_assoc], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

private theorem w3Wmac1_exec (cid : CoreId) (pc : Nat) (r1 : Kraken.RISCV.Reg)
    (hr1 : r1 = .x7 ∨ r1 = .x5 ∨ r1 = .x6) (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 cid pc 8 = some (w3WmacOps pc .x9 r1 .x1 .x14))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let xk := c0.eventMask
    let w1 := getSReg c0 r1
    let s1 := c0.regs.X9 * xk + c0.regs.X1
    let u1 := w1 + s1
    let c1v := bv32Mulhu c0.regs.X9 xk + (if s1.ult c0.regs.X1 then 1#32 else 0#32) +
      if u1.ult s1 then 1#32 else 0#32
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d =>
        BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 24) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X8 = c0.regs.X8 ∧
      c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.eventMask = c0.eventMask ∧ c1.regs.X14 = c1v ∧ c1.gpioMask = c0.gpioMask ∧
      getSReg c1 r1 = u1 ∧
      (r1 ≠ .x5 → c1.regs.X5 = c0.regs.X5) ∧
      (r1 ≠ .x6 → c1.regs.X6 = c0.regs.X6) ∧
      (r1 ≠ .x7 → c1.regs.X7 = c0.regs.X7) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  rcases hr1 with rfl | rfl | rfl
  all_goals
    let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have h2 := coreIoExec_of_slBlock4 cid 8 pc _ c0' im0 [] hd hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, w3WmacOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, w3WmacOps, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h2
    rcases h2 with ⟨hex2, _, _, _, _⟩
    simp only [bv32_add_ofNat_sm] at hex2
    dsimp only [getSReg, BioRegs.get]
    exact ⟨_, by simpa only [purePcs, List.map, List.cons_append, List.nil_append, Nat.add_zero]
      using hex2, rfl, rfl, by simp only [Nat.add_assoc], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h⟩

private theorem w3Wmac2_exec (cid : CoreId) (pc : Nat) (r2 r0 : Kraken.RISCV.Reg)
    (hrr : (r2 = .x5 ∧ r0 = .x6) ∨ (r2 = .x6 ∧ r0 = .x7) ∨ (r2 = .x7 ∧ r0 = .x5))
    (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 cid pc 8 = some (w3WmacOps pc .x3 r2 .x14 r0))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let xk := c0.eventMask
    let w2 := getSReg c0 r2
    let s2 := c0.regs.X3 * xk + c0.regs.X14
    let u2 := w2 + s2
    let c2v := bv32Mulhu c0.regs.X3 xk + (if s2.ult c0.regs.X14 then 1#32 else 0#32) +
      if u2.ult s2 then 1#32 else 0#32
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d =>
        BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 24) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X8 = c0.regs.X8 ∧
      c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.gpioMask = c0.gpioMask ∧
      getSReg c1 r2 = u2 ∧ getSReg c1 r0 = c2v ∧
      (r2 ≠ .x5 → r0 ≠ .x5 → c1.regs.X5 = c0.regs.X5) ∧
      (r2 ≠ .x6 → r0 ≠ .x6 → c1.regs.X6 = c0.regs.X6) ∧
      (r2 ≠ .x7 → r0 ≠ .x7 → c1.regs.X7 = c0.regs.X7) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have h3 := coreIoExec_of_slBlock4 cid 8 pc _ c0' im0 [] hd hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, w3WmacOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, w3WmacOps, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h3
    rcases h3 with ⟨hex3, _, _, _, _⟩
    simp only [bv32_add_ofNat_sm] at hex3
    dsimp only [getSReg, BioRegs.get]
    exact ⟨_, by simpa only [purePcs, List.map, List.cons_append, List.nil_append, Nat.add_zero]
      using hex3, rfl, rfl, by simp only [Nat.add_assoc], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl,
      by intro h1 h2; first | exact rfl | exact absurd rfl h1 | exact absurd rfl h2,
      by intro h1 h2; first | exact rfl | exact absurd rfl h1 | exact absurd rfl h2,
      by intro h1 h2; first | exact rfl | exact absurd rfl h1 | exact absurd rfl h2⟩

private theorem w3Step_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (ofsBv : BitVec 32)
    (pushFid : FifoId) (rot : Fin 3) (c0 : BioCoreState) (im0 : Imem)
    (hofs : ofs.toBitVec.setWidth 32 = ofsBv)
    (hregs : let (r0, r1, r2) := match rot.val with
        | 0 => (Kraken.RISCV.Reg.x6, Kraken.RISCV.Reg.x7, Kraken.RISCV.Reg.x5)
        | 1 => (.x7, .x5, .x6) | _ => (.x5, .x6, .x7)
      decodeSLBlock4 cid pc 7 = some (w3HeadOps pc ofs pushFid r0) ∧
      decodeSLBlock4 cid (pc + 24) 8 = some (w3WmacOps (pc + 24) .x9 r1 .x1 .x14) ∧
      decodeSLBlock4 cid (pc + 48) 8 = some (w3WmacOps (pc + 48) .x3 r2 .x14 r0))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hxk : isLocalWordAddr (c0.regs.X11 + ofsBv)) :
    let (r0, r1, r2) := match rot.val with
      | 0 => (Kraken.RISCV.Reg.x6, Kraken.RISCV.Reg.x7, Kraken.RISCV.Reg.x5)
      | 1 => (.x7, .x5, .x6) | _ => (.x5, .x6, .x7)
    let xk := im0.readWord ((c0.regs.X11 + ofsBv).extractLsb' 2 10)
    let st := bv32W3Step c0.regs.X8 c0.regs.X9 c0.regs.X3 xk (getSReg c0 r0) (getSReg c0 r1)
      (getSReg c0 r2)
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0, 4, 8, 12].map (fun d => BitVec.ofNat 32 (pc + d))) ++
        [(BitVec.ofNat 32 (pc + 14), .fifoPush pushFid st.1)] ++
        purePcs ([16, 20, 24, 28, 32, 34, 36, 40, 44, 46, 48, 52, 56, 58, 60, 64, 68, 70].map
          (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 72) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.gpioMask = c0.gpioMask ∧
      getSReg c1 r1 = st.2.1 ∧ getSReg c1 r2 = st.2.2.1 ∧ getSReg c1 r0 = st.2.2.2 := by
  have hstEq : ∀ xk w0 w1 w2,
      bv32W3Step c0.regs.X8 c0.regs.X9 c0.regs.X3 xk w0 w1 w2 =
        let o0 := c0.regs.X8 * xk + w0
        let c0v := bv32Mulhu c0.regs.X8 xk + if o0.ult w0 then 1#32 else 0#32
        let s1 := c0.regs.X9 * xk + c0v
        let u1 := w1 + s1
        let c1v := bv32Mulhu c0.regs.X9 xk + (if s1.ult c0v then 1#32 else 0#32) +
          if u1.ult s1 then 1#32 else 0#32
        let s2 := c0.regs.X3 * xk + c1v
        let u2 := w2 + s2
        let c2v := bv32Mulhu c0.regs.X3 xk + (if s2.ult c1v then 1#32 else 0#32) +
          if u2.ult s2 then 1#32 else 0#32
        (o0, u1, u2, c2v) := fun xk w0 w1 w2 => by
    unfold bv32W3Step; rw [bv32WmacPP_zero_prev_sm]; dsimp only
    rw [bv32WmacPP_comm_sm]; dsimp only; rw [bv32WmacPP_comm_sm]
  have htr : ∀ o : BitVec 32,
      (((purePcs ([0, 4, 8, 12].map (fun d => BitVec.ofNat 32 (pc + d))) ++
        [(BitVec.ofNat 32 (pc + 14), BioIoOp.fifoPush pushFid o)] ++
        purePcs ([16, 20].map (fun d => BitVec.ofNat 32 (pc + d)))) ++
        purePcs ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => BitVec.ofNat 32 (pc + 24 + d)))) ++
        purePcs ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => BitVec.ofNat 32 (pc + 48 + d)))) =
      purePcs ([0, 4, 8, 12].map (fun d => BitVec.ofNat 32 (pc + d))) ++
      [(BitVec.ofNat 32 (pc + 14), .fifoPush pushFid o)] ++
      purePcs ([16, 20, 24, 28, 32, 34, 36, 40, 44, 46, 48, 52, 56, 58, 60, 64, 68, 70].map
        (fun d => BitVec.ofNat 32 (pc + d))) := fun _ => by
    simp only [purePcs, List.map, List.cons_append, List.nil_append, Nat.add_assoc]
  rcases rot with ⟨rv, hrv⟩
  rcases (by omega : rv = 0 ∨ rv = 1 ∨ rv = 2) with rfl | rfl | rfl
  · dsimp only at hregs ⊢
    rcases w3Head_exec cid pc ofs ofsBv pushFid .x6 (Or.inl rfl) c0 im0 hofs hregs.1 hload hnt hnp
      hpc hxk with ⟨c1, hex1, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x3, hc1_x5, hc1_x6, hc1_x7,
      hc1_x8, hc1_x9, hc1_x10, hc1_x11, hc1_x13, hc1_gm⟩
    rcases w3Wmac1_exec cid (pc + 24) .x7 (Or.inl rfl) c1 im0 hregs.2.1 hload hnt1 hnp1 hc1_pc with
      ⟨c2, hex2, hnt2, hnp2, hc2_pc, hc2_x2, hc2_x3, hc2_x8, hc2_x9, hc2_x10, hc2_x11, hc2_x13,
       hc2_x14, hc2_gm, hc2_x7, hc2_x5, hc2_x6, _⟩
    rcases w3Wmac2_exec cid (pc + 48) .x5 .x6 (Or.inl ⟨rfl, rfl⟩) c2 im0 hregs.2.2 hload hnt2 hnp2
      (by rw [hc2_pc, Nat.add_assoc]) with
      ⟨c3, hex3, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x3, hc3_x8, hc3_x9, hc3_x10, hc3_x11, hc3_gm,
       hc3_x5, hc3_x6, _, _, hc3_x7⟩
    simp only [getSReg, BioRegs.get] at hex1 hc1_x1 hc2_x14 hc2_x7 hc3_x5 hc3_x6 ⊢
    have hcomp := (hex1.trans hex2).trans hex3
    rw [htr] at hcomp
    rw [hstEq]
    refine ⟨c3, hcomp, hnt3, hnp3, by rw [hc3_pc, Nat.add_assoc],
      by rw [hc3_x2, hc2_x2, hc1_x2], by rw [hc3_x10, hc2_x10, hc1_x10],
      by rw [hc3_x11, hc2_x11, hc1_x11], by rw [hc3_x8, hc2_x8, hc1_x8],
      by rw [hc3_x9, hc2_x9, hc1_x9], by rw [hc3_x3, hc2_x3, hc1_x3],
      by rw [hc3_gm, hc2_gm, hc1_gm], ?_, ?_, ?_⟩
    · simp only [hc3_x7 (by decide) (by decide), hc2_x7, hc1_x9, hc1_x13, hc1_x1, hc1_x7]; rfl
    · simp only [hc3_x5, hc2_x3, hc1_x3, hc2_x13, hc1_x13, hc2_x14, hc1_x9, hc1_x1, hc1_x7,
        hc2_x5 (by decide), hc1_x5]; rfl
    · simp only [hc3_x6, hc2_x3, hc1_x3, hc2_x13, hc1_x13, hc2_x14, hc1_x9, hc1_x1, hc1_x7,
        hc2_x5 (by decide), hc1_x5]; rfl
  · dsimp only at hregs ⊢
    rcases w3Head_exec cid pc ofs ofsBv pushFid .x7 (Or.inr (Or.inl rfl)) c0 im0 hofs hregs.1 hload
      hnt hnp hpc hxk with ⟨c1, hex1, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x3, hc1_x5, hc1_x6,
      hc1_x7, hc1_x8, hc1_x9, hc1_x10, hc1_x11, hc1_x13, hc1_gm⟩
    rcases w3Wmac1_exec cid (pc + 24) .x5 (Or.inr (Or.inl rfl)) c1 im0 hregs.2.1 hload hnt1 hnp1
      hc1_pc with ⟨c2, hex2, hnt2, hnp2, hc2_pc, hc2_x2, hc2_x3, hc2_x8, hc2_x9, hc2_x10, hc2_x11,
       hc2_x13, hc2_x14, hc2_gm, hc2_x5, _, hc2_x6, hc2_x7⟩
    rcases w3Wmac2_exec cid (pc + 48) .x6 .x7 (Or.inr (Or.inl ⟨rfl, rfl⟩)) c2 im0 hregs.2.2 hload
      hnt2 hnp2 (by rw [hc2_pc, Nat.add_assoc]) with
      ⟨c3, hex3, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x3, hc3_x8, hc3_x9, hc3_x10, hc3_x11, hc3_gm,
       hc3_x6, hc3_x7, hc3_x5, _, _⟩
    simp only [getSReg, BioRegs.get] at hex1 hc1_x1 hc2_x14 hc2_x5 hc3_x6 hc3_x7 ⊢
    have hcomp := (hex1.trans hex2).trans hex3
    rw [htr] at hcomp
    rw [hstEq]
    refine ⟨c3, hcomp, hnt3, hnp3, by rw [hc3_pc, Nat.add_assoc],
      by rw [hc3_x2, hc2_x2, hc1_x2], by rw [hc3_x10, hc2_x10, hc1_x10],
      by rw [hc3_x11, hc2_x11, hc1_x11], by rw [hc3_x8, hc2_x8, hc1_x8],
      by rw [hc3_x9, hc2_x9, hc1_x9], by rw [hc3_x3, hc2_x3, hc1_x3],
      by rw [hc3_gm, hc2_gm, hc1_gm], ?_, ?_, ?_⟩
    · simp only [hc3_x5 (by decide) (by decide), hc2_x5, hc1_x9, hc1_x13, hc1_x1, hc1_x5]; rfl
    · simp only [hc3_x6, hc2_x3, hc1_x3, hc2_x13, hc1_x13, hc2_x14, hc1_x9, hc1_x1, hc1_x5,
        hc2_x6 (by decide), hc1_x6]; rfl
    · simp only [hc3_x7, hc2_x3, hc1_x3, hc2_x13, hc1_x13, hc2_x14, hc1_x9, hc1_x1, hc1_x5,
        hc2_x6 (by decide), hc1_x6]; rfl
  · dsimp only at hregs ⊢
    rcases w3Head_exec cid pc ofs ofsBv pushFid .x5 (Or.inr (Or.inr rfl)) c0 im0 hofs hregs.1 hload
      hnt hnp hpc hxk with ⟨c1, hex1, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x3, hc1_x5, hc1_x6,
      hc1_x7, hc1_x8, hc1_x9, hc1_x10, hc1_x11, hc1_x13, hc1_gm⟩
    rcases w3Wmac1_exec cid (pc + 24) .x6 (Or.inr (Or.inr rfl)) c1 im0 hregs.2.1 hload hnt1 hnp1
      hc1_pc with ⟨c2, hex2, hnt2, hnp2, hc2_pc, hc2_x2, hc2_x3, hc2_x8, hc2_x9, hc2_x10, hc2_x11,
       hc2_x13, hc2_x14, hc2_gm, hc2_x6, hc2_x5, _, hc2_x7⟩
    rcases w3Wmac2_exec cid (pc + 48) .x7 .x5 (Or.inr (Or.inr ⟨rfl, rfl⟩)) c2 im0 hregs.2.2 hload
      hnt2 hnp2 (by rw [hc2_pc, Nat.add_assoc]) with
      ⟨c3, hex3, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x3, hc3_x8, hc3_x9, hc3_x10, hc3_x11, hc3_gm,
       hc3_x7, hc3_x5, _, hc3_x6, _⟩
    simp only [getSReg, BioRegs.get] at hex1 hc1_x1 hc2_x14 hc2_x6 hc3_x7 hc3_x5 ⊢
    have hcomp := (hex1.trans hex2).trans hex3
    rw [htr] at hcomp
    rw [hstEq]
    refine ⟨c3, hcomp, hnt3, hnp3, by rw [hc3_pc, Nat.add_assoc],
      by rw [hc3_x2, hc2_x2, hc1_x2], by rw [hc3_x10, hc2_x10, hc1_x10],
      by rw [hc3_x11, hc2_x11, hc1_x11], by rw [hc3_x8, hc2_x8, hc1_x8],
      by rw [hc3_x9, hc2_x9, hc1_x9], by rw [hc3_x3, hc2_x3, hc1_x3],
      by rw [hc3_gm, hc2_gm, hc1_gm], ?_, ?_, ?_⟩
    · simp only [hc3_x6 (by decide) (by decide), hc2_x6, hc1_x9, hc1_x13, hc1_x1, hc1_x6]; rfl
    · simp only [hc3_x7, hc2_x3, hc1_x3, hc2_x13, hc1_x13, hc2_x14, hc1_x9, hc1_x1, hc1_x6,
        hc2_x7 (by decide), hc1_x7]; rfl
    · simp only [hc3_x5, hc2_x3, hc1_x3, hc2_x13, hc1_x13, hc2_x14, hc1_x9, hc1_x1, hc1_x6,
        hc2_x7 (by decide), hc1_x7]; rfl

private theorem mul3LoopTail_exec (cid : CoreId) (lp : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hdDec : decodeSLBlock4 cid (lp + 72) 1 = some [(lp + 72, .imm .addi .x10 .x10 (-1), 2)])
    (hdBr : checkBranch4At cid (lp + 74) 0 .x10 .x0 150 2 = true)
    (heven : lp % 2 = 0) (hlt : lp + 232 < 2 ^ 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (lp + 72)) :
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs [BitVec.ofNat 32 (lp + 72), BitVec.ofNat 32 (lp + 74)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if (c0.regs.X10 + 0xffffffff#32 == 0#32) then BitVec.ofNat 32 (lp + 224)
        else BitVec.ofNat 32 (lp + 76)) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 + 0xffffffff#32 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧
      c1.regs.X3 = c0.regs.X3 ∧ c1.gpioMask = c0.gpioMask ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr; subst pw; subst pc'
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have h150 : (150 : Int64).toBitVec.setWidth 32 = 150#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 (lp + 72), ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid [(lp + 72, .imm .addi .x10 .x10 (-1), 2)] c0' im0 [] := by
    dsimp only [SLBlock4Pre, Mini4Pre, execMini4]; exact ⟨trivial, trivial⟩
  have h1 := coreIoExec_of_slBlock4 cid 1 (lp + 72) [(lp + 72, .imm .addi .x10 .x10 (-1), 2)]
    c0' im0 [] hdDec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [hm1, bv32_add_ofNat_sm, Nat.add_assoc] at hex1
  let cMid : BioCoreState :=
    ⟨BitVec.ofNat 32 (lp + 74),
     ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 + 0xffffffff#32, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hex2 := coreIoExec_branch4_tgt cid (lp + 74) 0 .x10 .x0 150 2
    (BitVec.ofNat 32 (lp + 224)) (BitVec.ofNat 32 (lp + 76)) cMid im0 hdBr
    (by rw [h150, bv32_add_ofNat_sm]; exact bv32_even_and_not1 (by omega) (by omega))
    (by simp only [bv32_add_ofNat_sm, Nat.add_assoc]) hld1 rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, cMid] at hex2
  have hcomp := hex1.trans hex2
  simp only [List.cons_append, List.nil_append] at hcomp
  refine ⟨{ cMid with pc := (if (x10 + 0xffffffff#32 == 0#32) then BitVec.ofNat 32 (lp + 224)
    else BitVec.ofNat 32 (lp + 76)) }, hcomp, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  dsimp only

private theorem mul3LoopBack_exec (cid : CoreId) (lp : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hdAdd : decodeSLBlock4 cid (lp + 220) 1 = some [(lp + 220, .imm .addi .x11 .x11 12, 2)])
    (hdJ : checkJal4At cid (lp + 222) .x0 (-222) 2 = true)
    (heven : lp % 2 = 0) (hlt : lp + 232 < 2 ^ 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (lp + 220)) :
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs [BitVec.ofNat 32 (lp + 220), BitVec.ofNat 32 (lp + 222)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 lp ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X11 = c0.regs.X11 + 12#32 ∧ c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧
      c1.regs.X3 = c0.regs.X3 ∧ c1.gpioMask = c0.gpioMask ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr; subst pw; subst pc'
  have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have hm222 : ((-222 : Int64).toBitVec.setWidth 32).toNat = 4294967074 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 (lp + 220), ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid [(lp + 220, .imm .addi .x11 .x11 12, 2)] c0' im0 [] := by
    dsimp only [SLBlock4Pre, Mini4Pre, execMini4]; exact ⟨trivial, trivial⟩
  have h1 := coreIoExec_of_slBlock4 cid 1 (lp + 220) [(lp + 220, .imm .addi .x11 .x11 12, 2)]
    c0' im0 [] hdAdd hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [h12, bv32_add_ofNat_sm] at hex1
  let cMid : BioCoreState :=
    ⟨BitVec.ofNat 32 (lp + 222),
     ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11 + 12#32, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hsub : BitVec.ofNat 32 (lp + 222) + (-222 : Int64).toBitVec.setWidth 32 =
    BitVec.ofNat 32 lp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm222]
    omega
  have hex2 := coreIoExec_jal4_tgt cid (lp + 222) .x0 (-222) 2 (BitVec.ofNat 32 (lp + 222) + 2#32)
    (BitVec.ofNat 32 lp) cMid im0 hdJ rfl
    (by rw [hsub]; exact bv32_even_and_not1 heven (by omega)) hld1 rfl rfl rfl
  exact ⟨_, hex1.trans hex2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mul3EndRet_exec (cid : CoreId) (pc : Nat) (pushFid : FifoId)
    (c0 : BioCoreState) (im0 : Imem)
    (hdP : decodeSLBlock4 cid pc 3 = some (mul3TailPushOps pc pushFid))
    (hdR : checkJalr4At cid (pc + 6) .x26 = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    ∃ c1 : BioCoreState,
      CoreIoExec cid [(BitVec.ofNat 32 pc, .fifoPush pushFid c0.regs.X7),
        (BitVec.ofNat 32 (pc + 2), .fifoPush pushFid c0.regs.X5),
        (BitVec.ofNat 32 (pc + 4), .fifoPush pushFid c0.regs.X6),
        (BitVec.ofNat 32 (pc + 6), .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = (c0.gpioMask &&& ~~~1#32) ∧
      c1.regs.X2 = c0.regs.X2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid (mul3TailPushOps pc pushFid) c0' im0 [] := by
    dsimp only [SLBlock4Pre, mul3TailPushOps, Mini4Pre, execMini4]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have h1 := coreIoExec_of_slBlock4 cid 3 pc (mul3TailPushOps pc pushFid) c0' im0 []
    hdP hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, mul3TailPushOps, execMini4, getSReg, BioRegs.get, c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [bv32_add_ofNat_sm] at hex1
  let cMid : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 6), ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hex2 := coreIoExec_jalr4 cid (pc + 6) .x26 cMid im0 hdR hld1 rfl rfl rfl
  exact ⟨_, by simpa only [List.cons_append, List.nil_append] using hex1.trans hex2, rfl, rfl, rfl,
    rfl⟩

public section

/-- **Complete Parametric `fe_mul_3rows_push` Specification (C0 `0x0328`, C2 `0x0574`,
    Zero-Kraken-TCB).**
Pops `b0, b1, b2` from `popFid` (`F0` on C0, `F2` on C2), streams exact `mul3Rows11 (readWords im0
a1 8) b0 b1 b2`
(11 words) to `pushFid` (`F3` on C0, `F1` on C2), zero stack writes, returns to `ra &&& ~~~1#32`! -/
theorem fe_mul_3rows_push_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 2)
    (c0 : BioCoreState) (im0 : Imem) (b0 b1 b2 : BitVec 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (if cid = 0 then 0x0328 else 0x0574))
    (hxHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (hxAl : c0.regs.X11.toNat % 4 = 0) :
    let base := if cid = 0 then 0x0328 else 0x0574
    let popFid : FifoId := if cid = 0 then 0 else 2
    let pushFid : FifoId := if cid = 0 then 3 else 1
    let x := readWords im0 c0.regs.X11 8
    ∃ c1 : BioCoreState,
      CoreIoExec cid (mul3RowsTr base popFid pushFid b0 b1 b2 (mul3Rows11 x b0 b1 b2))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X2 = c0.regs.X2 := by
  have hd : let base := if cid = 0 then 0x0328 else 0x0574
      let popFid : FifoId := if cid = 0 then 0 else 2
      let pushFid : FifoId := if cid = 0 then 3 else 1
      mul3Dec cid base popFid pushFid = true ∧ (base + 60) % 2 = 0 ∧ (base + 60) + 232 <
        2 ^ 32 := by
    rcases hcid with rfl | rfl
    · exact ⟨mul3_dec_c0, by decide, by decide⟩
    · exact ⟨mul3_dec_c2, by decide, by decide⟩
  let base := if cid = 0 then 0x0328 else 0x0574
  let popFid : FifoId := if cid = 0 then 0 else 2
  let pushFid : FifoId := if cid = 0 then 3 else 1
  let lp := base + 60
  have hdm := hd.1
  unfold mul3Dec at hdm
  simp only [Bool.and_eq_true, beq_iff_eq] at hdm
  rcases hdm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdK0A, hdK0B⟩, hdW0a⟩, hdW0b⟩, hdW0c⟩, hdDec⟩, hdBr⟩,
    hdW1a⟩, hdW1b⟩, hdW1c⟩, hdW2a⟩, hdW2b⟩, hdW2c⟩, hdAdd⟩, hdJ⟩, hdPush⟩, hdRet⟩
  have hX : ∀ k : Nat, k < 8 → isLocalWordAddr (c0.regs.X11 + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_sm c0.regs.X11 (4 * k) (by omega) hxAl (by omega)
  have haddK : ∀ a b : Nat, c0.regs.X11 + BitVec.ofNat 32 a + BitVec.ofNat 32 b =
      c0.regs.X11 + BitVec.ofNat 32 (a + b) := fun a b => by
    rw [BitVec.add_assoc, bv32_add_ofNat_sm]
  -- k = 0
  rcases mul3K0_exec cid base popFid pushFid c0 im0 b0 b1 b2 hdK0A hdK0B hload hnt hnp hpc
    ⟨by omega, hxAl⟩ with
    ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x2, hc1_x10, hc1_x11, hc1_x8, hc1_x9, hc1_x3, hc1_gm,
     hc1_x6, hc1_x7, hc1_x5⟩
  -- Iter 1: k = 1, 2, 3
  rcases w3Step_exec cid lp 4 4#32 pushFid 0 c1 im0 (by decide) ⟨hdW0a, hdW0b, hdW0c⟩
    hload hnt1 hnp1 hc1_pc (by rw [hc1_x11]; exact hX 1 (by decide)) with
    ⟨c2, hex1, hnt2, hnp2, hc2_pc, hc2_x2, hc2_x10, hc2_x11, hc2_x8, hc2_x9, hc2_x3, hc2_gm,
     hc2_x7, hc2_x5, hc2_x6⟩
  rcases mul3LoopTail_exec cid lp c2 im0 hdDec hdBr hd.2.1 hd.2.2 hload hnt2 hnp2 hc2_pc with
    ⟨c2b, hex1b, hnt2b, hnp2b, hc2b_pc, hc2b_x2, hc2b_x10, hc2b_x11, hc2b_x8, hc2b_x9, hc2b_x3,
     hc2b_gm, hc2b_x5, hc2b_x6, hc2b_x7⟩
  rw [hc2_x10, hc1_x10] at hc2b_pc hc2b_x10
  simp only [show (3#32 : BitVec 32) + 0xffffffff#32 = 2#32 from rfl,
    show ((2#32 : BitVec 32) == 0#32) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at hc2b_pc hc2b_x10
  rcases w3Step_exec cid (lp + 76) 8 8#32 pushFid 1 c2b im0 (by decide) ⟨hdW1a, hdW1b, hdW1c⟩
    hload hnt2b hnp2b hc2b_pc (by rw [hc2b_x11, hc2_x11, hc1_x11]; exact hX 2 (by decide)) with
    ⟨c3, hex2, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x10, hc3_x11, hc3_x8, hc3_x9, hc3_x3, hc3_gm,
     hc3_x5, hc3_x6, hc3_x7⟩
  rcases w3Step_exec cid (lp + 148) 12 12#32 pushFid 2 c3 im0 (by decide) ⟨hdW2a, hdW2b, hdW2c⟩
    hload hnt3 hnp3 hc3_pc
    (by rw [hc3_x11, hc2b_x11, hc2_x11, hc1_x11]; exact hX 3 (by decide)) with
    ⟨c4, hex3, hnt4, hnp4, hc4_pc, hc4_x2, hc4_x10, hc4_x11, hc4_x8, hc4_x9, hc4_x3, hc4_gm,
     hc4_x6, hc4_x7, hc4_x5⟩
  rcases mul3LoopBack_exec cid lp c4 im0 hdAdd hdJ hd.2.1 hd.2.2 hload hnt4 hnp4 hc4_pc with
    ⟨c4j, hex3j, hnt4j, hnp4j, hc4j_pc, hc4j_x2, hc4j_x10, hc4j_x11, hc4j_x8, hc4j_x9, hc4j_x3,
     hc4j_gm, hc4j_x5, hc4j_x6, hc4j_x7⟩
  -- Iter 2: k = 4, 5, 6
  rcases w3Step_exec cid lp 4 4#32 pushFid 0 c4j im0 (by decide) ⟨hdW0a, hdW0b, hdW0c⟩
    hload hnt4j hnp4j hc4j_pc
    (by
      rw [hc4j_x11, hc4_x11, hc3_x11, hc2b_x11, hc2_x11, hc1_x11, haddK]
      exact hX 4 (by decide)) with
    ⟨c5, hex4, hnt5, hnp5, hc5_pc, hc5_x2, hc5_x10, hc5_x11, hc5_x8, hc5_x9, hc5_x3, hc5_gm,
     hc5_x7, hc5_x5, hc5_x6⟩
  rcases mul3LoopTail_exec cid lp c5 im0 hdDec hdBr hd.2.1 hd.2.2 hload hnt5 hnp5 hc5_pc with
    ⟨c5b, hex4b, hnt5b, hnp5b, hc5b_pc, hc5b_x2, hc5b_x10, hc5b_x11, hc5b_x8, hc5b_x9, hc5b_x3,
     hc5b_gm, hc5b_x5, hc5b_x6, hc5b_x7⟩
  rw [hc5_x10, hc4j_x10, hc4_x10, hc3_x10, hc2b_x10] at hc5b_pc hc5b_x10
  simp only [show (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 from rfl,
    show ((1#32 : BitVec 32) == 0#32) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at hc5b_pc hc5b_x10
  rcases w3Step_exec cid (lp + 76) 8 8#32 pushFid 1 c5b im0 (by decide) ⟨hdW1a, hdW1b, hdW1c⟩
    hload hnt5b hnp5b hc5b_pc
    (by
      rw [hc5b_x11, hc5_x11, hc4j_x11, hc4_x11, hc3_x11, hc2b_x11, hc2_x11, hc1_x11, haddK]
      exact hX 5 (by decide)) with
    ⟨c6, hex5, hnt6, hnp6, hc6_pc, hc6_x2, hc6_x10, hc6_x11, hc6_x8, hc6_x9, hc6_x3, hc6_gm,
     hc6_x5, hc6_x6, hc6_x7⟩
  rcases w3Step_exec cid (lp + 148) 12 12#32 pushFid 2 c6 im0 (by decide) ⟨hdW2a, hdW2b, hdW2c⟩
    hload hnt6 hnp6 hc6_pc
    (by
      rw [hc6_x11, hc5b_x11, hc5_x11, hc4j_x11, hc4_x11, hc3_x11, hc2b_x11, hc2_x11, hc1_x11, haddK]
      exact hX 6 (by decide)) with
    ⟨c7, hex6, hnt7, hnp7, hc7_pc, hc7_x2, hc7_x10, hc7_x11, hc7_x8, hc7_x9, hc7_x3, hc7_gm,
     hc7_x6, hc7_x7, hc7_x5⟩
  rcases mul3LoopBack_exec cid lp c7 im0 hdAdd hdJ hd.2.1 hd.2.2 hload hnt7 hnp7 hc7_pc with
    ⟨c7j, hex6j, hnt7j, hnp7j, hc7j_pc, hc7j_x2, hc7j_x10, hc7j_x11, hc7j_x8, hc7j_x9, hc7j_x3,
     hc7j_gm, hc7j_x5, hc7j_x6, hc7j_x7⟩
  -- Iter 3: k = 7, then branch TAKEN to end push + jr x26
  rcases w3Step_exec cid lp 4 4#32 pushFid 0 c7j im0 (by decide) ⟨hdW0a, hdW0b, hdW0c⟩
    hload hnt7j hnp7j hc7j_pc
    (by
      rw [hc7j_x11, hc7_x11, hc6_x11, hc5b_x11, hc5_x11, hc4j_x11, hc4_x11, hc3_x11, hc2b_x11,
        hc2_x11, hc1_x11, haddK, haddK]
      exact hX 7 (by decide)) with
    ⟨c8, hex7, hnt8, hnp8, hc8_pc, hc8_x2, hc8_x10, _, _, _, _, hc8_gm, hc8_x7, hc8_x5, hc8_x6⟩
  rcases mul3LoopTail_exec cid lp c8 im0 hdDec hdBr hd.2.1 hd.2.2 hload hnt8 hnp8 hc8_pc with
    ⟨c8b, hex7b, hnt8b, hnp8b, hc8b_pc, hc8b_x2, _, _, _, _, _, hc8b_gm, hc8b_x5, hc8b_x6, hc8b_x7⟩
  rw [hc8_x10, hc7j_x10, hc7_x10, hc6_x10, hc5b_x10] at hc8b_pc
  simp only [show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl, beq_self_eq_true,
    ↓reduceIte] at hc8b_pc
  rcases mul3EndRet_exec cid (lp + 224) pushFid c8b im0 hdPush hdRet hload hnt8b hnp8b hc8b_pc with
    ⟨c9, hex8, hnt9, hnp9, hc9_pc, hc9_x2⟩
  -- Normalize all 11 outputs against `mul3Rows11`
  dsimp only [getSReg, BioRegs.get] at hex1 hc2_x7 hc2_x5 hc2_x6 hex2 hc3_x5 hc3_x6 hc3_x7
  dsimp only [getSReg, BioRegs.get] at hex3 hc4_x6 hc4_x7 hc4_x5 hex4 hc5_x7 hc5_x5 hc5_x6
  dsimp only [getSReg, BioRegs.get] at hex5 hc6_x5 hc6_x6 hc6_x7 hex6 hc7_x6 hc7_x7 hc7_x5
  dsimp only [getSReg, BioRegs.get] at hex7 hc8_x7 hc8_x5 hc8_x6
  simp only [hc1_x11, hc1_x8, hc1_x9, hc1_x3, hc1_x6, hc1_x7, hc1_x5] at hex1 hc2_x7 hc2_x5 hc2_x6
  simp only [hc2b_x11, hc2_x11, hc1_x11, hc2b_x8, hc2_x8, hc1_x8, hc2b_x9, hc2_x9, hc1_x9,
    hc2b_x3, hc2_x3, hc1_x3, hc2b_x7, hc2b_x5, hc2b_x6] at hex2 hc3_x5 hc3_x6 hc3_x7
  simp only [hc3_x11, hc2b_x11, hc2_x11, hc1_x11, hc3_x8, hc2b_x8, hc2_x8, hc1_x8,
    hc3_x9, hc2b_x9, hc2_x9, hc1_x9, hc3_x3, hc2b_x3, hc2_x3, hc1_x3] at hex3 hc4_x6 hc4_x7 hc4_x5
  simp only [hc4j_x11, hc4_x11, hc3_x11, hc2b_x11, hc2_x11, hc1_x11, haddK,
    hc4j_x8, hc4_x8, hc3_x8, hc2b_x8, hc2_x8, hc1_x8,
    hc4j_x9, hc4_x9, hc3_x9, hc2b_x9, hc2_x9, hc1_x9,
    hc4j_x3, hc4_x3, hc3_x3, hc2b_x3, hc2_x3, hc1_x3, hc4j_x6, hc4j_x7,
      hc4j_x5] at hex4 hc5_x7 hc5_x5 hc5_x6
  simp only [hc5b_x11, hc5_x11, hc4j_x11, hc4_x11, hc3_x11, hc2b_x11, hc2_x11, hc1_x11, haddK,
    hc5b_x8, hc5_x8, hc4j_x8, hc4_x8, hc3_x8, hc2b_x8, hc2_x8, hc1_x8,
    hc5b_x9, hc5_x9, hc4j_x9, hc4_x9, hc3_x9, hc2b_x9, hc2_x9, hc1_x9,
    hc5b_x3, hc5_x3, hc4j_x3, hc4_x3, hc3_x3, hc2b_x3, hc2_x3, hc1_x3,
    hc5b_x7, hc5b_x5, hc5b_x6] at hex5 hc6_x5 hc6_x6 hc6_x7
  simp only [hc6_x11, hc5b_x11, hc5_x11, hc4j_x11, hc4_x11, hc3_x11, hc2b_x11, hc2_x11, hc1_x11,
    haddK,
    hc6_x8, hc5b_x8, hc5_x8, hc4j_x8, hc4_x8, hc3_x8, hc2b_x8, hc2_x8, hc1_x8,
    hc6_x9, hc5b_x9, hc5_x9, hc4j_x9, hc4_x9, hc3_x9, hc2b_x9, hc2_x9, hc1_x9,
    hc6_x3, hc5b_x3, hc5_x3, hc4j_x3, hc4_x3, hc3_x3, hc2b_x3, hc2_x3,
      hc1_x3] at hex6 hc7_x6 hc7_x7 hc7_x5
  simp only [hc7j_x11, hc7_x11, hc6_x11, hc5b_x11, hc5_x11, hc4j_x11, hc4_x11, hc3_x11, hc2b_x11,
    hc2_x11, hc1_x11, haddK,
    hc7j_x8, hc7_x8, hc6_x8, hc5b_x8, hc5_x8, hc4j_x8, hc4_x8, hc3_x8, hc2b_x8, hc2_x8, hc1_x8,
    hc7j_x9, hc7_x9, hc6_x9, hc5b_x9, hc5_x9, hc4j_x9, hc4_x9, hc3_x9, hc2b_x9, hc2_x9, hc1_x9,
    hc7j_x3, hc7_x3, hc6_x3, hc5b_x3, hc5_x3, hc4j_x3, hc4_x3, hc3_x3, hc2b_x3, hc2_x3, hc1_x3,
    hc7j_x6, hc7j_x7, hc7j_x5] at hex7 hc8_x7 hc8_x5 hc8_x6
  simp only [hc8b_x7, hc8b_x5, hc8b_x6] at hex8
  have hcomp := (((((((((((hex0.trans hex1).trans hex1b).trans hex2).trans hex3).trans hex3j).trans
    hex4).trans hex4b).trans hex5).trans hex6).trans hex6j).trans hex7).trans (hex7b.trans hex8)
  have htr : ∀ (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 : BitVec 32),
      let w3 (pc : Nat) (o : BitVec 32) :=
        purePcs ([0, 4, 8, 12].map (fun d => BitVec.ofNat 32 (pc + d))) ++
        [(BitVec.ofNat 32 (pc + 14), .fifoPush pushFid o)] ++
        purePcs ([16, 20, 24, 28, 32, 34, 36, 40, 44, 46, 48, 52, 56, 58, 60, 64, 68, 70].map
          (fun d => BitVec.ofNat 32 (pc + d)))
      (((((((((((([(BitVec.ofNat 32 base, .pure),
        (BitVec.ofNat 32 (base + 2), .fifoPop popFid b0),
        (BitVec.ofNat 32 (base + 4), .fifoPop popFid b1),
        (BitVec.ofNat 32 (base + 6), .fifoPop popFid b2)] ++
        purePcs ([8, 12, 16, 20, 24].map (fun d => BitVec.ofNat 32 (base + d))) ++
        [(BitVec.ofNat 32 (base + 28), .fifoPush pushFid o0)] ++
        purePcs ([30, 32, 36, 40, 44, 48, 50, 52, 56, 58].map (fun d =>
          BitVec.ofNat 32 (base + d)))) ++
        w3 lp o1) ++ purePcs [BitVec.ofNat 32 (lp + 72), BitVec.ofNat 32 (lp + 74)]) ++
        w3 (lp + 76) o2) ++ w3 (lp + 148) o3) ++
        purePcs [BitVec.ofNat 32 (lp + 220), BitVec.ofNat 32 (lp + 222)]) ++
        w3 lp o4) ++ purePcs [BitVec.ofNat 32 (lp + 72), BitVec.ofNat 32 (lp + 74)]) ++
        w3 (lp + 76) o5) ++ w3 (lp + 148) o6) ++
        purePcs [BitVec.ofNat 32 (lp + 220), BitVec.ofNat 32 (lp + 222)]) ++
        w3 lp o7) ++ (purePcs [BitVec.ofNat 32 (lp + 72), BitVec.ofNat 32 (lp + 74)] ++
        [(BitVec.ofNat 32 (lp + 224), .fifoPush pushFid o8),
         (BitVec.ofNat 32 (lp + 226), .fifoPush pushFid o9),
         (BitVec.ofNat 32 (lp + 228), .fifoPush pushFid o10),
         (BitVec.ofNat 32 (lp + 230), .pure)]) =
      mul3RowsTr base popFid pushFid b0 b1 b2 [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10] :=
    fun _ _ _ _ _ _ _ _ _ _ _ => by simp only [mul3RowsTr, List.append_assoc, lp]
  rw [htr] at hcomp
  have h11 : [(bv32W3Step b0 b1 b2 (im0.readWord (c0.regs.X11.extractLsb' 2 10)) 0#32 0#32 0#32).1,
      (bv32W3Step b0 b1 b2 (im0.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10))
        (bv32W3Step b0 b1 b2 (im0.readWord (c0.regs.X11.extractLsb' 2 10)) 0#32 0#32 0#32).2.1
        (bv32W3Step b0 b1 b2 (im0.readWord (c0.regs.X11.extractLsb' 2 10)) 0#32 0#32 0#32).2.2.1
        (bv32W3Step b0 b1 b2 (im0.readWord (c0.regs.X11.extractLsb' 2 10)) 0#32 0#32 0#32).2.2.2).1,
      (bv32W3Step b0 b1 b2 (im0.readWord ((c0.regs.X11 +
        8#32).extractLsb' 2 10)) c2.regs.X7 c2.regs.X5 c2.regs.X6).1,
      (bv32W3Step b0 b1 b2 (im0.readWord ((c0.regs.X11 +
        12#32).extractLsb' 2 10)) c3.regs.X5 c3.regs.X6 c3.regs.X7).1,
      (bv32W3Step b0 b1 b2 (im0.readWord ((c0.regs.X11 +
        16#32).extractLsb' 2 10)) c4.regs.X6 c4.regs.X7 c4.regs.X5).1,
      (bv32W3Step b0 b1 b2 (im0.readWord ((c0.regs.X11 +
        20#32).extractLsb' 2 10)) c5.regs.X7 c5.regs.X5 c5.regs.X6).1,
      (bv32W3Step b0 b1 b2 (im0.readWord ((c0.regs.X11 +
        24#32).extractLsb' 2 10)) c6.regs.X5 c6.regs.X6 c6.regs.X7).1,
      (bv32W3Step b0 b1 b2 (im0.readWord ((c0.regs.X11 +
        28#32).extractLsb' 2 10)) c7.regs.X6 c7.regs.X7 c7.regs.X5).1,
      c8.regs.X7, c8.regs.X5, c8.regs.X6] =
      mul3Rows11 (readWords im0 c0.regs.X11 8) b0 b1 b2 := by
    have hr8 : readWords im0 c0.regs.X11 8 =
        [im0.readWord (c0.regs.X11.extractLsb' 2 10),
         im0.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10),
         im0.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10),
         im0.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10),
         im0.readWord ((c0.regs.X11 + 16#32).extractLsb' 2 10),
         im0.readWord ((c0.regs.X11 + 20#32).extractLsb' 2 10),
         im0.readWord ((c0.regs.X11 + 24#32).extractLsb' 2 10),
         im0.readWord ((c0.regs.X11 + 28#32).extractLsb' 2 10)] := by
      simp only [readWords, BitVec.add_assoc]; rfl
    rw [hr8]
    simp only [mul3Rows11, mul3RowsAux]
    rw [← hc2_x7, ← hc2_x5, ← hc2_x6, ← hc3_x5, ← hc3_x6, ← hc3_x7,
      ← hc4_x6, ← hc4_x7, ← hc4_x5, ← hc5_x7, ← hc5_x5, ← hc5_x6,
      ← hc6_x5, ← hc6_x6, ← hc6_x7, ← hc7_x6, ← hc7_x7, ← hc7_x5,
      ← hc8_x7, ← hc8_x5, ← hc8_x6]
  rw [h11] at hcomp
  refine ⟨c9, hcomp, hnt9, hnp9, ?_, ?_⟩
  · rw [hc9_pc, hc8b_gm, hc8_gm, hc7j_gm, hc7_gm, hc6_gm, hc5b_gm, hc5_gm, hc4j_gm, hc4_gm,
      hc3_gm, hc2b_gm, hc2_gm, hc1_gm]
  · rw [hc9_x2, hc8b_x2, hc8_x2, hc7j_x2, hc7_x2, hc6_x2, hc5b_x2, hc5_x2, hc4j_x2, hc4_x2,
      hc3_x2, hc2b_x2, hc2_x2, hc1_x2]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
