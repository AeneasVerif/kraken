/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.BeeuModN

/-!
# Scalar-Order CIOS Montgomery Multiply (`Verify1Bio.MulModN`)

Symbolic verification over `Eventually verifyStep` of `fe_mul_mod_n` (`0x760..0x852`),
computing `(A * B * R⁻¹) mod n256 < n256` using an 8-iteration CIOS loop and final
conditional subtraction of `n256`. Supports arbitrary aliasing among `dst`, `a`, `b`
(disjoint from the 64-byte stack frame).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. 32-Bit MAC & CIOS Arithmetic Helpers -/

private theorem bv32_sub64 (sp : BitVec 32) :
    sp + (-64 : Int64).toBitVec.setWidth 32 = sp - 64#32 := by
  rw [show (-64 : Int64).toBitVec.setWidth 32 = -64#32 by decide]
  exact (BitVec.sub_eq_add_neg sp 64#32).symm

private theorem bv32_sub64_add64 (sp : BitVec 32) :
    sp - 64#32 + (64 : Int64).toBitVec.setWidth 32 = sp := by
  rw [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, show (-64#32 : BitVec 32) + 64#32 = 0#32 by decide, BitVec.add_zero]

private theorem bv32_add_imm4 (base : BitVec 32) (k : Nat) :
    base + BitVec.ofNat 32 (4 * k) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (k + 1)) := by
  rw [bv32_pos4, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem framePreserved_idx4 {base : BitVec 32} {n k : Nat} {F : Mem 32 → Prop}
    {dm : Mem 32} {v : Int} (hF : FramePreserved base n F) (hfit : base.toNat + 4 * n ≤ 2 ^ 32)
    (hk : k < n) (hFd : F dm) :
    F (Mem.storeInt dm (base + BitVec.ofNat 32 (4 * k)) 4 v) := by
  have ha : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact hF dm _ v hFd (by rw [ha]; omega) (by rw [ha]; omega)

private theorem mac_sum_nat (v2 v1 vlo vhi vc1 vc2 cur prod cin B : Nat)
    (h0 : vlo + vhi * B = prod) (h1 : v1 + vc1 * B = cur + vlo) (h2 : v2 + vc2 * B = v1 + cin) :
    v2 + (vhi + vc1 + vc2) * B = cur + prod + cin := by
  rw [Nat.add_mul, Nat.add_mul]
  omega

private theorem u32_mac_cios_spec (s0 x cur cin : BitVec 32) :
    let lo := s0 * x
    let hi := rvMulhu s0 x
    let s1 := cur + lo
    let c1 : BitVec 32 := if s1.ult lo then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    s2.toNat + (hi + c1 + c2).toNat * 2 ^ 32 =
      cur.toNat + s0.toNat * x.toNat + cin.toNat := by
  dsimp only
  have hprod := u32_mul_mulhu_spec s0 x
  have hs0 := s0.isLt
  have hx := x.isLt
  have hcur := cur.isLt
  have hcin := cin.isLt
  have hbd : cur.toNat + s0.toNat * x.toNat + cin.toNat < 2 ^ 32 * 2 ^ 32 := by
    have hmul : s0.toNat * x.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : ∀ b : Nat, 1 ≤ b → (b - 1) * (b - 1) + 2 * (b - 1) < b * b := by
      intro b hb
      have h1 : (b - 1) * (b - 1) + (b - 1) = (b - 1) * b := by
        rw [← Nat.mul_succ, show Nat.succ (b - 1) = b by omega]
      have h2 : (b - 1) * b + b = b * b := by
        rw [← Nat.succ_mul, show Nat.succ (b - 1) = b by omega]
      omega
    have hconst := hsq (2 ^ 32) Nat.one_le_two_pow
    omega
  have h1' : (cur + s0 * x).toNat +
      (if (cur + s0 * x).ult (s0 * x) then 1#32 else 0#32).toNat * 2 ^ 32 =
      cur.toNat + (s0 * x).toNat := by
    rw [BitVec.ult_eq_decide]
    by_cases hlt : (cur + s0 * x).toNat < (s0 * x).toNat
    · rw [decide_eq_true hlt, ite_eq_left rfl]
      simp only [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 by decide] at hlt ⊢
      omega
    · rw [decide_eq_false hlt, ite_eq_right (by decide)]
      simp only [BitVec.toNat_add, show (0#32 : BitVec 32).toNat = 0 by decide] at hlt ⊢
      omega
  have h2' : (cur + s0 * x + cin).toNat +
      (if (cur + s0 * x + cin).ult cin then 1#32 else 0#32).toNat * 2 ^ 32 =
      (cur + s0 * x).toNat + cin.toNat := by
    rw [BitVec.ult_eq_decide]
    by_cases hlt : (cur + s0 * x + cin).toNat < cin.toNat
    · rw [decide_eq_true hlt, ite_eq_left rfl]
      simp only [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 by decide] at hlt ⊢
      omega
    · rw [decide_eq_false hlt, ite_eq_right (by decide)]
      simp only [BitVec.toNat_add, show (0#32 : BitVec 32).toNat = 0 by decide] at hlt ⊢
      omega
  have hsum : (cur + s0 * x + cin).toNat +
      ((rvMulhu s0 x).toNat + (if (cur + s0 * x).ult (s0 * x) then 1#32 else 0#32).toNat +
        (if (cur + s0 * x + cin).ult cin then 1#32 else 0#32).toNat) * 2 ^ 32 =
      cur.toNat + s0.toNat * x.toNat + cin.toNat :=
    mac_sum_nat _ _ _ _ _ _ _ _ _ _ hprod h1' h2'
  have hlt : (rvMulhu s0 x).toNat +
      (if (cur + s0 * x).ult (s0 * x) then 1#32 else 0#32).toNat +
      (if (cur + s0 * x + cin).ult cin then 1#32 else 0#32).toNat < 2 ^ 32 := by
    have hmulLt : ((rvMulhu s0 x).toNat +
        (if (cur + s0 * x).ult (s0 * x) then 1#32 else 0#32).toNat +
        (if (cur + s0 * x + cin).ult cin then 1#32 else 0#32).toNat) * 2 ^ 32 <
        2 ^ 32 * 2 ^ 32 := by omega
    exact Nat.lt_of_mul_lt_mul_right hmulLt
  have hcarry : (rvMulhu s0 x + (if (cur + s0 * x).ult (s0 * x) then 1#32 else 0#32) +
      (if (cur + s0 * x + cin).ult cin then 1#32 else 0#32)).toNat =
      (rvMulhu s0 x).toNat + (if (cur + s0 * x).ult (s0 * x) then 1#32 else 0#32).toNat +
        (if (cur + s0 * x + cin).ult cin then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  rw [hcarry]
  exact hsum

private theorem u32_add_sltu_spec (a b : BitVec 32) :
    let s := a + b
    let c : BitVec 32 := if s.ult b then 1#32 else 0#32
    c.toNat ≤ 1 ∧ s.toNat + c.toNat * 2 ^ 32 = a.toNat + b.toNat := by
  dsimp only
  rw [BitVec.ult_eq_decide]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hlt : (a + b).toNat < b.toNat
  · rw [decide_eq_true hlt, ite_eq_left rfl]
    simp only [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 by decide] at hlt ⊢
    omega
  · rw [decide_eq_false hlt, ite_eq_right (by decide)]
    simp only [BitVec.toNat_add, show (0#32 : BitVec 32).toNat = 0 by decide] at hlt ⊢
    omega

private theorem ninv0_const :
    (((974860 : Int64).toBitVec.setWidth 32 <<< 12).signExtend 32) +
      (-945 : Int64).toBitVec.setWidth 32 = 0xee00bc4f#32 := by decide

private theorem ninv0_cancel (t0 : BitVec 32) :
    let m := t0 * 0xee00bc4f#32
    let n0 := constNWords[0]'(by decide)
    t0 + m * n0 = 0#32 := by
  dsimp only
  have hn0 : constNWords[0]'(by decide) = 0xfc632551#32 := rfl
  have hmul : (0xee00bc4f#32 : BitVec 32) * 0xfc632551#32 = -1#32 := by decide
  rw [hn0, BitVec.mul_assoc, hmul, BitVec.mul_neg, BitVec.mul_one, BitVec.add_neg_eq_sub,
    BitVec.sub_self]

private theorem c0_mac_spec (t0 : BitVec 32) :
    let mVal := t0 * 0xee00bc4f#32
    let n0 := constNWords[0]'(by decide)
    let c0 := rvMulhu mVal n0 + (if (t0 + mVal * n0).ult (mVal * n0) then 1#32 else 0#32)
    c0.toNat * 2 ^ 32 = t0.toNat + mVal.toNat * n0.toNat := by
  intro mVal n0 c0
  have hmac0 := u32_mac_cios_spec mVal n0 t0 0#32
  dsimp only at hmac0
  have h0 : t0 + mVal * n0 = 0#32 := ninv0_cancel t0
  have h2 : (t0 + mVal * n0) + 0#32 = 0#32 := by rw [h0]; rfl
  have hc2 : (if ((t0 + mVal * n0) + 0#32).ult 0#32 then 1#32 else 0#32) = (0#32 : BitVec 32) := by
    rw [h2]; rfl
  rw [hc2, h2, BitVec.add_zero, BitVec.toNat_zero, Nat.zero_add, Nat.add_zero] at hmac0
  exact hmac0

private theorem evalWords32_split_head {ws : List (BitVec 32)} (h : 0 < ws.length) :
    evalWords32 ws = ws[0].toNat + 2 ^ 32 * evalWords32 (ws.drop 1) := by
  cases ws with
  | nil => simp at h
  | cons w tl =>
    simpa [List.drop_succ_cons, List.drop_zero, Nat.mul_comm] using evalWords32_cons w tl

/-! ## 2. `fe_mul_mod_n` (`0x760..0x852`) — CIOS Montgomery Multiplication mod `n256` -/

/-- Zero-fill loop `0x780..0x788`: clears 9 words starting at `base`. -/
private theorem cios_zero_loop {base : BitVec 32} {R F : Mem 32 → Prop}
    {post : MachineState 32 → Prop} (hba : base.toNat % 4 = 0)
    (hfit : base.toNat + 36 ≤ 2 ^ 32) (hF : FramePreserved base 9 F) :
    ∀ (cnt : Nat) (d : MachineData 32) (acc : List (BitVec 32))
      (_hle : cnt ≤ 9) (_hpos : 0 < cnt) (hlen : acc.length = 9),
      (∀ k (_hk : k < 9 - cnt), acc[k]'(by omega) = 0#32) →
      d.regs.get .x10 = base + BitVec.ofNat 32 (4 * (9 - cnt)) →
      d.regs.get .x13 = BitVec.ofNat 32 cnt →
      (d.dmem =⋆ WordsAt base acc ⋆ R) → F d.dmem →
      (∀ (d' : MachineData 32),
        (∀ r : Reg, r ≠ .x10 → r ≠ .x13 → d'.regs.get r = d.regs.get r) →
        (d'.dmem =⋆ WordsAt base (List.replicate 9 0#32) ⋆ R) → F d'.dmem →
        Eventually verifyStep post ⟨d', Int64.ofNat 0x78a⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x780⟩ := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ hpos; omega
  | succ k ih =>
    intro d acc hle _ hlen hzero hx10 hx13 hmem hFd hcont
    have hidx : 9 - (k + 1) < acc.length := by omega
    refine verifyStep_sw_wordsAt (pc := 0x780) (sz := 4) (rs2 := .x0) (rs1 := .x10) (off := 0)
      (base := base) (ws := acc) (i := 9 - (k + 1)) (by decide) hmem (by rw [hlen]; decide) hidx
      (by rw [hx10, bv32_add_zero_i64]) (aligned_base_idx (k := 9 - (k + 1)) hba (by omega)) ?_
    intro dm1 hdm1 hmem1
    rw [RegFile.get_x0] at hdm1 hmem1
    have hF1 : F dm1 := hdm1 ▸ framePreserved_idx4 hF hfit (by omega) hFd
    refine verifyStep_aluRun (pc := 0x784) (n := 2) (pcEnd := 0x788)
      (ops := [(0x784, .ADDI .x10 .x10 (.int64 4)), (0x786, .ADDI .x13 .x13 (.int64 (-1)))])
      (by decide) ?_
    refine verifyStep_bne (pc := 0x788) (sz := 2) (tgt := 0x780) (rs1 := .x13) (rs2 := .x0)
      (off := -8) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [hx13, bv32_sub_1_nat k]
    cases k with
    | zero =>
      rw [ite_eq_right (fun h => h (show BitVec.ofNat 32 0 = 0#32 from rfl))]
      have hrep : acc.set (9 - 1) 0#32 = List.replicate 9 0#32 := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi _
        rw [List.getElem_replicate]
        by_cases hi8 : i = 8
        · subst hi8; simp
        · rw [List.getElem_set_ne (by omega)]
          exact hzero i (by simp [hlen] at hi; omega)
      rw [hrep] at hmem1
      refine hcont _ (fun r h10 h13 => ?_) hmem1 hF1
      simp only [RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h10.symm]
    | succ m =>
      have hne : BitVec.ofNat 32 (m + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      refine ih _ (acc.set (9 - (m + 2)) 0#32) (by omega) (by omega) (by simp [hlen])
        (fun i hi => by
          by_cases he : i = 9 - (m + 2)
          · subst he; simp
          · rw [List.getElem_set_ne (by omega)]; exact hzero i (by omega))
        (by vreg_norm; rw [hx10, bv32_add_imm4, show 9 - (m + 2) + 1 = 9 - (m + 1) by omega])
        (by vreg_norm) hmem1 hF1 fun d' hpres hmem' hF' => ?_
      refine hcont d' (fun r h10 h13 => ?_) hmem' hF'
      rw [hpres r h10 h13]
      simp only [RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h10.symm]

private theorem alu_out_mac {rf : RegFile 32} {bv cur : BitVec 32}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat} :
    let rf' := applyAluRun (applyAluRun ((applyAluRun (rf.set .x13 bv)
        [(p1, .MUL .x14 .x8 .x13), (p2, .MULHU .x15 .x8 .x13)]).set .x3 cur)
        [(p3, .ADD .x3 .x3 .x14), (p4, .SLTU .x4 .x3 .x14),
         (p5, .ADD .x3 .x3 .x5), (p6, .SLTU .x13 .x3 .x5)])
        [(p7, .ADD .x5 .x15 .x4), (p8, .ADD .x5 .x5 .x13),
         (p9, .ADDI .x10 .x10 (.int64 4)), (p10, .ADDI .x12 .x12 (.int64 4)),
         (p11, .ADDI .x27 .x27 (.int64 (-1)))]
    let lo := rf.get .x8 * bv
    let s1 := cur + lo
    let c1 : BitVec 32 := if s1.ult lo then 1#32 else 0#32
    let s2 := s1 + rf.get .x5
    let c2 : BitVec 32 := if s2.ult (rf.get .x5) then 1#32 else 0#32
    rf'.get .x5 = rvMulhu (rf.get .x8) bv + c1 + c2 ∧
    rf'.get .x10 = rf.get .x10 + (4 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .x12 = rf.get .x12 + (4 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .x27 = rf.get .x27 + (-1 : Int64).toBitVec.setWidth 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> vreg_norm

private theorem alu_pres_9 {rf : RegFile 32} {bv cur : BitVec 32}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat} {r : Reg}
    (h3 : r ≠ .x3) (h4 : r ≠ .x4) (h5 : r ≠ .x5) (h10 : r ≠ .x10) (h12 : r ≠ .x12)
    (h13 : r ≠ .x13) (h14 : r ≠ .x14) (h15 : r ≠ .x15) (h27 : r ≠ .x27) :
    (applyAluRun (applyAluRun ((applyAluRun (rf.set .x13 bv)
        [(p1, .MUL .x14 .x8 .x13), (p2, .MULHU .x15 .x8 .x13)]).set .x3 cur)
        [(p3, .ADD .x3 .x3 .x14), (p4, .SLTU .x4 .x3 .x14),
         (p5, .ADD .x3 .x3 .x5), (p6, .SLTU .x13 .x3 .x5)])
        [(p7, .ADD .x5 .x15 .x4), (p8, .ADD .x5 .x5 .x13),
         (p9, .ADDI .x10 .x10 (.int64 4)), (p10, .ADDI .x12 .x12 (.int64 4)),
         (p11, .ADDI .x27 .x27 (.int64 (-1)))]).get r = rf.get r := by
  simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
    RegFile.get_set_of_ne _ h27.symm, RegFile.get_set_of_ne _ h12.symm,
    RegFile.get_set_of_ne _ h10.symm, RegFile.get_set_of_ne _ h5.symm,
    RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h3.symm,
    RegFile.get_set_of_ne _ h4.symm, RegFile.get_set_of_ne _ h15.symm,
    RegFile.get_set_of_ne _ h14.symm]

/-- Inner multiply-accumulate loop `.Lmn_mb` (`0x796..0x7c0`): adds `a_i * B` into `acc[0..7]`. -/
private theorem cios_mb_loop {sp64 bPtr : BitVec 32} {aVal : BitVec 32} {bWs : List (BitVec 32)}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hbLen : bWs.length = 8) (hspAl : sp64.toNat % 4 = 0) (hspFit : sp64.toNat + 32 ≤ 2 ^ 32)
    (hbAl : bPtr.toNat % 4 = 0) (hbFit : bPtr.toNat + 32 ≤ 2 ^ 32)
    (hF : FramePreserved sp64 8 F) (hFB : ∀ dm, F dm → MemHasWords dm bPtr bWs) :
    ∀ (cnt : Nat) (d : MachineData 32) (acc accOld : List (BitVec 32)) (cin : BitVec 32),
      cnt ≤ 8 → 0 < cnt → acc.length = 8 → accOld.length = 8 →
      acc.drop (8 - cnt) = accOld.drop (8 - cnt) →
      evalWords32 (acc.take (8 - cnt)) + cin.toNat * 2 ^ (32 * (8 - cnt)) =
        evalWords32 (accOld.take (8 - cnt)) + aVal.toNat * evalWords32 (bWs.take (8 - cnt)) →
      d.regs.get .x8 = aVal →
      d.regs.get .x10 = sp64 + BitVec.ofNat 32 (4 * (8 - cnt)) →
      d.regs.get .x12 = bPtr + BitVec.ofNat 32 (4 * (8 - cnt)) →
      d.regs.get .x5 = cin →
      d.regs.get .x27 = BitVec.ofNat 32 cnt →
      (d.dmem =⋆ WordsAt sp64 acc ⋆ R) → F d.dmem →
      (∀ (d' : MachineData 32) (acc' : List (BitVec 32)) (cout : BitVec 32),
        acc'.length = 8 →
        evalWords32 acc' + cout.toNat * 2 ^ 256 =
          evalWords32 accOld + aVal.toNat * evalWords32 bWs →
        d'.regs.get .x5 = cout →
        (∀ r : Reg, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x10 → r ≠ .x12 →
          r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → d'.regs.get r = d.regs.get r) →
        (d'.dmem =⋆ WordsAt sp64 acc' ⋆ R) → F d'.dmem →
        Eventually verifyStep post ⟨d', Int64.ofNat 0x7c4⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x796⟩ := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro d acc accOld cin hle _ hlen hoLen hdrop hinv hx8 hx10 hx12 hx5 hx27 hmem hFd hcont
    let idx := 8 - (k + 1)
    have hidxLt : idx < 8 := by omega
    have hhasB := memHasWords_idx (hFB d.dmem hFd) (by rw [hbLen]; decide) (i := idx) (by omega)
    have haccHas := memHasWords_idx (memHasWords_of_sep hmem (by rw [hlen]; decide))
      (by rw [hlen]; decide) (i := idx) (by omega)
    have haccEq : acc[idx]'(by omega) = accOld[idx]'(by omega) := by
      have h1 := congrArg (fun l : List (BitVec 32) => l[0]?) hdrop
      rw [List.getElem?_eq_getElem (by rw [List.length_drop, hlen]; omega),
        List.getElem?_eq_getElem (by rw [List.length_drop, hoLen]; omega)] at h1
      simpa only [Option.some.injEq, List.getElem_drop, Nat.add_zero] using h1
    refine verifyStep_lw (pc := 0x796) (sz := 2) (rd := .x13) (rs1 := .x12) (off := 0)
      (v := bWs[idx]'(by omega)) (by decide)
      (by rw [hx12, bv32_add_zero_i64]; exact hhasB)
      (by rw [hx12, bv32_add_zero_i64]; exact aligned_base_idx (k := idx) hbAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x798) (n := 2) (pcEnd := 0x7a0)
      (ops := [(0x798, .MUL .x14 .x8 .x13), (0x79c, .MULHU .x15 .x8 .x13)]) (by decide) ?_
    refine verifyStep_lw (pc := 0x7a0) (sz := 4) (rd := .x3) (rs1 := .x10) (off := 0)
      (v := acc[idx]'(by omega)) (by decide)
      (by vreg_norm; rw [hx10, bv32_add_zero_i64]; exact haccHas)
      (by vreg_norm; rw [hx10, bv32_add_zero_i64]; exact aligned_base_idx (k :=
        idx) hspAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x7a4) (n := 4) (pcEnd := 0x7b0)
      (ops := [(0x7a4, .ADD .x3 .x3 .x14), (0x7a6, .SLTU .x4 .x3 .x14),
        (0x7aa, .ADD .x3 .x3 .x5), (0x7ac, .SLTU .x13 .x3 .x5)]) (by decide) ?_
    let bv := bWs[idx]'(by omega)
    let cur := acc[idx]'(by omega)
    let s1 := cur + aVal * bv
    let c1 : BitVec 32 := if s1.ult (aVal * bv) then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    let cout := rvMulhu aVal bv + c1 + c2
    have hmac : s2.toNat + cout.toNat * 2 ^ 32 = cur.toNat + aVal.toNat * bv.toNat + cin.toNat :=
      u32_mac_cios_spec aVal bv cur cin
    refine verifyStep_sw_wordsAt (pc := 0x7b0) (sz := 4) (rs2 := .x3) (rs1 := .x10) (off := 0)
      (base := sp64) (ws := acc) (i := idx) (by decide) hmem (by rw [hlen]; decide) (by omega)
      (by vreg_norm; rw [hx10, bv32_add_zero_i64])
      (aligned_base_idx (k := idx) hspAl (by omega)) ?_
    intro dm1 hdm1 hmem1
    have hF1 : F dm1 := hdm1 ▸ framePreserved_idx4 hF hspFit (by omega) hFd
    have hx3Val : (applyAluRun ((applyAluRun (d.regs.set .x13 bv)
        [(0x798, .MUL .x14 .x8 .x13), (0x79c, .MULHU .x15 .x8 .x13)]).set .x3 cur)
        [(0x7a4, .ADD .x3 .x3 .x14), (0x7a6, .SLTU .x4 .x3 .x14),
         (0x7aa, .ADD .x3 .x3 .x5), (0x7ac, .SLTU .x13 .x3 .x5)]).get .x3 = s2 := by
      vreg_norm; rw [hx8, hx5]
    rw [hx3Val] at hmem1
    refine verifyStep_aluRun (pc := 0x7b4) (n := 5) (pcEnd := 0x7c0)
      (ops := [(0x7b4, .ADD .x5 .x15 .x4), (0x7b8, .ADD .x5 .x5 .x13),
        (0x7ba, .ADDI .x10 .x10 (.int64 4)), (0x7bc, .ADDI .x12 .x12 (.int64 4)),
        (0x7be, .ADDI .x27 .x27 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x7c0) (sz := 4) (tgt := 0x796) (rs1 := .x27) (rs2 := .x0)
      (off := -42) (by decide) (by decide) (by decide) (by decide) ?_
    have hinvNext : evalWords32 ((acc.set idx s2).take (idx + 1)) +
        cout.toNat * 2 ^ (32 * (idx + 1)) =
        evalWords32 (accOld.take (idx + 1)) + aVal.toNat * evalWords32 (bWs.take (idx + 1)) := by
      have h1 := evalWords32_take_succ (ws := acc.set idx s2) (k := idx) (by simp [hlen]; omega)
      have htake : (acc.set idx s2).take idx = acc.take idx := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi _
        have hilt : i < idx :=
          by rw [List.length_take_of_le (by simp [hlen]; omega)] at hi; exact hi
        simp only [List.getElem_take]
        rw [List.getElem_set_ne (by omega)]
      rw [htake, List.getElem_set_self] at h1
      have h2 := evalWords32_take_succ (ws := accOld) (k := idx) (by omega)
      have h3 := evalWords32_take_succ (ws := bWs) (k := idx) (by omega)
      rw [h1, h2, h3, show 32 * (idx + 1) = 32 * idx + 32 by omega, Nat.pow_add, Nat.mul_add]
      have hpow : s2.toNat * 2 ^ (32 * idx) + cout.toNat * (2 ^ (32 * idx) * 2 ^ 32) =
          (cur.toNat + aVal.toNat * bv.toNat + cin.toNat) * 2 ^ (32 * idx) := by
        rw [← hmac, Nat.add_mul, Nat.mul_assoc cout.toNat, Nat.mul_comm (2 ^ 32)]
      have hcurEq : cur.toNat = (accOld[idx]'(by omega)).toNat := congrArg BitVec.toNat haccEq
      rw [Nat.add_assoc, hpow, hcurEq, Nat.add_mul, Nat.add_mul]
      have hcm : aVal.toNat * bv.toNat * 2 ^ (32 * idx) =
          aVal.toNat * (bv.toNat * 2 ^ (32 * idx)) := Nat.mul_assoc ..
      rw [hcm]
      dsimp only [idx, bv] at hinv ⊢
      omega
    dsimp only
    let dNext : MachineData 32 :=
      ⟨applyAluRun (applyAluRun ((applyAluRun (d.regs.set .x13 bv)
          [(0x798, .MUL .x14 .x8 .x13), (0x79c, .MULHU .x15 .x8 .x13)]).set .x3 cur)
          [(0x7a4, .ADD .x3 .x3 .x14), (0x7a6, .SLTU .x4 .x3 .x14),
           (0x7aa, .ADD .x3 .x3 .x5), (0x7ac, .SLTU .x13 .x3 .x5)])
          [(0x7b4, .ADD .x5 .x15 .x4), (0x7b8, .ADD .x5 .x5 .x13),
           (0x7ba, .ADDI .x10 .x10 (.int64 4)), (0x7bc, .ADDI .x12 .x12 (.int64 4)),
           (0x7be, .ADDI .x27 .x27 (.int64 (-1)))], dm1, d.csrs⟩
    have hout := alu_out_mac (rf := d.regs) (bv := bv) (cur := cur)
      (p1 := 0x798) (p2 := 0x79c) (p3 := 0x7a4) (p4 := 0x7a6) (p5 := 0x7aa) (p6 := 0x7ac)
      (p7 := 0x7b4) (p8 := 0x7b8) (p9 := 0x7ba) (p10 := 0x7bc) (p11 := 0x7be)
    dsimp only at hout
    rw [hout.2.2.2, RegFile.get_x0, hx27, bv32_sub_1_nat k]
    cases k with
    | zero =>
      rw [ite_eq_right (fun h => h (show BitVec.ofNat 32 0 = 0#32 from rfl))]
      have htake8 : (acc.set 7 s2).take 8 = acc.set 7 s2 := List.take_of_length_le (by simp [hlen])
      have ho8 : accOld.take 8 = accOld := List.take_of_length_le (by omega)
      have hb8 : bWs.take 8 = bWs := List.take_of_length_le (by omega)
      rw [show idx + 1 = 8 by omega, htake8, ho8, hb8, show 32 * 8 = 256 by decide] at hinvNext
      exact hcont dNext (acc.set 7 s2) cout (by simp [hlen]) hinvNext
        (by dsimp only [dNext]; rw [hout.1, hx8, hx5])
        (fun r h3 h4 h5 h10 h12 h13 h14 h15 h27 => by
          dsimp only [dNext]
          exact alu_pres_9 h3 h4 h5 h10 h12 h13 h14 h15 h27) hmem1 hF1
    | succ m =>
      have hne : BitVec.ofNat 32 (m + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      rw [ite_eq_left hne]
      have hdropNext : (acc.set idx s2).drop (8 - (m + 1)) = accOld.drop (8 - (m + 1)) := by
        apply List.ext_getElem (by simp [hlen, hoLen])
        intro i hi _
        simp only [List.getElem_drop]
        rw [List.getElem_set_ne (by omega)]
        have h2 := congrArg (fun l : List (BitVec 32) => l[i + 1]?) hdrop
        rw [List.getElem?_eq_getElem (by rw [List.length_drop, hlen]; simp [hlen] at hi; omega),
          List.getElem?_eq_getElem
            (by rw [List.length_drop, hoLen]; simp [hlen] at hi; omega)] at h2
        simp only [Option.some.injEq, List.getElem_drop] at h2
        have hidxL : 8 - (m + 1 + 1) + (i + 1) = 8 - (m + 1) + i := by omega
        simp only [hidxL] at h2
        exact h2
      refine ih dNext (acc.set idx s2) accOld cout (by omega) (by omega) (by simp [hlen]) hoLen
        hdropNext (by rw [show 8 - (m + 1) = idx + 1 by omega]; exact hinvNext)
        (by dsimp only [dNext]
            rw [alu_pres_9 (r := .x8) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide), hx8])
        (by dsimp only [dNext]; rw [hout.2.1, hx10, bv32_add_imm4,
          show 8 - (m + 1 + 1) + 1 = 8 - (m + 1) by omega])
        (by dsimp only [dNext]; rw [hout.2.2.1, hx12, bv32_add_imm4,
          show 8 - (m + 1 + 1) + 1 = 8 - (m + 1) by omega])
        (by dsimp only [dNext]; rw [hout.1, hx8, hx5])
        (by dsimp only [dNext]; rw [hout.2.2.2, hx27, bv32_sub_1_nat (m + 1)]) hmem1 hF1
        fun d' acc' cout' ha'L ha'Eq hx5' hpres' hmem' hF' => ?_
      refine hcont d' acc' cout' ha'L ha'Eq hx5' (fun r h3 h4 h5 h10 h12 h13 h14 h15 h27 => ?_)
        hmem' hF'
      rw [hpres' r h3 h4 h5 h10 h12 h13 h14 h15 h27]
      dsimp only [dNext]
      exact alu_pres_9 h3 h4 h5 h10 h12 h13 h14 h15 h27

/-- Inner Montgomery reduction-and-shift loop `.Lmn_rn` (`0x7f2..0x81c`):
computes `acc[j] ← acc[j+1] + m * N[j+1] + cin` for `j = 0..6`. -/
private theorem cios_rn_loop {sp64 : BitVec 32} {mVal : BitVec 32}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hspAl : sp64.toNat % 4 = 0) (hspFit : sp64.toNat + 32 ≤ 2 ^ 32)
    (hF : FramePreserved sp64 8 F) (hFN : ∀ dm, F dm → MemHasWords dm 0x0c44#32 constNWords) :
    ∀ (cnt : Nat) (d : MachineData 32) (acc accOld : List (BitVec 32)) (cin cin0 : BitVec 32),
      cnt ≤ 7 → 0 < cnt → acc.length = 8 → accOld.length = 8 →
      acc.drop (7 - cnt + 1) = accOld.drop (7 - cnt + 1) →
      evalWords32 (acc.take (7 - cnt)) + cin.toNat * 2 ^ (32 * (7 - cnt)) =
        evalWords32 ((accOld.drop 1).take (7 - cnt)) +
          mVal.toNat * evalWords32 ((constNWords.drop 1).take (7 - cnt)) + cin0.toNat →
      d.regs.get .x8 = mVal →
      d.regs.get .x10 = sp64 + BitVec.ofNat 32 (4 * (7 - cnt)) →
      d.regs.get .x12 = 0x0c44#32 + BitVec.ofNat 32 (4 * (7 - cnt + 1)) →
      d.regs.get .x5 = cin →
      d.regs.get .x27 = BitVec.ofNat 32 cnt →
      (d.dmem =⋆ WordsAt sp64 acc ⋆ R) → F d.dmem →
      (∀ (d' : MachineData 32) (acc' : List (BitVec 32)) (cout : BitVec 32),
        acc'.length = 8 →
        evalWords32 (acc'.take 7) + cout.toNat * 2 ^ 224 =
          evalWords32 (accOld.drop 1) + mVal.toNat * evalWords32 (constNWords.drop 1) +
            cin0.toNat →
        d'.regs.get .x5 = cout →
        (∀ r : Reg, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x10 → r ≠ .x12 →
          r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → d'.regs.get r = d.regs.get r) →
        (d'.dmem =⋆ WordsAt sp64 acc' ⋆ R) → F d'.dmem →
        Eventually verifyStep post ⟨d', Int64.ofNat 0x820⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x7f2⟩ := by
  have hconstNLen : constNWords.length = 8 := by decide
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro d acc accOld cin cin0 hle _ hlen hoLen hdrop hinv hx8 hx10 hx12 hx5 hx27 hmem hFd hcont
    let idx := 7 - (k + 1)
    have hidxLt : idx < 7 := by omega
    have hhasN := memHasWords_idx (hFN d.dmem hFd) (by decide) (i := idx + 1) (by omega)
    have haccHas := memHasWords_idx (memHasWords_of_sep hmem (by rw [hlen]; decide))
      (by rw [hlen]; decide) (i := idx + 1) (by omega)
    have haccEq : acc[idx + 1]'(by omega) = accOld[idx + 1]'(by omega) := by
      have h1 := congrArg (fun l : List (BitVec 32) => l[0]?) hdrop
      rw [List.getElem?_eq_getElem (by rw [List.length_drop, hlen]; omega),
        List.getElem?_eq_getElem (by rw [List.length_drop, hoLen]; omega)] at h1
      simpa only [Option.some.injEq, List.getElem_drop, Nat.add_zero] using h1
    refine verifyStep_lw (pc := 0x7f2) (sz := 2) (rd := .x13) (rs1 := .x12) (off := 0)
      (v := constNWords[idx + 1]'(by omega)) (by decide)
      (by rw [hx12, bv32_add_zero_i64]; exact hhasN)
      (by rw [hx12, bv32_add_zero_i64]
          exact aligned_base_idx (k := idx + 1) (by decide) (by
            rw [show (0x0c44#32 : BitVec 32).toNat = 0xc44 by decide]; omega)) ?_
    refine verifyStep_aluRun (pc := 0x7f4) (n := 2) (pcEnd := 0x7fc)
      (ops := [(0x7f4, .MUL .x14 .x8 .x13), (0x7f8, .MULHU .x15 .x8 .x13)]) (by decide) ?_
    refine verifyStep_lw (pc := 0x7fc) (sz := 4) (rd := .x3) (rs1 := .x10) (off := 4)
      (v := acc[idx + 1]'(by omega)) (by decide)
      (by vreg_norm; rw [hx10, bv32_add_imm4]; exact haccHas)
      (by vreg_norm; rw [hx10, bv32_add_imm4]; exact aligned_base_idx (k := idx +
        1) hspAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x800) (n := 4) (pcEnd := 0x80c)
      (ops := [(0x800, .ADD .x3 .x3 .x14), (0x802, .SLTU .x4 .x3 .x14),
        (0x806, .ADD .x3 .x3 .x5), (0x808, .SLTU .x13 .x3 .x5)]) (by decide) ?_
    let nv := constNWords[idx + 1]'(by omega)
    let cur := acc[idx + 1]'(by omega)
    let s1 := cur + mVal * nv
    let c1 : BitVec 32 := if s1.ult (mVal * nv) then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    let cout := rvMulhu mVal nv + c1 + c2
    have hmac : s2.toNat + cout.toNat * 2 ^ 32 = cur.toNat + mVal.toNat * nv.toNat + cin.toNat :=
      u32_mac_cios_spec mVal nv cur cin
    refine verifyStep_sw_wordsAt (pc := 0x80c) (sz := 4) (rs2 := .x3) (rs1 := .x10) (off := 0)
      (base := sp64) (ws := acc) (i := idx) (by decide) hmem (by rw [hlen]; decide) (by omega)
      (by vreg_norm; rw [hx10, bv32_add_zero_i64])
      (aligned_base_idx (k := idx) hspAl (by omega)) ?_
    intro dm1 hdm1 hmem1
    have hF1 : F dm1 := hdm1 ▸ framePreserved_idx4 hF hspFit (by omega) hFd
    have hx3Val : (applyAluRun ((applyAluRun (d.regs.set .x13 nv)
        [(0x7f4, .MUL .x14 .x8 .x13), (0x7f8, .MULHU .x15 .x8 .x13)]).set .x3 cur)
        [(0x800, .ADD .x3 .x3 .x14), (0x802, .SLTU .x4 .x3 .x14),
         (0x806, .ADD .x3 .x3 .x5), (0x808, .SLTU .x13 .x3 .x5)]).get .x3 = s2 := by
      vreg_norm; rw [hx8, hx5]
    rw [hx3Val] at hmem1
    refine verifyStep_aluRun (pc := 0x810) (n := 5) (pcEnd := 0x81c)
      (ops := [(0x810, .ADD .x5 .x15 .x4), (0x814, .ADD .x5 .x5 .x13),
        (0x816, .ADDI .x10 .x10 (.int64 4)), (0x818, .ADDI .x12 .x12 (.int64 4)),
        (0x81a, .ADDI .x27 .x27 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x81c) (sz := 4) (tgt := 0x7f2) (rs1 := .x27) (rs2 := .x0)
      (off := -42) (by decide) (by decide) (by decide) (by decide) ?_
    have hinvNext : evalWords32 ((acc.set idx s2).take (idx + 1)) +
        cout.toNat * 2 ^ (32 * (idx + 1)) =
        evalWords32 ((accOld.drop 1).take (idx + 1)) +
          mVal.toNat * evalWords32 ((constNWords.drop 1).take (idx + 1)) + cin0.toNat := by
      have h1 := evalWords32_take_succ (ws := acc.set idx s2) (k := idx) (by simp [hlen]; omega)
      have htake : (acc.set idx s2).take idx = acc.take idx := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi _
        have hilt : i < idx :=
          by rw [List.length_take_of_le (by simp [hlen]; omega)] at hi; exact hi
        simp only [List.getElem_take]
        rw [List.getElem_set_ne (by omega)]
      rw [htake, List.getElem_set_self] at h1
      have h2 := evalWords32_take_succ (ws := accOld.drop 1) (k := idx)
        (by rw [List.length_drop, hoLen]; omega)
      have h3 := evalWords32_take_succ (ws := constNWords.drop 1) (k := idx)
        (by rw [List.length_drop, hconstNLen]; omega)
      simp only [List.getElem_drop, show 1 + idx = idx + 1 by omega] at h2 h3
      rw [h1, h2, h3, show 32 * (idx + 1) = 32 * idx + 32 by omega, Nat.pow_add, Nat.mul_add]
      have hpow : s2.toNat * 2 ^ (32 * idx) + cout.toNat * (2 ^ (32 * idx) * 2 ^ 32) =
          (cur.toNat + mVal.toNat * nv.toNat + cin.toNat) * 2 ^ (32 * idx) := by
        rw [← hmac, Nat.add_mul, Nat.mul_assoc cout.toNat, Nat.mul_comm (2 ^ 32)]
      have hcurEq : cur.toNat = (accOld[idx + 1]'(by omega)).toNat := congrArg BitVec.toNat haccEq
      rw [Nat.add_assoc, hpow, hcurEq, Nat.add_mul, Nat.add_mul]
      have hcm : mVal.toNat * nv.toNat * 2 ^ (32 * idx) =
          mVal.toNat * (nv.toNat * 2 ^ (32 * idx)) := Nat.mul_assoc ..
      rw [hcm]
      dsimp only [idx, nv] at hinv ⊢
      omega
    dsimp only
    let dNext : MachineData 32 :=
      ⟨applyAluRun (applyAluRun ((applyAluRun (d.regs.set .x13 nv)
          [(0x7f4, .MUL .x14 .x8 .x13), (0x7f8, .MULHU .x15 .x8 .x13)]).set .x3 cur)
          [(0x800, .ADD .x3 .x3 .x14), (0x802, .SLTU .x4 .x3 .x14),
           (0x806, .ADD .x3 .x3 .x5), (0x808, .SLTU .x13 .x3 .x5)])
          [(0x810, .ADD .x5 .x15 .x4), (0x814, .ADD .x5 .x5 .x13),
           (0x816, .ADDI .x10 .x10 (.int64 4)), (0x818, .ADDI .x12 .x12 (.int64 4)),
           (0x81a, .ADDI .x27 .x27 (.int64 (-1)))], dm1, d.csrs⟩
    have hout := alu_out_mac (rf := d.regs) (bv := nv) (cur := cur)
      (p1 := 0x7f4) (p2 := 0x7f8) (p3 := 0x800) (p4 := 0x802) (p5 := 0x806) (p6 := 0x808)
      (p7 := 0x810) (p8 := 0x814) (p9 := 0x816) (p10 := 0x818) (p11 := 0x81a)
    dsimp only at hout
    rw [hout.2.2.2, RegFile.get_x0, hx27, bv32_sub_1_nat k]
    cases k with
    | zero =>
      rw [ite_eq_right (fun h => h (show BitVec.ofNat 32 0 = 0#32 from rfl))]
      have ho7 : (accOld.drop 1).take 7 = accOld.drop 1 :=
        List.take_of_length_le (by simp [hoLen])
      have hn7 : (constNWords.drop 1).take 7 = constNWords.drop 1 := by decide
      rw [show idx + 1 = 7 by omega, ho7, hn7, show 32 * 7 = 224 by decide] at hinvNext
      exact hcont dNext (acc.set 6 s2) cout (by simp [hlen]) hinvNext
        (by dsimp only [dNext]; rw [hout.1, hx8, hx5])
        (fun r h3 h4 h5 h10 h12 h13 h14 h15 h27 => by
          dsimp only [dNext]
          exact alu_pres_9 h3 h4 h5 h10 h12 h13 h14 h15 h27) hmem1 hF1
    | succ m =>
      have hne : BitVec.ofNat 32 (m + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      rw [ite_eq_left hne]
      have hdropNext : (acc.set idx s2).drop (7 - (m + 1) + 1) =
          accOld.drop (7 - (m + 1) + 1) := by
        apply List.ext_getElem (by simp [hlen, hoLen])
        intro i hi _
        simp only [List.getElem_drop]
        rw [List.getElem_set_ne (by omega)]
        have h2 := congrArg (fun l : List (BitVec 32) => l[i + 1]?) hdrop
        rw [List.getElem?_eq_getElem (by rw [List.length_drop, hlen]; simp [hlen] at hi; omega),
          List.getElem?_eq_getElem
            (by rw [List.length_drop, hoLen]; simp [hlen] at hi; omega)] at h2
        simp only [Option.some.injEq, List.getElem_drop] at h2
        have hidxL : 7 - (m + 1 + 1) + 1 + (i + 1) = 7 - (m + 1) + 1 + i := by omega
        simp only [hidxL] at h2
        exact h2
      refine ih dNext (acc.set idx s2) accOld cout cin0 (by omega) (by omega) (by simp [hlen]) hoLen
        hdropNext (by rw [show 7 - (m + 1) = idx + 1 by omega]; exact hinvNext)
        (by dsimp only [dNext]
            rw [alu_pres_9 (r := .x8) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide), hx8])
        (by dsimp only [dNext]; rw [hout.2.1, hx10, bv32_add_imm4,
          show 7 - (m + 1 + 1) + 1 = 7 - (m + 1) by omega])
        (by dsimp only [dNext]; rw [hout.2.2.1, hx12, bv32_add_imm4,
          show 7 - (m + 1 + 1) + 1 + 1 = 7 - (m + 1) + 1 by omega])
        (by dsimp only [dNext]; rw [hout.1, hx8, hx5])
        (by dsimp only [dNext]; rw [hout.2.2.2, hx27, bv32_sub_1_nat (m + 1)]) hmem1 hF1
        fun d' acc' cout' ha'L ha'Eq hx5' hpres' hmem' hF' => ?_
      refine hcont d' acc' cout' ha'L ha'Eq hx5' (fun r h3 h4 h5 h10 h12 h13 h14 h15 h27 => ?_)
        hmem' hF'
      rw [hpres' r h3 h4 h5 h10 h12 h13 h14 h15 h27]
      dsimp only [dNext]
      exact alu_pres_9 h3 h4 h5 h10 h12 h13 h14 h15 h27

private theorem cios_step_alg
    (B B7 B8 accN acc2_7 hiN t2 c3 w7 hi1 hiW cRn cMb acc1 acc8 aB acc1d m N N0 Nd c0 t0 : Int)
    (hB8 : B8 = B7 * B)
    (e1 : accN = acc2_7 + w7 * B7) (e2 : hiN = t2 + c3)
    (e3 : w7 + c3 * B = hi1 + cRn) (e4 : hi1 + t2 * B = hiW + cMb)
    (e5 : acc2_7 + cRn * B7 = acc1d + m * Nd + c0) (e6 : c0 * B = t0 + m * N0)
    (e7 : acc1 + cMb * B8 = acc8 + aB) (e8 : acc1 = t0 + B * acc1d) (e9 : N = N0 + B * Nd) :
    (accN + hiN * B8) * B = (acc8 + hiW * B8) + aB + m * N := by
  have h1 : accN + hiN * B8 = acc2_7 + (w7 + c3 * B) * B7 + t2 * B8 := by
    rw [e1, e2, Int.add_mul, Int.add_mul, hB8, Int.mul_assoc c3, Int.mul_comm B B7]; omega
  have h2 : accN + hiN * B8 = (acc2_7 + cRn * B7) + (hi1 + t2 * B) * B7 := by
    rw [h1, e3, Int.add_mul, Int.add_mul, hB8, Int.mul_assoc t2, Int.mul_comm B B7]; omega
  have h3 : accN + hiN * B8 = acc1d + m * Nd + c0 + hiW * B7 + cMb * B7 := by
    rw [h2, e4, e5, Int.add_mul]; omega
  calc (accN + hiN * B8) * B
    _ = (acc1d + m * Nd + c0 + hiW * B7 + cMb * B7) * B := by rw [h3]
    _ = acc1d * B + m * Nd * B + c0 * B + hiW * (B7 * B) + cMb * (B7 * B) := by
      simp only [Int.add_mul, Int.mul_assoc]
    _ = (t0 + B * acc1d) + cMb * B8 + hiW * B8 + m * (N0 + B * Nd) := by
      rw [e6, ← hB8, Int.mul_add, Int.mul_comm B acc1d, Int.mul_comm B Nd, Int.mul_assoc]; omega
    _ = acc8 + aB + hiW * B8 + m * N := by rw [← e8, e7, ← e9]
    _ = (acc8 + hiW * B8) + aB + m * N := by omega

private theorem cios_step_nat
    (B B7 B8 accN acc2_7 hiN t2 c3 w7 hi1 hiW cRn cMb acc1 acc8 aB acc1d m N N0 Nd c0 t0 : Nat)
    (hB8 : B8 = B7 * B)
    (e1 : accN = acc2_7 + w7 * B7) (e2 : hiN = t2 + c3)
    (e3 : w7 + c3 * B = hi1 + cRn) (e4 : hi1 + t2 * B = hiW + cMb)
    (e5 : acc2_7 + cRn * B7 = acc1d + m * Nd + c0) (e6 : c0 * B = t0 + m * N0)
    (e7 : acc1 + cMb * B8 = acc8 + aB) (e8 : acc1 = t0 + B * acc1d) (e9 : N = N0 + B * Nd) :
    (accN + hiN * B8) * B = (acc8 + hiW * B8) + aB + m * N := by
  have hI := cios_step_alg B B7 B8 accN acc2_7 hiN t2 c3 w7 hi1 hiW cRn cMb acc1 acc8 aB acc1d
    m N N0 Nd c0 t0 (by exact_mod_cast hB8) (by exact_mod_cast e1) (by exact_mod_cast e2)
    (by exact_mod_cast e3) (by exact_mod_cast e4) (by exact_mod_cast e5) (by exact_mod_cast e6)
    (by exact_mod_cast e7) (by exact_mod_cast e8) (by exact_mod_cast e9)
  exact_mod_cast hI

/-- Middle block `0x7c4..0x7f2` of `.Lmn_out`: updates `hiW += cMb`, computes Montgomery
quotient `m = acc[0] * ninv0`, and computes carry `c0` from `acc[0] + m * N[0]`. -/
private theorem cios_mid_block {sp64 : BitVec 32} {acc1 stkHi : List (BitVec 32)}
    {hiW cMb : BitVec 32} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    {d1 : MachineData 32}
    (hacc1L : acc1.length = 8) (hhiLen : stkHi.length = 7)
    (hspAl : sp64.toNat % 4 = 0) (hspFit : sp64.toNat + 64 ≤ 2 ^ 32)
    (hhiNinv : stkHi[0]'(by omega) = 0xee00bc4f#32)
    (hhiN : stkHi[3]'(by omega) = 0x0c44#32)
    (hFhi : FramePreserved (sp64 + 32#32) 1 F)
    (hFN : ∀ dm, F dm → MemHasWords dm 0x0c44#32 constNWords)
    (hsp1 : d1.regs.get .x2 = sp64) (hx5_1 : d1.regs.get .x5 = cMb)
    (hmem1 : d1.dmem =⋆ WordsAt sp64 acc1 ⋆ (WordsAt (sp64 + 32#32) [hiW] ⋆
      (WordsAt (sp64 + 36#32) stkHi ⋆ R))) (hF1 : F d1.dmem)
    (hcont : ∀ (dMid : MachineData 32),
      let hi1 := hiW + cMb
      let t2 : BitVec 32 := if hi1.ult cMb then 1#32 else 0#32
      let t0 := acc1[0]'(by omega)
      let mVal := t0 * 0xee00bc4f#32
      let n0 := constNWords[0]'(by decide)
      let c0 := rvMulhu mVal n0 + (if (t0 + mVal * n0).ult (mVal * n0) then 1#32 else 0#32)
      dMid.regs.get .x2 = sp64 → dMid.regs.get .x5 = c0 → dMid.regs.get .x7 = t2 →
      dMid.regs.get .x8 = mVal → dMid.regs.get .x10 = sp64 →
      dMid.regs.get .x11 = d1.regs.get .x11 → dMid.regs.get .x12 = 0x0c48#32 →
      dMid.regs.get .x26 = d1.regs.get .x26 → dMid.regs.get .x27 = 7#32 →
      (dMid.dmem =⋆ WordsAt sp64 acc1 ⋆ (WordsAt (sp64 + 32#32) [hi1] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ R))) → F dMid.dmem →
      Eventually verifyStep post ⟨dMid, Int64.ofNat 0x7f2⟩) :
    Eventually verifyStep post ⟨d1, Int64.ofNat 0x7c4⟩ := by
  have hsp32Al : (sp64 + 32#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 by decide]; omega
  have hsp32Fit : (sp64 + 32#32).toNat + 4 ≤ 2 ^ 32 := by
    simp only [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 by decide]; omega
  have hhiHas : MemHasU32 d1.dmem (sp64 + 32#32) hiW := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp64 acc1) (WordsAt (sp64 + 32#32) [hiW])
      (WordsAt (sp64 + 36#32) stkHi ⋆ R)
    have hm' := memHasWords_of_sep (h1 ▸ hmem1) (by simp)
    simpa using memHasWords_idx hm' (by simp) (i := 0) (by simp)
  refine verifyStep_lw (pc := 0x7c4) (sz := 2) (rd := .x3) (rs1 := .x2) (off := 32) (v := hiW)
    (by decide)
    (by rw [hsp1, show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide]; exact hhiHas)
    (by rw [hsp1, show (32 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 8) by decide]
        exact aligned_base_idx (k := 8) hspAl (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x7c6) (n := 2) (pcEnd := 0x7cc)
    (ops := [(0x7c6, .ADD .x3 .x3 .x5), (0x7c8, .SLTU .x7 .x3 .x5)]) (by decide) ?_
  let hi1 := hiW + cMb
  have hmem1Hi : d1.dmem =⋆ WordsAt (sp64 + 32#32) [hiW] ⋆
      (WordsAt sp64 acc1 ⋆ (WordsAt (sp64 + 36#32) stkHi ⋆ R)) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt sp64 acc1) (WordsAt (sp64 + 32#32) [hiW])
      (WordsAt (sp64 + 36#32) stkHi ⋆ R)
    exact h ▸ hmem1
  refine verifyStep_sw_wordsAt (pc := 0x7cc) (sz := 2) (rs2 := .x3) (rs1 := .x2) (off := 32)
    (base := sp64 + 32#32) (ws := [hiW]) (i := 0) (by decide) hmem1Hi (by simp) (by simp)
    (by vreg_norm; rw [hsp1, show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide]; simp)
    (by simp only [Nat.mul_zero, BitVec.add_zero]; exact isAligned_w32_of_mod hsp32Al) ?_
  intro dm2 hdm2 hmem2Hi
  have hx3_1 : (applyAluRun (d1.regs.set .x3 hiW)
      [(0x7c6, .ADD .x3 .x3 .x5), (0x7c8, .SLTU .x7 .x3 .x5)]).get .x3 = hi1 := by
    vreg_norm; rw [hx5_1]
  rw [hx3_1] at hmem2Hi
  have hF2 : F dm2 := hdm2 ▸ framePreserved_idx4 hFhi hsp32Fit (by decide) hF1
  have hmem2 : dm2 =⋆ WordsAt sp64 acc1 ⋆ (WordsAt (sp64 + 32#32) [hi1] ⋆
      (WordsAt (sp64 + 36#32) stkHi ⋆ R)) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt (sp64 + 32#32) [hi1]) (WordsAt sp64 acc1)
      (WordsAt (sp64 + 36#32) stkHi ⋆ R)
    exact h ▸ hmem2Hi
  have hstkHiHas : MemHasWords dm2 (sp64 + 36#32) stkHi := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp64 + 32#32) [hi1])
      (WordsAt (sp64 + 36#32) stkHi) R
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp64 acc1) (WordsAt (sp64 + 36#32) stkHi)
      (WordsAt (sp64 + 32#32) [hi1] ⋆ R)
    exact memHasWords_of_sep (h2 ▸ h1 ▸ hmem2) (by rw [hhiLen]; decide)
  have hldStk : ∀ (j : Nat) (hj : j < 7),
      MemHasU32 dm2 (sp64 + BitVec.ofNat 32 (36 + 4 * j)) (stkHi[j]'(by omega)) := by
    intro j hj
    have h := memHasWords_idx hstkHiHas (by rw [hhiLen]; decide) (i := j) (by omega)
    have haddr : sp64 + 36#32 + BitVec.ofNat 32 (4 * j) = sp64 + BitVec.ofNat 32 (36 + 4 * j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [haddr] at h; exact h
  have hacc1_0 : MemHasU32 dm2 sp64 (acc1[0]'(by omega)) := by
    have hm := memHasWords_of_sep hmem2 (by rw [hacc1L]; decide)
    simpa using memHasWords_idx hm (by rw [hacc1L]; decide) (i := 0) (by omega)
  let t0 := acc1[0]'(by omega)
  let n0 := constNWords[0]'(by decide)
  refine verifyStep_lw (pc := 0x7ce) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 0) (v := t0)
    (by decide)
    (by vreg_norm; rw [hsp1, bv32_add_zero_i64]; exact hacc1_0)
    (by vreg_norm; rw [hsp1, bv32_add_zero_i64]; exact isAligned_w32_of_mod hspAl) ?_
  refine verifyStep_lw (pc := 0x7d0) (sz := 2) (rd := .x14) (rs1 := .x2) (off := 36)
    (v := 0xee00bc4f#32) (by decide)
    (by vreg_norm; rw [hsp1, ← hhiNinv]
        have h := hldStk 0 (by decide)
        simpa [show (36 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (36 + 4 *
          0) by decide] using h)
    (by vreg_norm; rw [hsp1, show (36 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
      9) by decide]
        exact aligned_base_idx (k := 9) hspAl (by omega)) ?_
  refine verifyStep_alu (pc := 0x7d2) (sz := 4) (op := .MUL .x8 .x13 .x14) (by decide) rfl ?_
  refine verifyStep_lw (pc := 0x7d6) (sz := 2) (rd := .x12) (rs1 := .x2) (off := 48)
    (v := 0x0c44#32) (by decide)
    (by vreg_norm; rw [hsp1, ← hhiN]
        have h := hldStk 3 (by decide)
        simpa [show (48 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (36 + 4 *
          3) by decide] using h)
    (by vreg_norm; rw [hsp1, show (48 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
      12) by decide]
        exact aligned_base_idx (k := 12) hspAl (by omega)) ?_
  refine verifyStep_lw (pc := 0x7d8) (sz := 2) (rd := .x13) (rs1 := .x12) (off := 0) (v := n0)
    (by decide)
    (by vreg_norm; rw [bv32_add_zero_i64]
        simpa using memHasWords_idx (hFN dm2 hF2) (by decide) (i := 0) (by decide))
    (by vreg_norm; rw [bv32_add_zero_i64]; exact isAligned_w32_of_mod (by decide)) ?_
  refine verifyStep_aluRun (pc := 0x7da) (n := 2) (pcEnd := 0x7e2)
    (ops := [(0x7da, .MUL .x14 .x8 .x13), (0x7de, .MULHU .x5 .x8 .x13)]) (by decide) ?_
  refine verifyStep_lw (pc := 0x7e2) (sz := 2) (rd := .x3) (rs1 := .x2) (off := 0) (v := t0)
    (by decide)
    (by vreg_norm; rw [hsp1, bv32_add_zero_i64]; exact hacc1_0)
    (by vreg_norm; rw [hsp1, bv32_add_zero_i64]; exact isAligned_w32_of_mod hspAl) ?_
  refine verifyStep_aluRun (pc := 0x7e4) (n := 6) (pcEnd := 0x7f2)
    (ops := [(0x7e4, .ADD .x3 .x3 .x14), (0x7e6, .SLTU .x4 .x3 .x14),
      (0x7ea, .ADD .x5 .x5 .x4), (0x7ec, .ADD .x10 .x0 .x2),
      (0x7ee, .ADDI .x12 .x12 (.int64 4)), (0x7f0, .ADDI .x27 .x0 (.int64 7))]) (by decide) ?_
  exact hcont _ (by vreg_norm; exact hsp1) (by vreg_norm; rfl) (by vreg_norm; rw [hx5_1])
    (by vreg_norm; rfl) (by vreg_norm; exact hsp1) (by vreg_norm)
    (by vreg_norm; decide) (by vreg_norm) (by vreg_norm; exact bv32_pos7) hmem2 hF2

private theorem cios_tail_math {aWs bWs acc8 acc1 acc2 : List (BitVec 32)}
    {hiW cMb hi1 t2 c0 mVal cRn w7 c3 : BitVec 32} {idx : Nat}
    (hidxLt : idx < 8) (haLen : aWs.length = 8) (hbLt : evalWords32 bWs < n256)
    (hacc1L : acc1.length = 8) (hacc2L : acc2.length = 8)
    (hTlt : evalWords32 acc8 + hiW.toNat * 2 ^ 256 < 2 * n256)
    (hTcong : ((evalWords32 acc8 + hiW.toNat * 2 ^ 256) * 2 ^ (32 * idx)) % n256 =
      (evalWords32 (aWs.take idx) * evalWords32 bWs) % n256)
    (hmbEq : evalWords32 acc1 + cMb.toNat * 2 ^ 256 =
      evalWords32 acc8 + (aWs[idx]'(by omega)).toNat * evalWords32 bWs)
    (hhi1Spec : t2.toNat ≤ 1 ∧ hi1.toNat + t2.toNat * 2 ^ 32 = hiW.toNat + cMb.toNat)
    (hc0Eq : c0.toNat * 2 ^ 32 = (acc1[0]'(by omega)).toNat +
      mVal.toNat * (constNWords[0]'(by decide)).toNat)
    (hrnEq : evalWords32 (acc2.take 7) + cRn.toNat * 2 ^ 224 =
      evalWords32 (acc1.drop 1) + mVal.toNat * evalWords32 (constNWords.drop 1) + c0.toNat)
    (hw7Spec : c3.toNat ≤ 1 ∧ w7.toNat + c3.toNat * 2 ^ 32 = hi1.toNat + cRn.toNat) :
    let accNext := acc2.set 7 w7
    let hiNext := t2 + c3
    evalWords32 accNext + hiNext.toNat * 2 ^ 256 < 2 * n256 ∧
    ((evalWords32 accNext + hiNext.toNat * 2 ^ 256) * 2 ^ (32 * (idx + 1))) % n256 =
      (evalWords32 (aWs.take (idx + 1)) * evalWords32 bWs) % n256 := by
  dsimp only
  let aV := aWs[idx]'(by omega)
  let t0 := acc1[0]'(by omega)
  let n0 := constNWords[0]'(by decide)
  let accNext := acc2.set 7 w7
  let hiNext := t2 + c3
  have haccNextEval : evalWords32 accNext = evalWords32 (acc2.take 7) + w7.toNat * 2 ^ 224 := by
    have h1 := evalWords32_take_succ (ws := accNext) (k := 7) (by simp [accNext, hacc2L])
    have h8 : accNext.take 8 = accNext := List.take_of_length_le (by simp [accNext, hacc2L])
    have h7 : accNext.take 7 = acc2.take 7 := by
      apply List.ext_getElem (by simp [accNext, hacc2L])
      intro i hi _
      simp only [List.getElem_take]
      rw [List.getElem_set_ne (by simp [accNext, hacc2L] at hi; omega)]
    rw [h8, h7, List.getElem_set_self, show 32 * 7 = 224 by decide] at h1
    exact h1
  have hhiNextNat : hiNext.toNat = t2.toNat + c3.toNat := by
    simp only [hiNext, BitVec.toNat_add]
    have hlt2 : 1 + 1 < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (by decide : 1 + 1 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2 ≤ 32))
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hhi1Spec.1 hw7Spec.1) hlt2)
  have hCiosStep : (evalWords32 accNext + hiNext.toNat * 2 ^ 256) * 2 ^ 32 =
      (evalWords32 acc8 + hiW.toNat * 2 ^ 256) + aV.toNat * evalWords32 bWs +
        mVal.toNat * n256 := by
    have hacc1Sp : evalWords32 acc1 = t0.toNat + 2 ^ 32 * evalWords32 (acc1.drop 1) :=
      evalWords32_split_head (by omega)
    have hNSp : n256 = n0.toNat + 2 ^ 32 * evalWords32 (constNWords.drop 1) := by
      rw [← evalWords32_constN]
      exact evalWords32_split_head (by decide)
    exact cios_step_nat (2 ^ 32) (2 ^ 224) (2 ^ 256) (evalWords32 accNext)
      (evalWords32 (acc2.take 7)) hiNext.toNat t2.toNat c3.toNat w7.toNat hi1.toNat hiW.toNat
      cRn.toNat cMb.toNat (evalWords32 acc1) (evalWords32 acc8) (aV.toNat * evalWords32 bWs)
      (evalWords32 (acc1.drop 1)) mVal.toNat n256 n0.toNat (evalWords32 (constNWords.drop 1))
      c0.toNat t0.toNat (Nat.pow_add 2 224 32) haccNextEval hhiNextNat hw7Spec.2 hhi1Spec.2
      hrnEq hc0Eq hmbEq hacc1Sp hNSp
  have hTNextLt : evalWords32 accNext + hiNext.toNat * 2 ^ 256 < 2 * n256 := by
    have h1 : aV.toNat * evalWords32 bWs ≤ (2 ^ 32 - 1) * n256 :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt aV.isLt) (Nat.le_of_lt hbLt)
    have h2 : mVal.toNat * n256 ≤ (2 ^ 32 - 1) * n256 :=
      Nat.mul_le_mul_right n256 (Nat.le_sub_one_of_lt mVal.isLt)
    have h4 : 2 * n256 + (2 ^ 32 - 1) * n256 + (2 ^ 32 - 1) * n256 = (2 * n256) * 2 ^ 32 := by
      have hadd : ∀ x : Nat, 1 ≤ x → 2 + (x - 1) + (x - 1) = 2 * x := fun x hx => by omega
      rw [← Nat.add_mul, ← Nat.add_mul, hadd (2 ^ 32) Nat.one_le_two_pow,
        Nat.mul_comm (2 * n256), ← Nat.mul_assoc, Nat.mul_comm (2 ^ 32) 2]
    have h3 : (evalWords32 accNext + hiNext.toNat * 2 ^ 256) * 2 ^ 32 < (2 * n256) * 2 ^ 32 := by
      rw [hCiosStep, ← h4]
      exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hTlt h1) h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have hTNextCong : ((evalWords32 accNext + hiNext.toNat * 2 ^ 256) *
      2 ^ (32 * (idx + 1))) % n256 =
      (evalWords32 (aWs.take (idx + 1)) * evalWords32 bWs) % n256 := by
    rw [show 32 * (idx + 1) = 32 + 32 * idx by omega, Nat.pow_add, ← Nat.mul_assoc, hCiosStep,
      Nat.add_mul, Nat.add_mul, Nat.mul_assoc mVal.toNat n256, Nat.mul_comm n256,
      ← Nat.mul_assoc mVal.toNat, Nat.add_mul_mod_self_right, Nat.add_mod, hTcong,
      ← Nat.add_mod, evalWords32_take_succ (ws := aWs) (k := idx) (by omega), Nat.add_mul]
    congr 2
    rw [Nat.mul_assoc aV.toNat, Nat.mul_comm (evalWords32 bWs), ← Nat.mul_assoc]
  exact ⟨hTNextLt, hTNextCong⟩

/-- Tail block `0x820..0x832` of `.Lmn_out`: stores `acc[7]`, updates `hiW`, increments `aPtr`
and decrements loop counter `x26`, then branches back to `0x78c` if `x26 ≠ 0`. -/
private theorem cios_post_rn_block {sp64 aPtr : BitVec 32} {acc2 stkHi : List (BitVec 32)}
    {hi1 t2 cRn : BitVec 32} {idx k : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    {d2 : MachineData 32}
    (hacc2L : acc2.length = 8) (hspAl : sp64.toNat % 4 = 0) (hspFit : sp64.toNat + 64 ≤ 2 ^ 32)
    (hF8 : FramePreserved sp64 8 F) (hFhi : FramePreserved (sp64 + 32#32) 1 F)
    (hsp2 : d2.regs.get .x2 = sp64) (hx5_2 : d2.regs.get .x5 = cRn)
    (hx7_2 : d2.regs.get .x7 = t2) (hx11_2 : d2.regs.get .x11 = aPtr + BitVec.ofNat 32 (4 * idx))
    (hx26_2 : d2.regs.get .x26 = BitVec.ofNat 32 (k + 1))
    (hmem3 : d2.dmem =⋆ WordsAt sp64 acc2 ⋆ (WordsAt (sp64 + 32#32) [hi1] ⋆
      (WordsAt (sp64 + 36#32) stkHi ⋆ R))) (hF3 : F d2.dmem)
    (hcont : ∀ (d3 : MachineData 32),
      let w7 := hi1 + cRn
      let c3 : BitVec 32 := if w7.ult cRn then 1#32 else 0#32
      let hiNext := t2 + c3
      d3.regs.get .x2 = sp64 →
      d3.regs.get .x11 = aPtr + BitVec.ofNat 32 (4 * (idx + 1)) →
      d3.regs.get .x26 = BitVec.ofNat 32 k →
      (d3.dmem =⋆ WordsAt sp64 (acc2.set 7 w7) ⋆ (WordsAt (sp64 + 32#32) [hiNext] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ R))) → F d3.dmem →
      Eventually verifyStep post ⟨d3,
        if BitVec.ofNat 32 k ≠ 0#32 then Int64.ofNat 0x78c else Int64.ofNat 0x836⟩) :
    Eventually verifyStep post ⟨d2, Int64.ofNat 0x820⟩ := by
  have hsp32Al : (sp64 + 32#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 by decide]; omega
  have hsp32Fit : (sp64 + 32#32).toNat + 4 ≤ 2 ^ 32 := by
    simp only [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 by decide]; omega
  have hhiHas : MemHasU32 d2.dmem (sp64 + 32#32) hi1 := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp64 acc2) (WordsAt (sp64 + 32#32) [hi1])
      (WordsAt (sp64 + 36#32) stkHi ⋆ R)
    have hm' := memHasWords_of_sep (h1 ▸ hmem3) (by simp)
    simpa using memHasWords_idx hm' (by simp) (i := 0) (by simp)
  refine verifyStep_lw (pc := 0x820) (sz := 2) (rd := .x3) (rs1 := .x2) (off := 32) (v := hi1)
    (by decide)
    (by rw [hsp2, show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide]; exact hhiHas)
    (by rw [hsp2, show (32 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 8) by decide]
        exact aligned_base_idx (k := 8) hspAl (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x822) (n := 2) (pcEnd := 0x828)
    (ops := [(0x822, .ADD .x3 .x3 .x5), (0x824, .SLTU .x13 .x3 .x5)]) (by decide) ?_
  let w7 := hi1 + cRn
  let c3 : BitVec 32 := if w7.ult cRn then 1#32 else 0#32
  refine verifyStep_sw_wordsAt (pc := 0x828) (sz := 2) (rs2 := .x3) (rs1 := .x2) (off := 28)
    (base := sp64) (ws := acc2) (i := 7) (by decide) hmem3 (by rw [hacc2L]; decide) (by omega)
    (by vreg_norm; rw [hsp2, bv32_pos28])
    (aligned_base_idx (k := 7) hspAl (by omega)) ?_
  intro dm4 hdm4 hmem4
  have hx3_2 : (applyAluRun (d2.regs.set .x3 hi1)
      [(0x822, .ADD .x3 .x3 .x5), (0x824, .SLTU .x13 .x3 .x5)]).get .x3 = w7 := by
    vreg_norm; rw [hx5_2]
  rw [hx3_2] at hmem4
  have hF4 : F dm4 := hdm4 ▸ framePreserved_idx4 hF8 (by omega) (by decide) hF3
  refine verifyStep_alu (pc := 0x82a) (sz := 2) (op := .ADD .x7 .x7 .x13) (by decide) rfl ?_
  let hiNext := t2 + c3
  have hmem4Hi : dm4 =⋆ WordsAt (sp64 + 32#32) [hi1] ⋆
      (WordsAt sp64 (acc2.set 7 w7) ⋆ (WordsAt (sp64 + 36#32) stkHi ⋆ R)) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt sp64 (acc2.set 7 w7))
      (WordsAt (sp64 + 32#32) [hi1]) (WordsAt (sp64 + 36#32) stkHi ⋆ R)
    exact h ▸ hmem4
  refine verifyStep_sw_wordsAt (pc := 0x82c) (sz := 2) (rs2 := .x7) (rs1 := .x2) (off := 32)
    (base := sp64 + 32#32) (ws := [hi1]) (i := 0) (by decide) hmem4Hi (by simp) (by simp)
    (by vreg_norm; rw [hsp2, show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide]; simp)
    (by simp only [Nat.mul_zero, BitVec.add_zero]; exact isAligned_w32_of_mod hsp32Al) ?_
  intro dm5 hdm5 hmem5Hi
  have hx7_3 : (execAluOp 0x82a (applyAluRun (d2.regs.set .x3 hi1)
      [(0x822, .ADD .x3 .x3 .x5), (0x824, .SLTU .x13 .x3 .x5)]) (.ADD .x7 .x7 .x13)).get .x7 =
      hiNext := by
    vreg_norm; rw [hx7_2, hx5_2]
  rw [hx7_3] at hmem5Hi
  have hF5 : F dm5 := hdm5 ▸ framePreserved_idx4 hFhi hsp32Fit (by decide) hF4
  have hmem5 : dm5 =⋆ WordsAt sp64 (acc2.set 7 w7) ⋆ (WordsAt (sp64 + 32#32) [hiNext] ⋆
      (WordsAt (sp64 + 36#32) stkHi ⋆ R)) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt (sp64 + 32#32) [hiNext])
      (WordsAt sp64 (acc2.set 7 w7)) (WordsAt (sp64 + 36#32) stkHi ⋆ R)
    exact h ▸ hmem5Hi
  refine verifyStep_aluRun (pc := 0x82e) (n := 2) (pcEnd := 0x832)
    (ops := [(0x82e, .ADDI .x11 .x11 (.int64 4)), (0x830, .ADDI .x26 .x26 (.int64 (-1)))])
    (by decide) ?_
  refine verifyStep_bne (pc := 0x832) (sz := 4) (tgt := 0x78c) (rs1 := .x26) (rs2 := .x0)
    (off := -166) (by decide) (by decide) (by decide) (by decide) ?_
  vreg_norm
  rw [hx26_2, bv32_sub_1_nat k]
  exact hcont _ (by vreg_norm; exact hsp2) (by vreg_norm; rw [hx11_2, bv32_add_imm4])
    (by vreg_norm) hmem5 hF5

/-- Outer 8-iteration CIOS loop `.Lmn_out` (`0x78c..0x832`). -/
private theorem cios_outer_loop {sp64 aPtr bPtr dst : BitVec 32}
    {aWs bWs stkHi : List (BitVec 32)} {retPc : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (haLen : aWs.length = 8) (hbLen : bWs.length = 8) (hhiLen : stkHi.length = 7)
    (hbLt : evalWords32 bWs < n256)
    (hspAl : sp64.toNat % 4 = 0) (hspFit : sp64.toNat + 64 ≤ 2 ^ 32)
    (haAl : aPtr.toNat % 4 = 0) (haFit : aPtr.toNat + 32 ≤ 2 ^ 32)
    (hbAl : bPtr.toNat % 4 = 0) (hbFit : bPtr.toNat + 32 ≤ 2 ^ 32)
    (hhiNinv : stkHi[0]'(by omega) = 0xee00bc4f#32)
    (_hhiDst : stkHi[1]'(by omega) = dst)
    (hhiB : stkHi[2]'(by omega) = bPtr)
    (hhiN : stkHi[3]'(by omega) = 0x0c44#32)
    (_hhiRa : stkHi[5]'(by omega) = BitVec.ofNat 32 retPc)
    (hF : FramePreserved sp64 9 F)
    (hFA : ∀ dm, F dm → MemHasWords dm aPtr aWs)
    (hFB : ∀ dm, F dm → MemHasWords dm bPtr bWs)
    (hFN : ∀ dm, F dm → MemHasWords dm 0x0c44#32 constNWords) :
    ∀ (cnt : Nat) (d : MachineData 32) (acc8 : List (BitVec 32)) (hiW : BitVec 32),
      cnt ≤ 8 → 0 < cnt → acc8.length = 8 →
      evalWords32 acc8 + hiW.toNat * 2 ^ 256 < 2 * n256 →
      ((evalWords32 acc8 + hiW.toNat * 2 ^ 256) * 2 ^ (32 * (8 - cnt))) % n256 =
        (evalWords32 (aWs.take (8 - cnt)) * evalWords32 bWs) % n256 →
      d.regs.get .x2 = sp64 →
      d.regs.get .x11 = aPtr + BitVec.ofNat 32 (4 * (8 - cnt)) →
      d.regs.get .x26 = BitVec.ofNat 32 cnt →
      (d.dmem =⋆ WordsAt sp64 acc8 ⋆ (WordsAt (sp64 + 32#32) [hiW] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ R))) →
      F d.dmem →
      (∀ (d' : MachineData 32) (accF : List (BitVec 32)) (hiF : BitVec 32),
        accF.length = 8 →
        evalWords32 accF + hiF.toNat * 2 ^ 256 < 2 * n256 →
        ((evalWords32 accF + hiF.toNat * 2 ^ 256) * 2 ^ 256) % n256 =
          (evalWords32 aWs * evalWords32 bWs) % n256 →
        d'.regs.get .x2 = sp64 →
        (d'.dmem =⋆ WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆
          (WordsAt (sp64 + 36#32) stkHi ⋆ R))) →
        F d'.dmem →
        Eventually verifyStep post ⟨d', Int64.ofNat 0x836⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x78c⟩ := by
  have hF8 : FramePreserved sp64 8 F := fun dm a v h h1 h2 => hF dm a v h h1 (by omega)
  have hFhi : FramePreserved (sp64 + 32#32) 1 F := by
    have h32 : (sp64 + 32#32).toNat = sp64.toNat + 32 := by
      simp only [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 by decide]; omega
    exact fun dm a v h h1 h2 => hF dm a v h (by omega) (by omega)
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro d acc8 hiW hle _ hlen hTlt hTcong hsp hx11 hx26 hmem hFd hcont
    let idx := 8 - (k + 1)
    have hidxLt : idx < 8 := by omega
    have hhasA := memHasWords_idx (hFA d.dmem hFd) (by rw [haLen]; decide) (i := idx) (by omega)
    have hstkHiHas : ∀ (dm : Mem 32) (a : List (BitVec 32)) (hw : BitVec 32),
        (dm =⋆ WordsAt sp64 a ⋆ (WordsAt (sp64 + 32#32) [hw] ⋆
          (WordsAt (sp64 + 36#32) stkHi ⋆ R))) →
        MemHasWords dm (sp64 + 36#32) stkHi := by
      intro dm a hw hm
      have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp64 + 32#32) [hw])
        (WordsAt (sp64 + 36#32) stkHi) R
      have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp64 a) (WordsAt (sp64 + 36#32) stkHi)
        (WordsAt (sp64 + 32#32) [hw] ⋆ R)
      rw [h1, h2] at hm
      exact memHasWords_of_sep hm (by rw [hhiLen]; decide)
    have hldStk : ∀ (dm : Mem 32) (a : List (BitVec 32)) (hw : BitVec 32) (j : Nat) (hj : j < 7),
        (dm =⋆ WordsAt sp64 a ⋆ (WordsAt (sp64 + 32#32) [hw] ⋆
          (WordsAt (sp64 + 36#32) stkHi ⋆ R))) →
        MemHasU32 dm (sp64 + BitVec.ofNat 32 (36 + 4 * j)) (stkHi[j]'(by omega)) := by
      intro dm a hw j hj hm
      have h := memHasWords_idx (hstkHiHas dm a hw hm) (by rw [hhiLen]; decide) (i := j) (by omega)
      have haddr : sp64 + 36#32 + BitVec.ofNat 32 (4 * j) = sp64 + BitVec.ofNat 32 (36 + 4 * j) :=
        by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rwa [haddr] at h
    refine verifyStep_lw (pc := 0x78c) (sz := 2) (rd := .x8) (rs1 := .x11) (off := 0)
      (v := aWs[idx]'(by omega)) (by decide)
      (by rw [hx11, bv32_add_zero_i64]; exact hhasA)
      (by rw [hx11, bv32_add_zero_i64]; exact aligned_base_idx (k := idx) haAl (by omega)) ?_
    refine verifyStep_lw (pc := 0x78e) (sz := 2) (rd := .x12) (rs1 := .x2) (off := 44) (v := bPtr)
      (by decide)
      (by vreg_norm; rw [hsp, ← hhiB]
          have h := hldStk d.dmem acc8 hiW 2 (by decide) hmem
          simpa [show (44 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (36 + 4 *
            2) by decide] using h)
      (by vreg_norm; rw [hsp, show (44 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
        11) by decide]
          exact aligned_base_idx (k := 11) hspAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x790) (n := 3) (pcEnd := 0x796)
      (ops := [(0x790, .ADD .x10 .x0 .x2), (0x792, .ADDI .x5 .x0 (.int64 0)),
        (0x794, .ADDI .x27 .x0 (.int64 8))]) (by decide) ?_
    let aV := aWs[idx]'(by omega)
    refine cios_mb_loop (sp64 := sp64) (bPtr := bPtr) (aVal := aV) (bWs := bWs)
      hbLen hspAl (by omega) hbAl hbFit hF8 hFB 8 _ acc8 acc8 0#32
      (by decide) (by decide) hlen hlen rfl
      (by simp only [Nat.sub_self, List.take_zero, evalWords32_nil,
          show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_mul, Nat.mul_zero, Nat.add_zero])
      (by vreg_norm; rfl)
      (by vreg_norm; rw [hsp, show BitVec.ofNat 32 (4 * (8 - 8)) = 0#32 by decide, BitVec.add_zero])
      (by vreg_norm; rw [show BitVec.ofNat 32 (4 * (8 - 8)) = 0#32 by decide, BitVec.add_zero])
      (by vreg_norm; exact bv32_pos0) (by vreg_norm; exact bv32_pos8) hmem hFd
      fun d1 acc1 cMb hacc1L hmbEq hx5_1 hp1 hmem1 hF1 => ?_
    have hsp1 : d1.regs.get .x2 = sp64 := by
      rw [hp1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      vreg_norm; exact hsp
    have hx11_1 : d1.regs.get .x11 = aPtr + BitVec.ofNat 32 (4 * idx) := by
      rw [hp1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      vreg_norm; exact hx11
    have hx26_1 : d1.regs.get .x26 = BitVec.ofNat 32 (k + 1) := by
      rw [hp1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      vreg_norm; exact hx26
    refine cios_mid_block (sp64 := sp64) (acc1 := acc1) (stkHi := stkHi) (hiW := hiW) (cMb := cMb)
      hacc1L hhiLen hspAl hspFit hhiNinv hhiN hFhi hFN hsp1 hx5_1 hmem1 hF1
      fun dMid hspM hx5M hx7M hx8M hx10M hx11M hx12M hx26M hx27M hmem2 hF2 => ?_
    let hi1 := hiW + cMb
    let t2 : BitVec 32 := if hi1.ult cMb then 1#32 else 0#32
    have hhi1Spec : t2.toNat ≤ 1 ∧ hi1.toNat + t2.toNat * 2 ^ 32 = hiW.toNat + cMb.toNat :=
      u32_add_sltu_spec hiW cMb
    let t0 := acc1[0]'(by omega)
    let mVal := t0 * 0xee00bc4f#32
    let n0 := constNWords[0]'(by decide)
    let c0 := rvMulhu mVal n0 + (if (t0 + mVal * n0).ult (mVal * n0) then 1#32 else 0#32)
    have hc0Eq : c0.toNat * 2 ^ 32 = t0.toNat + mVal.toNat * n0.toNat := c0_mac_spec t0
    refine cios_rn_loop (sp64 := sp64) (mVal :=
      mVal) hspAl (by omega) hF8 hFN 7 dMid acc1 acc1 c0 c0
      (by decide) (by decide) hacc1L hacc1L rfl
      (by simp only [Nat.sub_self, List.take_zero, evalWords32_nil, Nat.mul_zero, Nat.pow_zero,
          Nat.mul_one, Nat.zero_add])
      hx8M
      (by rw [hx10M, show BitVec.ofNat 32 (4 * (7 - 7)) = 0#32 by decide, BitVec.add_zero])
      (by rw [hx12M]; decide)
      hx5M hx27M hmem2 hF2
      fun d2 acc2 cRn hacc2L hrnEq hx5_2 hp2 hmem3 hF3 => ?_
    have hsp2 : d2.regs.get .x2 = sp64 := by
      rw [hp2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hspM]
    have hx7_2 : d2.regs.get .x7 = t2 := by
      rw [hp2 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx7M]
    have hx11_2 : d2.regs.get .x11 = aPtr + BitVec.ofNat 32 (4 * idx) := by
      rw [hp2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx11M, hx11_1]
    have hx26_2 : d2.regs.get .x26 = BitVec.ofNat 32 (k + 1) := by
      rw [hp2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx26M, hx26_1]
    refine cios_post_rn_block (sp64 := sp64) (aPtr := aPtr) (acc2 := acc2) (stkHi := stkHi)
      (hi1 := hi1) (t2 := t2) (cRn := cRn) (idx := idx) (k := k) hacc2L hspAl hspFit hF8 hFhi
      hsp2 hx5_2 hx7_2 hx11_2 hx26_2 hmem3 hF3 fun d3 hsp3 hx11_3 hx26_3 hmem5 hF5 => ?_
    let w7 := hi1 + cRn
    let c3 : BitVec 32 := if w7.ult cRn then 1#32 else 0#32
    have hw7Spec : c3.toNat ≤ 1 ∧ w7.toNat + c3.toNat * 2 ^ 32 = hi1.toNat + cRn.toNat :=
      u32_add_sltu_spec hi1 cRn
    let hiNext := t2 + c3
    let accNext := acc2.set 7 w7
    have ⟨hTNextLt, hTNextCong⟩ := cios_tail_math hidxLt haLen hbLt hacc1L hacc2L hTlt hTcong
      hmbEq hhi1Spec hc0Eq hrnEq hw7Spec
    cases k with
    | zero =>
      rw [ite_eq_right (c := (BitVec.ofNat 32 0 ≠ 0#32)) (fun h => h (show BitVec.ofNat 32 0 =
        0#32 from rfl))]
      have ha8 : aWs.take 8 = aWs := List.take_of_length_le (by omega)
      rw [show idx + 1 = 8 by omega, ha8, show 32 * 8 = 256 by decide] at hTNextCong
      exact hcont d3 accNext hiNext (by simp [accNext, hacc2L]) hTNextLt hTNextCong hsp3 hmem5 hF5
    | succ m =>
      have hne : BitVec.ofNat 32 (m + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      rw [ite_eq_left (c := (BitVec.ofNat 32 (m + 1) ≠ 0#32)) hne]
      have hidxEq : 8 - (m + 1) = idx + 1 := by omega
      have hTNextCong' : ((evalWords32 accNext + hiNext.toNat * 2 ^ 256) *
          2 ^ (32 * (8 - (m + 1)))) % n256 =
          (evalWords32 (aWs.take (8 - (m + 1))) * evalWords32 bWs) % n256 := by
        rw [hidxEq]; exact hTNextCong
      exact ih d3 accNext hiNext (by omega) (by omega) (by simp [accNext, hacc2L]) hTNextLt
        hTNextCong' hsp3 (by rw [hidxEq]; exact hx11_3) hx26_3 hmem5 hF5 hcont

/-- Full specification of `fe_mul_mod_n` (`0x760`): computes `(A * B * R⁻¹) mod n256 < n256`
into `dst` (supporting arbitrary aliasing among `dst`, `a`, `b`, disjoint from 64-byte stack). -/
theorem fe_mul_mod_n_spec {d : MachineData 32} {dst a b sp : BitVec 32}
    {dstOld aWs bWs stkOld : List (BitVec 32)} {retPc : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 8) (haLen : aWs.length = 8) (hbLen : bWs.length = 8)
    (hstkLen : stkOld.length = 16)
    (hbLt : evalWords32 bWs < n256)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hspGe : 64 ≤ sp.toNat) (hspAl : sp.toNat % 4 = 0)
    (hdAl : dst.toNat % 4 = 0) (hdFit : dst.toNat + 32 ≤ 2 ^ 32)
    (haAl : a.toNat % 4 = 0) (haFit : a.toNat + 32 ≤ 2 ^ 32)
    (hbAl : b.toNat % 4 = 0) (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hspRo : 0x0d24 ≤ (sp - 64#32).toNat ∧ (sp - 64#32).toNat + 64 ≤ 0x1000)
    (hdRo : 0x0d24 ≤ dst.toNat ∧ dst.toNat + 32 ≤ 0x1000)
    (hdisjA_stk : (sp - 64#32).toNat + 64 ≤ a.toNat ∨ a.toNat + 32 ≤ (sp - 64#32).toNat)
    (hdisjB_stk : (sp - 64#32).toNat + 64 ≤ b.toNat ∨ b.toNat + 32 ≤ (sp - 64#32).toNat)
    (hdisjD_stk : (sp - 64#32).toNat + 64 ≤ dst.toNat ∨ dst.toNat + 32 ≤ (sp - 64#32).toNat)
    (hFsp : FramePreserved (sp - 64#32) 16 F) (hFd : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (hsp : d.regs.get .x2 = sp)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hmem : d.dmem =⋆ WordsAt (sp - 64#32) stkOld ⋆ (WordsAt dst dstOld ⋆ R))
    (hHasA : MemHasWords d.dmem a aWs) (hHasB : MemHasWords d.dmem b bWs)
    (hro : HasVerifyRodata d.dmem) (hFinit : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (stk' out : List (BitVec 32)),
      stk'.length = 16 → out.length = 8 →
      evalWords32 out < n256 →
      (evalWords32 out * 2 ^ 256) % n256 = (evalWords32 aWs * evalWords32 bWs) % n256 →
      d'.regs.get .x2 = sp → d'.regs.get .x10 = dst →
      (d'.dmem =⋆ WordsAt (sp - 64#32) stk' ⋆ (WordsAt dst out ⋆ R)) →
      HasVerifyRodata d'.dmem → F d'.dmem → post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x760⟩ := by
  let sp64 := sp - 64#32
  have hsp64Nat : sp64.toNat = sp.toNat - 64 := by
    simp only [sp64, BitVec.toNat_sub, show (64#32 : BitVec 32).toNat = 64 by decide]
    have := sp.isLt; omega
  have hsp64Al : sp64.toNat % 4 = 0 := by omega
  have hsp64Fit : sp64.toNat + 64 ≤ 2 ^ 32 := by have := sp.isLt; omega
  change sp64.toNat + 64 ≤ dst.toNat ∨ dst.toNat + 32 ≤ sp64.toNat at hdisjD_stk
  let Fall : Mem 32 → Prop := fun dm =>
    F dm ∧ HasVerifyRodata dm ∧ MemHasWords dm a aWs ∧ MemHasWords dm b bWs
  have hFallSp : FramePreserved sp64 16 Fall :=
    framePreserved_and hFsp <| framePreserved_and (framePreserved_rodata hspRo.1 hspRo.2) <|
      framePreserved_and
        (framePreserved_hasWords hsp64Fit (by rw [haLen]; exact haFit)
          (by rw [haLen]; exact hdisjA_stk))
        (framePreserved_hasWords hsp64Fit (by rw [hbLen]; exact hbFit)
          (by rw [hbLen]; exact hdisjB_stk))
  have hFroD : FramePreserved dst 8 (fun dm => F dm ∧ HasVerifyRodata dm) :=
    framePreserved_and hFd (framePreserved_rodata hdRo.1 hdRo.2)
  refine verifyStep_alu (pc := 0x760) (sz := 2) (op := .ADDI .x2 .x2 (.int64 (-64)))
    (by decide) rfl ?_
  have hsp1 : (execAluOp 0x760 d.regs (.ADDI .x2 .x2 (.int64 (-64)))).get .x2 = sp64 := by
    vreg_norm; rw [hsp, bv32_sub64]
  refine verifyStep_sw_wordsAt (pc := 0x762) (sz := 2) (rs2 := .x1) (rs1 := .x2) (off := 56)
    (base := sp64) (ws := stkOld) (i := 14) (by decide) hmem (by rw [hstkLen]; decide) (by omega)
    (by rw [hsp1]; congr 1) (aligned_base_idx (k := 14) hsp64Al (by omega)) ?_
  intro dm1 hdm1 hmem1
  have hF1 : Fall dm1 := hdm1 ▸ framePreserved_idx4 hFallSp hsp64Fit (by decide) ⟨hFinit, hro,
    hHasA, hHasB⟩
  refine verifyStep_sw_wordsAt (pc := 0x764) (sz := 2) (rs2 := .x10) (rs1 := .x2) (off := 40)
    (base := sp64) (i := 10) (by decide) hmem1 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1]; congr 1) (aligned_base_idx (k := 10) hsp64Al (by omega)) ?_
  intro dm2 hdm2 hmem2
  have hF2 : Fall dm2 := hdm2 ▸ framePreserved_idx4 hFallSp hsp64Fit (by decide) hF1
  refine verifyStep_sw_wordsAt (pc := 0x766) (sz := 2) (rs2 := .x12) (rs1 := .x2) (off := 44)
    (base := sp64) (i := 11) (by decide) hmem2 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1]; congr 1) (aligned_base_idx (k := 11) hsp64Al (by omega)) ?_
  intro dm3 hdm3 hmem3
  have hF3 : Fall dm3 := hdm3 ▸ framePreserved_idx4 hFallSp hsp64Fit (by decide) hF2
  refine verifyStep_la (pc := 0x768) (rd := .x13) (addr := 0x0c44#32) (hi := 0) (lo := 1244)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_sw_wordsAt (pc := 0x770) (sz := 2) (rs2 := .x13) (rs1 := .x2) (off := 48)
    (base := sp64) (i := 12) (by decide) hmem3 (by simp [hstkLen]) (by simp [hstkLen])
    (by vreg_norm; rw [hsp, bv32_sub64]; congr 1) (aligned_base_idx (k := 12) hsp64Al (by omega)) ?_
  intro dm4 hdm4 hmem4
  have hF4 : Fall dm4 := hdm4 ▸ framePreserved_idx4 hFallSp hsp64Fit (by decide) hF3
  refine verifyStep_aluRun (pc := 0x772) (n := 2) (pcEnd := 0x77a)
    (ops := [(0x772, .LUI .x13 (.int64 974860)), (0x776, .ADDI .x13 .x13 (.int64 (-945)))])
    (by decide) ?_
  refine verifyStep_sw_wordsAt (pc := 0x77a) (sz := 2) (rs2 := .x13) (rs1 := .x2) (off := 36)
    (base := sp64) (i := 9) (by decide) hmem4 (by simp [hstkLen]) (by simp [hstkLen])
    (by vreg_norm; rw [hsp, bv32_sub64]; congr 1) (aligned_base_idx (k := 9) hsp64Al (by omega)) ?_
  intro dm5 hdm5 hmem5
  have hF5 : Fall dm5 := hdm5 ▸ framePreserved_idx4 hFallSp hsp64Fit (by decide) hF4
  have hra1 : (execAluOp 0x760 d.regs (.ADDI .x2 .x2 (.int64 (-64)))).get .x1 =
      BitVec.ofNat 32 retPc := by vreg_norm; exact hra
  have ha01 : (execAluOp 0x760 d.regs (.ADDI .x2 .x2 (.int64 (-64)))).get .x10 = dst := by
    vreg_norm; exact ha0
  have ha21 : (execAluOp 0x760 d.regs (.ADDI .x2 .x2 (.int64 (-64)))).get .x12 = b := by
    vreg_norm; exact ha2
  have hninv1 : (applyAluRun ((execAluOp 0x760 d.regs (.ADDI .x2 .x2 (.int64 (-64)))).set
      .x13 0x0c44#32) [(0x772, .LUI .x13 (.int64 974860)),
      (0x776, .ADDI .x13 .x13 (.int64 (-945)))]).get .x13 = 0xee00bc4f#32 := by
    vreg_norm; exact ninv0_const
  have hx13_N : ((execAluOp 0x760 d.regs (.ADDI .x2 .x2 (.int64 (-64)))).set .x13 0x0c44#32).get
      .x13 = 0x0c44#32 := by vreg_norm
  rw [hra1, ha01, ha21, hx13_N, hninv1] at hmem5
  let stk1 := ((((stkOld.set 14 (BitVec.ofNat 32 retPc)).set 10 dst).set 11 b).set
    12 0x0c44#32).set 9 0xee00bc4f#32
  have hstk1L : stk1.length = 16 := by simp [stk1, hstkLen]
  let stkHi := stk1.drop 9
  have hstkHiL : stkHi.length = 7 := by simp [stkHi, hstk1L]
  have hsplit5 : WordsAt sp64 stk1 = WordsAt sp64 (stk1.take 9) ⋆ WordsAt (sp64 + 36#32) stkHi := by
    have h := WordsAt_append sp64 (stk1.take 9) (stk1.drop 9) (by simp [hstk1L])
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at h
    simpa [show BitVec.ofNat 32 (4 * 9) = 36#32 by decide] using h
  rw [hsplit5, Std.ExtHashMap.sep_assoc] at hmem5
  refine verifyStep_aluRun (pc := 0x77c) (n := 2) (pcEnd := 0x780)
    (ops := [(0x77c, .ADD .x10 .x0 .x2), (0x77e, .ADDI .x13 .x0 (.int64 9))]) (by decide) ?_
  have hFall9 : FramePreserved sp64 9 Fall := fun dm a v h h1 h2 => hFallSp dm a v h h1 (by omega)
  refine cios_zero_loop (base := sp64) hsp64Al (by omega) hFall9 9 _ (stk1.take 9)
    (by decide) (by decide) (by simp [hstk1L]) (fun _ h => by omega)
    (by vreg_norm; rw [hsp, bv32_sub64, show BitVec.ofNat 32 (4 * (9 - 9)) = 0#32 by decide,
        BitVec.add_zero]) (by vreg_norm; decide) hmem5 hF5
    fun d0 hp0 hmem0 hF0 => ?_
  refine verifyStep_alu (pc := 0x78a) (sz := 2) (op := .ADDI .x26 .x0 (.int64 8)) (by decide) rfl ?_
  have hsp0 : d0.regs.get .x2 = sp64 := by
    rw [hp0 .x2 (by decide) (by decide)]; vreg_norm; rw [hsp, bv32_sub64]
  have hx11_0 : d0.regs.get .x11 = a := by
    rw [hp0 .x11 (by decide) (by decide)]; vreg_norm; exact ha1
  have hrep9 : WordsAt sp64 (List.replicate 9 (0#32 : BitVec 32)) =
      WordsAt sp64 (List.replicate 8 0#32) ⋆ WordsAt (sp64 + 32#32) [0#32] := by
    have h := WordsAt_append sp64 (List.replicate 8 (0#32 : BitVec 32)) [0#32] (by decide)
    simpa [show List.replicate 8 (0#32 : BitVec 32) ++ [0#32] = List.replicate 9 0#32 from rfl,
      show BitVec.ofNat 32 (4 * 8) = 32#32 by decide] using h
  rw [hrep9, Std.ExtHashMap.sep_assoc] at hmem0
  refine cios_outer_loop (sp64 := sp64) (aPtr := a) (bPtr := b) (dst := dst)
    (aWs := aWs) (bWs := bWs) (stkHi := stkHi) (retPc := retPc) haLen hbLen hstkHiL hbLt
    hsp64Al hsp64Fit haAl haFit hbAl hbFit
    (by simp [stkHi, stk1]) (by simp [stkHi, stk1])
    (by simp [stkHi, stk1]) (by simp [stkHi, stk1])
    (by simp [stkHi, stk1]) hFall9 (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
    (fun _ h => hasVerifyRodata_constN h.2.1) 8 _ (List.replicate 8 0#32) 0#32
    (by decide) (by decide) (by decide)
    (by rw [evalWords32_replicate_zero, show (0#32 : BitVec 32).toNat = 0 by decide, Nat.zero_mul,
        Nat.add_zero]; exact Nat.mul_pos (by decide) n256_pos)
    (by rw [evalWords32_replicate_zero, show (0#32 : BitVec 32).toNat = 0 by decide]
        simp only [Nat.sub_self, List.take_zero, evalWords32_nil, Nat.zero_mul, Nat.add_zero])
    (by vreg_norm; exact hsp0)
    (by vreg_norm; rw [hx11_0, show BitVec.ofNat 32 (4 * (8 - 8)) = 0#32 by decide,
      BitVec.add_zero])
    (by vreg_norm; decide)
    hmem0 hF0 fun d1 accF hiF haccFL hTlt hTcong hsp_d1 hmemF hFF => ?_
  have hstkHasF : ∀ (dm : Mem 32) (dWs : List (BitVec 32)),
      (dm =⋆ WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ (WordsAt dst dWs ⋆ R)))) →
      MemHasWords dm (sp64 + 36#32) stkHi := by
    intro dm dWs hm
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp64 + 32#32) [hiF])
      (WordsAt (sp64 + 36#32) stkHi) (WordsAt dst dWs ⋆ R)
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp64 accF) (WordsAt (sp64 + 36#32) stkHi)
      (WordsAt (sp64 + 32#32) [hiF] ⋆ (WordsAt dst dWs ⋆ R))
    rw [h1, h2] at hm
    exact memHasWords_of_sep hm (by rw [hstkHiL]; decide)
  have hldStkF : ∀ (dm : Mem 32) (dWs : List (BitVec 32)) (j : Nat) (hj : j < 7),
      (dm =⋆ WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ (WordsAt dst dWs ⋆ R)))) →
      MemHasU32 dm (sp64 + BitVec.ofNat 32 (36 + 4 * j)) (stkHi[j]'(by omega)) := by
    intro dm dWs j hj hm
    have h := memHasWords_idx (hstkHasF dm dWs hm) (by rw [hstkHiL]; decide) (i := j) (by omega)
    have haddr : sp64 + 36#32 + BitVec.ofNat 32 (4 * j) = sp64 + BitVec.ofNat 32 (36 + 4 * j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rwa [haddr] at h
  have hhiHasF : ∀ (dm : Mem 32) (dWs : List (BitVec 32)),
      (dm =⋆ WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ (WordsAt dst dWs ⋆ R)))) →
      MemHasU32 dm (sp64 + 32#32) hiF := by
    intro dm dWs hm
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp64 accF) (WordsAt (sp64 + 32#32) [hiF])
      (WordsAt (sp64 + 36#32) stkHi ⋆ (WordsAt dst dWs ⋆ R))
    have hm' := memHasWords_of_sep (h1 ▸ hm) (by simp)
    simpa using memHasWords_idx hm' (by simp) (i := 0) (by simp)
  have haccHasF : ∀ (dm : Mem 32) (dWs : List (BitVec 32)),
      (dm =⋆ WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ (WordsAt dst dWs ⋆ R)))) →
      MemHasWords dm sp64 accF :=
    fun dm dWs hm => memHasWords_of_sep hm (by rw [haccFL]; decide)
  have hhiLe1 : hiF.toNat ≤ 1 := by
    have hn : n256 < 2 ^ 256 := n256_lt_pow256
    omega
  refine verifyStep_lw (pc := 0x836) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 40) (v := dst)
    (by decide)
    (by rw [hsp_d1]
        have h := hldStkF d1.dmem dstOld 1 (by decide) hmemF
        simpa [stkHi, stk1, hstkLen,
          show (40 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (36 + 4 * 1) by decide] using h)
    (by rw [hsp_d1, show (40 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 10) by decide]
        exact aligned_base_idx (k := 10) hsp64Al (by omega)) ?_
  refine verifyStep_alu (pc := 0x838) (sz := 2) (op := .ADD .x11 .x0 .x2) (by decide) rfl ?_
  refine verifyStep_lw (pc := 0x83a) (sz := 2) (rd := .x12) (rs1 := .x2) (off := 48)
    (v := 0x0c44#32) (by decide)
    (by vreg_norm; rw [hsp_d1]
        have h := hldStkF d1.dmem dstOld 3 (by decide) hmemF
        simpa [stkHi, stk1, hstkLen,
          show (48 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (36 + 4 * 3) by decide] using h)
    (by vreg_norm; rw [hsp_d1, show (48 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
      12) by decide]
        exact aligned_base_idx (k := 12) hsp64Al (by omega)) ?_
  refine verifyStep_jal (pc := 0x83c) (sz := 2) (tgt := 0x5ac) (rd := .x1) (off := -656)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemDstF : d1.dmem =⋆ WordsAt dst dstOld ⋆
      (WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆ (WordsAt (sp64 + 36#32) stkHi ⋆ R))) :=
        by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp64 + 36#32) stkHi) (WordsAt dst dstOld) R
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp64 + 32#32) [hiF]) (WordsAt dst dstOld)
      (WordsAt (sp64 + 36#32) stkHi ⋆ R)
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp64 accF) (WordsAt dst dstOld)
      (WordsAt (sp64 + 32#32) [hiF] ⋆ (WordsAt (sp64 + 36#32) stkHi ⋆ R))
    rw [h1, h2, h3] at hmemF
    exact hmemF
  have hNP_dst_sp : NonPartialOverlap dst sp64 8 := by
    rcases hdisjD_stk with h | h
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
  have hNP_dst_N : NonPartialOverlap dst 0x0c44#32 8 :=
    Or.inr (Or.inr (by have : (0x0c44#32 : BitVec 32).toNat = 0xc44 := rfl; omega))
  refine eventually_verifyStep_join (sub8_spec (retPc := 0x83e) (xs := accF) (ys := constNWords)
    hdLen haccFL (by decide) (by decide) (by decide) hdAl hsp64Al (by decide) hdFit (by omega)
    (by decide) hNP_dst_sp hNP_dst_N hFroD (by vreg_norm) (by vreg_norm)
    (by vreg_norm; exact hsp_d1)
    (by vreg_norm) hmemDstF ⟨hFF.1, hFF.2.1⟩ (haccHasF d1.dmem dstOld hmemF)
    (hasVerifyRodata_constN hFF.2.1) fun d2 subOut bout hsubL hbout hsubEq hlp2 ha0_2 hmemSub hFro2
      => ?_)
  have hsp_d2 : d2.regs.get .x2 = sp64 := by rw [hlp2.1]; vreg_norm; exact hsp_d1
  have hmemSubRe : d2.dmem =⋆ WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆
      (WordsAt (sp64 + 36#32) stkHi ⋆ (WordsAt dst subOut ⋆ R))) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt dst subOut) (WordsAt sp64 accF)
      (WordsAt (sp64 + 32#32) [hiF] ⋆ (WordsAt (sp64 + 36#32) stkHi ⋆ R))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt dst subOut) (WordsAt (sp64 + 32#32) [hiF])
      (WordsAt (sp64 + 36#32) stkHi ⋆ R)
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt dst subOut) (WordsAt (sp64 + 36#32) stkHi) R
    rw [h1, h2, h3] at hmemSub
    exact hmemSub
  refine verifyStep_lw (pc := 0x83e) (sz := 2) (rd := .x14) (rs1 := .x2) (off := 32) (v := hiF)
    (by decide)
    (by rw [hsp_d2, show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide]
        exact hhiHasF d2.dmem subOut hmemSubRe)
    (by rw [hsp_d2, show (32 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 8) by decide]
        exact aligned_base_idx (k := 8) hsp64Al (by omega)) ?_
  refine verifyStep_bgeu (pc := 0x840) (sz := 4) (tgt := 0x84c) (rs1 := .x14) (rs2 := .x10)
    (off := 12) (by decide) (by decide) (by decide) (by decide) ?_
  vreg_norm
  rw [ha0_2]
  have hretStep : ∀ (dF : MachineData 32) (out : List (BitVec 32)),
      out.length = 8 → evalWords32 out < n256 →
      (evalWords32 out * 2 ^ 256) % n256 = (evalWords32 aWs * evalWords32 bWs) % n256 →
      dF.regs.get .x2 = sp64 →
      (dF.dmem =⋆ WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ (WordsAt dst out ⋆ R)))) →
      (F dF.dmem ∧ HasVerifyRodata dF.dmem) →
      Eventually verifyStep post ⟨dF, Int64.ofNat 0x84c⟩ := by
    intro dF out hoL hoLt hoCong hspF hmF hFroF
    refine verifyStep_lw (pc := 0x84c) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 40) (v := dst)
      (by decide)
      (by rw [hspF]
          have h := hldStkF dF.dmem out 1 (by decide) hmF
          simpa [stkHi, stk1, hstkLen,
            show (40 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (36 + 4 *
              1) by decide] using h)
      (by rw [hspF, show (40 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 10) by decide]
          exact aligned_base_idx (k := 10) hsp64Al (by omega)) ?_
    refine verifyStep_lw (pc := 0x84e) (sz := 2) (rd := .x1) (rs1 := .x2) (off := 56)
      (v := BitVec.ofNat 32 retPc) (by decide)
      (by vreg_norm; rw [hspF]
          have h := hldStkF dF.dmem out 5 (by decide) hmF
          simpa [stkHi, stk1, hstkLen,
            show (56 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (36 + 4 *
              5) by decide] using h)
      (by vreg_norm; rw [hspF, show (56 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
        14) by decide]
          exact aligned_base_idx (k := 14) hsp64Al (by omega)) ?_
    refine verifyStep_alu (pc := 0x850) (sz := 2) (op :=
      .ADDI .x2 .x2 (.int64 64)) (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x852) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
      (by decide) (by vreg_norm) hretEven hretLt ?_
    have hstkRe : WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆ WordsAt (sp64 +
      36#32) stkHi) =
        WordsAt sp64 (accF ++ [hiF] ++ stkHi) := by
      have h1 := WordsAt_append (sp64 + 32#32) [hiF] stkHi (by simp [hstkHiL])
      rw [List.length_singleton, BitVec.add_assoc,
        show (32#32 : BitVec 32) + BitVec.ofNat 32 (4 * 1) = 36#32 by decide] at h1
      have h2 := WordsAt_append sp64 accF ([hiF] ++ stkHi) (by simp [haccFL, hstkHiL])
      rw [haccFL, show BitVec.ofNat 32 (4 * 8) = 32#32 by decide] at h2
      rw [← h1, ← h2, List.append_assoc]
    have hmemFinal : dF.dmem =⋆ WordsAt (sp - 64#32) (accF ++ [hiF] ++ stkHi) ⋆
        (WordsAt dst out ⋆ R) := by
      change (WordsAt sp64 (accF ++ [hiF] ++ stkHi) ⋆ (WordsAt dst out ⋆ R)) dF.dmem
      rw [← hstkRe]
      simpa only [Std.ExtHashMap.sep_assoc] using hmF
    exact .done _ (hpost _ (accF ++ [hiF] ++ stkHi) out (by simp [haccFL, hstkHiL]) hoL hoLt hoCong
      (by vreg_norm; rw [hspF]; exact bv32_sub64_add64 sp) (by vreg_norm)
      hmemFinal hFroF.2 hFroF.1)
  rw [evalWords32_constN] at hsubEq
  have haccFLt := evalWords32_8_lt haccFL
  have hsubOLt := evalWords32_8_lt hsubL
  have hnLt : n256 < 2 ^ 256 := n256_lt_pow256
  cases hge : hiF.ult bout with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hleB : bout.toNat ≤ hiF.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at hge
      omega
    have hbeq : bout.toNat = hiF.toNat := by
      rcases (by omega : hiF.toNat = 0 ∨ hiF.toNat = 1) with h0 | h1
      · omega
      · by_cases hb0 : bout.toNat = 0
        · rw [hb0, Nat.zero_mul, Nat.add_zero] at hsubEq
          omega
        · omega
    have hsubVal : evalWords32 subOut + n256 = evalWords32 accF + hiF.toNat * 2 ^ 256 := by
      rw [← hbeq]; exact hsubEq
    have hsubLtN : evalWords32 subOut < n256 := by omega
    have hsubCong : (evalWords32 subOut * 2 ^ 256) % n256 =
        (evalWords32 aWs * evalWords32 bWs) % n256 := by
      rw [← hTcong, ← hsubVal, Nat.add_mul, Nat.add_mul_mod_self_left]
    exact hretStep _ subOut hsubL hsubLtN hsubCong (by vreg_norm; exact hsp_d2) hmemSubRe hFro2
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hltB : hiF.toNat < bout.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hge
      exact hge
    have hhi0 : hiF.toNat = 0 := by omega
    have hbout1 : bout.toNat = 1 := by omega
    have haccLtN : evalWords32 accF < n256 := by omega
    have haccCong : (evalWords32 accF * 2 ^ 256) % n256 =
        (evalWords32 aWs * evalWords32 bWs) % n256 := by
      rw [hhi0, Nat.zero_mul, Nat.add_zero] at hTcong
      exact hTcong
    refine verifyStep_lw (pc := 0x844) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 40) (v := dst)
      (by decide)
      (by vreg_norm; rw [hsp_d2]
          have h := hldStkF d2.dmem subOut 1 (by decide) hmemSubRe
          simpa [stkHi, stk1, hstkLen,
            show (40 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (36 + 4 *
              1) by decide] using h)
      (by vreg_norm; rw [hsp_d2, show (40 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
        10) by decide]
          exact aligned_base_idx (k := 10) hsp64Al (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x846) (n := 2) (pcEnd := 0x84a)
      (ops := [(0x846, .ADD .x11 .x0 .x2), (0x848, .ADDI .x12 .x0 (.int64 8))]) (by decide) ?_
    refine verifyStep_jal (pc := 0x84a) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -838)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0x84c) (srcWs := accF)
      (by decide) hsubL haccFL (by decide) (by decide) hdAl hsp64Al hdFit (by omega) hNP_dst_sp
      hFroD (by vreg_norm) (by vreg_norm) (by vreg_norm; exact hsp_d2)
      (by vreg_norm; exact bv32_pos8)
      hmemSub (haccHasF d2.dmem subOut hmemSubRe) hFro2 fun d3 hlp3 hmem3 hFro3 => ?_)
    have hsp_d3 : d3.regs.get .x2 = sp64 := by rw [hlp3.1]; vreg_norm; exact hsp_d2
    have hmem3Re : d3.dmem =⋆ WordsAt sp64 accF ⋆ (WordsAt (sp64 + 32#32) [hiF] ⋆
        (WordsAt (sp64 + 36#32) stkHi ⋆ (WordsAt dst accF ⋆ R))) := by
      have h1 := Std.ExtHashMap.sep_comm_l (WordsAt dst accF) (WordsAt sp64 accF)
        (WordsAt (sp64 + 32#32) [hiF] ⋆ (WordsAt (sp64 + 36#32) stkHi ⋆ R))
      have h2 := Std.ExtHashMap.sep_comm_l (WordsAt dst accF) (WordsAt (sp64 + 32#32) [hiF])
        (WordsAt (sp64 + 36#32) stkHi ⋆ R)
      have h3 := Std.ExtHashMap.sep_comm_l (WordsAt dst accF) (WordsAt (sp64 + 36#32) stkHi) R
      rw [h1, h2, h3] at hmem3
      exact hmem3
    exact hretStep d3 accF haccFL haccLtN haccCong hsp_d3 hmem3Re hFro3

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
