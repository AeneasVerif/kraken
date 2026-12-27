/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.BasicOps

/-!
# Multi-Limb Arithmetic Primitives (`Verify1Bio.ArithOps`)

Symbolic verification over `Eventually verifyStep` of the 3 mutating 256-bit arithmetic leaf
routines in `p256_verify_1core.S`:
- `add8` (`0x586`): alias-safe 256-bit addition with carry-out in `a0`
- `sub8` (`0x5ac`): alias-safe 256-bit subtraction with borrow-out in `a0`
- `shr1_8` (`0x5d4`): in-place 256-bit right shift by 1 with MSB carry-in and LSB carry-out in `a1`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

private theorem u32_adc_carry_right (a b cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    let bc := b + cin
    let c1 : BitVec 32 := if bc.ult cin then 1#32 else 0#32
    let s := a + bc
    let c2 : BitVec 32 := if s.ult bc then 1#32 else 0#32
    let cout := c2 + c1
    cout.toNat ≤ 1 ∧ s.toNat + cout.toNat * 2 ^ 32 = a.toNat + b.toNat + cin.toNat := by
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  have hbc : (b + cin).toNat = (b.toNat + cin.toNat) % 2 ^ 32 := BitVec.toNat_add b cin
  have hs : (a + (b + cin)).toNat = (a.toNat + (b + cin).toNat) % 2 ^ 32 :=
    BitVec.toNat_add a (b + cin)
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide]
  by_cases h1 : b.toNat + cin.toNat < 2 ^ 32
  · have hbc1 : (b + cin).toNat = b.toNat + cin.toNat := by rw [hbc, Nat.mod_eq_of_lt h1]
    have hc1 : ¬ (b + cin).toNat < cin.toNat := by omega
    by_cases h2 : a.toNat + (b + cin).toNat < 2 ^ 32
    · have hs1 : (a + (b + cin)).toNat = a.toNat + (b + cin).toNat := by
        rw [hs, Nat.mod_eq_of_lt h2]
      have hc2 : ¬ (a + (b + cin)).toNat < (b + cin).toNat := by omega
      simp only [hc1, hc2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show (0#32 + 0#32).toNat = 0 by decide]; omega
    · have hs1 : (a + (b + cin)).toNat = a.toNat + (b + cin).toNat - 2 ^ 32 := by rw [hs]; omega
      have hc2 : (a + (b + cin)).toNat < (b + cin).toNat := by omega
      simp only [hc1, hc2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      rw [show (1#32 + 0#32).toNat = 1 by decide]; omega
  · have hbc1 : (b + cin).toNat = 0 := by rw [hbc]; omega
    have hc1 : (b + cin).toNat < cin.toNat := by omega
    have hs1 : (a + (b + cin)).toNat = a.toNat := by
      rw [hs, hbc1, Nat.add_zero, Nat.mod_eq_of_lt ha]
    have hc2 : ¬ (a + (b + cin)).toNat < (b + cin).toNat := by omega
    simp only [hc1, hc2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (0#32 + 1#32).toNat = 1 by decide]; omega

private theorem add8_loop {dst a b : BitVec 32} {xs ys : List (BitVec 32)} {retPc : Nat}
    {R F : Mem 32 → Prop}
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (hdFit : dst.toNat + 32 ≤ 2 ^ 32) (haFit : a.toNat + 32 ≤ 2 ^ 32)
    (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hnpa : NonPartialOverlap dst a 8) (hnpb : NonPartialOverlap dst b 8)
    (hF : FramePreserved dst 8 F) {post : MachineState 32 → Prop} :
    ∀ (rem k : Nat) (d : MachineData 32) (cur : List (BitVec 32)) (cin : BitVec 32),
      k + rem = 8 → 0 < rem → cur.length = 8 → cin.toNat ≤ 1 →
      evalWords32 (cur.take k) + cin.toNat * 2 ^ (32 * k) =
        evalWords32 (xs.take k) + evalWords32 (ys.take k) →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = dst + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x11 = a + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x12 = b + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x15 = BitVec.ofNat 32 rem → d.regs.get .x5 = cin →
      (d.dmem =⋆ WordsAt dst cur ⋆ R) → F d.dmem →
      (∀ j (hj : j < 8), k ≤ j →
        MemHasU32 d.dmem (a + BitVec.ofNat 32 (4 * j)) (xs[j]'(by omega))) →
      (∀ j (hj : j < 8), k ≤ j →
        MemHasU32 d.dmem (b + BitVec.ofNat 32 (4 * j)) (ys[j]'(by omega))) →
      (∀ (d' : MachineData 32) (out : List (BitVec 32)) (cout : BitVec 32),
        out.length = 8 → cout.toNat ≤ 1 →
        evalWords32 out + cout.toNat * 2 ^ 256 = evalWords32 xs + evalWords32 ys →
        LeafRegsPres d d' → d'.regs.get .x10 = cout →
        (d'.dmem =⋆ WordsAt dst out ⋆ R) → F d'.dmem →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x58a⟩
  | 0, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, k, d, cur, cin, hsum, _, hcurLen, hcin, heq, hra, ha0, ha1, ha2, ha5, ht0,
      hmem, hFd, hxs, hys, hpost => by
    have hk : k < 8 := by omega
    let xk := xs[k]'(by omega)
    let yk := ys[k]'(by omega)
    refine verifyStep_lw (pc := 0x58a) (sz := 2) (rd := .x13) (rs1 := .x11) (off := 0)
      (v := xk) (by decide)
      (by rw [ha1, bv32_add_zero_i64]; exact hxs k hk (Nat.le_refl k))
      (by rw [ha1, bv32_add_zero_i64]; exact aligned_base_idx haAl (by omega)) ?_
    refine verifyStep_lw (pc := 0x58c) (sz := 2) (rd := .x14) (rs1 := .x12) (off := 0)
      (v := yk) (by decide)
      (by vreg_norm; rw [ha2, bv32_add_zero_i64]; exact hys k hk (Nat.le_refl k))
      (by vreg_norm; rw [ha2, bv32_add_zero_i64]; exact aligned_base_idx hbAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x58e) (n := 4) (pcEnd := 0x59a)
      (ops := [(0x58e, .ADD .x14 .x14 .x5), (0x590, .SLTU .x8 .x14 .x5),
        (0x594, .ADD .x13 .x13 .x14), (0x596, .SLTU .x5 .x13 .x14)]) (by decide) ?_
    let sumW := xk + (yk + cin)
    refine verifyStep_sw_wordsAt (pc := 0x59a) (sz := 2) (rs2 := .x13) (rs1 := .x10) (off := 0)
      (base := dst) (ws := cur) (R := R) (i := k) (by decide) hmem
      (by rw [hcurLen]; decide) (by rw [hcurLen]; exact hk)
      (by vreg_norm; rw [ha0, bv32_add_zero_i64]) (aligned_base_idx hdAl (by omega)) ?_
    intro dm' hdmEq hmem'
    have hswVal : (applyAluRun ((d.regs.set .x13 xk).set .x14 yk)
        [(0x58e, .ADD .x14 .x14 .x5), (0x590, .SLTU .x8 .x14 .x5),
         (0x594, .ADD .x13 .x13 .x14), (0x596, .SLTU .x5 .x13 .x14)]).get .x13 = sumW := by
      vreg_norm; rw [ht0]
    rw [hswVal] at hmem'
    have hFd' : F dm' := by
      rw [hdmEq]
      have hka : (dst + BitVec.ofNat 32 (4 * k)).toNat = dst.toNat + 4 * k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact hF d.dmem _ _ hFd (by rw [hka]; omega) (by rw [hka]; omega)
    refine verifyStep_aluRun (pc := 0x59c) (n := 5) (pcEnd := 0x5a6)
      (ops := [(0x59c, .ADD .x5 .x5 .x8), (0x59e, .ADDI .x10 .x10 (.int64 4)),
        (0x5a0, .ADDI .x11 .x11 (.int64 4)), (0x5a2, .ADDI .x12 .x12 (.int64 4)),
        (0x5a4, .ADDI .x15 .x15 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x5a6) (sz := 2) (tgt := 0x58a) (rs1 := .x15) (rs2 := .x0)
      (off := -28) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha5, bv32_sub_1_nat]
    let cout : BitVec 32 :=
      (if sumW.ult (yk + cin) then 1#32 else 0#32) + (if (yk + cin).ult cin then 1#32 else 0#32)
    have ⟨hcoutLe', hcoutEq'⟩ := u32_adc_carry_right xk yk cin hcin
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    have heq' : evalWords32 ((cur.set k sumW).take (k + 1)) + cout.toNat * 2 ^ (32 * (k + 1)) =
        evalWords32 (xs.take (k + 1)) + evalWords32 (ys.take (k + 1)) := by
      rw [evalWords32_take_succ (by rw [List.length_set, hcurLen]; exact hk),
        List.take_set_of_le (Nat.le_refl k), List.getElem_set_self,
        evalWords32_take_succ (by omega : k < xs.length),
        evalWords32_take_succ (by omega : k < ys.length), hpow]
      have hmul : (sumW.toNat + cout.toNat * 2 ^ 32) * 2 ^ (32 * k) =
          (xk.toNat + yk.toNat + cin.toNat) * 2 ^ (32 * k) := congrArg (· * 2 ^ (32 * k)) hcoutEq'
      dsimp only [xk, yk] at hmul
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at hmul
      omega
    cases rem with
    | zero =>
      simp only [not_true_eq_false, ↓reduceIte]
      refine verifyStep_alu (pc := 0x5a8) (sz := 2) (op := .ADD .x10 .x0 .x5) (by decide) rfl ?_
      refine verifyStep_jalr0 (pc := 0x5aa) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      have hk1 : k + 1 = 8 := by omega
      rw [show (cur.set k sumW).take (k + 1) = cur.set k sumW from
            List.take_of_length_le (by rw [List.length_set, hcurLen]; omega),
          show xs.take (k + 1) = xs from List.take_of_length_le (by omega),
          show ys.take (k + 1) = ys from List.take_of_length_le (by omega), hk1] at heq'
      refine .done _ (hpost _ (cur.set k sumW) cout (by rw [List.length_set, hcurLen]) hcoutLe'
        heq' (by vleaf) (by vreg_norm; rw [ht0]) hmem' hFd')
    | succ r' =>
      have hne : BitVec.ofNat 32 (r' + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      have hxs' : ∀ j (hj : j < 8), k + 1 ≤ j →
          MemHasU32 dm' (a + BitVec.ofNat 32 (4 * j)) (xs[j]'(by omega)) := fun j hj hkj => by
        rw [hdmEq]
        exact storeInt_preserves_nonPartial_gt (hxs j hj (by omega)) hdFit haFit hnpa (by omega) hj
      have hys' : ∀ j (hj : j < 8), k + 1 ≤ j →
          MemHasU32 dm' (b + BitVec.ofNat 32 (4 * j)) (ys[j]'(by omega)) := fun j hj hkj => by
        rw [hdmEq]
        exact storeInt_preserves_nonPartial_gt (hys j hj (by omega)) hdFit hbFit hnpb (by omega) hj
      refine add8_loop hxLen hyLen hretEven hretLt hdAl haAl hbAl hdFit haFit hbFit hnpa hnpb hF
        (r' + 1) (k + 1) _ (cur.set k sumW) cout (by omega) (by omega)
        (by rw [List.length_set, hcurLen]) hcoutLe' heq'
        (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_add_4_idx])
        (by vreg_norm; rw [ha1, bv32_add_4_idx]) (by vreg_norm; rw [ha2, bv32_add_4_idx])
        (by vreg_norm) (by vreg_norm; rw [ht0])
        hmem' hFd' hxs' hys' ?_
      intro d' out cout2 ho hc heq2 hlp ha0' hmem2 hFd2
      exact hpost d' out cout2 ho hc heq2 (leafRegsPres_trans (by vleaf) hlp) ha0' hmem2 hFd2

/-- **`add8` (`0x586`) Spec:** 256-bit addition with carry-out in `a0` (alias-safe). -/
theorem add8_spec {d : MachineData 32} {dst a b : BitVec 32} {dstOld xs ys : List (BitVec 32)}
    {retPc : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 8) (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (hdFit : dst.toNat + 32 ≤ 2 ^ 32) (haFit : a.toNat + 32 ≤ 2 ^ 32)
    (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hnpa : NonPartialOverlap dst a 8) (hnpb : NonPartialOverlap dst b 8)
    (hF : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hmem : d.dmem =⋆ WordsAt dst dstOld ⋆ R) (hFd : F d.dmem)
    (hxs : MemHasWords d.dmem a xs) (hys : MemHasWords d.dmem b ys)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)) (cout : BitVec 32),
      out.length = 8 → cout.toNat ≤ 1 →
      evalWords32 out + cout.toNat * 2 ^ 256 = evalWords32 xs + evalWords32 ys →
      LeafRegsPres d d' → d'.regs.get .x10 = cout →
      (d'.dmem =⋆ WordsAt dst out ⋆ R) → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x586⟩ := by
  refine verifyStep_aluRun (pc := 0x586) (n := 2) (pcEnd := 0x58a)
    (ops := [(0x586, .ADDI .x5 .x0 (.int64 0)), (0x588, .ADDI .x15 .x0 (.int64 8))])
    (by decide) ?_
  refine add8_loop hxLen hyLen hretEven hretLt hdAl haAl hbAl hdFit haFit hbFit hnpa hnpb hF
    8 0 _ dstOld 0#32 rfl (by decide) hdLen (by decide) (by simp [evalWords32_nil])
    (by vreg_norm; exact hra) (by vreg_norm; simpa using ha0) (by vreg_norm; simpa using ha1)
    (by vreg_norm; simpa using ha2) (by vreg_norm; exact bv32_pos8)
    (by vreg_norm; exact bv32_pos0) hmem hFd
    (fun j hj _ => memHasWords_idx hxs (by rw [hxLen]; decide) (by omega))
    (fun j hj _ => memHasWords_idx hys (by rw [hyLen]; decide) (by omega)) ?_
  intro d' out cout ho hc heq2 hlp ha0' hmem2 hFd2
  exact hpost d' out cout ho hc heq2 (leafRegsPres_trans (by vleaf) hlp) ha0' hmem2 hFd2

private theorem sub8_loop {dst a b : BitVec 32} {xs ys : List (BitVec 32)} {retPc : Nat}
    {R F : Mem 32 → Prop}
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (hdFit : dst.toNat + 32 ≤ 2 ^ 32) (haFit : a.toNat + 32 ≤ 2 ^ 32)
    (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hnpa : NonPartialOverlap dst a 8) (hnpb : NonPartialOverlap dst b 8)
    (hF : FramePreserved dst 8 F) {post : MachineState 32 → Prop} :
    ∀ (rem k : Nat) (d : MachineData 32) (cur : List (BitVec 32)) (bin : BitVec 32),
      k + rem = 8 → 0 < rem → cur.length = 8 → bin.toNat ≤ 1 →
      evalWords32 (cur.take k) + evalWords32 (ys.take k) =
        evalWords32 (xs.take k) + bin.toNat * 2 ^ (32 * k) →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = dst + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x11 = a + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x12 = b + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x15 = BitVec.ofNat 32 rem → d.regs.get .x5 = bin →
      (d.dmem =⋆ WordsAt dst cur ⋆ R) → F d.dmem →
      (∀ j (hj : j < 8), k ≤ j →
        MemHasU32 d.dmem (a + BitVec.ofNat 32 (4 * j)) (xs[j]'(by omega))) →
      (∀ j (hj : j < 8), k ≤ j →
        MemHasU32 d.dmem (b + BitVec.ofNat 32 (4 * j)) (ys[j]'(by omega))) →
      (∀ (d' : MachineData 32) (out : List (BitVec 32)) (bout : BitVec 32),
        out.length = 8 → bout.toNat ≤ 1 →
        evalWords32 out + evalWords32 ys = evalWords32 xs + bout.toNat * 2 ^ 256 →
        LeafRegsPres d d' → d'.regs.get .x10 = bout →
        (d'.dmem =⋆ WordsAt dst out ⋆ R) → F d'.dmem →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x5b0⟩
  | 0, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, k, d, cur, bin, hsum, _, hcurLen, hbin, heq, hra, ha0, ha1, ha2, ha5, ht0,
      hmem, hFd, hxs, hys, hpost => by
    have hk : k < 8 := by omega
    let xk := xs[k]'(by omega)
    let yk := ys[k]'(by omega)
    refine verifyStep_lw (pc := 0x5b0) (sz := 2) (rd := .x13) (rs1 := .x11) (off := 0)
      (v := xk) (by decide)
      (by rw [ha1, bv32_add_zero_i64]; exact hxs k hk (Nat.le_refl k))
      (by rw [ha1, bv32_add_zero_i64]; exact aligned_base_idx haAl (by omega)) ?_
    refine verifyStep_lw (pc := 0x5b2) (sz := 2) (rd := .x14) (rs1 := .x12) (off := 0)
      (v := yk) (by decide)
      (by vreg_norm; rw [ha2, bv32_add_zero_i64]; exact hys k hk (Nat.le_refl k))
      (by vreg_norm; rw [ha2, bv32_add_zero_i64]; exact aligned_base_idx hbAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x5b4) (n := 4) (pcEnd := 0x5c2)
      (ops := [(0x5b4, .SLTU .x8 .x13 .x5), (0x5b8, .SUB .x13 .x13 .x5),
        (0x5bc, .SLTU .x5 .x13 .x14), (0x5c0, .SUB .x13 .x13 .x14)]) (by decide) ?_
    let diffW := (xk - bin) - yk
    refine verifyStep_sw_wordsAt (pc := 0x5c2) (sz := 2) (rs2 := .x13) (rs1 := .x10) (off := 0)
      (base := dst) (ws := cur) (R := R) (i := k) (by decide) hmem
      (by rw [hcurLen]; decide) (by rw [hcurLen]; exact hk)
      (by vreg_norm; rw [ha0, bv32_add_zero_i64]) (aligned_base_idx hdAl (by omega)) ?_
    intro dm' hdmEq hmem'
    have hswVal : (applyAluRun ((d.regs.set .x13 xk).set .x14 yk)
        [(0x5b4, .SLTU .x8 .x13 .x5), (0x5b8, .SUB .x13 .x13 .x5),
         (0x5bc, .SLTU .x5 .x13 .x14), (0x5c0, .SUB .x13 .x13 .x14)]).get .x13 = diffW := by
      vreg_norm; rw [ht0]
    rw [hswVal] at hmem'
    have hFd' : F dm' := by
      rw [hdmEq]
      have hka : (dst + BitVec.ofNat 32 (4 * k)).toNat = dst.toNat + 4 * k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact hF d.dmem _ _ hFd (by rw [hka]; omega) (by rw [hka]; omega)
    refine verifyStep_aluRun (pc := 0x5c4) (n := 5) (pcEnd := 0x5ce)
      (ops := [(0x5c4, .ADD .x5 .x5 .x8), (0x5c6, .ADDI .x10 .x10 (.int64 4)),
        (0x5c8, .ADDI .x11 .x11 (.int64 4)), (0x5ca, .ADDI .x12 .x12 (.int64 4)),
        (0x5cc, .ADDI .x15 .x15 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x5ce) (sz := 2) (tgt := 0x5b0) (rs1 := .x15) (rs2 := .x0)
      (off := -30) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha5, bv32_sub_1_nat]
    let bout : BitVec 32 :=
      (if (xk - bin).ult yk then 1#32 else 0#32) + (if xk.ult bin then 1#32 else 0#32)
    have ⟨hboutLe, hboutEq⟩ := u32_sub_borrow_full_spec xk yk bin hbin
    have hboutLe' : bout.toNat ≤ 1 := by
      simpa only [bout, BitVec.add_comm _ (if xk.ult bin then 1#32 else 0#32)] using hboutLe
    have hboutEq' : diffW.toNat + yk.toNat + bin.toNat = xk.toNat + bout.toNat * 2 ^ 32 := by
      simpa only [bout, diffW, BitVec.add_comm _ (if xk.ult bin then 1#32 else 0#32)] using hboutEq
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    have heq' : evalWords32 ((cur.set k diffW).take (k + 1)) + evalWords32 (ys.take (k + 1)) =
        evalWords32 (xs.take (k + 1)) + bout.toNat * 2 ^ (32 * (k + 1)) := by
      rw [evalWords32_take_succ (by rw [List.length_set, hcurLen]; exact hk),
        List.take_set_of_le (Nat.le_refl k), List.getElem_set_self,
        evalWords32_take_succ (by omega : k < xs.length),
        evalWords32_take_succ (by omega : k < ys.length), hpow]
      have hmul : (diffW.toNat + yk.toNat + bin.toNat) * 2 ^ (32 * k) =
          (xk.toNat + bout.toNat * 2 ^ 32) * 2 ^ (32 * k) := congrArg (· * 2 ^ (32 * k)) hboutEq'
      dsimp only [xk, yk] at hmul
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at hmul
      omega
    cases rem with
    | zero =>
      simp only [not_true_eq_false, ↓reduceIte]
      refine verifyStep_alu (pc := 0x5d0) (sz := 2) (op := .ADD .x10 .x0 .x5) (by decide) rfl ?_
      refine verifyStep_jalr0 (pc := 0x5d2) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      have hk1 : k + 1 = 8 := by omega
      rw [show (cur.set k diffW).take (k + 1) = cur.set k diffW from
            List.take_of_length_le (by rw [List.length_set, hcurLen]; omega),
          show xs.take (k + 1) = xs from List.take_of_length_le (by omega),
          show ys.take (k + 1) = ys from List.take_of_length_le (by omega), hk1] at heq'
      refine .done _ (hpost _ (cur.set k diffW) bout (by rw [List.length_set, hcurLen]) hboutLe'
        heq' (by vleaf) (by vreg_norm; rw [ht0]) hmem' hFd')
    | succ r' =>
      have hne : BitVec.ofNat 32 (r' + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      have hxs' : ∀ j (hj : j < 8), k + 1 ≤ j →
          MemHasU32 dm' (a + BitVec.ofNat 32 (4 * j)) (xs[j]'(by omega)) := fun j hj hkj => by
        rw [hdmEq]
        exact storeInt_preserves_nonPartial_gt (hxs j hj (by omega)) hdFit haFit hnpa (by omega) hj
      have hys' : ∀ j (hj : j < 8), k + 1 ≤ j →
          MemHasU32 dm' (b + BitVec.ofNat 32 (4 * j)) (ys[j]'(by omega)) := fun j hj hkj => by
        rw [hdmEq]
        exact storeInt_preserves_nonPartial_gt (hys j hj (by omega)) hdFit hbFit hnpb (by omega) hj
      refine sub8_loop hxLen hyLen hretEven hretLt hdAl haAl hbAl hdFit haFit hbFit hnpa hnpb hF
        (r' + 1) (k + 1) _ (cur.set k diffW) bout (by omega) (by omega)
        (by rw [List.length_set, hcurLen]) hboutLe' heq'
        (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_add_4_idx])
        (by vreg_norm; rw [ha1, bv32_add_4_idx]) (by vreg_norm; rw [ha2, bv32_add_4_idx])
        (by vreg_norm) (by vreg_norm; rw [ht0])
        hmem' hFd' hxs' hys' ?_
      intro d' out bout2 ho hb heq2 hlp ha0' hmem2 hFd2
      exact hpost d' out bout2 ho hb heq2 (leafRegsPres_trans (by vleaf) hlp) ha0' hmem2 hFd2

/-- **`sub8` (`0x5ac`) Spec:** 256-bit subtraction with borrow-out in `a0` (alias-safe). -/
theorem sub8_spec {d : MachineData 32} {dst a b : BitVec 32} {dstOld xs ys : List (BitVec 32)}
    {retPc : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 8) (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (hdFit : dst.toNat + 32 ≤ 2 ^ 32) (haFit : a.toNat + 32 ≤ 2 ^ 32)
    (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hnpa : NonPartialOverlap dst a 8) (hnpb : NonPartialOverlap dst b 8)
    (hF : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hmem : d.dmem =⋆ WordsAt dst dstOld ⋆ R) (hFd : F d.dmem)
    (hxs : MemHasWords d.dmem a xs) (hys : MemHasWords d.dmem b ys)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)) (bout : BitVec 32),
      out.length = 8 → bout.toNat ≤ 1 →
      evalWords32 out + evalWords32 ys = evalWords32 xs + bout.toNat * 2 ^ 256 →
      LeafRegsPres d d' → d'.regs.get .x10 = bout →
      (d'.dmem =⋆ WordsAt dst out ⋆ R) → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x5ac⟩ := by
  refine verifyStep_aluRun (pc := 0x5ac) (n := 2) (pcEnd := 0x5b0)
    (ops := [(0x5ac, .ADDI .x5 .x0 (.int64 0)), (0x5ae, .ADDI .x15 .x0 (.int64 8))])
    (by decide) ?_
  refine sub8_loop hxLen hyLen hretEven hretLt hdAl haAl hbAl hdFit haFit hbFit hnpa hnpb hF
    8 0 _ dstOld 0#32 rfl (by decide) hdLen (by decide) (by simp [evalWords32_nil])
    (by vreg_norm; exact hra) (by vreg_norm; simpa using ha0) (by vreg_norm; simpa using ha1)
    (by vreg_norm; simpa using ha2) (by vreg_norm; exact bv32_pos8)
    (by vreg_norm; exact bv32_pos0) hmem hFd
    (fun j hj _ => memHasWords_idx hxs (by rw [hxLen]; decide) (by omega))
    (fun j hj _ => memHasWords_idx hys (by rw [hyLen]; decide) (by omega)) ?_
  intro d' out bout ho hb heq2 hlp ha0' hmem2 hFd2
  exact hpost d' out bout ho hb heq2 (leafRegsPres_trans (by vleaf) hlp) ha0' hmem2 hFd2

private theorem nat_lor_two_pow_31 {a : Nat} (ha : a < 2 ^ 31) :
    a ||| 2 ^ 31 = a + 2 ^ 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i < 31
  · rw [decide_eq_false (by omega : 31 ≠ i), Bool.or_false, Nat.testBit, Nat.testBit,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 31 = 2 ^ (31 - i) * 2 ^ i := by
      rw [← Nat.pow_add, show 31 - i + i = 31 by omega]
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hev : 2 ∣ 2 ^ (31 - i) := by
      rw [show 31 - i = (30 - i) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    rcases hev with ⟨m, hm⟩
    rw [hm, Nat.and_comm 1, Nat.and_comm 1 (a / 2 ^ i + 2 * m),
      Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
  · by_cases heq : i = 31
    · subst heq
      rw [decide_eq_true rfl, Bool.or_true, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show (a + 2 ^ 31) / 2 ^ 31 = 1 by omega]
      decide
    · have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [decide_eq_false (by omega : 31 ≠ i), Bool.or_false, Nat.testBit_lt_two_pow (by omega),
        Nat.testBit_lt_two_pow (by omega)]

private theorem u32_shr1_or_spec (w cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    let lsb := w &&& (1 : Int64).toBitVec.setWidth 32
    let sh := w.ushiftRight 1 ||| (cin <<< 31)
    lsb.toNat ≤ 1 ∧ 2 * sh.toNat + lsb.toNat = w.toNat + cin.toNat * 2 ^ 32 := by
  dsimp only
  rw [bv32_pos1]
  have hw := w.isLt
  have hlsb : (w &&& 1#32).toNat = w.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32).toNat = 1 by decide, Nat.and_one_is_mod]
  have hsr : (w.ushiftRight 1).toNat = w.toNat / 2 := by
    change (w >>> 1).toNat = w.toNat / 2
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hc : cin = 0#32 ∨ cin = 1#32 := by
    rcases (by omega : cin.toNat = 0 ∨ cin.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases hc with rfl | rfl
  · rw [show (0#32 <<< 31 : BitVec 32) = 0#32 by decide, BitVec.or_zero, hsr, hlsb,
      show (0#32).toNat = 0 by decide]
    omega
  · rw [BitVec.toNat_or, hsr, show (1#32 <<< 31 : BitVec 32).toNat = 2 ^ 31 by decide,
      nat_lor_two_pow_31 (by omega), hlsb, show (1#32).toNat = 1 by decide]
    omega

private theorem shr1_8_loop {dst : BitVec 32} {xs : List (BitVec 32)} {cin0 : BitVec 32}
    {retPc : Nat} {R F : Mem 32 → Prop}
    (hxLen : xs.length = 8) (hcin0 : cin0.toNat ≤ 1)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (hdFit : dst.toNat + 32 ≤ 2 ^ 32)
    (hF : FramePreserved dst 8 F) {post : MachineState 32 → Prop} :
    ∀ (idx : Nat) (d : MachineData 32) (cur : List (BitVec 32)) (cin : BitVec 32),
      idx < 8 → cur.length = 8 → cin.toNat ≤ 1 →
      cur.take (idx + 1) = xs.take (idx + 1) →
      2 * evalWords32 (cur.drop (idx + 1)) + cin.toNat =
        evalWords32 (xs.drop (idx + 1)) + cin0.toNat * 2 ^ (32 * (7 - idx)) →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = dst → d.regs.get .x11 = cin →
      d.regs.get .x9 = BitVec.ofNat 32 (4 * idx) →
      (d.dmem =⋆ WordsAt dst cur ⋆ R) → F d.dmem →
      (∀ (d' : MachineData 32) (out : List (BitVec 32)) (cout : BitVec 32),
        out.length = 8 → cout.toNat ≤ 1 →
        2 * evalWords32 out + cout.toNat = evalWords32 xs + cin0.toNat * 2 ^ 256 →
        LeafRegsPres d d' → d'.regs.get .x10 = dst → d'.regs.get .x11 = cout →
        (d'.dmem =⋆ WordsAt dst out ⋆ R) → F d'.dmem →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x5d6⟩
  | idx, d, cur, cin, hidx, hcurLen, hcin, hpref, heq, hra, ha0, ha1, hs1, hmem, hFd, hpost => by
    have hcurIdx : cur[idx]'(by omega) = xs[idx]'(by omega) := by
      have h1 := congrArg (fun l => l[idx]?) hpref
      simp only [List.getElem?_take_of_lt (by omega : idx < idx + 1),
        List.getElem?_eq_getElem (by omega : idx < cur.length),
        List.getElem?_eq_getElem (by omega : idx < xs.length), Option.some.injEq] at h1
      exact h1
    refine verifyStep_alu (pc := 0x5d6) (sz := 4) (op := .ADD .x15 .x10 .x9) (by decide) rfl ?_
    have ha5 : (execAluOp 0x5d6 d.regs (.ADD .x15 .x10 .x9)).get .x15 =
        dst + BitVec.ofNat 32 (4 * idx) := by
      vreg_norm; rw [ha0, hs1]
    have hhasCur : MemHasU32 d.dmem (dst + BitVec.ofNat 32 (4 * idx)) (xs[idx]'(by omega)) := by
      rw [← hcurIdx]
      exact memHasWords_idx (memHasWords_of_sep hmem (by rw [hcurLen]; decide))
        (by rw [hcurLen]; decide) (by omega)
    refine verifyStep_lw (pc := 0x5da) (sz := 2) (rd := .x13) (rs1 := .x15) (off := 0)
      (v := xs[idx]'(by omega)) (by decide)
      (by rw [ha5, bv32_add_zero_i64]; exact hhasCur)
      (by rw [ha5, bv32_add_zero_i64]; exact aligned_base_idx hdAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x5dc) (n := 4) (pcEnd := 0x5e6)
      (ops := [(0x5dc, .ANDI .x14 .x13 (.int64 1)), (0x5e0, .SRLI .x13 .x13 1),
        (0x5e2, .SLLI .x11 .x11 31), (0x5e4, .OR .x13 .x13 .x11)]) (by decide) ?_
    let xw := xs[idx]'(by omega)
    let shW := xw.ushiftRight 1 ||| (cin <<< 31)
    let cout := xw &&& (1 : Int64).toBitVec.setWidth 32
    refine verifyStep_sw_wordsAt (pc := 0x5e6) (sz := 2) (rs2 := .x13) (rs1 := .x15) (off := 0)
      (base := dst) (ws := cur) (R := R) (i := idx) (by decide) hmem
      (by rw [hcurLen]; decide) (by rw [hcurLen]; exact hidx)
      (by vreg_norm; rw [ha0, hs1, bv32_add_zero_i64]) (aligned_base_idx hdAl (by omega)) ?_
    intro dm' hdmEq hmem'
    have hswVal : (applyAluRun ((execAluOp 0x5d6 d.regs (.ADD .x15 .x10 .x9)).set .x13 xw)
        [(0x5dc, .ANDI .x14 .x13 (.int64 1)), (0x5e0, .SRLI .x13 .x13 1),
         (0x5e2, .SLLI .x11 .x11 31), (0x5e4, .OR .x13 .x13 .x11)]).get .x13 = shW := by
      vreg_norm; rw [ha1]
    rw [hswVal] at hmem'
    have hFd' : F dm' := by
      rw [hdmEq]
      have hka : (dst + BitVec.ofNat 32 (4 * idx)).toNat = dst.toNat + 4 * idx := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact hF d.dmem _ _ hFd (by rw [hka]; omega) (by rw [hka]; omega)
    refine verifyStep_aluRun (pc := 0x5e8) (n := 2) (pcEnd := 0x5ec)
      (ops := [(0x5e8, .ADD .x11 .x0 .x14), (0x5ea, .ADDI .x9 .x9 (.int64 (-4)))]) (by decide) ?_
    refine verifyStep_bge (pc := 0x5ec) (sz := 4) (tgt := 0x5d6) (rs1 := .x9) (rs2 := .x0)
      (off := -22) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [hs1]
    have ⟨hcoutLe, hshrEq⟩ := u32_shr1_or_spec xw cin hcin
    have hdropCur : (cur.set idx shW).drop idx = shW :: cur.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [List.length_set, hcurLen]; exact hidx),
        List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self idx)]
    have hdropXs : xs.drop idx = xw :: xs.drop (idx + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hpow : 2 ^ 32 * 2 ^ (32 * (7 - idx)) = 2 ^ (32 * (8 - idx)) := by
      rw [← Nat.pow_add, show 32 + 32 * (7 - idx) = 32 * (8 - idx) by omega]
    have heq' : 2 * evalWords32 ((cur.set idx shW).drop idx) + cout.toNat =
        evalWords32 (xs.drop idx) + cin0.toNat * 2 ^ (32 * (8 - idx)) := by
      rw [hdropCur, hdropXs, evalWords32_cons, evalWords32_cons]
      have hmul : 2 ^ 32 * (2 * evalWords32 (cur.drop (idx + 1)) + cin.toNat) =
          2 ^ 32 * (evalWords32 (xs.drop (idx + 1)) + cin0.toNat * 2 ^ (32 * (7 - idx))) :=
        congrArg (2 ^ 32 * ·) heq
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (2 ^ 32) cin0.toNat,
        Nat.mul_comm (2 ^ 32) cin0.toNat, Nat.mul_assoc cin0.toNat, hpow,
        ← Nat.mul_assoc (2 ^ 32) 2, Nat.mul_comm (2 ^ 32) 2, Nat.mul_assoc 2 (2 ^ 32)] at hmul
      rw [Nat.mul_add]
      have hshr' : 2 * shW.toNat + cout.toNat = xw.toNat + cin.toNat * 2 ^ 32 := hshrEq
      rw [Nat.mul_comm cin.toNat (2 ^ 32)] at hshr'
      omega
    cases idx with
    | zero =>
      have hslt : (BitVec.ofNat 32 (4 * 0) + (-4 : Int64).toBitVec.setWidth 32).slt 0#32 = true :=
        by
        decide
      rw [hslt]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine verifyStep_jalr0 (pc := 0x5f0) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      simp only [List.drop_zero] at heq'
      exact .done _ (hpost _ (cur.set 0 shW) cout (by rw [List.length_set, hcurLen]) hcoutLe
        heq' (by vleaf) (by vreg_norm; exact ha0) (by vreg_norm; rfl) hmem' hFd')
    | succ m =>
      have heq4 : BitVec.ofNat 32 (4 * (m + 1)) + (-4 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (4 * m) := by
        rw [bv32_neg4, show 4 * (m + 1) = 4 * m + 4 by omega, BitVec.ofNat_add,
          BitVec.add_assoc, show (4#32 + 0xfffffffc#32 : BitVec 32) = 0#32 by decide,
          BitVec.add_zero]
      have hnslt : (BitVec.ofNat 32 (4 * (m + 1)) + (-4 : Int64).toBitVec.setWidth 32).slt 0#32 =
          false := by
        rw [heq4, BitVec.slt_eq_decide]
        have hmsb : (BitVec.ofNat 32 (4 * m)).toInt = ((4 * m : Nat) : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 4 * m < 2 ^ 32), ite_eq_left (by omega)]
        rw [hmsb, show (0#32).toInt = 0 by decide]
        exact decide_eq_false (by omega)
      rw [hnslt]
      simp only [Bool.not_false, ↓reduceIte]
      have hpref' : (cur.set (m + 1) shW).take (m + 1) = xs.take (m + 1) := by
        rw [List.take_set_of_le (Nat.le_refl (m + 1))]
        have := congrArg (List.take (m + 1)) hpref
        simpa [List.take_take, Nat.min_eq_left (Nat.le_succ (m + 1))] using this
      refine shr1_8_loop hxLen hcin0 hretEven hretLt hdAl hdFit hF
        m _ (cur.set (m + 1) shW) cout (by omega) (by rw [List.length_set, hcurLen]) hcoutLe
        hpref' (by rw [show 7 - m = 8 - (m + 1) by omega]; exact heq')
        (by vreg_norm; exact hra) (by vreg_norm; exact ha0) (by vreg_norm; rfl)
        (by vreg_norm; exact heq4) hmem' hFd' ?_
      intro d' out cout2 ho hc heq2 hlp ha0' ha1' hmem2 hFd2
      exact hpost d' out cout2 ho hc heq2 (leafRegsPres_trans (by vleaf) hlp) ha0' ha1' hmem2 hFd2

/-- **`shr1_8` (`0x5d4`) Spec:** 256-bit right shift by 1 with MSB carry-in `a1` (`≤ 1`) and
LSB carry-out returned in `a1` (preserves `a0`). -/
theorem shr1_8_spec {d : MachineData 32} {dst cin0 : BitVec 32} {xs : List (BitVec 32)}
    {retPc : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hxLen : xs.length = 8) (hcin0 : cin0.toNat ≤ 1)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (hdFit : dst.toNat + 32 ≤ 2 ^ 32)
    (hF : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = cin0)
    (hmem : d.dmem =⋆ WordsAt dst xs ⋆ R) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)) (cout : BitVec 32),
      out.length = 8 → cout.toNat ≤ 1 →
      2 * evalWords32 out + cout.toNat = evalWords32 xs + cin0.toNat * 2 ^ 256 →
      LeafRegsPres d d' → d'.regs.get .x10 = dst → d'.regs.get .x11 = cout →
      (d'.dmem =⋆ WordsAt dst out ⋆ R) → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x5d4⟩ := by
  refine verifyStep_alu (pc := 0x5d4) (sz := 2) (op := .ADDI .x9 .x0 (.int64 28))
    (by decide) rfl ?_
  refine shr1_8_loop hxLen hcin0 hretEven hretLt hdAl hdFit hF 7 _ xs cin0 (by decide) hxLen hcin0
    rfl (by simp [List.drop_of_length_le (by omega : xs.length ≤ 8), evalWords32_nil])
    (by vreg_norm; exact hra) (by vreg_norm; exact ha0) (by vreg_norm; exact ha1)
    (by vreg_norm; exact bv32_pos28) hmem hFd ?_
  intro d' out cout ho hc heq2 hlp ha0' ha1' hmem2 hFd2
  exact hpost d' out cout ho hc heq2 (leafRegsPres_trans (by vleaf) hlp) ha0' ha1' hmem2 hFd2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
