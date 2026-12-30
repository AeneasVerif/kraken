/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.FieldOps

/-!
# P-256 Lazy Add-Fold & 32-Bit Carry Lemmas (`Verify1Bio.FeMulFold`)

Low-level 32-bit carry/borrow/bitwise-not identities and symbolic verification of
`.Llazy_fold_add_reg` (`0x008..0x060`) in `p256_verify_1core.S` (`p256_field_lazy.inc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Low-Level 32-Bit Carry/Borrow/Not Identities -/

theorem u32_add_sltu_r (a b : BitVec 32) :
    let c : BitVec 32 := if (a + b).ult b then 1#32 else 0#32
    c.toNat ≤ 1 ∧ (a + b).toNat + c.toNat * 2 ^ 32 = a.toNat + b.toNat := by
  dsimp only
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.ult_eq_decide, BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · rw [Nat.mod_eq_of_lt h, decide_eq_false (by omega), ite_eq_right (by decide)]
    rw [show (0#32).toNat = 0 by decide]; omega
  · rw [show (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat - 2 ^ 32 by omega,
      decide_eq_true (by omega), ite_eq_left rfl, show (1#32).toNat = 1 by decide]
    omega

theorem u32_sub_sltu (a b : BitVec 32) :
    let c : BitVec 32 := if a.ult b then 1#32 else 0#32
    c.toNat ≤ 1 ∧ (a - b).toNat + b.toNat = a.toNat + c.toNat * 2 ^ 32 := by
  dsimp only
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.ult_eq_decide, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h, ite_eq_left rfl, show (1#32).toNat = 1 by decide]; omega
  · rw [decide_eq_false h, ite_eq_right (by decide), show (0#32).toNat = 0 by decide]; omega

theorem u32_sub_not_borrow (a b : BitVec 32) :
    let c : BitVec 32 := (if a.ult b then 1#32 else 0#32) ^^^ (1 : Int64).toBitVec.setWidth 32
    c.toNat ≤ 1 ∧ (a - b).toNat + c.toNat * 2 ^ 32 = a.toNat + (2 ^ 32 - b.toNat) := by
  dsimp only
  rw [bv32_pos1]
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.ult_eq_decide, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h, ite_eq_left rfl, show (1#32 ^^^ 1#32).toNat = 0 by decide]; omega
  · rw [decide_eq_false h, ite_eq_right (by decide), show (0#32 ^^^ 1#32).toNat =
      1 by decide]; omega

theorem u32_not_toNat (a : BitVec 32) :
    (a ^^^ (-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 - a.toNat := by
  rw [bv32_neg1]
  have h1 : a ^^^ 0xffffffff#32 = ~~~a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hff : (0xffffffff#32).getLsbD i = true := by
      rw [BitVec.getLsbD, show (0xffffffff#32).toNat = 2 ^ 32 - 1 by decide,
        Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, hff, decide_eq_true hi, Bool.true_and]
    cases a.getLsbD i <;> rfl
  rw [h1, BitVec.toNat_not]

theorem u32_acc_add {acc c : BitVec 32} (x : BitVec 32) (hc : c.toNat ≤ 10) :
    let acc' := acc + x
    let c' := c + (if acc'.ult x then 1#32 else 0#32)
    c'.toNat ≤ c.toNat + 1 ∧
    acc'.toNat + c'.toNat * 2 ^ 32 = acc.toNat + x.toNat + c.toNat * 2 ^ 32 := by
  dsimp only
  have ⟨hl, he⟩ := u32_add_sltu_r acc x
  have hca : (c + (if (acc + x).ult x then 1#32 else 0#32)).toNat =
      c.toNat + (if (acc + x).ult x then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [hca, Nat.add_mul]; omega

theorem evalWords32_8 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] =
      w0.toNat + w1.toNat * 2 ^ 32 + w2.toNat * 2 ^ 64 + w3.toNat * 2 ^ 96 +
      w4.toNat * 2 ^ 128 + w5.toNat * 2 ^ 160 + w6.toNat * 2 ^ 192 + w7.toNat * 2 ^ 224 := by
  simp only [evalWords32_cons, evalWords32_nil]; omega

/-! ## 2. `.Llazy_fold_add_reg` (`0x008..0x060`) — O(1) Per-Limb Abstracted -/

private theorem step_fold_sub {d : MachineData 32} {pc1 pc2 pc3 sz3 : Nat} {rx : Reg}
    {off : Int64} {dst u bin : BitVec 32} {ws : List (BitVec 32)} {i : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (h1 : checkOp pc1 4 (.SUB .x13 rx .x14) = true)
    (h2 : checkOp pc2 4 (.SLTU .x14 rx .x14) = true)
    (h3 : checkOp pc3 sz3 (.SW .x13 ⟨.x10, .int64 off⟩) = true)
    (hp12 : pc1 + 4 = pc2) (hp23 : pc2 + 4 = pc3)
    (hrxNe : rx ≠ .x13 ∧ rx ≠ .x14 ∧ rx ≠ .x0)
    (hlen : ws.length = 8) (hi : i < 8)
    (hdAl : dst.toNat % 4 = 0) (hdFit : dst.toNat + 32 ≤ 2 ^ 32)
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i))
    (hF : FramePreserved dst 8 F)
    (ha0 : d.regs.get .x10 = dst) (hrx : d.regs.get rx = u) (ha4 : d.regs.get .x14 = bin)
    (hmem : d.dmem =⋆ WordsAt dst ws ⋆ R) (hFd : F d.dmem)
    (hcont : ∀ (d' : MachineData 32) (r bout : BitVec 32),
      bout.toNat ≤ 1 → r.toNat + bin.toNat = u.toNat + bout.toNat * 2 ^ 32 →
      (∀ reg, reg ≠ .x13 → reg ≠ .x14 → d'.regs.get reg = d.regs.get reg) →
      d'.regs.get .x14 = bout →
      (d'.dmem =⋆ WordsAt dst (ws.set i r) ⋆ R) → F d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat (pc3 + sz3)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc1⟩ := by
  refine verifyStep_alu h1 rfl ?_
  rw [hp12]
  refine verifyStep_alu h2 rfl ?_
  rw [hp23]
  refine verifyStep_sw_wordsAt h3 hmem (by rw [hlen]; decide) (by rw [hlen]; exact hi)
    (by vreg_norm; rw [ha0, hoff]) (aligned_base_idx hdAl (by omega)) ?_
  intro dm' hdm' hmem'
  have hrEq : (execAluOp pc2 (execAluOp pc1 d.regs (.SUB .x13 rx .x14))
      (.SLTU .x14 rx .x14)).get .x13 = u - bin := by
    vreg_norm; rw [hrx, ha4]
  have hbEq : (execAluOp pc2 (execAluOp pc1 d.regs (.SUB .x13 rx .x14))
      (.SLTU .x14 rx .x14)).get .x14 = (if u.ult bin then 1#32 else 0#32) := by
    vreg_norm
    rw [RegFile.get_set_of_ne _ hrxNe.1.symm, hrx, ha4]
  rw [hrEq] at hmem'
  have hFd' : F dm' := by
    rw [hdm']
    have ha : (dst + BitVec.ofNat 32 (4 * i)).toNat = dst.toNat + 4 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact hF d.dmem _ _ hFd (by rw [ha]; omega) (by rw [ha]; omega)
  have ⟨hbl, hbe⟩ := u32_sub_sltu u bin
  refine hcont _ (u - bin) (if u.ult bin then 1#32 else 0#32) hbl hbe ?_ hbEq hmem' hFd'
  intro reg hne13 hne14
  simp only [execAluOp, stepAluOp, Option.getD_some,
    RegFile.get_set_of_ne _ hne14.symm, RegFile.get_set_of_ne _ hne13.symm]

/-- **`.Llazy_fold_add_reg` (`0x008`) Spec:** stores `U + k * p256Delta` to `0..28(a0)` for
`k ∈ {0, 1}` with `U + k * p256Delta < 2^256`, preserving `a0 = dst` and `sp`. -/
theorem lazy_fold_add_spec {d : MachineData 32} {dst k : BitVec 32}
    {u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32} {dstOld : List (BitVec 32)}
    {retPc : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 8) (hk : k.toNat ≤ 1)
    (hfitOut : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta < 2 ^ 256)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (hdFit : dst.toNat + 32 ≤ 2 ^ 32)
    (hF : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (ha0 : d.regs.get .x10 = dst)
    (ha5 : d.regs.get .x15 = k)
    (hs0 : d.regs.get .x8 = u0) (hs1 : d.regs.get .x9 = u1)
    (hgp : d.regs.get .x3 = u2) (htp : d.regs.get .x4 = u3)
    (hx26 : d.regs.get .x26 = u4) (hx27 : d.regs.get .x27 = u5)
    (ha1 : d.regs.get .x11 = u6) (ha2 : d.regs.get .x12 = u7)
    (hmem : d.dmem =⋆ WordsAt dst dstOld ⋆ R) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)),
      out.length = 8 →
      evalWords32 out = evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta →
      d'.regs.get .x2 = d.regs.get .x2 → d'.regs.get .x10 = dst →
      (d'.dmem =⋆ WordsAt dst out ⋆ R) → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x008⟩ := by
  have hFidx : ∀ dm i v, F dm → i < 8 →
      F (Mem.storeInt dm (dst + BitVec.ofNat 32 (4 * i)) 4 v) := fun dm i v hfd hi => by
    have ha : (dst + BitVec.ofNat 32 (4 * i)).toNat = dst.toNat + 4 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact hF dm _ v hfd (by rw [ha]; omega) (by rw [ha]; omega)
  refine verifyStep_alu (pc := 0x008) (sz := 2) (op := .ADD .x8 .x8 .x15) (by decide) rfl ?_
  refine verifyStep_sw_wordsAt (pc := 0x00a) (sz := 2) (rs2 := .x8) (rs1 := .x10) (off := 0)
    (base := dst) (ws := dstOld) (R := R) (i := 0) (by decide) hmem
    (by rw [hdLen]; decide) (by rw [hdLen]; decide)
    (by vreg_norm; rw [ha0, bv32_add_zero_i64, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl,
          BitVec.add_zero]) (aligned_base_idx hdAl (by omega)) ?_
  intro dm0 hdm0 hmem0
  have hr0Eq : (execAluOp 0x008 d.regs (.ADD .x8 .x8 .x15)).get .x8 = u0 + k := by
    vreg_norm; rw [hs0, ha5]
  rw [hr0Eq] at hmem0
  have hF0 : F dm0 := by rw [hdm0]; exact hFidx _ 0 _ hFd (by decide)
  have ⟨hc1l, hc1e⟩ := u32_add_sltu_r u0 k
  generalize hr0def : u0 + k = r0 at hc1l hc1e hmem0
  generalize hc1def : (if r0.ult k then 1#32 else 0#32) = c1 at hc1l hc1e
  refine verifyStep_aluRun (pc := 0x00c) (n := 2) (pcEnd := 0x012)
    (ops := [(0x00c, .SLTU .x14 .x8 .x15), (0x010, .ADD .x9 .x9 .x14)]) (by decide) ?_
  refine verifyStep_sw_wordsAt (pc := 0x012) (sz := 2) (rs2 := .x9) (rs1 := .x10) (off := 4)
    (base := dst) (ws := dstOld.set 0 r0) (R := R) (i := 1) (by decide) hmem0
    (by simp [hdLen]) (by simp [hdLen]) (by vreg_norm; rw [ha0, bv32_pos4])
    (aligned_base_idx hdAl (by omega)) ?_
  intro dm1 hdm1 hmem1
  have hr1Eq : (applyAluRun (execAluOp 0x008 d.regs (.ADD .x8 .x8 .x15))
      [(0x00c, .SLTU .x14 .x8 .x15), (0x010, .ADD .x9 .x9 .x14)]).get .x9 = u1 + c1 := by
    vreg_norm; rw [hs0, hs1, ha5, hr0def, hc1def]
  rw [hr1Eq] at hmem1
  have hF1 : F dm1 := by rw [hdm1]; exact hFidx _ 1 _ hF0 (by decide)
  have ⟨hc2l, hc2e⟩ := u32_add_sltu_r u1 c1
  generalize hr1def : u1 + c1 = r1 at hc2l hc2e hmem1
  generalize hc2def : (if r1.ult c1 then 1#32 else 0#32) = c2 at hc2l hc2e
  refine verifyStep_aluRun (pc := 0x014) (n := 4) (pcEnd := 0x024)
    (ops := [(0x014, .SLTU .x14 .x9 .x14), (0x018, .ADD .x3 .x3 .x14),
      (0x01c, .SLTU .x14 .x3 .x14), (0x020, .SUB .x14 .x15 .x14)]) (by decide) ?_
  refine verifyStep_sw_wordsAt (pc := 0x024) (sz := 4) (rs2 := .x3) (rs1 := .x10) (off := 8)
    (base := dst) (ws := (dstOld.set 0 r0).set 1 r1) (R := R) (i := 2) (by decide) hmem1
    (by simp [hdLen]) (by simp [hdLen])
    (by vreg_norm; rw [ha0, show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide])
    (aligned_base_idx hdAl (by omega)) ?_
  intro dm2 hdm2 hmem2
  have hr2Eq : (applyAluRun (applyAluRun (execAluOp 0x008 d.regs (.ADD .x8 .x8 .x15))
      [(0x00c, .SLTU .x14 .x8 .x15), (0x010, .ADD .x9 .x9 .x14)])
      [(0x014, .SLTU .x14 .x9 .x14), (0x018, .ADD .x3 .x3 .x14),
       (0x01c, .SLTU .x14 .x3 .x14), (0x020, .SUB .x14 .x15 .x14)]).get .x3 = u2 + c2 := by
    vreg_norm; rw [hs0, hs1, hgp, ha5, hr0def, hc1def, hr1def, hc2def]
  rw [hr2Eq] at hmem2
  have hF2 : F dm2 := by rw [hdm2]; exact hFidx _ 2 _ hF1 (by decide)
  have ⟨hc3l, hc3e⟩ := u32_add_sltu_r u2 c2
  generalize hr2def : u2 + c2 = r2 at hc3l hc3e hmem2
  generalize hc3def : (if r2.ult c2 then 1#32 else 0#32) = c3 at hc3l hc3e
  have ha4_2 : (applyAluRun (applyAluRun (execAluOp 0x008 d.regs (.ADD .x8 .x8 .x15))
      [(0x00c, .SLTU .x14 .x8 .x15), (0x010, .ADD .x9 .x9 .x14)])
      [(0x014, .SLTU .x14 .x9 .x14), (0x018, .ADD .x3 .x3 .x14),
       (0x01c, .SLTU .x14 .x3 .x14), (0x020, .SUB .x14 .x15 .x14)]).get .x14 = k - c3 := by
    vreg_norm; rw [hs0, hs1, hgp, ha5, hr0def, hc1def, hr1def, hc2def, hr2def, hc3def]
  let b3 := k - c3
  refine step_fold_sub (pc1 := 0x028) (pc2 := 0x02c) (pc3 := 0x030) (sz3 := 4) (rx := .x4)
    (off := 12) (u := u3) (i := 3) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by simp [hdLen]) (by decide) hdAl hdFit (by decide) hF (by vreg_norm; exact ha0)
    (by vreg_norm; exact htp) ha4_2 hmem2 hF2 ?_
  intro d3 r3 b4 hb4l hb4e hpres3 ha4_3 hmem3 hF3
  refine step_fold_sub (pc1 := 0x034) (pc2 := 0x038) (pc3 := 0x03c) (sz3 := 4) (rx := .x26)
    (off := 16) (u := u4) (i := 4) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by simp [hdLen]) (by decide) hdAl hdFit (by decide) hF
    (by rw [hpres3 .x10 (by decide) (by decide)]; vreg_norm; exact ha0)
    (by rw [hpres3 .x26 (by decide) (by decide)]; vreg_norm; exact hx26) ha4_3 hmem3 hF3 ?_
  intro d4 r4 b5 hb5l hb5e hpres4 ha4_4 hmem4 hF4
  refine step_fold_sub (pc1 := 0x040) (pc2 := 0x044) (pc3 := 0x048) (sz3 := 2) (rx := .x27)
    (off := 20) (u := u5) (i := 5) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by simp [hdLen]) (by decide) hdAl hdFit (by decide) hF
    (by rw [hpres4 .x10 (by decide) (by decide), hpres3 .x10 (by decide) (by decide)]
        vreg_norm; exact ha0)
    (by rw [hpres4 .x27 (by decide) (by decide), hpres3 .x27 (by decide) (by decide)]
        vreg_norm; exact hx27) ha4_4 hmem4 hF4 ?_
  intro d5 r5 b6 hb6l hb6e hpres5 ha4_5 hmem5 hF5
  refine verifyStep_alu (pc := 0x04a) (sz := 2) (op := .ADD .x14 .x14 .x15) (by decide) rfl ?_
  have ha5_5 : d5.regs.get .x15 = k := by
    rw [hpres5 .x15 (by decide) (by decide), hpres4 .x15 (by decide) (by decide),
      hpres3 .x15 (by decide) (by decide)]; vreg_norm; exact ha5
  have ha0_5 : d5.regs.get .x10 = dst := by
    rw [hpres5 .x10 (by decide) (by decide), hpres4 .x10 (by decide) (by decide),
      hpres3 .x10 (by decide) (by decide)]; vreg_norm; exact ha0
  have ha1_5 : d5.regs.get .x11 = u6 := by
    rw [hpres5 .x11 (by decide) (by decide), hpres4 .x11 (by decide) (by decide),
      hpres3 .x11 (by decide) (by decide)]; vreg_norm; exact ha1
  refine step_fold_sub (pc1 := 0x04c) (pc2 := 0x050) (pc3 := 0x054) (sz3 := 4) (rx := .x11)
    (off := 24) (u := u6) (i := 6) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by simp [hdLen]) (by decide) hdAl hdFit (by decide) hF
    (by vreg_norm; exact ha0_5) (by vreg_norm; exact ha1_5)
    (by vreg_norm; rw [ha4_5, ha5_5]) hmem5 hF5 ?_
  intro d6 r6 b7 hb7l hb7e hpres6 ha4_6 hmem6 hF6
  have ha5_6 : d6.regs.get .x15 = k := by
    rw [hpres6 .x15 (by decide) (by decide)]; vreg_norm; exact ha5_5
  have ha0_6 : d6.regs.get .x10 = dst := by
    rw [hpres6 .x10 (by decide) (by decide)]; vreg_norm; exact ha0_5
  have ha2_6 : d6.regs.get .x12 = u7 := by
    rw [hpres6 .x12 (by decide) (by decide)]; vreg_norm
    rw [hpres5 .x12 (by decide) (by decide), hpres4 .x12 (by decide) (by decide),
      hpres3 .x12 (by decide) (by decide)]; vreg_norm; exact ha2
  have hra_6 : d6.regs.get .x1 = BitVec.ofNat 32 retPc := by
    rw [hpres6 .x1 (by decide) (by decide)]; vreg_norm
    rw [hpres5 .x1 (by decide) (by decide), hpres4 .x1 (by decide) (by decide),
      hpres3 .x1 (by decide) (by decide)]; vreg_norm; exact hra
  have hsp_6 : d6.regs.get .x2 = d.regs.get .x2 := by
    rw [hpres6 .x2 (by decide) (by decide)]; vreg_norm
    rw [hpres5 .x2 (by decide) (by decide), hpres4 .x2 (by decide) (by decide),
      hpres3 .x2 (by decide) (by decide)]; vreg_norm
  refine verifyStep_aluRun (pc := 0x058) (n := 2) (pcEnd := 0x05e)
    (ops := [(0x058, .SUB .x15 .x15 .x14), (0x05c, .ADD .x12 .x12 .x15)]) (by decide) ?_
  refine verifyStep_sw_wordsAt (pc := 0x05e) (sz := 2) (rs2 := .x12) (rs1 := .x10) (off := 28)
    (base := dst)
    (ws := ((((((dstOld.set 0 r0).set 1 r1).set 2 r2).set 3 r3).set 4 r4).set 5 r5).set 6 r6)
    (R := R) (i := 7) (by decide) hmem6 (by simp [hdLen]) (by simp [hdLen])
    (by vreg_norm; rw [ha0_6, bv32_pos28]) (aligned_base_idx hdAl (by omega)) ?_
  intro dm7 hdm7 hmem7
  let r7 := u7 + (k - b7)
  have hr7Eq : (applyAluRun d6.regs
      [(0x058, .SUB .x15 .x15 .x14), (0x05c, .ADD .x12 .x12 .x15)]).get .x12 = r7 := by
    vreg_norm; rw [ha2_6, ha5_6, ha4_6]
  rw [hr7Eq] at hmem7
  have hF7 : F dm7 := by rw [hdm7]; exact hFidx _ 7 _ hF6 (by decide)
  refine verifyStep_jalr0 (pc := 0x060) (sz := 4) (rd := .x0) (rs1 := .x1) (retPc := retPc)
    (by decide) (by vreg_norm; exact hra_6) hretEven hretLt ?_
  have houtList : (((((((dstOld.set 0 r0).set 1 r1).set 2 r2).set 3 r3).set 4 r4).set 5 r5).set 6
      r6).set 7 r7 = [r0, r1, r2, r3, r4, r5, r6, r7] := by
    rcases dstOld with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ |
      ⟨w7, tl⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hdLen)
    cases tl with
    | cons _ _ => simp at hdLen
    | nil => rfl
  rw [houtList] at hmem7
  have houtEq : evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7] =
      evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta := by
    rw [evalWords32_8] at hfitOut
    rw [evalWords32_8, evalWords32_8]
    have hdelta : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
    have hkcases : k = 0#32 ∨ k = 1#32 := by
      rcases (by omega : k.toNat = 0 ∨ k.toNat = 1) with h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    rcases hkcases with rfl | rfl
    · have hk0 : (0#32).toNat = 0 := by decide
      have hc10 : c1.toNat = 0 := by have := u0.isLt; omega
      have hc20 : c2.toNat = 0 := by have := u1.isLt; omega
      have hc30 : c3.toNat = 0 := by have := u2.isLt; omega
      have hb30 : (0#32 - c3).toNat = 0 := by
        rw [show c3 = 0#32 from BitVec.eq_of_toNat_eq hc30]; decide
      rw [hb30] at hb4e
      have hb40 : b4.toNat = 0 := by have := u3.isLt; omega
      have hb50 : b5.toNat = 0 := by have := u4.isLt; omega
      have hb60 : b6.toNat = 0 := by have := u5.isLt; omega
      have hd60 : (b6 + 0#32).toNat = 0 := by rw [BitVec.add_zero]; exact hb60
      rw [hd60] at hb7e
      have hb70 : b7.toNat = 0 := by have := u6.isLt; omega
      have hr7n : r7.toNat = u7.toNat := by
        dsimp only [r7]; rw [show b7 = 0#32 from BitVec.eq_of_toNat_eq hb70]; simp
      rw [hk0, Nat.zero_mul, Nat.add_zero]
      omega
    · have hk1 : (1#32).toNat = 1 := by decide
      have hb3n : (1#32 - c3).toNat = 1 - c3.toNat := by rw [BitVec.toNat_sub, hk1]; omega
      have hd6n : (b6 + 1#32).toNat = b6.toNat + 1 := by
        rw [BitVec.toNat_add, hk1, Nat.mod_eq_of_lt (by omega)]
      rw [hb3n] at hb4e
      rw [hd6n] at hb7e
      have hd7n : (1#32 - b7).toNat = 1 - b7.toNat := by rw [BitVec.toNat_sub, hk1]; omega
      have hfit1 : u0.toNat + u1.toNat * 2 ^ 32 + u2.toNat * 2 ^ 64 + u3.toNat * 2 ^ 96 +
          u4.toNat * 2 ^ 128 + u5.toNat * 2 ^ 160 + u6.toNat * 2 ^ 192 + u7.toNat * 2 ^ 224 +
          (2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1) < 2 ^ 256 := by
        simpa only [hdelta, hk1, Nat.one_mul] using hfitOut
      have hr7n : r7.toNat = u7.toNat + (1 - b7.toNat) := by
        dsimp only [r7]
        rw [BitVec.toNat_add, hd7n, Nat.mod_eq_of_lt (by
          have := u0.isLt; have := u1.isLt; have := u2.isLt; have := u3.isLt
          have := u4.isLt; have := u5.isLt; have := u6.isLt; have := u7.isLt
          have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt
          have := r4.isLt; have := r5.isLt; have := r6.isLt
          omega)]
      rw [hdelta, hk1, Nat.one_mul]
      omega
  exact .done _ (hpost _ [r0, r1, r2, r3, r4, r5, r6, r7] rfl houtEq
    (by vreg_norm; exact hsp_6) (by vreg_norm; exact ha0_6) hmem7 hF7)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
