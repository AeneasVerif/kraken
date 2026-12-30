/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemcpyBase
import LeanQbe.T.Logic.MemLemmas

/-!
# Bao1x Boot0 Zero-Assumption General `memcpy` (`0x6001_3df4`, ALL Alignments & Lengths)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemcpy`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` machine-code proofs of `memcpy` (`0x6001_3df4..0x6001_4004`):
- **`bao1xBoot0_memcpy_any_pure`**: pure-M2 general `memcpy(dst, src, n)` for ANY `(dst, src, n)`
  across all 16 alignment pairs (`dst.toNat + n < 2^32`, `src.toNat + n < 2^32`),
- **`bao1xBoot0_memcpy_any`** / **`bao1xBoot0_memcpy_word_any`**: `Bao1xMmioMemLayout`-preserving
  corollaries when `InSramSpan spBase 16 ∧ InSramSpan dst n`,
- **`bao1xBoot0_memcpy_unaligned_40_to3`**, **`bao1xBoot0_memcpy_unaligned_40_from3`**, and
  **`bao1xBoot0_memcpy_unaligned_64_to1`**: direct corollaries of `bao1xBoot0_memcpy_any_pure`. -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open Std.ExtHashMap (sep_assoc sep_comm sep_comm_l sep_emp emp_sep)

/-! ## 1. Certified `memcpy` Traces & Branch Decodes (`0x6001_3df4..0x6001_4004`) -/

private abbrev McpTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_g_pre : McpTrace := [
  (0x60013df4#32, 4, .AUIPC .t1 (.int64 0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116)),
  (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, .int64 12⟩),
  (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_g_lt16 : McpTrace := [
  (0x60013ed4#32, 2, .ADD .a3 .x0 .a0), (0x60013ed6#32, 4, .ADD .a4 .a0 .a2)]
private noncomputable def tr_g_al : McpTrace := [
  (0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)]
private noncomputable def tr_g_hpre : McpTrace := [
  (0x60013e82#32, 2, .ADD .a4 .x0 .a6), (0x60013e84#32, 2, .ADD .a3 .x0 .a0),
  (0x60013e86#32, 2, .ADD .a5 .x0 .a1)]
private noncomputable def tr_g_mid : McpTrace := [
  (0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
  (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
  (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)]
private noncomputable def tr_g_lp0 : McpTrace := [(0x60013eb2#32, 2, .ADD .a2 .x0 .s0)]
private noncomputable def tr_g_ep1 : McpTrace := [
  (0x60013ec2#32, 4, .ADD .a1 .s0 .a4), (0x60013ec6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013eca#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_g_epj : McpTrace := [(0x60013ed2#32, 2, .JAL .x0 (.int64 28))]
private noncomputable def tr_g_epi : McpTrace := [
  (0x60013eee#32, 2, .LW .s0 ⟨.sp, .int64 12⟩), (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]
private noncomputable def tr_g_u01 : McpTrace := [
  (0x60013ef4#32, 2, .ADDI .a6 .x0 (.int64 0)), (0x60013ef6#32, 2, .ADDI .a5 .x0 (.int64 4)),
  (0x60013ef8#32, 2, .SW .x0 ⟨.sp, .int64 8⟩), (0x60013efa#32, 4, .SUB .t2 .a5 .a2),
  (0x60013efe#32, 4, .ADDI .t0 .sp (.int64 8)), (0x60013f02#32, 4, .ANDI .t1 .t2 (.int64 1)),
  (0x60013f06#32, 4, .OR .t0 .t0 .a2)]
private noncomputable def tr_g_u0e : McpTrace := [(0x60013f0e#32, 4, .ANDI .a5 .t2 (.int64 2))]
private noncomputable def tr_g_u2 : McpTrace := [
  (0x60013f58#32, 4, .LBU .a5 ⟨.s0, .int64 0⟩), (0x60013f5c#32, 4, .SB .a5 ⟨.t0, .int64 0⟩),
  (0x60013f60#32, 2, .ADDI .a6 .x0 (.int64 1)), (0x60013f62#32, 4, .ANDI .a5 .t2 (.int64 2))]
private noncomputable def tr_g_u3a : McpTrace := [(0x60013f68#32, 4, .ADD .a5 .s0 .a6)]
private noncomputable def tr_g_u3b : McpTrace := [(0x60013f70#32, 2, .ADD .a6 .a6 .t0)]
private noncomputable def tr_g_u4hi : McpTrace := [
  (0x60013f76#32, 2, .LW .t4 ⟨.sp, .int64 8⟩), (0x60013f78#32, 4, .SLLI .a6 .a2 3),
  (0x60013f7c#32, 4, .ADDI .a5 .t6 (.int64 4)), (0x60013f80#32, 4, .SUB .t5 .s0 .a2)]
private noncomputable def tr_g_u4lo : McpTrace := [
  (0x60013f14#32, 2, .LW .t4 ⟨.sp, .int64 8⟩), (0x60013f16#32, 4, .SLLI .a6 .a2 3),
  (0x60013f1a#32, 4, .ADDI .a5 .t6 (.int64 4)), (0x60013f1e#32, 4, .SUB .t5 .s0 .a2)]
private noncomputable def tr_g_lpre : McpTrace := [
  (0x60013f26#32, 4, .SUB .a5 .x0 .a6), (0x60013f2a#32, 4, .ANDI .t3 .a5 (.int64 24))]
private noncomputable def tr_g_f0 : McpTrace := [
  (0x60013f56#32, 2, .JAL .x0 (.int64 56)), (0x60013f8e#32, 4, .SB .x0 ⟨.sp, .int64 4⟩),
  (0x60013f92#32, 2, .ADDI .a5 .x0 (.int64 1)), (0x60013f94#32, 4, .SB .x0 ⟨.sp, .int64 2⟩)]
private noncomputable def tr_g_f1r1 : McpTrace := [
  (0x60013f9c#32, 2, .ADDI .a5 .x0 (.int64 0)), (0x60013f9e#32, 2, .ADDI .t3 .x0 (.int64 0)),
  (0x60013fa0#32, 2, .ADDI .t4 .x0 (.int64 0)), (0x60013fa2#32, 2, .ADDI .a2 .sp (.int64 4)),
  (0x60013fa4#32, 2, .JAL .x0 (.int64 22)), (0x60013fba#32, 4, .ANDI .a1 .s0 (.int64 1))]
private noncomputable def tr_g_f1r23 : McpTrace := [
  (0x60013fa6#32, 4, .LBU .a5 ⟨.t2, .int64 4⟩), (0x60013faa#32, 4, .LBU .t3 ⟨.t2, .int64 5⟩),
  (0x60013fae#32, 2, .ADDI .t4 .x0 (.int64 2)), (0x60013fb0#32, 4, .SB .a5 ⟨.sp, .int64 4⟩),
  (0x60013fb4#32, 2, .SLLI .t3 .t3 8), (0x60013fb6#32, 4, .ADDI .a2 .sp (.int64 2)),
  (0x60013fba#32, 4, .ANDI .a1 .s0 (.int64 1))]
private noncomputable def tr_g_f2od_a : McpTrace := [
  (0x60013fc4#32, 2, .ADD .t2 .t2 .t4), (0x60013fc6#32, 4, .LBU .a1 ⟨.t2, .int64 4⟩),
  (0x60013fca#32, 4, .SB .a1 ⟨.a2, .int64 0⟩), (0x60013fce#32, 4, .LBU .a2 ⟨.sp, .int64 2⟩),
  (0x60013fd2#32, 4, .LBU .a5 ⟨.sp, .int64 4⟩)]
private noncomputable def tr_g_f2od_b : McpTrace := [
  (0x60013fd6#32, 2, .SLLI .a2 .a2 16), (0x60013fd8#32, 2, .OR .a2 .a2 .a5),
  (0x60013fda#32, 4, .SRL .a1 .t0 .a6), (0x60013fde#32, 4, .SUB .a5 .x0 .a6),
  (0x60013fe2#32, 4, .OR .a2 .t3 .a2), (0x60013fe6#32, 2, .ANDI .a5 .a5 (.int64 24)),
  (0x60013fe8#32, 4, .SLL .a2 .a2 .a5), (0x60013fec#32, 2, .OR .a1 .a1 .a2)]
private noncomputable def tr_g_f2ev_b : McpTrace := [
  (0x60013fc0#32, 2, .ADDI .a2 .x0 (.int64 0)), (0x60013fc2#32, 2, .JAL .x0 (.int64 22)),
  (0x60013fd8#32, 2, .OR .a2 .a2 .a5), (0x60013fda#32, 4, .SRL .a1 .t0 .a6),
  (0x60013fde#32, 4, .SUB .a5 .x0 .a6), (0x60013fe2#32, 4, .OR .a2 .t3 .a2),
  (0x60013fe6#32, 2, .ANDI .a5 .a5 (.int64 24)), (0x60013fe8#32, 4, .SLL .a2 .a2 .a5),
  (0x60013fec#32, 2, .OR .a1 .a1 .a2)]
private noncomputable def tr_g_f2sw : McpTrace := [(0x60013fee#32, 4, .SW .a1 ⟨.t1, .int64 0⟩)]
private noncomputable def tr_g_f2c : McpTrace := [
  (0x60013ff2#32, 4, .ADD .a1 .s0 .a4), (0x60013ff6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013ffa#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_g_fjmp : McpTrace := [(0x60014002#32, 2, .JAL .x0 (.int64 (-276)))]

private theorem chk_g_tr1 :
    boot0CheckTrace tr_g_pre ∧ boot0CheckTrace tr_g_lt16 ∧ boot0CheckTrace tr_g_al ∧
    boot0CheckTrace tr_g_hpre ∧ boot0CheckTrace tr_g_mid ∧ boot0CheckTrace tr_g_lp0 ∧
    boot0CheckTrace tr_g_ep1 ∧ boot0CheckTrace tr_g_epj ∧ boot0CheckTrace tr_g_epi := by decide

private theorem chk_g_tr2 :
    boot0CheckTrace tr_g_u01 ∧ boot0CheckTrace tr_g_u0e ∧ boot0CheckTrace tr_g_u2 ∧
    boot0CheckTrace tr_g_u3a ∧ boot0CheckTrace tr_g_u3b ∧ boot0CheckTrace tr_g_u4hi ∧
    boot0CheckTrace tr_g_u4lo ∧ boot0CheckTrace tr_g_lpre := by decide

private theorem chk_g_tr3 :
    boot0CheckTrace tr_g_f0 ∧ boot0CheckTrace tr_g_f1r1 ∧ boot0CheckTrace tr_g_f1r23 ∧
    boot0CheckTrace tr_g_f2od_a ∧ boot0CheckTrace tr_g_f2od_b ∧ boot0CheckTrace tr_g_f2ev_b ∧
    boot0CheckTrace tr_g_f2sw ∧ boot0CheckTrace tr_g_f2c ∧ boot0CheckTrace tr_g_fjmp := by decide

private theorem chk_g_br1 :
    boot0FetchDecode 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) ∧
    boot0FetchDecode 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) ∧
    boot0FetchDecode 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) ∧
    boot0FetchDecode 0x60013eae#32 = some (4, ⟨.BGEU .t6 .a3 (.int64 20)⟩) ∧
    boot0FetchDecode 0x60013ece#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 16)⟩) ∧
    boot0FetchDecode 0x60013eda#32 = some (4, ⟨.BGEU .a0 .a4 (.int64 20)⟩) ∧
    boot0FetchDecode 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem chk_g_br2 :
    boot0FetchDecode 0x60013f0a#32 = some (4, ⟨.BNE .t1 .x0 (.int64 78)⟩) ∧
    boot0FetchDecode 0x60013f12#32 = some (2, ⟨.BNE .a5 .x0 (.int64 86)⟩) ∧
    boot0FetchDecode 0x60013f22#32 = some (4, ⟨.BGEU .a5 .a3 (.int64 102)⟩) ∧
    boot0FetchDecode 0x60013f66#32 = some (2, ⟨.BEQ .a5 .x0 (.int64 (-82))⟩) ∧
    boot0FetchDecode 0x60013f84#32 = some (4, ⟨.BLTU .a5 .a3 (.int64 (-94))⟩) ∧
    boot0FetchDecode 0x60013f98#32 = some (4, ⟨.BNE .a2 .a5 (.int64 14)⟩) ∧
    boot0FetchDecode 0x60013fbe#32 = some (2, ⟨.BNE .a1 .x0 (.int64 6)⟩) ∧
    boot0FetchDecode 0x60013ffe#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 (-288))⟩) := by decide

/-! ## 2. Region Split Helpers & `diff-mod4` Init (`0x6001_3ef4..0x6001_3f26`) -/

private theorem mcA0 {rf e} (h : rfMcSnap rf = e) : rf.get .a0 = e.a0 := congrArg McSnap.a0 h
private theorem mcA1 {rf e} (h : rfMcSnap rf = e) : rf.get .a1 = e.a1 := congrArg McSnap.a1 h
private theorem mcA2 {rf e} (h : rfMcSnap rf = e) : rf.get .a2 = e.a2 := congrArg McSnap.a2 h
private theorem mcA3 {rf e} (h : rfMcSnap rf = e) : rf.get .a3 = e.a3 := congrArg McSnap.a3 h
private theorem mcA4 {rf e} (h : rfMcSnap rf = e) : rf.get .a4 = e.a4 := congrArg McSnap.a4 h
private theorem mcA5 {rf e} (h : rfMcSnap rf = e) : rf.get .a5 = e.a5 := congrArg McSnap.a5 h
private theorem mcA6 {rf e} (h : rfMcSnap rf = e) : rf.get .a6 = e.a6 := congrArg McSnap.a6 h
private theorem mcA7 {rf e} (h : rfMcSnap rf = e) : rf.get .a7 = e.a7 := congrArg McSnap.a7 h
private theorem mcT0 {rf e} (h : rfMcSnap rf = e) : rf.get .t0 = e.t0 := congrArg McSnap.t0 h
private theorem mcT1 {rf e} (h : rfMcSnap rf = e) : rf.get .t1 = e.t1 := congrArg McSnap.t1 h
private theorem mcT2 {rf e} (h : rfMcSnap rf = e) : rf.get .t2 = e.t2 := congrArg McSnap.t2 h
private theorem mcT3 {rf e} (h : rfMcSnap rf = e) : rf.get .t3 = e.t3 := congrArg McSnap.t3 h
private theorem mcT4 {rf e} (h : rfMcSnap rf = e) : rf.get .t4 = e.t4 := congrArg McSnap.t4 h
private theorem mcT5 {rf e} (h : rfMcSnap rf = e) : rf.get .t5 = e.t5 := congrArg McSnap.t5 h
private theorem mcT6 {rf e} (h : rfMcSnap rf = e) : rf.get .t6 = e.t6 := congrArg McSnap.t6 h
private theorem mcRa {rf e} (h : rfMcSnap rf = e) : rf.get .ra = e.ra := congrArg McSnap.ra h
private theorem mcSp {rf e} (h : rfMcSnap rf = e) : rf.get .sp = e.sp := congrArg McSnap.sp h
private theorem mcCal {rf e} (h : rfMcSnap rf = e) :
    rfCalleeRegs rf = e.cal := congrArg McSnap.cal h
private theorem calS0 {rf c} (h : rfCalleeRegs rf = c) : rf.get .s0 = c.s0 :=
  congrArg CalleeRegs.s0 h
private theorem rf_t {r1 r2 : RegFile 32} {r : Reg} {v : BitVec 32}
    (h : r1 = r2) (hv : r2.get r = v) : r1.get r = v := h ▸ hv

private theorem bv32_add_neg_zero (b c : BitVec 32) : (b + c) + (-c) = b := by
  rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
private theorem bv32_add_mod4_zero {b : BitVec 32} {k : Nat}
    (hb : b.toNat % 4 = 0) (hk : k % 4 = 0) (hnw : b.toNat + k < 2 ^ 32) :
    (b + BitVec.ofNat 32 k).toNat % 4 = 0 := by
  rw [bv32_add_ofNat_toNat_vr hnw, Nat.add_mod, hb, hk]
private theorem bv32_add_nw {b : BitVec 32} {k m : Nat} (h : b.toNat + (k + m) < 2 ^ 32) :
    (b + BitVec.ofNat 32 k).toNat + m < 2 ^ 32 := by
  rw [bv32_add_ofNat_toNat_vr (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right k m) _) h),
      Nat.add_assoc]; exact h
private theorem bv32_add_nw_le {b : BitVec 32} {k m : Nat} (h : b.toNat + (k + m) < 2 ^ 32) :
    (b + BitVec.ofNat 32 k).toNat + m ≤ 2 ^ 32 := Nat.le_of_lt (bv32_add_nw h)
private theorem bv32_and3_eq {x : Nat} (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x &&& 3#32 = BitVec.ofNat 32 (x % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 3 from rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x (by decide : 0 < 4)) (by decide))]
private theorem bv32_ult_add_ofNat_eq {b : BitVec 32} {k : Nat} (hk : b.toNat + k < 2 ^ 32) :
    (!(b.ult (b + BitVec.ofNat 32 k))) = decide (k = 0) := by
  rw [BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr hk]
  cases k with
  | zero => rw [Nat.add_zero, decide_eq_false (Nat.lt_irrefl _)]; rfl
  | succ k =>
    rw [decide_eq_true (Nat.lt_add_of_pos_right (Nat.succ_pos k)),
        decide_eq_false (Nat.succ_ne_zero k)]; rfl
private theorem bv32_ult_add_pos {b : BitVec 32} {k : Nat} (hpos : 0 < k)
    (hk : b.toNat + k < 2 ^ 32) : b.ult (b + BitVec.ofNat 32 k) = true := by
  rw [BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr hk]
  exact decide_eq_true (Nat.lt_add_of_pos_right hpos)
private theorem nat_r123_of_lt4_ne0 {r : Nat} (h4 : r < 4) (h0 : r ≠ 0) :
    r = 1 ∨ r = 2 ∨ r = 3 := by
  cases r with
  | zero => exact absurd rfl h0
  | succ r => cases r with | zero => exact Or.inl rfl | succ r => cases r with
    | zero => exact Or.inr (Or.inl rfl) | succ r => cases r with
      | zero => exact Or.inr (Or.inr rfl)
      | succ r => exact absurd h4 (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le r) 4))
private theorem nat_head_mod4 (x : Nat) : (x + (4 - x % 4) % 4) % 4 = 0 := by
  rw [Nat.add_mod, Nat.mod_mod]; have h4 := Nat.mod_lt x (by decide : 0 < 4)
  cases hm : x % 4 with
  | zero => rfl
  | succ r => cases r with | zero => rfl | succ r => cases r with
    | zero => rfl | succ r => cases r with | zero => rfl | succ r =>
      rw [hm] at h4; exact absurd h4 (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le r) 4))
private theorem nat_4nW_sub_4 {nW : Nat} (h : 1 ≤ nW) : 4 * (nW - 1) + 4 = 4 * nW := by
  rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.mul_le_mul_left 4 h)]
private theorem nat_sub_sub_add_eq {nW r d : Nat} (hGe3 : 3 ≤ nW) (hR : r < 4) (hd : d ≤ 4) :
    4 - r + 4 * (nW - 2) + (4 - d) = 4 * nW - r - d := by
  have h4r : r ≤ 4 := Nat.le_of_lt hR
  have h1 : 4 * (nW - 2) + 8 = 4 * nW := by
    rw [Nat.mul_sub, show 4 * 2 = 8 from rfl,
        Nat.sub_add_cancel (Nat.le_trans (by decide : 8 ≤ 4 * 3) (Nat.mul_le_mul_left 4 hGe3))]
  have h2 : (4 - r) + 4 * (nW - 2) + 4 = 4 * nW - r := by
    rw [Nat.add_right_comm, ← Nat.sub_add_comm h4r,
        ← Nat.sub_add_comm (Nat.le_trans h4r (by decide : 4 ≤ 4 + 4)), Nat.add_comm (4 + 4), h1]
  rw [← Nat.add_sub_assoc hd, h2]

private theorem sep_rcomm (a b c : Mem 32 → Prop) : a ⋆ b ⋆ c = a ⋆ c ⋆ b := by
  rw [sep_assoc a b c, sep_comm b c, ← sep_assoc]
private theorem sep_r2 {p x a b : Mem 32 → Prop} : p ⋆ x ⋆ a ⋆ b = p ⋆ a ⋆ b ⋆ x := by
  rw [sep_rcomm p x a, sep_rcomm (p ⋆ a) x b]
private theorem sep_r3 {p x a b c : Mem 32 → Prop} : p ⋆ x ⋆ a ⋆ b ⋆ c = p ⋆ a ⋆ b ⋆ c ⋆ x := by
  rw [sep_r2 (p := p) (x := x) (a := a) (b := b), sep_rcomm (p ⋆ a ⋆ b) x c]
private theorem sep_r4 {p x a b c d : Mem 32 → Prop} :
    p ⋆ x ⋆ a ⋆ b ⋆ c ⋆ d = p ⋆ a ⋆ b ⋆ c ⋆ d ⋆ x := by
  rw [sep_r3 (p := p) (x := x) (a := a) (b := b) (c := c), sep_rcomm (p ⋆ a ⋆ b ⋆ c) x d]
private theorem sep_r5 {p x a b c d e : Mem 32 → Prop} :
    p ⋆ x ⋆ a ⋆ b ⋆ c ⋆ d ⋆ e = p ⋆ a ⋆ b ⋆ c ⋆ d ⋆ e ⋆ x := by
  rw [sep_r4 (p := p) (x := x) (a := a) (b := b) (c := c) (d := d),
      sep_rcomm (p ⋆ a ⋆ b ⋆ c ⋆ d) x e]
private theorem sep_diff_mod4_m0 {a b c d e f g h : Mem 32 → Prop} :
    (a ⋆ b ⋆ c) ⋆ d ⋆ (e ⋆ f ⋆ g) ⋆ h = b ⋆ e ⋆ (a ⋆ c ⋆ d ⋆ f ⋆ g ⋆ h) := by
  simp only [← sep_assoc]
  rw [sep_comm a b, ← sep_r3 (p := b) (x := e) (a := a) (b := c) (c := d)]
private theorem sep_diff_mod4_m1 {a b c d e f g h : Mem 32 → Prop} :
    b ⋆ e ⋆ (a ⋆ c ⋆ d ⋆ f ⋆ g ⋆ h) = d ⋆ f ⋆ (b ⋆ a ⋆ c ⋆ e ⋆ g ⋆ h) := by
  simp only [← sep_assoc]
  rw [sep_r2 (p := b) (x := e) (a := a) (b := c),
      sep_assoc (b ⋆ a ⋆ c ⋆ e) d f, sep_comm (b ⋆ a ⋆ c ⋆ e) (d ⋆ f)]
  simp only [← sep_assoc]
private theorem sep_diff_mod4_m3 {a b c d1 d2 e f g h : Mem 32 → Prop} :
    (d1 ⋆ d2) ⋆ f ⋆ (b ⋆ a ⋆ c ⋆ e ⋆ g ⋆ h) = a ⋆ d2 ⋆ g ⋆ (b ⋆ c ⋆ d1 ⋆ e ⋆ f ⋆ h) := by
  simp only [← sep_assoc]
  rw [sep_comm d1 d2, sep_r3 (p := d2) (x := d1) (a := f) (b := b) (c := a),
      sep_r2 (p := d2) (x := f) (a := b) (b := a),
      sep_rcomm d2 b a, sep_comm d2 a,
      sep_r4 (p := a ⋆ d2) (x := b) (a := f) (b := d1) (c := c) (d := e),
      ← sep_r5 (p := a ⋆ d2) (x := g) (a := f) (b := d1) (c := c) (d := e) (e := b),
      sep_r3 (p := a ⋆ d2 ⋆ g) (x := f) (a := d1) (b := c) (c := e),
      sep_rcomm (a ⋆ d2 ⋆ g) d1 c,
      ← sep_r4 (p := a ⋆ d2 ⋆ g) (x := b) (a := c) (b := d1) (c := e) (d := f)]
private theorem sep_diff_mod4_m4 {a b c d1 d2 e f g h : Mem 32 → Prop} :
    a ⋆ d2 ⋆ g ⋆ (b ⋆ c ⋆ d1 ⋆ e ⋆ f ⋆ h) = (a ⋆ b ⋆ c) ⋆ (d1 ⋆ d2) ⋆ (e ⋆ f ⋆ g) ⋆ h := by
  simp only [← sep_assoc]
  rw [sep_r5 (p := a ⋆ d2) (x := g) (a := b) (b := c) (c := d1) (d := e) (e := f),
      sep_r3 (p := a) (x := d2) (a := b) (b := c) (c := d1)]
private theorem sep_unaligned_split3 {sp a b c s fr : Mem 32 → Prop} :
    sp ⋆ (a ⋆ b ⋆ c) ⋆ s ⋆ fr = sp ⋆ b ⋆ s ⋆ (a ⋆ c ⋆ fr) := by
  simp only [← sep_assoc]
  rw [sep_rcomm sp a b, sep_r2 (p := sp ⋆ b) (x := a) (a := c) (b := s),
      sep_rcomm (sp ⋆ b) c s, sep_rcomm (sp ⋆ b ⋆ s) c a]
private theorem sep_unaligned_split2 {sp a b s fr : Mem 32 → Prop} :
    sp ⋆ (a ⋆ b) ⋆ s ⋆ fr = sp ⋆ b ⋆ s ⋆ (a ⋆ fr) := by
  simp only [← sep_assoc]; rw [sep_rcomm sp a b, sep_rcomm (sp ⋆ b) a s]
private theorem sep_unaligned_src3 {sp d a b c fr : Mem 32 → Prop} :
    sp ⋆ d ⋆ (a ⋆ b ⋆ c) ⋆ fr = sp ⋆ d ⋆ b ⋆ (a ⋆ c ⋆ fr) := by
  simp only [← sep_assoc]; rw [sep_rcomm (sp ⋆ d) a b]
private theorem sep_any_m4sp {sp d0 d1 d2 s0 s1 s2 fr : Mem 32 → Prop} :
    sp ⋆ ((d0 ⋆ d1 ⋆ d2) ⋆ (s0 ⋆ s1 ⋆ s2) ⋆ fr) = d0 ⋆ s0 ⋆ (sp ⋆ d1 ⋆ s1 ⋆ (d2 ⋆ s2 ⋆ fr)) := by
  simp only [← sep_assoc]
  rw [sep_comm sp d0, ← sep_r3 (p := d0) (x := s0) (a := sp) (b := d1) (c := d2),
      sep_r2 (p := d0 ⋆ s0 ⋆ sp ⋆ d1) (x := d2) (a := s1) (b := s2),
      sep_rcomm (d0 ⋆ s0 ⋆ sp ⋆ d1 ⋆ s1) s2 d2]
private theorem sep_any_to_tail {sp d1 s1 pH d2 s2 fr : Mem 32 → Prop} :
    sp ⋆ d1 ⋆ s1 ⋆ pH ⋆ (d2 ⋆ s2 ⋆ fr) = d2 ⋆ s2 ⋆ (sp ⋆ d1 ⋆ s1 ⋆ pH ⋆ fr) := by
  rw [← sep_assoc (sp ⋆ d1 ⋆ s1 ⋆ pH) (d2 ⋆ s2) fr, sep_comm (sp ⋆ d1 ⋆ s1 ⋆ pH) (d2 ⋆ s2),
      sep_assoc (d2 ⋆ s2) (sp ⋆ d1 ⋆ s1 ⋆ pH) fr]
private theorem sep_any_glue_out {sp d0 d1 d2 s0 s1 s2 fr : Mem 32 → Prop} :
    sp ⋆ d1 ⋆ s1 ⋆ (d0 ⋆ s0) ⋆ (d2 ⋆ s2 ⋆ fr) = sp ⋆ (d0 ⋆ d1 ⋆ d2) ⋆ (s0 ⋆ s1 ⋆ s2) ⋆ fr := by
  simp only [← sep_assoc]
  rw [← sep_r2 (p := sp) (x := d0) (a := d1) (b := s1),
      sep_rcomm (sp ⋆ d0 ⋆ d1) s1 s0,
      ← sep_r2 (p := sp ⋆ d0 ⋆ d1) (x := d2) (a := s0) (b := s1)]
private theorem sep_any_mh_to_w {d0 s0 sp d1 s1 rest : Mem 32 → Prop} :
    d0 ⋆ s0 ⋆ (sp ⋆ d1 ⋆ s1 ⋆ rest) = d1 ⋆ s1 ⋆ (sp ⋆ (d0 ⋆ s0) ⋆ rest) := by
  rw [sep_assoc sp d1 s1, sep_comm sp (d1 ⋆ s1), sep_assoc (d1 ⋆ s1) sp rest,
      sep_comm_l (d0 ⋆ s0) (d1 ⋆ s1) (sp ⋆ rest),
      sep_comm_l (d0 ⋆ s0) sp rest, ← sep_assoc sp (d0 ⋆ s0) rest]
private theorem sep_any_w_to_fin {d1 s1 sp pH rest : Mem 32 → Prop} :
    d1 ⋆ s1 ⋆ (sp ⋆ pH ⋆ rest) = sp ⋆ d1 ⋆ s1 ⋆ pH ⋆ rest := by
  simp only [← sep_assoc]; rw [sep_comm (d1 ⋆ s1) sp, ← sep_assoc sp d1 s1]
private theorem sep_any_mh_to_diff {d0 s0 sp d1 s1 rest : Mem 32 → Prop} :
    d0 ⋆ s0 ⋆ (sp ⋆ d1 ⋆ s1 ⋆ rest) = sp ⋆ d1 ⋆ s1 ⋆ ((d0 ⋆ s0) ⋆ rest) := by
  rw [sep_comm (d0 ⋆ s0) (sp ⋆ d1 ⋆ s1 ⋆ rest), sep_assoc (sp ⋆ d1 ⋆ s1) rest (d0 ⋆ s0),
      sep_comm rest (d0 ⋆ s0)]
private theorem sep_reg_pair_lh {a b c fr : Mem 32 → Prop} :
    a ⋆ (b ⋆ c) ⋆ fr = c ⋆ (a ⋆ b ⋆ fr) := by
  simp only [← sep_assoc]; rw [sep_rcomm a b c, sep_comm a c]
private theorem sep_reg_pair_sh {a b c fr : Mem 32 → Prop} :
    (a ⋆ b) ⋆ c ⋆ fr = b ⋆ (a ⋆ c ⋆ fr) := by
  simp only [← sep_assoc]; rw [sep_comm a b]
private theorem sep_reg_pair_sh2 {a b c fr : Mem 32 → Prop} :
    (a ⋆ b) ⋆ (c ⋆ fr) = b ⋆ (a ⋆ c ⋆ fr) := by
  simp only [← sep_assoc]; rw [sep_comm a b]
private theorem sep_reg_pair_w {a b c fr : Mem 32 → Prop} :
    b ⋆ (a ⋆ c ⋆ fr) = (a ⋆ b) ⋆ (c ⋆ fr) := sep_reg_pair_sh2.symm
private theorem sep_last_m0 {a b c fr : Mem 32 → Prop} : a ⋆ b ⋆ c ⋆ fr = a ⋆ (b ⋆ c ⋆ fr) := by
  rw [sep_assoc a b c, sep_assoc a (b ⋆ c) fr]
private theorem sep_last_m2 {a b c fr : Mem 32 → Prop} : a ⋆ (b ⋆ c ⋆ fr) = a ⋆ c ⋆ (b ⋆ fr) := by
  simp only [← sep_assoc]; rw [sep_rcomm a b c]
private theorem sep_last_m6 {a b c fr : Mem 32 → Prop} : a ⋆ c ⋆ (b ⋆ fr) = b ⋆ (a ⋆ c ⋆ fr) := by
  simp only [← sep_assoc]; rw [sep_rcomm a c b, sep_comm a b]
private theorem sep_last_out {a b c fr : Mem 32 → Prop} : b ⋆ (a ⋆ c ⋆ fr) = a ⋆ b ⋆ c ⋆ fr := by
  simp only [← sep_assoc]; rw [sep_comm b a]

private theorem cryptoMemV2_mk02_matches {r0 r2 : CryptoRegionV2} {fr : Mem 32 → Prop}
    {dmem : Mem 32} (h0 : r0.Valid) (h2 : r2.Valid) (hM : dmem =⋆ r0.asSep ⋆ r2.asSep ⋆ fr) :
    (CryptoMemV2.mk r0 .empty r2 .empty .empty .empty).Matches fr dmem := by
  refine ⟨h0, trivial, h2, trivial, trivial, trivial, ?_⟩
  have hE : CryptoRegionV2.empty.asSep = Std.ExtHashMap.emp := rfl
  dsimp only [CryptoMemV2.asSep]; rw [hE, sep_emp, sep_emp, sep_emp, sep_emp]; exact hM
private theorem cryptoMemV2_mk02_unmatch {r0 r2 : CryptoRegionV2} {fr : Mem 32 → Prop}
    {dmem : Mem 32} (h : (CryptoMemV2.mk r0 .empty r2 .empty .empty .empty).Matches fr dmem) :
    dmem =⋆ r0.asSep ⋆ r2.asSep ⋆ fr := by
  have h1 := h.2.2.2.2.2.2; have hE : CryptoRegionV2.empty.asSep = Std.ExtHashMap.emp := rfl
  dsimp only [CryptoMemV2.asSep] at h1; rw [hE, sep_emp, sep_emp, sep_emp, sep_emp] at h1; exact h1
private theorem sp_word2_zero_byte4 (b : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word b 1 (fun j => if j == 0 then 0#32 else w j)).asSep =
      (CryptoRegionV2.byte b 4 (fun _ => 0)).asSep := by
  rw [wordRegionV2_congr b 1 _ (fun _ => 0#32) (fun j hj => by rw [Nat.lt_one_iff.mp hj]; rfl),
      wordRegionV2_eq_byteRegionV2,
      byteRegionV2_congr b 4 (wordBytes (fun _ => 0#32)) (fun _ => 0)
        (fun i _ => wordBytes_zero_eq i)]
private theorem byte_to_eq_at2 (b : BitVec 32) (f : Nat → UInt8) :
    (CryptoRegionV2.byte b 2 f).asSep = Eq ([f 0, f 1].At b) := rfl
private theorem byte_split_1_2 (b : BitVec 32) (f : Nat → UInt8) :
    (CryptoRegionV2.byte b 3 f).asSep =
      (CryptoRegionV2.byte b 1 f).asSep ⋆ Eq ([f 1, f 2].At (b + 1#32)) := by
  rw [byteRegionV2_split_at b 1 2 f (by decide), byte_to_eq_at2]
private theorem word4_split_8_12 (sp : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word sp 4 w).asSep =
      (CryptoRegionV2.byte sp 8 (wordBytes w)).asSep ⋆
      (CryptoRegionV2.word (sp + 8#32) 1 (fun i => w (2 + i))).asSep ⋆
      (CryptoRegionV2.word (sp + 12#32) 1 (fun i => w (3 + i))).asSep := by
  rw [wordRegionV2_split_at sp 2 2 w (by decide),
      wordRegionV2_split_at (sp + BitVec.ofNat 32 (4 * 2)) 1 1 (fun i => w (2 + i)) (by decide),
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      show sp + 8#32 + BitVec.ofNat 32 (4 * 1) = sp + 12#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_eq_byteRegionV2 sp 2 w,
      show (fun i => w (2 + (1 + i))) = fun i => w (3 + i) from
        funext fun i => congrArg w (Nat.add_assoc 2 1 i).symm, ← sep_assoc]
private theorem word4_glue_8_12 (sp : BitVec 32) (b8 : Nat → UInt8) (w8 w12 : Nat → BitVec 32) :
    ∃ w' : Nat → BitVec 32, w' 3 = w12 0 ∧
      (CryptoRegionV2.byte sp 8 b8).asSep ⋆
      (CryptoRegionV2.word (sp + 8#32) 1 w8).asSep ⋆
      (CryptoRegionV2.word (sp + 12#32) 1 w12).asSep = (CryptoRegionV2.word sp 4 w').asSep := by
  let w' : Nat → BitVec 32 := fun i =>
    if i < 2 then leBytesToWord b8 i else if i = 2 then w8 0 else w12 0
  refine ⟨w', rfl, ?_⟩
  rw [wordRegionV2_split_at sp 2 2 w' (by decide),
      wordRegionV2_split_at (sp + BitVec.ofNat 32 (4 * 2)) 1 1 (fun i => w' (2 + i)) (by decide),
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      show sp + 8#32 + BitVec.ofNat 32 (4 * 1) = sp + 12#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr sp 2 w' (leBytesToWord b8) (fun i hi => by
        dsimp only [w']; simp only [hi, ↓reduceIte]),
      wordRegionV2_leBytesToWord_eq_byte sp 2 b8,
      wordRegionV2_congr (sp + 8#32) 1 (fun i => w' (2 + i)) w8 (fun i hi => by
        rw [Nat.lt_one_iff.mp hi]; rfl),
      wordRegionV2_congr (sp + 12#32) 1 (fun i => w' (2 + (1 + i))) w12 (fun i hi => by
        rw [Nat.lt_one_iff.mp hi]; rfl), ← sep_assoc]
private theorem u8_at2_to_byte4_hi (b : BitVec 32) (x0 x1 y0 y1 : UInt8) :
    Eq ([x0, x1].At b) ⋆ Eq ([y0, y1].At (b + 2#32)) =
      (CryptoRegionV2.word b 1 (fun _ => pack4 x0 x1 y0 y1)).asSep := by
  let f : Nat → UInt8 := fun j => match j with | 0 => x0 | 1 => x1 | 2 => y0 | _ => y1
  change Eq ([f 0, f 1].At b) ⋆ Eq ([f 2, f 3].At (b + 2#32)) = _
  rw [← byte4_split_2_2 b f, ← wordRegionV2_leBytesToWord_eq_byte b 1 f]
  exact wordRegionV2_congr b 1 (leBytesToWord f) (fun _ => pack4 x0 x1 y0 y1) fun j hj => by
    rw [Nat.lt_one_iff.mp hj]; exact leBytesToWord_eq_pack4 f 0

/-- Shared `u4hi → BLTU(3f84)` / `u4lo → BGEU(3f22)` exit of `gmc_diff_init`. -/
private theorem gmc_diff_init_u4 (env : MmioEnv 32) (isHi : Bool)
    {sp dst s0 : BitVec 32} {nW r rem : Nat} {wVal : BitVec 32} {fr : Mem 32 → Prop}
    {st : MmioState 32} (hGe3 : 3 ≤ nW) (hR : r = 1 ∨ r = 2 ∨ r = 3) (hSpAl : sp.toNat % 4 = 0)
    (hSpNW : sp.toNat + 16 < 2 ^ 32) (hDstNW : dst.toNat + 4 * nW < 2 ^ 32)
    (hPc : st.mach.pc = pc64 (if isHi then 0x60013f76#32 else 0x60013f14#32))
    (hSp : st.mach.data.regs.get .sp = sp) (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 r)
    (hA3 : st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW))
    (hA4 : st.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW))
    (hA7 : st.mach.data.regs.get .a7 = BitVec.ofNat 32 rem)
    (hT6 : st.mach.data.regs.get .t6 = dst) (hS0 : st.mach.data.regs.get .s0 = s0)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (sp + 8#32) 1 (fun _ => wVal)).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f26#32 ∧ st'.mach.data.regs.get .a2 = BitVec.ofNat 32 r ∧
      st'.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a6 = BitVec.ofNat 32 (8 * r) ∧
      st'.mach.data.regs.get .a7 = BitVec.ofNat 32 rem ∧ st'.mach.data.regs.get .t4 = wVal ∧
      st'.mach.data.regs.get .t5 = (s0 + BitVec.ofNat 32 (4 - r)) + (-4#32) ∧
      st'.mach.data.regs.get .t6 = dst ∧ st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (sp + 8#32) 1 (fun _ => wVal)).asSep ⋆ fr) := by
  have hT2 := chk_g_tr2; have hB2 := chk_g_br2
  have hSp8NW : sp.toNat + 8 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 8 ≤ 16) _) hSpNW
  have hSp8Al : (sp + 8#32).toNat % 4 = 0 := bv32_add_mod4_zero hSpAl rfl hSp8NW
  have hSp8V : (CryptoRegionV2.word (sp + 8#32) 1 (fun _ => wVal)).Valid :=
    ⟨hSp8Al, bv32_add_nw_le
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 8 + 4 ≤ 16) _) hSpNW)⟩
  have h4Lt : 4 < 4 * nW := Nat.lt_of_lt_of_le (by decide : 4 < 4 * 3) (Nat.mul_le_mul_left 4 hGe3)
  have hUltHi : (dst + 4#32).ult (dst + BitVec.ofNat 32 (4 * nW)) = true := by
    rw [BitVec.ult_eq_decide,
        bv32_add_ofNat_toNat_vr (k := 4)
          (Nat.lt_trans (Nat.add_lt_add_left h4Lt _) hDstNW),
        bv32_add_ofNat_toNat_vr hDstNW]
    exact decide_eq_true (Nat.add_lt_add_left h4Lt _)
  have hS0Sub : s0 - BitVec.ofNat 32 r = (s0 + BitVec.ofNat 32 (4 - r)) + (-4#32) := by
    rw [BitVec.add_assoc]; rcases hR with rfl | rfl | rfl <;>
      (rw [BitVec.sub_eq_add_neg]; exact congrArg (s0 + ·) (by decide))
  have hSh8 : BitVec.ofNat 32 r <<< 3 = BitVec.ofNat 32 (8 * r) := by
    rcases hR with rfl | rfl | rfl <;> decide
  let rf0 := st.mach.data.regs
  let m0 : CryptoMemV2 :=
    ⟨.word (sp + 8#32) 1 (fun _ => wVal), .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 (sp + 8#32) (-8#32))]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by dsimp only [RVal.eval]; rw [hSp, bv32_add_neg_zero], rfl⟩
  let snap1 : McSnap := { rfMcSnap rf0 with
    t4 := wVal, a6 := rf0.X12 <<< 3, a5 := rf0.X31 + 4#32, t5 := rf0.X8 - rf0.X12,
    sp := (sp + 8#32) + (-8#32) }
  have hFinish : ∀ (k1 : Nat) (s1 s2 : MmioState 32),
      Boot0Steps env k1 st s1 → Boot0Step env s1 s2 → s2.mach.pc = pc64 0x60013f26#32 →
      s2.mach.data.regs = s1.mach.data.regs → s2.mach.data.dmem = s1.mach.data.dmem →
      s1.mmioLog = st.mmioLog → s2.mmioLog = s1.mmioLog →
      m0.Matches fr s1.mach.data.dmem → rfMcSnap s1.mach.data.regs = snap1 →
      ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x60013f26#32 ∧ st'.mach.data.regs.get .a2 = BitVec.ofNat 32 r ∧
        st'.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW) ∧
        st'.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW) ∧
        st'.mach.data.regs.get .a6 = BitVec.ofNat 32 (8 * r) ∧
        st'.mach.data.regs.get .a7 = BitVec.ofNat 32 rem ∧ st'.mach.data.regs.get .t4 = wVal ∧
        st'.mach.data.regs.get .t5 = (s0 + BitVec.ofNat 32 (4 - r)) + (-4#32) ∧
        st'.mach.data.regs.get .t6 = dst ∧ st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
        st'.mach.data.regs.get .sp = sp ∧
        rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word (sp + 8#32) 1 (fun _ => wVal)).asSep ⋆ fr) := by
    intro k1 s1 s2 hB1 hS2 hP2 hR2 hD2 hL1 hL2 hM1 hSn1
    refine ⟨_, s2, hB1.trans (boot0Steps_one hS2), hL2.trans hL1, hP2,
      get_eq_of_rf hR2 ((mcA2 hSn1).trans hA2), get_eq_of_rf hR2 ((mcA3 hSn1).trans hA3),
      get_eq_of_rf hR2 ((mcA4 hSn1).trans hA4),
      by rw [hR2]; have h := mcA6 hSn1
         change s1.mach.data.regs.get .a6 = rf0.get .a2 <<< 3 at h; rw [h, hA2, hSh8],
      get_eq_of_rf hR2 ((mcA7 hSn1).trans hA7),
      get_eq_of_rf hR2 (mcT4 hSn1),
      by rw [hR2]; have h := mcT5 hSn1
         change s1.mach.data.regs.get .t5 = rf0.get .s0 - rf0.get .a2 at h
         rw [h, hS0, hA2]; exact hS0Sub,
      get_eq_of_rf hR2 ((mcT6 hSn1).trans hT6),
      get_eq_of_rf hR2 (mcRa hSn1),
      by rw [hR2]; have h := mcSp hSn1
         change s1.mach.data.regs.get .sp = (sp + 8#32) + (-8#32) at h; rw [h, bv32_add_neg_zero],
      cal_eq_of_rf hR2 (mcCal hSn1), hD2 ▸ (cryptoMemV2_mk1_unmatch hM1).2⟩
  cases isHi
  · simp only [Bool.false_eq_true, ↓reduceIte] at hPc
    obtain ⟨s1, hB1, hL1, hP1, hM1, hSn1⟩ :=
      symV2_mc_mem env tr_g_u4lo hT2.2.2.2.2.2.2.1 0x60013f22#32 snap1
        hPc hAg0 (cryptoMemV2_mk1_matches hSp8V hMem) rfl
    obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bgeu env hP1 hB2.2.2.1 (by decide)
    have hA5_1 : s1.mach.data.regs.get .a5 = dst + 4#32 := by
      have h := mcA5 hSn1; change s1.mach.data.regs.get .a5 = rf0.get .t6 + 4#32 at h; rw [h, hT6]
    have hGe : (!(s1.mach.data.regs.get .a5).ult (s1.mach.data.regs.get .a3)) = false := by
      rw [hA5_1, (mcA3 hSn1).trans hA3, hUltHi]; rfl
    simp only [hGe, Bool.false_eq_true, ↓reduceIte] at hP2
    exact hFinish _ s1 s2 hB1 hS2 hP2 hR2 hD2 hL1 hL2 hM1 hSn1
  · simp only [↓reduceIte] at hPc
    obtain ⟨s1, hB1, hL1, hP1, hM1, hSn1⟩ :=
      symV2_mc_mem env tr_g_u4hi hT2.2.2.2.2.2.1 0x60013f84#32 snap1
        hPc hAg0 (cryptoMemV2_mk1_matches hSp8V hMem) rfl
    obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bltu env hP1 hB2.2.2.2.2.1 (by decide)
    have hA5_1 : s1.mach.data.regs.get .a5 = dst + 4#32 := by
      have h := mcA5 hSn1; change s1.mach.data.regs.get .a5 = rf0.get .t6 + 4#32 at h; rw [h, hT6]
    simp only [hA5_1, (mcA3 hSn1).trans hA3, hUltHi, ↓reduceIte] at hP2
    exact hFinish _ s1 s2 hB1 hS2 hP2 hR2 hD2 hL1 hL2 hM1 hSn1

/-- Shared `LH(3f6c) + SH(3f72)` halfword-copy helper for `r ∈ {1, 2}` (`0x6001_3f68..3f76`). -/
private theorem gmc_diff_lh_sh (env : MmioEnv 32) {sp s0 : BitVec 32} {r : Nat}
    {o0 o1 b0 b1 : UInt8} {frLh frSh : Mem 32 → Prop} {st : MmioState 32}
    (hSpAl : sp.toNat % 4 = 0) (hSpNW : sp.toNat + 16 < 2 ^ 32)
    (hAddrAl : (s0 + BitVec.ofNat 32 (if r = 1 then 1 else 0)).toNat % 2 = 0)
    (hPc : st.mach.pc = pc64 0x60013f68#32) (hS0 : st.mach.data.regs.get .s0 = s0)
    (hA6 : st.mach.data.regs.get .a6 = BitVec.ofNat 32 (if r = 1 then 1 else 0))
    (hT0 : st.mach.data.regs.get .t0 = sp + BitVec.ofNat 32 (if r = 1 then 9 else 10))
    (hMemLh : st.mach.data.dmem =⋆
      Eq ([b0, b1].At (s0 + BitVec.ofNat 32 (if r = 1 then 1 else 0))) ⋆ frLh)
    (hMemSh : st.mach.data.dmem =⋆ Eq ([o0, o1].At (sp + 10#32)) ⋆ frSh) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f76#32 ∧ st'.mach.data.regs.get .a2 = st.mach.data.regs.get .a2 ∧
      st'.mach.data.regs.get .a3 = st.mach.data.regs.get .a3 ∧
      st'.mach.data.regs.get .a4 = st.mach.data.regs.get .a4 ∧
      st'.mach.data.regs.get .a7 = st.mach.data.regs.get .a7 ∧
      st'.mach.data.regs.get .t6 = st.mach.data.regs.get .t6 ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ Eq ([b0, b1].At (sp + 10#32)) ⋆ frSh) := by
  have hT2 := chk_g_tr2
  have hSp10Al : (sp + 10#32).toNat % 2 = 0 := by
    rw [bv32_add_ofNat_toNat_vr (k := 10)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 10 ≤ 16) _) hSpNW),
      Nat.add_mod, ← Nat.mod_mod_of_dvd sp.toNat (by decide : 2 ∣ 4), hSpAl]
  let rf0 := st.mach.data.regs
  obtain ⟨s1, hB1, hL1, hP1, hD1, hSn1⟩ :=
    symV2_mc_alu env tr_g_u3a hT2.2.2.2.1 0x60013f6c#32
      { rfMcSnap rf0 with a5 := rf0.X8 + rf0.X16 } hPc rfl
  have hA5_1 : s1.mach.data.regs.get .a5 = s0 + BitVec.ofNat 32 (if r = 1 then 1 else 0) := by
    have h := mcA5 hSn1; change s1.mach.data.regs.get .a5 = rf0.get .s0 + rf0.get .a6 at h
    rw [h, hS0, hA6]
  obtain ⟨s2, hS2, hL2, hP2, hD2, hR2⟩ :=
    boot0Step_lh_3f6c env (b0 := b0) (b1 := b1) (rest := frLh) hP1 hA5_1 hAddrAl (hD1 ▸ hMemLh)
  let rf2 := s2.mach.data.regs
  obtain ⟨s3, hB3, hL3, hP3, hD3, hSn3⟩ :=
    symV2_mc_alu env tr_g_u3b hT2.2.2.2.2.1 0x60013f72#32
      { rfMcSnap rf2 with a6 := rf2.X16 + rf2.X5 } hP2 rfl
  have hA6_3 : s3.mach.data.regs.get .a6 = sp + 10#32 := by
    have h := mcA6 hSn3; change s3.mach.data.regs.get .a6 = rf2.get .a6 + rf2.get .t0 at h
    rw [h]; dsimp only [rf2]; rw [hR2, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), (mcA6 hSn1).trans hA6, (mcT0 hSn1).trans hT0]
    by_cases hr1 : r = 1 <;> simp only [hr1, ↓reduceIte]
    · rw [BitVec.add_comm 1#32, BitVec.add_assoc]; rfl
    · rw [BitVec.zero_add]
  have hA5_3 : s3.mach.data.regs.get .a5 = (BitVec.ofInt 16 (Int.ofBytes [b0,
    b1])).signExtend 32 := by
    have h := mcA5 hSn3; change s3.mach.data.regs.get .a5 = rf2.get .a5 at h
    rw [h]; dsimp only [rf2]; rw [hR2, RegFile.get_set_same _ (by decide)]
  obtain ⟨s4, hS4, hL4, hP4, hR4, hM4⟩ :=
    boot0Step_sh_3f72 env (addr := sp + 10#32) (o0 := o0) (o1 := o1) (rest := frSh)
      hP3 hA6_3 hA5_3 hSp10Al (hD3 ▸ hD2 ▸ hD1 ▸ hMemSh)
  rw [toBytes2_signExt_ofBytes] at hM4
  have hCal2 : rfCalleeRegs rf2 = rfCalleeRegs rf0 := by
    dsimp only [rf2]; rw [hR2]; exact (show rfCalleeRegs (s1.mach.data.regs.set .a5 _) =
      rfCalleeRegs s1.mach.data.regs from rfl).trans (mcCal hSn1)
  have hS2Ne : ∀ {reg : Reg}, reg ≠ .a5 → s2.mach.data.regs.get reg = s1.mach.data.regs.get reg :=
    fun hne => by rw [hR2]; exact RegFile.get_set_of_ne _ hne.symm _
  refine ⟨_, s4, ((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4),
    hL4.trans (hL3.trans (hL2.trans hL1)), hP4,
    get_eq_of_rf hR4 ((mcA2 hSn3).trans ((hS2Ne (by decide)).trans (mcA2 hSn1))),
    get_eq_of_rf hR4 ((mcA3 hSn3).trans ((hS2Ne (by decide)).trans (mcA3 hSn1))),
    get_eq_of_rf hR4 ((mcA4 hSn3).trans ((hS2Ne (by decide)).trans (mcA4 hSn1))),
    get_eq_of_rf hR4 ((mcA7 hSn3).trans ((hS2Ne (by decide)).trans (mcA7 hSn1))),
    get_eq_of_rf hR4 ((mcT6 hSn3).trans ((hS2Ne (by decide)).trans (mcT6 hSn1))),
    get_eq_of_rf hR4 ((mcRa hSn3).trans ((hS2Ne (by decide)).trans (mcRa hSn1))),
    get_eq_of_rf hR4 ((mcSp hSn3).trans ((hS2Ne (by decide)).trans (mcSp hSn1))),
    cal_eq_of_rf hR4 ((mcCal hSn3).trans hCal2), hM4⟩

/-- Phase 2B-1: `diff-mod4` (`r ∈ {1, 2, 3}`) initial word assembly (`0x6001_3ef4..3f26`). -/
private theorem gmc_diff_init (env : MmioEnv 32) {sp dst s0 : BitVec 32} {nW r rem : Nat}
    {w8 : Nat → BitVec 32} {srcB' : Nat → UInt8} {fr : Mem 32 → Prop} {st : MmioState 32}
    (hGe3 : 3 ≤ nW) (hR : r = 1 ∨ r = 2 ∨ r = 3) (hRem : 4 * nW ≤ rem)
    (hSpAl : sp.toNat % 4 = 0) (hSpNW : sp.toNat + 16 < 2 ^ 32)
    (hDstNW : dst.toNat + 4 * nW < 2 ^ 32) (hSrcNW : s0.toNat + rem < 2 ^ 32)
    (hS0Mod : s0.toNat % 4 = r) (hPc : st.mach.pc = pc64 0x60013ef4#32)
    (hSp : st.mach.data.regs.get .sp = sp) (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 r)
    (hA3 : st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW))
    (hA4 : st.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW))
    (hA7 : st.mach.data.regs.get .a7 = BitVec.ofNat 32 rem)
    (hT6 : st.mach.data.regs.get .t6 = dst) (hS0 : st.mach.data.regs.get .s0 = s0)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (sp + 8#32) 1 w8).asSep ⋆
      (CryptoRegionV2.byte s0 (4 - r) srcB').asSep ⋆ fr) :
    let initT4 : BitVec 32 :=
      if r = 1 then pack4 0 (srcB' 0) (srcB' 1) (srcB' 2)
      else if r = 2 then pack4 0 0 (srcB' 0) (srcB' 1) else pack4 0 0 0 (srcB' 0)
    ∃ k st' w8', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f26#32 ∧ st'.mach.data.regs.get .a2 = BitVec.ofNat 32 r ∧
      st'.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a6 = BitVec.ofNat 32 (8 * r) ∧
      st'.mach.data.regs.get .a7 = BitVec.ofNat 32 rem ∧ st'.mach.data.regs.get .t4 = initT4 ∧
      st'.mach.data.regs.get .t5 = (s0 + BitVec.ofNat 32 (4 - r)) + (-4#32) ∧
      st'.mach.data.regs.get .t6 = dst ∧ st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (sp + 8#32) 1 w8').asSep ⋆
        (CryptoRegionV2.byte s0 (4 - r) srcB').asSep ⋆ fr) := by
  intro initT4
  have hT2 := chk_g_tr2; have hB2 := chk_g_br2
  have hSp8NW : sp.toNat + 8 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 8 ≤ 16) _) hSpNW
  have hSp8Al : (sp + 8#32).toNat % 4 = 0 := bv32_add_mod4_zero hSpAl rfl hSp8NW
  have hSp8Le : (sp + 8#32).toNat + 4 ≤ 2 ^ 32 :=
    bv32_add_nw_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 8 + 4 ≤ 16) _) hSpNW)
  have hSp8V : (CryptoRegionV2.word (sp + 8#32) 1 w8).Valid := ⟨hSp8Al, hSp8Le⟩
  have h12LeRem : 12 ≤ rem := Nat.le_trans (Nat.mul_le_mul_left 4 hGe3) hRem
  have hSp8Add2 : (sp + 8#32) + 2#32 = sp + 10#32 := by rw [BitVec.add_assoc]; rfl
  let rf0 := st.mach.data.regs
  let m0 : CryptoMemV2 := ⟨.word (sp + 8#32) 1 w8, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 (sp + 8#32) (-8#32)), (.a2, .val (BitVec.ofNat 32 r))]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨Reg.noConfusion, by dsimp only [RVal.eval]; rw [hSp, bv32_add_neg_zero], rfl⟩
    · exact ⟨Reg.noConfusion, hA2, trivial⟩
  let w8z : Nat → BitVec 32 := fun j => if j == 0 then 0#32 else w8 j
  let m1 : CryptoMemV2 := ⟨.word (sp + 8#32) 1 w8z, .empty, .empty, .empty, .empty, .empty⟩
  let fr0 := (CryptoRegionV2.byte s0 (4 - r) srcB').asSep ⋆ fr
  obtain ⟨s1, hB1, hL1, hP1, hM1, hSn1⟩ :=
    symV2_mc_mem env tr_g_u01 hT2.1 (m1 := m1) (frame := fr0) 0x60013f0a#32
      { rfMcSnap rf0 with
        a2 := BitVec.ofNat 32 r, a5 := 4#32, a6 := 0#32,
        t2 := 4#32 - BitVec.ofNat 32 r,
        t0 := ((sp + 8#32) + ((-8#32) + 8#32)) ||| BitVec.ofNat 32 r,
        t1 := (4#32 - BitVec.ofNat 32 r) &&& 1#32, sp := (sp + 8#32) + (-8#32) }
      hPc hAg0 (cryptoMemV2_mk1_matches hSp8V (by rw [sep_assoc] at hMem; exact hMem)) rfl
  have hM1b : s1.mach.data.dmem =⋆
      (CryptoRegionV2.byte (sp + 8#32) 4 (fun _ => 0)).asSep ⋆ fr0 := by
    have hU := (cryptoMemV2_mk1_unmatch hM1).2
    rw [sp_word2_zero_byte4 (sp + 8#32) w8] at hU; exact hU
  have hT0_1 : s1.mach.data.regs.get .t0 = (sp + 8#32) + BitVec.ofNat 32 r := by
    have h := mcT0 hSn1
    change s1.mach.data.regs.get .t0 = ((sp + 8#32) + ((-8#32) + 8#32)) ||| BitVec.ofNat 32 r at h
    rw [h, show (-8#32 : BitVec 32) + 8#32 = 0#32 by decide, BitVec.add_zero]
    exact aligned4_or_lt4 hSp8Al (by
      rw [BitVec.toNat_ofNat]
      rcases hR with rfl | rfl | rfl <;> decide)
  have hSp1 : s1.mach.data.regs.get .sp = sp := by
    have h := mcSp hSn1; change s1.mach.data.regs.get .sp = (sp + 8#32) + (-8#32) at h
    rw [h, bv32_add_neg_zero]
  obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bne env hP1 hB2.1 (by decide)
  rcases hR with rfl | rfl | rfl
  · -- `r = 1`
    have hBr2 : (s1.mach.data.regs.get .t1 != s1.mach.data.regs.get .x0) = true := by
      rw [mcT1 hSn1]; rfl
    simp only [hBr2, ↓reduceIte] at hP2
    let b8_1 : Nat → UInt8 := fun j =>
      if j == 1 then UInt8.ofBitVec ((srcB' 0).toBitVec.zeroExtend 32 |>.setWidth 8) else 0
    let m2 : CryptoMemV2 :=
      ⟨.byte (sp + 8#32) 4 (fun _ => 0), .empty, .byte s0 3 srcB', .empty, .empty, .empty⟩
    let rf2 := s2.mach.data.regs
    let r2 := mkCryptoRegsV2 rf2
      [(.s0, .ptr 2 s0 0#32), (.t0, .ptr 0 (sp + 8#32) 1#32), (.t2, .val 3#32)]
    have hAg2 : r2.agrees m2 rf2 := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 ((congrArg CalleeRegs.s0 (mcCal hSn1)).trans
          (hS0.trans (BitVec.add_zero _).symm)), rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 hT0_1, rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 (mcT2 hSn1), trivial⟩
    let m3 : CryptoMemV2 :=
      ⟨.byte (sp + 8#32) 4 b8_1, .empty, .byte s0 3 srcB', .empty, .empty, .empty⟩
    have hS03Lt : s0.toNat + 3 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (by decide : 3 ≤ 12) h12LeRem) _) hSrcNW
    have hM2 : m2.Matches fr s2.mach.data.dmem :=
      cryptoMemV2_mk02_matches hSp8Le (Nat.le_of_lt hS03Lt)
        (by rw [hD2]; dsimp only [fr0] at hM1b; rw [← sep_assoc] at hM1b; exact hM1b)
    obtain ⟨s3, hB3, hL3, hP3, hM3, hSn3⟩ :=
      symV2_mc_mem env tr_g_u2 hT2.2.2.1 (m1 := m3) 0x60013f66#32
        { rfMcSnap rf2 with
          a5 := 2#32, a6 := 1#32, t0 := (sp + 8#32) + 1#32, t2 := 3#32,
          cal := { rfCalleeRegs rf2 with s0 := s0 + 0#32 } }
        hP2 hAg2 hM2 rfl
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_beq env hP3 hB2.2.2.2.1 (by decide)
    have hBr4 : (s3.mach.data.regs.get .a5 == s3.mach.data.regs.get .x0) = false := by
      rw [mcA5 hSn3]; rfl
    simp only [hBr4, Bool.false_eq_true, ↓reduceIte] at hP4
    have hM4s : s4.mach.data.dmem =⋆
        (CryptoRegionV2.byte (sp + 8#32) 4 b8_1).asSep ⋆ (CryptoRegionV2.byte s0 3 srcB').asSep ⋆
          fr :=
      hD4 ▸ cryptoMemV2_mk02_unmatch hM3
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      cal_eq_of_rf hR4 ((mcCal hSn3).trans (by
        dsimp only [rf2]; rw [hR2, mcCal hSn1, BitVec.add_zero, ← hS0]; rfl))
    let frLh := (CryptoRegionV2.byte (sp + 8#32) 4 b8_1).asSep ⋆
      (CryptoRegionV2.byte s0 1 srcB').asSep ⋆ fr
    let frSh := Eq ([b8_1 0, b8_1 1].At (sp + 8#32)) ⋆ (CryptoRegionV2.byte s0 3 srcB').asSep ⋆ fr
    have hS01Al : (s0 + BitVec.ofNat 32 (if (1 : Nat) = 1 then 1 else 0)).toNat % 2 = 0 := by
      change (s0 + 1#32).toNat % 2 = 0
      rw [bv32_add_ofNat_toNat_vr (k := 1)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hS03Lt),
        Nat.add_mod, ← Nat.mod_mod_of_dvd s0.toNat (by decide : 2 ∣ 4), hS0Mod]
    obtain ⟨k5, s5, hB5, hL5, hP5, hA2_5, hA3_5, hA4_5, hA7_5, hT6_5, hR5, hSp5, hC5, hM5⟩ :=
      gmc_diff_lh_sh env (sp := sp) (s0 := s0) (r := 1) (o0 := b8_1 2) (o1 := b8_1 3)
        (b0 := srcB' 1) (b1 := srcB' 2) (frLh := frLh) (frSh := frSh) hSpAl hSpNW hS01Al hP4
        ((congrArg CalleeRegs.s0 hCal4).trans hS0) (get_eq_of_rf hR4 (mcA6 hSn3))
        (by rw [hR4, mcT0 hSn3, BitVec.add_assoc]; rfl)
        (by rw [byte_split_1_2 s0 srcB', sep_reg_pair_lh] at hM4s; exact hM4s)
        (by rw [byte4_split_2_2 (sp + 8#32) b8_1, hSp8Add2, sep_reg_pair_sh] at hM4s; exact hM4s)
    have hM5w : s5.mach.data.dmem =⋆
        (CryptoRegionV2.word (sp + 8#32) 1 (fun _ => pack4 0 (srcB' 0) (srcB' 1) (srcB' 2))).asSep ⋆
        fr0 := by
      have hb0 : b8_1 0 = 0 := rfl; have hb1 : b8_1 1 = srcB' 0 := u8_zext_trunc_id_vr (srcB' 0)
      rw [← hSp8Add2] at hM5
      rw [← u8_at2_to_byte4_hi (sp + 8#32) 0 (srcB' 0) (srcB' 1) (srcB' 2)]
      dsimp only [frSh, fr0] at hM5 ⊢; rw [hb0, hb1, sep_reg_pair_w] at hM5; exact hM5
    obtain ⟨k6, s6, hB6, hL6, hP6, hA2_6, hA3_6, hA4_6, hA6_6, hA7_6, hT4_6, hT5_6, hT6_6,
      hR6, hSp6, hC6, hM6⟩ :=
      gmc_diff_init_u4 env true (sp := sp) (dst := dst) (s0 := s0) (nW := nW) (r := 1) (rem := rem)
        (wVal := pack4 0 (srcB' 0) (srcB' 1) (srcB' 2)) (fr := fr0) hGe3 (Or.inl rfl) hSpAl hSpNW
        hDstNW hP5 (hSp5.trans (rf_t hR4 ((mcSp hSn3).trans (rf_t hR2 hSp1))))
        (hA2_5.trans (rf_t hR4 ((mcA2 hSn3).trans (rf_t hR2 (mcA2 hSn1)))))
        (hA3_5.trans (rf_t hR4 ((mcA3 hSn3).trans (rf_t hR2 ((mcA3 hSn1).trans hA3)))))
        (hA4_5.trans (rf_t hR4 ((mcA4 hSn3).trans (rf_t hR2 ((mcA4 hSn1).trans hA4)))))
        (hA7_5.trans (rf_t hR4 ((mcA7 hSn3).trans (rf_t hR2 ((mcA7 hSn1).trans hA7)))))
        (hT6_5.trans (rf_t hR4 ((mcT6 hSn3).trans (rf_t hR2 ((mcT6 hSn1).trans hT6)))))
        (congrArg CalleeRegs.s0 (hC5.trans hCal4) |>.trans hS0) hM5w
    have hB14 := ((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)
    exact ⟨_, s6, fun _ => pack4 0 (srcB' 0) (srcB' 1) (srcB' 2), (hB14.trans hB5).trans hB6,
      hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1)))), hP6, hA2_6, hA3_6, hA4_6,
      hA6_6, hA7_6, hT4_6, hT5_6, hT6_6,
      hR6.trans (hR5.trans (rf_t hR4 ((mcRa hSn3).trans (rf_t hR2 (mcRa hSn1))))),
      hSp6, hC6.trans (hC5.trans hCal4),
      (by dsimp only [fr0] at hM6; rw [← sep_assoc] at hM6; exact hM6)⟩
  · -- `r = 2`
    have hBr2 : (s1.mach.data.regs.get .t1 != s1.mach.data.regs.get .x0) = false := by
      rw [mcT1 hSn1]; rfl
    simp only [hBr2, Bool.false_eq_true, ↓reduceIte] at hP2
    let rf2 := s2.mach.data.regs
    obtain ⟨s3, hB3, hL3, hP3, hD3, hSn3⟩ :=
      symV2_mc_alu env tr_g_u0e hT2.2.1 0x60013f12#32
        { rfMcSnap rf2 with a5 := rf2.X7 &&& 2#32 } hP2 rfl
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bne env hP3 hB2.2.1 (by decide)
    have hBr4 : (s3.mach.data.regs.get .a5 != s3.mach.data.regs.get .x0) = true := by
      have h := mcA5 hSn3; change s3.mach.data.regs.get .a5 = rf2.get .t2 &&& 2#32 at h
      have hT2 : s1.mach.data.regs.get .t2 = 4#32 - 2#32 := mcT2 hSn1
      rw [h]; dsimp only [rf2]; rw [hR2, hT2, show s3.mach.data.regs.get .x0 = 0#32 from rfl]
      decide
    simp only [hBr4, ↓reduceIte] at hP4
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      cal_eq_of_rf hR4 ((mcCal hSn3).trans (cal_eq_of_rf hR2 (mcCal hSn1)))
    have hM4b : s4.mach.data.dmem =⋆
        (CryptoRegionV2.byte (sp + 8#32) 4 (fun _ => 0)).asSep ⋆ fr0 := hD4 ▸ hD3 ▸ hD2 ▸ hM1b
    let frLh := (CryptoRegionV2.byte (sp + 8#32) 4 (fun _ => 0)).asSep ⋆ fr
    let frSh := Eq ([(0 : UInt8), 0].At (sp + 8#32)) ⋆ (CryptoRegionV2.byte s0 2 srcB').asSep ⋆ fr
    have hS02Al : (s0 + BitVec.ofNat 32 (if (2 : Nat) = 1 then 1 else 0)).toNat % 2 = 0 := by
      change (s0 + 0#32).toNat % 2 = 0
      rw [BitVec.add_zero, ← Nat.mod_mod_of_dvd s0.toNat (by decide : 2 ∣ 4), hS0Mod]
    obtain ⟨k5, s5, hB5, hL5, hP5, hA2_5, hA3_5, hA4_5, hA7_5, hT6_5, hR5, hSp5, hC5, hM5⟩ :=
      gmc_diff_lh_sh env (sp := sp) (s0 := s0) (r := 2) (o0 := 0) (o1 := 0)
        (b0 := srcB' 0) (b1 := srcB' 1) (frLh := frLh) (frSh := frSh) hSpAl hSpNW hS02Al hP4
        ((congrArg CalleeRegs.s0 hCal4).trans hS0)
        (get_eq_of_rf hR4 ((mcA6 hSn3).trans (get_eq_of_rf hR2 (mcA6 hSn1))))
        (by
          rw [get_eq_of_rf hR4 ((mcT0 hSn3).trans (get_eq_of_rf hR2 hT0_1)), BitVec.add_assoc]
          rfl)
        (by dsimp only [fr0, frLh] at hM4b ⊢
            rw [byte_to_eq_at2 s0 srcB', sep_comm_l] at hM4b
            change s4.mach.data.dmem =⋆ Eq ([srcB' 0, srcB' 1].At (s0 + 0#32)) ⋆ _
            rw [BitVec.add_zero]; exact hM4b)
        (by rw [byte4_split_2_2 (sp + 8#32) (fun _ => 0), hSp8Add2] at hM4b
            dsimp only [fr0, frSh] at hM4b ⊢; rw [sep_reg_pair_sh2] at hM4b; exact hM4b)
    have hM5w : s5.mach.data.dmem =⋆
        (CryptoRegionV2.word (sp + 8#32) 1 (fun _ => pack4 0 0 (srcB' 0) (srcB' 1))).asSep ⋆
          fr0 := by
      rw [← hSp8Add2] at hM5
      rw [← u8_at2_to_byte4_hi (sp + 8#32) 0 0 (srcB' 0) (srcB' 1)]
      dsimp only [fr0, frSh] at hM5 ⊢; rw [sep_reg_pair_w] at hM5; exact hM5
    obtain ⟨k6, s6, hB6, hL6, hP6, hA2_6, hA3_6, hA4_6, hA6_6, hA7_6, hT4_6, hT5_6, hT6_6,
      hR6, hSp6, hC6, hM6⟩ :=
      gmc_diff_init_u4 env true (sp := sp) (dst := dst) (s0 := s0) (nW := nW) (r := 2) (rem := rem)
        (wVal := pack4 0 0 (srcB' 0) (srcB' 1)) (fr := fr0) hGe3 (Or.inr (Or.inl rfl)) hSpAl hSpNW
        hDstNW hP5 (hSp5.trans (rf_t hR4 ((mcSp hSn3).trans (rf_t hR2 hSp1))))
        (hA2_5.trans (rf_t hR4 ((mcA2 hSn3).trans (rf_t hR2 (mcA2 hSn1)))))
        (hA3_5.trans (rf_t hR4 ((mcA3 hSn3).trans (rf_t hR2 ((mcA3 hSn1).trans hA3)))))
        (hA4_5.trans (rf_t hR4 ((mcA4 hSn3).trans (rf_t hR2 ((mcA4 hSn1).trans hA4)))))
        (hA7_5.trans (rf_t hR4 ((mcA7 hSn3).trans (rf_t hR2 ((mcA7 hSn1).trans hA7)))))
        (hT6_5.trans (rf_t hR4 ((mcT6 hSn3).trans (rf_t hR2 ((mcT6 hSn1).trans hT6)))))
        (congrArg CalleeRegs.s0 (hC5.trans hCal4) |>.trans hS0) hM5w
    have hB14 := ((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)
    exact ⟨_, s6, fun _ => pack4 0 0 (srcB' 0) (srcB' 1), (hB14.trans hB5).trans hB6,
      hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1)))), hP6, hA2_6, hA3_6, hA4_6,
      hA6_6, hA7_6, hT4_6, hT5_6, hT6_6,
      hR6.trans (hR5.trans (rf_t hR4 ((mcRa hSn3).trans (rf_t hR2 (mcRa hSn1))))),
      hSp6, hC6.trans (hC5.trans hCal4),
      (by dsimp only [fr0] at hM6; rw [← sep_assoc] at hM6; exact hM6)⟩
  · -- `r = 3`
    have hBr2 : (s1.mach.data.regs.get .t1 != s1.mach.data.regs.get .x0) = true := by
      rw [mcT1 hSn1]; rfl
    simp only [hBr2, ↓reduceIte] at hP2
    let b8_3 : Nat → UInt8 := fun j =>
      if j == 3 then UInt8.ofBitVec ((srcB' 0).toBitVec.zeroExtend 32 |>.setWidth 8) else 0
    let m2 : CryptoMemV2 :=
      ⟨.byte (sp + 8#32) 4 (fun _ => 0), .empty, .byte s0 1 srcB', .empty, .empty, .empty⟩
    let rf2 := s2.mach.data.regs
    let r2 := mkCryptoRegsV2 rf2
      [(.s0, .ptr 2 s0 0#32), (.t0, .ptr 0 (sp + 8#32) 3#32), (.t2, .val 1#32)]
    have hAg2 : r2.agrees m2 rf2 := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 ((congrArg CalleeRegs.s0 (mcCal hSn1)).trans
          (hS0.trans (BitVec.add_zero _).symm)), rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 hT0_1, rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 (mcT2 hSn1), trivial⟩
    let m3 : CryptoMemV2 :=
      ⟨.byte (sp + 8#32) 4 b8_3, .empty, .byte s0 1 srcB', .empty, .empty, .empty⟩
    have hS01Le : s0.toNat + 1 ≤ 2 ^ 32 :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 12) h12LeRem) _) hSrcNW)
    have hM2 : m2.Matches fr s2.mach.data.dmem :=
      cryptoMemV2_mk02_matches hSp8Le hS01Le
        (by rw [hD2]; dsimp only [fr0] at hM1b; rw [← sep_assoc] at hM1b; exact hM1b)
    obtain ⟨s3, hB3, hL3, hP3, hM3, hSn3⟩ :=
      symV2_mc_mem env tr_g_u2 hT2.2.2.1 (m1 := m3) 0x60013f66#32
        { rfMcSnap rf2 with
          a5 := 0#32, a6 := 1#32, t0 := (sp + 8#32) + 3#32, t2 := 1#32,
          cal := { rfCalleeRegs rf2 with s0 := s0 + 0#32 } }
        hP2 hAg2 hM2 rfl
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_beq env hP3 hB2.2.2.2.1 (by decide)
    have hBr4 : (s3.mach.data.regs.get .a5 == s3.mach.data.regs.get .x0) = true := by
      rw [mcA5 hSn3]; rfl
    simp only [hBr4, ↓reduceIte] at hP4
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      cal_eq_of_rf hR4 ((mcCal hSn3).trans (by
        dsimp only [rf2]; rw [hR2, mcCal hSn1, BitVec.add_zero, ← hS0]; rfl))
    have hM4w : s4.mach.data.dmem =⋆
        (CryptoRegionV2.word (sp + 8#32) 1 (fun _ => pack4 0 0 0 (srcB' 0))).asSep ⋆ fr0 := by
      have h := cryptoMemV2_mk02_unmatch hM3
      have hEqW : (CryptoRegionV2.byte (sp + 8#32) 4 b8_3).asSep =
          (CryptoRegionV2.word (sp + 8#32) 1 (fun _ => pack4 0 0 0 (srcB' 0))).asSep := by
        rw [← wordRegionV2_leBytesToWord_eq_byte (sp + 8#32) 1 b8_3]
        apply wordRegionV2_congr; intro j hj
        rw [Nat.lt_one_iff.mp hj, leBytesToWord_eq_pack4]
        change pack4 0 0 0 (b8_3 3) = pack4 0 0 0 (srcB' 0)
        rw [show b8_3 3 = srcB' 0 from u8_zext_trunc_id_vr (srcB' 0)]
      rw [hEqW, sep_assoc] at h; rw [hD4]; exact h
    obtain ⟨k5, s5, hB5, hL5, hP5, hA2_5, hA3_5, hA4_5, hA6_5, hA7_5, hT4_5, hT5_5, hT6_5,
      hR5, hSp5, hC5, hM5⟩ :=
      gmc_diff_init_u4 env false (sp := sp) (dst := dst) (s0 := s0) (nW := nW) (r := 3) (rem := rem)
        (wVal := pack4 0 0 0 (srcB' 0)) (fr := fr0) hGe3 (Or.inr (Or.inr rfl)) hSpAl hSpNW
        hDstNW hP4
        (get_eq_of_rf hR4 ((mcSp hSn3).trans (get_eq_of_rf hR2 hSp1)))
        (get_eq_of_rf hR4 ((mcA2 hSn3).trans (get_eq_of_rf hR2 (mcA2 hSn1))))
        (get_eq_of_rf hR4 ((mcA3 hSn3).trans (get_eq_of_rf hR2 ((mcA3 hSn1).trans hA3))))
        (get_eq_of_rf hR4 ((mcA4 hSn3).trans (get_eq_of_rf hR2 ((mcA4 hSn1).trans hA4))))
        (get_eq_of_rf hR4 ((mcA7 hSn3).trans (get_eq_of_rf hR2 ((mcA7 hSn1).trans hA7))))
        (get_eq_of_rf hR4 ((mcT6 hSn3).trans (get_eq_of_rf hR2 ((mcT6 hSn1).trans hT6))))
        ((congrArg CalleeRegs.s0 hCal4).trans hS0) hM4w
    exact ⟨_, s5, fun _ => pack4 0 0 0 (srcB' 0),
      (((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)).trans hB5,
      hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1))), hP5, hA2_5, hA3_5, hA4_5, hA6_5, hA7_5,
      hT4_5, hT5_5, hT6_5,
      hR5.trans (get_eq_of_rf hR4 ((mcRa hSn3).trans (get_eq_of_rf hR2 (mcRa hSn1)))),
      hSp5, hC5.trans hCal4,
      (by dsimp only [fr0] at hM5; rw [← sep_assoc] at hM5; exact hM5)⟩

/-! ## 3. Phase 2B-3: `diff-mod4` Final Word Assembly (`0x6001_3f56..0x6001_3ffe`) -/

/-- Shared `SW a1, 0(t1) + tr_g_f2c` tail (`0x6001_3fee..0x6001_3ffe`). -/
private theorem gmc_diff_last_sw (env : MmioEnv 32) {dst s0 : BitVec 32} {nW rem : Nat}
    {dstLast : Nat → BitVec 32} {wFinal : BitVec 32} {fr : Mem 32 → Prop} {st : MmioState 32}
    (hGe3 : 3 ≤ nW) (_hRem : 4 * nW ≤ rem) (hRemLt : rem < 2 ^ 32) (hDstAl : dst.toNat % 4 = 0)
    (hDstNW : dst.toNat + 4 * nW < 2 ^ 32) (hPc : st.mach.pc = pc64 0x60013fee#32)
    (hA1 : st.mach.data.regs.get .a1 = wFinal)
    (hA3 : st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW))
    (hA4 : st.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW))
    (hA7 : st.mach.data.regs.get .a7 = BitVec.ofNat 32 rem)
    (hT1 : st.mach.data.regs.get .t1 = dst + BitVec.ofNat 32 (4 * (nW - 1)))
    (hS0 : st.mach.data.regs.get .s0 = s0)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (dst + BitVec.ofNat 32 (4 * (nW - 1))) 1 dstLast).asSep ⋆ fr) :
    let tail := rem % 4
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013ffe#32 ∧
      st'.mach.data.regs.get .a1 = s0 + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a2 = BitVec.ofNat 32 tail ∧
      st'.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a4 = (dst + BitVec.ofNat 32 (4 * nW)) + BitVec.ofNat 32 tail ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word (dst + BitVec.ofNat 32 (4 * (nW - 1))) 1
          (fun _ => wFinal)).asSep ⋆ fr) := by
  intro tail; have hT3 := chk_g_tr3
  let pLast := dst + BitVec.ofNat 32 (4 * (nW - 1))
  have h4nWSub : 4 * (nW - 1) + 4 = 4 * nW := nat_4nW_sub_4 (Nat.le_trans (by decide : 1 ≤ 3) hGe3)
  have hPLastNw0 : dst.toNat + 4 * (nW - 1) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (h4nWSub ▸ Nat.le_add_right _ 4) _) hDstNW
  have hPLastAl : pLast.toNat % 4 = 0 :=
    bv32_add_mod4_zero hDstAl (Nat.mul_mod_right 4 (nW - 1)) hPLastNw0
  have hPLastNW : pLast.toNat + 4 * 1 ≤ 2 ^ 32 :=
    bv32_add_nw_le (by rw [Nat.mul_one, h4nWSub]; exact hDstNW)
  have hTailEq : BitVec.ofNat 32 rem &&& 3#32 = BitVec.ofNat 32 tail := bv32_and3_eq hRemLt
  obtain ⟨s1, hB1, hL1, hP1, hR1, hM1⟩ :=
    symV2_store_pure_word env (rs2 := .a1) (breg := .t1) (base := pLast) (nW := 1) (ws := dstLast)
      (off := 0#32) (fr :=
        fr) hT3.2.2.2.2.2.2.1 (by decide) hPc (hT1.trans (BitVec.add_zero _).symm)
      hA1 hPLastAl hPLastNW (by decide) (by decide) hMem
  let rf1 := s1.mach.data.regs
  obtain ⟨s2, hB2, hL2, hP2, hD2, hSn2⟩ :=
    symV2_mc_alu env tr_g_f2c hT3.2.2.2.2.2.2.2.1 0x60013ffe#32
      { rfMcSnap rf1 with
        a1 := rf1.X8 + rf1.X14, a2 := rf1.X17 &&& 3#32, a4 := rf1.X13 + (rf1.X17 &&& 3#32) }
      hP1 rfl
  have hM2 : s2.mach.data.dmem =⋆ (CryptoRegionV2.word pLast 1 (fun _ => wFinal)).asSep ⋆ fr := by
    rw [hD2]
    rw [wordRegionV2_congr pLast 1 _ (fun _ => wFinal) (fun j hj => by
      rw [Nat.lt_one_iff.mp hj]; rfl)] at hM1
    exact hM1
  refine ⟨_, s2, hB1.trans hB2, hL2.trans hL1, hP2,
    by have h := mcA1 hSn2; change s2.mach.data.regs.get .a1 = rf1.get .s0 + rf1.get .a4 at h
       rw [h]; dsimp only [rf1]; rw [hR1, hS0, hA4],
    by have h := mcA2 hSn2; change s2.mach.data.regs.get .a2 = rf1.get .a7 &&& 3#32 at h
       rw [h]; dsimp only [rf1]; rw [hR1, hA7]; exact hTailEq,
    (mcA3 hSn2).trans (get_eq_of_rf hR1 hA3),
    by have h := mcA4 hSn2
       change s2.mach.data.regs.get .a4 = rf1.get .a3 + (rf1.get .a7 &&& 3#32) at h
       rw [h]; dsimp only [rf1]; rw [hR1, hA3, hA7, hTailEq],
    (mcRa hSn2).trans (get_eq_of_rf (r := .ra) hR1 rfl),
    (mcSp hSn2).trans (get_eq_of_rf (r := .sp) hR1 rfl),
    (mcCal hSn2).trans (cal_eq_of_rf hR1 rfl), hM2⟩

/-- Phase 2B-3: `diff-mod4` (`r ∈ {1, 2, 3}`) final word assembly (`0x6001_3f56..0x6001_3ffe`). -/
private theorem gmc_diff_last (env : MmioEnv 32) {sp dst s0 : BitVec 32} {nW r rem : Nat}
    {b8 : Nat → UInt8} {dstLast : Nat → BitVec 32} {srcB' : Nat → UInt8} {fr : Mem 32 → Prop}
    {st : MmioState 32} (hGe3 : 3 ≤ nW) (hR : r = 1 ∨ r = 2 ∨ r = 3) (hRem : 4 * nW ≤ rem)
    (_hSpAl : sp.toNat % 4 = 0) (hSpNW : sp.toNat + 16 < 2 ^ 32) (hDstAl : dst.toNat % 4 = 0)
    (hDstNW : dst.toNat + 4 * nW < 2 ^ 32) (hSrcNW : s0.toNat + rem < 2 ^ 32)
    (hS0Mod : s0.toNat % 4 = r) (hPc : st.mach.pc = pc64 0x60013f56#32)
    (hSp : st.mach.data.regs.get .sp = sp) (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 r)
    (hA3 : st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW))
    (hA4 : st.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW))
    (hA6 : st.mach.data.regs.get .a6 = BitVec.ofNat 32 (8 * r))
    (hA7 : st.mach.data.regs.get .a7 = BitVec.ofNat 32 rem)
    (hT0 : st.mach.data.regs.get .t0 =
      pack4 (srcB' (4 * nW - r - 4)) (srcB' (4 * nW - r - 3))
            (srcB' (4 * nW - r - 2)) (srcB' (4 * nW - r - 1)))
    (hT1 : st.mach.data.regs.get .t1 = dst + BitVec.ofNat 32 (4 * (nW - 1)))
    (hT2 : st.mach.data.regs.get .t2 = (s0 + BitVec.ofNat 32 (4 * nW - r)) + (-4#32))
    (hS0 : st.mach.data.regs.get .s0 = s0)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.byte sp 8 b8).asSep ⋆
      (CryptoRegionV2.word (dst + BitVec.ofNat 32 (4 * (nW - 1))) 1 dstLast).asSep ⋆
      (CryptoRegionV2.byte (s0 + BitVec.ofNat 32 (4 * nW - r)) r
        (fun i => srcB' (4 * nW - r + i))).asSep ⋆ fr) :
    let tail := rem % 4
    ∃ k st' b8', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013ffe#32 ∧
      st'.mach.data.regs.get .a1 = s0 + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a2 = BitVec.ofNat 32 tail ∧
      st'.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a4 = (dst + BitVec.ofNat 32 (4 * nW)) + BitVec.ofNat 32 tail ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧ st'.mach.data.regs.get .sp = sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte sp 8 b8').asSep ⋆
        (CryptoRegionV2.word (dst + BitVec.ofNat 32 (4 * (nW - 1))) 1
          (fun _ => leBytesToWord srcB' (nW - 1))).asSep ⋆
        (CryptoRegionV2.byte (s0 + BitVec.ofNat 32 (4 * nW - r)) r
          (fun i => srcB' (4 * nW - r + i))).asSep ⋆ fr) := by
  intro tail
  have hT3 := chk_g_tr3; have hB2 := chk_g_br2
  let pLast := dst + BitVec.ofNat 32 (4 * (nW - 1))
  let pSfx := s0 + BitVec.ofNat 32 (4 * nW - r)
  let sfxB : Nat → UInt8 := fun i => srcB' (4 * nW - r + i)
  have hRLt4 : r < 4 := by rcases hR with rfl | rfl | rfl <;> decide
  have hRLe4nW : r ≤ 4 * nW :=
    Nat.le_trans (Nat.le_of_lt hRLt4)
      (Nat.le_trans (by decide : 4 ≤ 4 * 3) (Nat.mul_le_mul_left 4 hGe3))
  have hRemLt : rem < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left rem s0.toNat) hSrcNW
  have hSp8Le : sp.toNat + 8 ≤ 2 ^ 32 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 8 ≤ 16) _) hSpNW)
  have hSfxNW : pSfx.toNat + r ≤ 2 ^ 32 :=
    bv32_add_nw_le (by
      rw [Nat.sub_add_cancel hRLe4nW]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hRem s0.toNat) hSrcNW)
  have h4nWSub : 4 * (nW - 1) + 4 = 4 * nW := nat_4nW_sub_4 (Nat.le_trans (by decide : 1 ≤ 3) hGe3)
  have hS0And1 : s0 &&& 1#32 = BitVec.ofNat 32 (r % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat,
        show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt r (by decide : 0 < 2)) (by decide)),
        ← Nat.mod_mod_of_dvd s0.toNat (by decide : 2 ∣ 4), hS0Mod]
  let rf0 := st.mach.data.regs
  let b8z : Nat → UInt8 := fun j => if j == 2 then 0 else if j == 4 then 0 else b8 j
  let m0 : CryptoMemV2 := ⟨.byte sp 8 b8, .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 := ⟨.byte sp 8 b8z, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 sp 0#32)]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, hSp.trans (BitVec.add_zero _).symm, rfl⟩
  let fr0 := (CryptoRegionV2.word pLast 1 dstLast).asSep ⋆
    (CryptoRegionV2.byte pSfx r sfxB).asSep ⋆ fr
  obtain ⟨s1, hB1, hL1, hP1, hM1, hSn1⟩ :=
    symV2_mc_mem env tr_g_f0 hT3.1 (m1 := m1) (frame := fr0) 0x60013f98#32
      { rfMcSnap rf0 with a5 := 1#32, sp := sp + 0#32 }
      hPc hAg0 (cryptoMemV2_mk1_matches hSp8Le (by
        dsimp only [fr0, pLast, pSfx, sfxB]; rw [sep_last_m0] at hMem; exact hMem)) rfl
  obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bne env hP1 hB2.2.2.2.2.2.1 (by decide)
  have hA2_1 : s1.mach.data.regs.get .a2 = BitVec.ofNat 32 r := (mcA2 hSn1).trans hA2
  have hA5_1 : s1.mach.data.regs.get .a5 = 1#32 := mcA5 hSn1
  have hSp1 : s1.mach.data.regs.get .sp = sp := (mcSp hSn1).trans (BitVec.add_zero sp)
  have hM1s : s2.mach.data.dmem =⋆ (CryptoRegionV2.byte sp 8 b8z).asSep ⋆ fr0 :=
    hD2 ▸ (cryptoMemV2_mk1_unmatch hM1).2
  -- Shared odd-case `tr_g_f2od_b` + `gmc_diff_last_sw` tail (`r ∈ {1, 3}`).
  let hOddTail (s5 : MmioState 32) (b8f : Nat → UInt8) (rVal : Nat) (fr2 : Mem 32 → Prop)
      (hP5 : s5.mach.pc = pc64 0x60013fd6#32)
      (hA1Val :
        ((s5.mach.data.regs.get .t0).ushiftRight ((s5.mach.data.regs.get .a6).toNat % 32) |||
          ((s5.mach.data.regs.get .t3 ||| ((s5.mach.data.regs.get .a2 <<< 16) |||
            s5.mach.data.regs.get .a5)) <<<
            (((0#32 - s5.mach.data.regs.get .a6) &&& 24#32).toNat % 32))) =
          leBytesToWord srcB' (nW - 1))
      (hA3_5 : s5.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW))
      (hA4_5 : s5.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW))
      (hA7_5 : s5.mach.data.regs.get .a7 = BitVec.ofNat 32 rem)
      (hT1_5 : s5.mach.data.regs.get .t1 = dst + BitVec.ofNat 32 (4 * (nW - 1)))
      (hRa_5 : s5.mach.data.regs.get .ra = rf0.get .ra) (hSp_5 : s5.mach.data.regs.get .sp = sp)
      (hCal5 : rfCalleeRegs s5.mach.data.regs = rfCalleeRegs rf0)
      (hM5 : s5.mach.data.dmem =⋆
        (CryptoRegionV2.byte sp 8 b8f).asSep ⋆ (CryptoRegionV2.byte pSfx rVal sfxB).asSep ⋆ fr2)
      (hFr2 : fr2 = (CryptoRegionV2.word pLast 1 dstLast).asSep ⋆ fr) :
      ∃ k st', Boot0Steps env k s5 st' ∧ st'.mmioLog = s5.mmioLog ∧
        st'.mach.pc = pc64 0x60013ffe#32 ∧
        st'.mach.data.regs.get .a1 = s0 + BitVec.ofNat 32 (4 * nW) ∧
        st'.mach.data.regs.get .a2 = BitVec.ofNat 32 tail ∧
        st'.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW) ∧
        st'.mach.data.regs.get .a4 = (dst + BitVec.ofNat 32 (4 * nW)) + BitVec.ofNat 32 tail ∧
        st'.mach.data.regs.get .ra = rf0.get .ra ∧ st'.mach.data.regs.get .sp = sp ∧
        rfCalleeRegs st'.mach.data.regs = rfCalleeRegs rf0 ∧
        (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte sp 8 b8f).asSep ⋆
          (CryptoRegionV2.word pLast 1 (fun _ => leBytesToWord srcB' (nW - 1))).asSep ⋆
          (CryptoRegionV2.byte pSfx rVal sfxB).asSep ⋆ fr) := by
    let rf5 := s5.mach.data.regs
    obtain ⟨s6, hB6, hL6, hP6, hD6, hSn6⟩ :=
      symV2_mc_alu env tr_g_f2od_b hT3.2.2.2.2.1 0x60013fee#32
        { rfMcSnap rf5 with
          a5 := (0#32 - rf5.X16) &&& 24#32,
          a2 := (rf5.X28 ||| ((rf5.X12 <<< 16) ||| rf5.X15)) <<<
            (((0#32 - rf5.X16) &&& 24#32).toNat % 32),
          a1 := (rf5.X5.ushiftRight (rf5.X16.toNat % 32)) |||
            ((rf5.X28 ||| ((rf5.X12 <<< 16) ||| rf5.X15)) <<<
              (((0#32 - rf5.X16) &&& 24#32).toNat % 32)) } hP5 rfl
    have hCal6 : rfCalleeRegs s6.mach.data.regs = rfCalleeRegs rf0 := (mcCal hSn6).trans hCal5
    let frSw :=
      (CryptoRegionV2.byte sp 8 b8f).asSep ⋆ (CryptoRegionV2.byte pSfx rVal sfxB).asSep ⋆ fr
    have hM6s : s6.mach.data.dmem =⋆ (CryptoRegionV2.word pLast 1 dstLast).asSep ⋆ frSw := by
      rw [hD6]; rw [hFr2] at hM5; rw [sep_last_m6] at hM5; exact hM5
    obtain ⟨k7, s7, hB7, hL7, hP7, h1_7, h2_7, h3_7, h4_7, hR7, hSp7, hC7, hM7⟩ :=
      gmc_diff_last_sw env (dst := dst) (s0 := s0) (nW := nW) (rem := rem) (dstLast := dstLast)
        (wFinal := leBytesToWord srcB' (nW - 1)) (fr := frSw) hGe3 hRem hRemLt hDstAl hDstNW hP6
        ((mcA1 hSn6).trans hA1Val) ((mcA3 hSn6).trans hA3_5) ((mcA4 hSn6).trans hA4_5)
        ((mcA7 hSn6).trans hA7_5) ((mcT1 hSn6).trans hT1_5)
        ((congrArg CalleeRegs.s0 hCal6).trans hS0) hM6s
    exact ⟨_, s7, hB6.trans hB7, hL7.trans hL6, hP7, h1_7, h2_7, h3_7, h4_7,
      hR7.trans ((mcRa hSn6).trans hRa_5), hSp7.trans ((mcSp hSn6).trans hSp_5),
      hC7.trans hCal6, (by dsimp only [frSw] at hM7; rw [sep_last_out] at hM7; exact hM7)⟩
  rcases hR with rfl | rfl | rfl
  · -- Case `r = 1`: `f1r1` → `f2od_a` → `hOddTail`
    have hBr2 : (s1.mach.data.regs.get .a2 != s1.mach.data.regs.get .a5) = false := by
      rw [hA2_1, hA5_1]; rfl
    simp only [hBr2, Bool.false_eq_true, ↓reduceIte] at hP2
    let rf2 := s2.mach.data.regs
    obtain ⟨s3, hB3, hL3, hP3, hD3, hSn3⟩ :=
      symV2_mc_alu env tr_g_f1r1 hT3.2.1 0x60013fbe#32
        { rfMcSnap rf2 with
          a5 := 0#32, t3 := 0#32, t4 := 0#32, a2 := rf2.X2 + 4#32, a1 := rf2.X8 &&& 1#32 }
        hP2 rfl
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bne env hP3 hB2.2.2.2.2.2.2.1 (by decide)
    have hA1_3 : s3.mach.data.regs.get .a1 = 1#32 := by
      have h := mcA1 hSn3; change s3.mach.data.regs.get .a1 = rf2.get .s0 &&& 1#32 at h
      rw [h]; dsimp only [rf2]; rw [hR2, (calS0 (mcCal hSn1)).trans hS0]; exact hS0And1
    simp only [hA1_3, show (1#32 != s3.mach.data.regs.get .x0) = true from rfl, ↓reduceIte] at hP4
    let b8f : Nat → UInt8 := fun j =>
      if j == 4 then UInt8.ofBitVec ((sfxB 0).toBitVec.zeroExtend 32 |>.setWidth 8) else b8z j
    let m4 : CryptoMemV2 := ⟨.byte sp 8 b8z, .empty, .byte pSfx 1 sfxB, .empty, .empty, .empty⟩
    let m5 : CryptoMemV2 := ⟨.byte sp 8 b8f, .empty, .byte pSfx 1 sfxB, .empty, .empty, .empty⟩
    let rf4 := s4.mach.data.regs
    let r4 := mkCryptoRegsV2 rf4
      [(.sp, .ptr 0 sp 0#32), (.a2, .ptr 0 sp 4#32), (.t2, .ptr 2 pSfx (-4#32)), (.t4, .val 0#32)]
    have hAg4 : r4.agrees m4 rf4 := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨Reg.noConfusion,
          rf_t hR4 ((mcSp hSn3).trans (rf_t hR2 (hSp1.trans (BitVec.add_zero _).symm))), rfl⟩
      · exact ⟨Reg.noConfusion, (by
          dsimp only [rf4]; rw [hR4]; have h := mcA2 hSn3
          change s3.mach.data.regs.get .a2 = rf2.get .sp + 4#32 at h; rw [h]
          dsimp only [rf2]; rw [hR2, hSp1]; rfl), rfl⟩
      · exact ⟨Reg.noConfusion,
          get_eq_of_rf hR4 ((mcT2 hSn3).trans (get_eq_of_rf hR2 ((mcT2 hSn1).trans hT2))), rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR4 (mcT4 hSn3), trivial⟩
    let fr4 := (CryptoRegionV2.word pLast 1 dstLast).asSep ⋆ fr
    have hM4 : m4.Matches fr4 s4.mach.data.dmem :=
      cryptoMemV2_mk02_matches hSp8Le hSfxNW (by
        rw [hD4, hD3]; dsimp only [fr0, fr4] at hM1s ⊢; rw [sep_last_m2] at hM1s; exact hM1s)
    obtain ⟨s5, hB5, hL5, hP5, hM5, hSn5⟩ :=
      symV2_mc_mem env tr_g_f2od_a hT3.2.2.2.1 (m1 := m5) 0x60013fd6#32
        { rfMcSnap rf4 with
          a1 := (sfxB 0).toBitVec.zeroExtend 32, a2 := (0 : UInt8).toBitVec.zeroExtend 32,
          a5 := (UInt8.ofBitVec
            ((sfxB 0).toBitVec.zeroExtend 32 |>.setWidth 8)).toBitVec.zeroExtend 32,
          t2 := pSfx + ((-4#32) + 0#32), t4 := 0#32, sp := sp + 0#32 } hP4 hAg4 hM4 rfl
    have hA1V :
        ((s5.mach.data.regs.get .t0).ushiftRight ((s5.mach.data.regs.get .a6).toNat % 32) |||
        ((s5.mach.data.regs.get .t3 ||| ((s5.mach.data.regs.get .a2 <<< 16) |||
          s5.mach.data.regs.get .a5)) <<<
          (((0#32 - s5.mach.data.regs.get .a6) &&& 24#32).toNat % 32))) =
        leBytesToWord srcB' (nW - 1) := by
      rw [(mcT0 hSn5).trans (rf_t hR4 ((mcT0 hSn3).trans (rf_t hR2 ((mcT0 hSn1).trans hT0)))),
          (mcA6 hSn5).trans (rf_t hR4 ((mcA6 hSn3).trans (rf_t hR2 ((mcA6 hSn1).trans hA6)))),
          (mcT3 hSn5).trans (rf_t hR4 (mcT3 hSn3)), mcA2 hSn5,
          (mcA5 hSn5).trans (by rw [u8_zext_trunc_id_vr]),
          show (BitVec.ofNat 32 (8 * 1)).toNat % 32 = 8 by decide,
          show ((0#32 - BitVec.ofNat 32 (8 * 1)) &&& 24#32).toNat % 32 = 24 by decide,
          show (0 : UInt8).toBitVec.zeroExtend 32 <<< 16 = 0#32 by decide,
          pack4_r1_or_eq, pack4_shift1, leBytesToWord_eq_pack4]
      dsimp only [sfxB]; rw [← h4nWSub, Nat.add_sub_assoc (by decide : 1 ≤ 4), Nat.add_zero]; rfl
    obtain ⟨k6, s7, hB6, hL6, hP7, h1_7, h2_7, h3_7, h4_7, hR7, hSp7, hC7, hM7⟩ :=
      hOddTail s5 b8f 1 fr4 hP5 hA1V
        ((mcA3 hSn5).trans (rf_t hR4 ((mcA3 hSn3).trans (rf_t hR2 ((mcA3 hSn1).trans hA3)))))
        ((mcA4 hSn5).trans (rf_t hR4 ((mcA4 hSn3).trans (rf_t hR2 ((mcA4 hSn1).trans hA4)))))
        ((mcA7 hSn5).trans (rf_t hR4 ((mcA7 hSn3).trans (rf_t hR2 ((mcA7 hSn1).trans hA7)))))
        ((mcT1 hSn5).trans (rf_t hR4 ((mcT1 hSn3).trans (rf_t hR2 ((mcT1 hSn1).trans hT1)))))
        ((mcRa hSn5).trans (rf_t hR4 ((mcRa hSn3).trans (rf_t hR2 (mcRa hSn1)))))
        ((mcSp hSn5).trans (BitVec.add_zero sp))
        ((mcCal hSn5).trans (cal_eq_of_rf hR4 ((mcCal hSn3).trans (cal_eq_of_rf hR2 (mcCal hSn1)))))
        (cryptoMemV2_mk02_unmatch hM5) rfl
    have hB14 := ((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)
    exact ⟨_, s7, b8f, (hB14.trans hB5).trans hB6,
      hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1)))),
      hP7, h1_7, h2_7, h3_7, h4_7, hR7, hSp7, hC7, hM7⟩
  · -- Case `r = 2`: `f1r23` → `f2ev_b` (pure ALU!) → `gmc_diff_last_sw`
    have hBr2 : (s1.mach.data.regs.get .a2 != s1.mach.data.regs.get .a5) = true := by
      rw [hA2_1, hA5_1]; rfl
    simp only [hBr2, ↓reduceIte] at hP2
    let b8_2 : Nat → UInt8 := fun j =>
      if j == 4 then UInt8.ofBitVec ((sfxB 0).toBitVec.zeroExtend 32 |>.setWidth 8) else b8z j
    let m2 : CryptoMemV2 := ⟨.byte sp 8 b8z, .empty, .byte pSfx 2 sfxB, .empty, .empty, .empty⟩
    let m3 : CryptoMemV2 := ⟨.byte sp 8 b8_2, .empty, .byte pSfx 2 sfxB, .empty, .empty, .empty⟩
    let rf2 := s2.mach.data.regs
    let r2 := mkCryptoRegsV2 rf2 [(.sp, .ptr 0 sp 0#32), (.t2, .ptr 2 pSfx (-4#32))]
    have hAg2 : r2.agrees m2 rf2 := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 (hSp1.trans (BitVec.add_zero _).symm), rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 ((mcT2 hSn1).trans hT2), rfl⟩
    let fr2 := (CryptoRegionV2.word pLast 1 dstLast).asSep ⋆ fr
    have hM2 : m2.Matches fr2 s2.mach.data.dmem :=
      cryptoMemV2_mk02_matches hSp8Le hSfxNW (by
        dsimp only [fr0, fr2] at hM1s ⊢; rw [sep_last_m2] at hM1s; exact hM1s)
    obtain ⟨s3, hB3, hL3, hP3, hM3, hSn3⟩ :=
      symV2_mc_mem env tr_g_f1r23 hT3.2.2.1 (m1 := m3) 0x60013fbe#32
        { rfMcSnap rf2 with
          a1 := rf2.X8 &&& 1#32, a2 := sp + 2#32, a5 := (sfxB 0).toBitVec.zeroExtend 32,
          t2 := pSfx + (-4#32), t3 := (sfxB 1).toBitVec.zeroExtend 32 <<< 8, t4 := 2#32,
          sp := sp + 0#32 }
        hP2 hAg2 hM2 rfl
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bne env hP3 hB2.2.2.2.2.2.2.1 (by decide)
    have hA1_3 : s3.mach.data.regs.get .a1 = 0#32 := by
      have h := mcA1 hSn3; change s3.mach.data.regs.get .a1 = rf2.get .s0 &&& 1#32 at h
      rw [h]; dsimp only [rf2]; rw [hR2, (calS0 (mcCal hSn1)).trans hS0]
      exact hS0And1
    simp only [hA1_3, show (0#32 != s3.mach.data.regs.get .x0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hP4
    let rf4 := s4.mach.data.regs
    obtain ⟨s5, hB5, hL5, hP5, hD5, hSn5⟩ :=
      symV2_mc_alu env tr_g_f2ev_b hT3.2.2.2.2.2.1 0x60013fee#32
        { rfMcSnap rf4 with
          a5 := (0#32 - rf4.X16) &&& 24#32,
          a2 := (rf4.X28 ||| (0#32 ||| rf4.X15)) <<< (((0#32 - rf4.X16) &&& 24#32).toNat % 32),
          a1 := (rf4.X5.ushiftRight (rf4.X16.toNat % 32)) |||
                ((rf4.X28 ||| (0#32 ||| rf4.X15)) <<< (((0#32 - rf4.X16) &&& 24#32).toNat % 32)) }
        hP4 rfl
    have hA1_5 : s5.mach.data.regs.get .a1 = leBytesToWord srcB' (nW - 1) := by
      have h := mcA1 hSn5
      change s5.mach.data.regs.get .a1 =
        (rf4.get .t0).ushiftRight ((rf4.get .a6).toNat % 32) |||
        ((rf4.get .t3 ||| (0#32 |||
          rf4.get .a5)) <<< (((0#32 - rf4.get .a6) &&& 24#32).toNat % 32)) at h
      have ht0_4 : rf4.get .t0 = pack4 (srcB' (4 * nW - 2 - 4)) (srcB' (4 * nW - 2 - 3))
          (srcB' (4 * nW - 2 - 2)) (srcB' (4 * nW - 2 - 1)) :=
        get_eq_of_rf hR4 ((mcT0 hSn3).trans (get_eq_of_rf hR2 ((mcT0 hSn1).trans hT0)))
      have ha6_4 : rf4.get .a6 = 16#32 :=
        get_eq_of_rf hR4 ((mcA6 hSn3).trans (get_eq_of_rf hR2 ((mcA6 hSn1).trans hA6)))
      have ht3_4 : rf4.get .t3 = (sfxB 1).toBitVec.zeroExtend 32 <<< 8 :=
        get_eq_of_rf hR4 (mcT3 hSn3)
      have ha5_4 : rf4.get .a5 = (sfxB 0).toBitVec.zeroExtend 32 :=
        get_eq_of_rf hR4 (mcA5 hSn3)
      rw [h, ht0_4, ha6_4, ht3_4, ha5_4,
          show (16#32 : BitVec 32).toNat % 32 = 16 by decide,
          show ((0#32 - 16#32) &&& 24#32).toNat % 32 = 16 by decide,
          pack4_r2_or_eq, pack4_shift2, leBytesToWord_eq_pack4]
      dsimp only [sfxB]
      rw [← h4nWSub, Nat.add_sub_assoc (by decide : 2 ≤ 4), Nat.add_zero]
      rfl
    have hCal5 : rfCalleeRegs s5.mach.data.regs = rfCalleeRegs rf0 :=
      (mcCal hSn5).trans
        (cal_eq_of_rf hR4 ((mcCal hSn3).trans (cal_eq_of_rf hR2 (mcCal hSn1))))
    let frSw := (CryptoRegionV2.byte sp 8 b8_2).asSep ⋆ (CryptoRegionV2.byte pSfx 2 sfxB).asSep ⋆ fr
    have hM5s : s5.mach.data.dmem =⋆ (CryptoRegionV2.word pLast 1 dstLast).asSep ⋆ frSw := by
      have hm := cryptoMemV2_mk02_unmatch hM3
      rw [hD5, hD4]; dsimp only [fr2, frSw] at hm ⊢; rw [sep_last_m6] at hm; exact hm
    obtain ⟨k6, s6, hB6, hL6, hP6, h1_6, h2_6, h3_6, h4_6, hR6, hSp6, hC6, hM6⟩ :=
      gmc_diff_last_sw env (dst := dst) (s0 := s0) (nW := nW) (rem := rem) (dstLast := dstLast)
        (wFinal := leBytesToWord srcB' (nW - 1)) (fr := frSw) hGe3 hRem hRemLt hDstAl hDstNW
        hP5 hA1_5
        ((mcA3 hSn5).trans (get_eq_of_rf hR4 ((mcA3 hSn3).trans (get_eq_of_rf hR2
          ((mcA3 hSn1).trans hA3)))))
        ((mcA4 hSn5).trans (get_eq_of_rf hR4 ((mcA4 hSn3).trans (get_eq_of_rf hR2
          ((mcA4 hSn1).trans hA4)))))
        ((mcA7 hSn5).trans (get_eq_of_rf hR4 ((mcA7 hSn3).trans (get_eq_of_rf hR2
          ((mcA7 hSn1).trans hA7)))))
        ((mcT1 hSn5).trans (get_eq_of_rf hR4 ((mcT1 hSn3).trans (get_eq_of_rf hR2
          ((mcT1 hSn1).trans hT1)))))
        ((congrArg CalleeRegs.s0 hCal5).trans hS0) hM5s
    exact ⟨_, s6, b8_2,
      ((((hB1.trans (boot0Steps_one hS2)).trans hB3).trans
      (boot0Steps_one hS4)).trans hB5).trans hB6,
      hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1)))),
      hP6, h1_6, h2_6, h3_6, h4_6,
      hR6.trans ((mcRa hSn5).trans (get_eq_of_rf hR4 ((mcRa hSn3).trans (get_eq_of_rf hR2
        (mcRa hSn1))))),
      hSp6.trans ((mcSp hSn5).trans (get_eq_of_rf hR4 ((mcSp hSn3).trans (BitVec.add_zero sp)))),
      hC6.trans hCal5, (by
        dsimp only [frSw, pLast, pSfx, sfxB] at hM6 ⊢; rw [sep_last_out] at hM6; exact hM6)⟩
  · -- Case `r = 3`: `f1r23` → `f2od_a` (3 ptr regs) → `f2od_b` (pure ALU) → `gmc_diff_last_sw`
    have hBr2 : (s1.mach.data.regs.get .a2 != s1.mach.data.regs.get .a5) = true := by
      rw [hA2_1, hA5_1]; rfl
    simp only [hBr2, ↓reduceIte] at hP2
    let b8_3a : Nat → UInt8 := fun j =>
      if j == 4 then UInt8.ofBitVec ((sfxB 0).toBitVec.zeroExtend 32 |>.setWidth 8) else b8z j
    let m2 : CryptoMemV2 := ⟨.byte sp 8 b8z, .empty, .byte pSfx 3 sfxB, .empty, .empty, .empty⟩
    let m3 : CryptoMemV2 := ⟨.byte sp 8 b8_3a, .empty, .byte pSfx 3 sfxB, .empty, .empty, .empty⟩
    let rf2 := s2.mach.data.regs
    let r2 := mkCryptoRegsV2 rf2 [(.sp, .ptr 0 sp 0#32), (.t2, .ptr 2 pSfx (-4#32))]
    have hAg2 : r2.agrees m2 rf2 := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 (hSp1.trans (BitVec.add_zero _).symm), rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR2 ((mcT2 hSn1).trans hT2), rfl⟩
    let fr2 := (CryptoRegionV2.word pLast 1 dstLast).asSep ⋆ fr
    have hM2 : m2.Matches fr2 s2.mach.data.dmem :=
      cryptoMemV2_mk02_matches hSp8Le hSfxNW (by
        dsimp only [fr0, fr2] at hM1s ⊢; rw [sep_last_m2] at hM1s; exact hM1s)
    obtain ⟨s3, hB3, hL3, hP3, hM3, hSn3⟩ :=
      symV2_mc_mem env tr_g_f1r23 hT3.2.2.1 (m1 := m3) 0x60013fbe#32
        { rfMcSnap rf2 with
          a1 := rf2.X8 &&& 1#32, a2 := sp + 2#32, a5 := (sfxB 0).toBitVec.zeroExtend 32,
          t2 := pSfx + (-4#32), t3 := (sfxB 1).toBitVec.zeroExtend 32 <<< 8, t4 := 2#32,
          sp := sp + 0#32 }
        hP2 hAg2 hM2 rfl
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bne env hP3 hB2.2.2.2.2.2.2.1 (by decide)
    have hA1_3 : s3.mach.data.regs.get .a1 = 1#32 := by
      have h := mcA1 hSn3; change s3.mach.data.regs.get .a1 = rf2.get .s0 &&& 1#32 at h
      rw [h]; dsimp only [rf2]; rw [hR2, (calS0 (mcCal hSn1)).trans hS0]
      exact hS0And1
    simp only [hA1_3, show (1#32 != s3.mach.data.regs.get .x0) = true from rfl, ↓reduceIte] at hP4
    let b8f : Nat → UInt8 := fun j =>
      if j == 2 then UInt8.ofBitVec ((sfxB 2).toBitVec.zeroExtend 32 |>.setWidth 8) else b8_3a j
    let m5 : CryptoMemV2 := ⟨.byte sp 8 b8f, .empty, .byte pSfx 3 sfxB, .empty, .empty, .empty⟩
    let rf4 := s4.mach.data.regs
    let r4 := mkCryptoRegsV2 rf4
      [(.sp, .ptr 0 sp 0#32), (.a2, .ptr 0 sp 2#32), (.t2, .ptr 2 pSfx (-4#32)), (.t4, .val 2#32)]
    have hAg4 : r4.agrees m3 rf4 := by
      have hSp3 := mcSp hSn3; dsimp only at hSp3
      have hA2_3 := mcA2 hSn3; dsimp only at hA2_3
      have hT2_3 := mcT2 hSn3; dsimp only at hT2_3
      have hT4_3 := mcT4 hSn3; dsimp only at hT4_3
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR4 hSp3, rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR4 hA2_3, rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR4 hT2_3, rfl⟩
      · exact ⟨Reg.noConfusion, get_eq_of_rf hR4 hT4_3, trivial⟩
    obtain ⟨s5, hB5, hL5, hP5, hM5, hSn5⟩ :=
      symV2_mc_mem env tr_g_f2od_a hT3.2.2.2.1 (m1 := m5) 0x60013fd6#32
        { rfMcSnap rf4 with
          a1 := (sfxB 2).toBitVec.zeroExtend 32,
          a2 := (UInt8.ofBitVec
            ((sfxB 2).toBitVec.zeroExtend 32 |>.setWidth 8)).toBitVec.zeroExtend 32,
          a5 := (UInt8.ofBitVec
            ((sfxB 0).toBitVec.zeroExtend 32 |>.setWidth 8)).toBitVec.zeroExtend 32,
          t2 := pSfx + ((-4#32) + 2#32), t4 := 2#32, sp := sp + 0#32 }
        hP4 hAg4 (hD4 ▸ hM3) rfl
    have hA1V :
        ((s5.mach.data.regs.get .t0).ushiftRight ((s5.mach.data.regs.get .a6).toNat % 32) |||
        ((s5.mach.data.regs.get .t3 ||| ((s5.mach.data.regs.get .a2 <<< 16) |||
          s5.mach.data.regs.get .a5)) <<<
          (((0#32 - s5.mach.data.regs.get .a6) &&& 24#32).toNat % 32))) =
        leBytesToWord srcB' (nW - 1) := by
      rw [(mcT0 hSn5).trans (rf_t hR4 ((mcT0 hSn3).trans (rf_t hR2 ((mcT0 hSn1).trans hT0)))),
          (mcA6 hSn5).trans (rf_t hR4 ((mcA6 hSn3).trans (rf_t hR2 ((mcA6 hSn1).trans hA6)))),
          (mcT3 hSn5).trans (rf_t hR4 (mcT3 hSn3)),
          (mcA2 hSn5).trans (congrArg (fun u => u.toBitVec.zeroExtend 32) (u8_zext_trunc_id_vr _)),
          (mcA5 hSn5).trans (congrArg (fun u => u.toBitVec.zeroExtend 32) (u8_zext_trunc_id_vr _)),
          show (BitVec.ofNat 32 (8 * 3)).toNat % 32 = 24 by decide,
          show ((0#32 - BitVec.ofNat 32 (8 * 3)) &&& 24#32).toNat % 32 = 8 by decide,
          pack4_zero_or_eq, pack4_shift3, leBytesToWord_eq_pack4]
      dsimp only [sfxB]; rw [← h4nWSub, Nat.add_sub_assoc (by decide : 3 ≤ 4), Nat.add_zero]; rfl
    obtain ⟨k6, s7, hB6, hL6, hP7, h1_7, h2_7, h3_7, h4_7, hR7, hSp7, hC7, hM7⟩ :=
      hOddTail s5 b8f 3 fr2 hP5 hA1V
        ((mcA3 hSn5).trans (rf_t hR4 ((mcA3 hSn3).trans (rf_t hR2 ((mcA3 hSn1).trans hA3)))))
        ((mcA4 hSn5).trans (rf_t hR4 ((mcA4 hSn3).trans (rf_t hR2 ((mcA4 hSn1).trans hA4)))))
        ((mcA7 hSn5).trans (rf_t hR4 ((mcA7 hSn3).trans (rf_t hR2 ((mcA7 hSn1).trans hA7)))))
        ((mcT1 hSn5).trans (rf_t hR4 ((mcT1 hSn3).trans (rf_t hR2 ((mcT1 hSn1).trans hT1)))))
        ((mcRa hSn5).trans (rf_t hR4 ((mcRa hSn3).trans (rf_t hR2 (mcRa hSn1)))))
        ((mcSp hSn5).trans (BitVec.add_zero sp))
        ((mcCal hSn5).trans (cal_eq_of_rf hR4 ((mcCal hSn3).trans (cal_eq_of_rf hR2 (mcCal hSn1)))))
        (cryptoMemV2_mk02_unmatch hM5) rfl
    have hB14 := ((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)
    exact ⟨_, s7, b8f, (hB14.trans hB5).trans hB6,
      hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1)))),
      hP7, h1_7, h2_7, h3_7, h4_7, hR7, hSp7, hC7, hM7⟩

/-! ## 4. Full `diff-mod4` Pipeline (`0x6001_3ef4..0x6001_3ffe`) & Master `bao1xBoot0_memcpy_any` -/

private theorem gmc_diff_mod4 (env : MmioEnv 32) {spBase dstAl s0 : BitVec 32} {nW r rem : Nat}
    {stW1 dstW0 : Nat → BitVec 32} {srcB' : Nat → UInt8} {fr : Mem 32 → Prop} {st : MmioState 32}
    (hGe3 : 3 ≤ nW) (hR123 : r = 1 ∨ r = 2 ∨ r = 3) (hRem : 4 * nW ≤ rem)
    (hSpAl : spBase.toNat % 4 = 0) (hSpNW : spBase.toNat + 16 < 2 ^ 32)
    (hDstAlMod : dstAl.toNat % 4 = 0) (hDstAlNW : dstAl.toNat + 4 * nW < 2 ^ 32)
    (hS0NW : s0.toNat + rem < 2 ^ 32) (hS0Mod : s0.toNat % 4 = r)
    (hPc : st.mach.pc = pc64 0x60013ef4#32) (hSp : st.mach.data.regs.get .sp = spBase)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 r)
    (hA3 : st.mach.data.regs.get .a3 = dstAl + BitVec.ofNat 32 (4 * nW))
    (hA4 : st.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW))
    (hA7 : st.mach.data.regs.get .a7 = BitVec.ofNat 32 rem)
    (hT6 : st.mach.data.regs.get .t6 = dstAl) (hS0 : st.mach.data.regs.get .s0 = s0)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stW1).asSep ⋆
      (CryptoRegionV2.word dstAl nW dstW0).asSep ⋆
      (CryptoRegionV2.byte s0 (4 * nW) srcB').asSep ⋆ fr) :
    let tail := rem % 4
    ∃ k st' sw', sw' 3 = stW1 3 ∧ Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013ffe#32 ∧
      st'.mach.data.regs.get .a1 = s0 + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a2 = BitVec.ofNat 32 tail ∧
      st'.mach.data.regs.get .a3 = dstAl + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a4 = (dstAl + BitVec.ofNat 32 (4 * nW)) + BitVec.ofNat 32 tail ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧ st'.mach.data.regs.get .sp = spBase ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw').asSep ⋆
        (CryptoRegionV2.word dstAl nW (leBytesToWord srcB')).asSep ⋆
        (CryptoRegionV2.byte s0 (4 * nW) srcB').asSep ⋆ fr) := by
  intro tail; have hT2 := chk_g_tr2
  let srcAl : BitVec 32 := s0 + BitVec.ofNat 32 (4 - r)
  let pSfx : BitVec 32 := s0 + BitVec.ofNat 32 (4 * nW - r)
  let srcAlB : Nat → UInt8 := fun i => srcB' (4 - r + i)
  let srcAlW : Nat → BitVec 32 := leBytesToWord srcAlB
  let sfxB : Nat → UInt8 := fun i => srcB' (4 * nW - r + i)
  have hRLt4 : 1 ≤ r ∧ r < 4 := by rcases hR123 with rfl | rfl | rfl <;> decide
  have h1LeNW : 1 ≤ nW := Nat.le_trans (by decide : 1 ≤ 3) hGe3
  have h2LeNW : 2 ≤ nW := Nat.le_trans (by decide : 2 ≤ 3) hGe3
  have h4nWSub : 4 * (nW - 1) + 4 = 4 * nW := nat_4nW_sub_4 h1LeNW
  have hS04nW : s0.toNat + 4 * nW < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hRem s0.toNat) hS0NW
  have h4rLe : 4 - r ≤ 4 * nW :=
    Nat.le_trans (Nat.sub_le 4 r)
      (Nat.le_trans (by decide : 4 ≤ 4 * 3) (Nat.mul_le_mul_left 4 hGe3))
  have hS0Add4r : s0.toNat + (4 - r) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left h4rLe s0.toNat) hS04nW
  have hSrcAlMod : srcAl.toNat % 4 = 0 := by
    dsimp only [srcAl]; rw [bv32_add_ofNat_toNat_vr hS0Add4r, Nat.add_mod, hS0Mod]
    rcases hR123 with rfl | rfl | rfl <;> decide
  have hPartSrc : 4 - r + (4 * (nW - 1) + r) = 4 * nW := by
    rw [Nat.add_comm (4 * (nW - 1)) r, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hRLt4.2),
        Nat.add_comm 4, h4nWSub]
  have hPartSrcSub : 4 - r + 4 * (nW - 1) = 4 * nW - r := by
    have h1 : 4 - r + 4 * (nW - 1) + r = 4 * nW := by rw [Nat.add_assoc]; exact hPartSrc
    exact Nat.eq_sub_of_add_eq h1
  have hSrcAlV : (CryptoRegionV2.word srcAl (nW - 1) srcAlW).Valid :=
    ⟨hSrcAlMod, bv32_add_nw_le (by
      rw [hPartSrcSub]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le (4 * nW) r) _) hS04nW)⟩
  have hSplitSrcW : (CryptoRegionV2.byte s0 (4 * nW) srcB').asSep =
      (CryptoRegionV2.byte s0 (4 - r) srcB').asSep ⋆
      (CryptoRegionV2.word srcAl (nW - 1) srcAlW).asSep ⋆
      (CryptoRegionV2.byte pSfx r sfxB).asSep := by
    have h1 := byteRegionV2_split_at s0 (4 - r) (4 * (nW - 1) + r) srcB'
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ s0.toNat) (hPartSrc ▸ hS04nW)))
    rw [hPartSrc] at h1
    have h2 := byteRegionV2_split_at srcAl (4 * (nW - 1)) r srcAlB
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ (4 - r))
        (hPartSrc ▸ Nat.lt_of_le_of_lt (Nat.le_add_left _ s0.toNat) hS04nW)))
    rw [h1, show s0 + BitVec.ofNat 32 (4 - r) = srcAl from rfl, h2,
        wordRegionV2_leBytesToWord_eq_byte srcAl (nW - 1) srcAlB,
        show srcAl + BitVec.ofNat 32 (4 * (nW - 1)) = pSfx by
          dsimp only [srcAl, pSfx]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hPartSrcSub],
        byteRegionV2_congr pSfx r (fun i => srcAlB (4 * (nW - 1) + i)) sfxB
          (fun i _ => by dsimp only [srcAlB, sfxB]; rw [← Nat.add_assoc, hPartSrcSub]),
        ← sep_assoc]
  let pSp8 := (CryptoRegionV2.byte spBase 8 (wordBytes stW1)).asSep
  let pSp12 := (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stW1 (3 + i))).asSep
  let pDst := (CryptoRegionV2.word dstAl nW dstW0).asSep
  let pSAl := (CryptoRegionV2.word srcAl (nW - 1) srcAlW).asSep
  let pSfxR := (CryptoRegionV2.byte pSfx r sfxB).asSep
  let frInit := pSp8 ⋆ pSp12 ⋆ pDst ⋆ pSAl ⋆ pSfxR ⋆ fr
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stW1 (2 + i))).asSep ⋆
      (CryptoRegionV2.byte s0 (4 - r) srcB').asSep ⋆ frInit := by
    rw [word4_split_8_12 spBase stW1, hSplitSrcW] at hMem
    dsimp only [frInit, pSp8, pSp12, pDst, pSAl, pSfxR] at hMem ⊢
    rw [sep_diff_mod4_m0] at hMem; exact hMem
  obtain ⟨k1, s1, w8', hB1, hL1, hP1, hA2_1, hA3_1, hA4_1, hA6_1, hA7_1, hT4_1, hT5_1, hT6_1,
    hR1, hSp1, hC1, hM1⟩ :=
    gmc_diff_init env (sp := spBase) (dst := dstAl) (s0 := s0) (nW := nW) (r := r) (rem := rem)
      (w8 := fun i => stW1 (2 + i)) (srcB' := srcB') (fr := frInit)
      hGe3 hR123 hRem hSpAl hSpNW hDstAlNW hS0NW hS0Mod hPc hSp hA2 hA3
      hA4 hA7 hT6 hS0 hM0
  let rf1 := s1.mach.data.regs
  obtain ⟨s2, hB2, hL2, hP2, hD2, hSn2⟩ :=
    symV2_mc_alu env tr_g_lpre hT2.2.2.2.2.2.2.2 0x60013f2e#32
      { rfMcSnap rf1 with a5 := 0#32 - rf1.X16, t3 := (0#32 - rf1.X16) &&& 24#32 } hP1 rfl
  have hT3_2 : s2.mach.data.regs.get .t3 = BitVec.ofNat 32 (8 * (4 - r)) := by
    have h := mcT3 hSn2; change s2.mach.data.regs.get .t3 = (0#32 - rf1.get .a6) &&& 24#32 at h
    rw [h, hA6_1]; rcases hR123 with h | h | h <;> (rw [h]; decide)
  let pW8' := (CryptoRegionV2.word (spBase + 8#32) 1 w8').asSep
  let pSPfx := (CryptoRegionV2.byte s0 (4 - r) srcB').asSep
  let frLp := pW8' ⋆ pSp8 ⋆ pSp12 ⋆ pSPfx ⋆ pSfxR ⋆ fr
  let initT4 : BitVec 32 :=
    if r = 1 then pack4 0 (srcB' 0) (srcB' 1) (srcB' 2)
    else if r = 2 then pack4 0 0 (srcB' 0) (srcB' 1)
    else pack4 0 0 0 (srcB' 0)
  obtain ⟨k3, s3, hB3, hL3, hP3, hA2_3, hA3_3, hA4_3, hA6_3, hA7_3, hT0_3, hT1_3, hT2_3,
    hR3, hSp3, hC3, hM3⟩ :=
    gmc_unaligned_wloop env (dst := dstAl) (srcAl := srcAl) (nW := nW) (dst0 := dstW0)
      (srcAlW := srcAlW) (fr := frLp) (8 * r) (8 * (4 - r)) initT4 h2LeNW
      (by rcases hR123 with rfl | rfl | rfl <;> decide)
      (by rcases hR123 with rfl | rfl | rfl <;> decide)
      hDstAlMod hDstAlNW hSrcAlV hP2 ((mcA3 hSn2).trans hA3_1)
      ((mcA6 hSn2).trans hA6_1) hT3_2 ((mcT4 hSn2).trans hT4_1)
      ((mcT5 hSn2).trans hT5_1) ((mcT6 hSn2).trans hT6_1)
      (by rw [hD2]; dsimp only [frInit, frLp] at hM1 ⊢; rw [sep_diff_mod4_m1] at hM1; exact hM1)
  let prevW (j : Nat) : BitVec 32 := match j with | 0 => initT4 | k + 1 => srcAlW k
  let outW (j : Nat) : BitVec 32 :=
    if j < nW - 1 then (prevW j).ushiftRight (8 * r) ||| (srcAlW j <<< (8 * (4 - r))) else dstW0 j
  have hOutEq : ∀ j < nW - 1, outW j = leBytesToWord srcB' j := by
    intro j hj; dsimp only [outW]; simp only [hj, ↓reduceIte]
    have hSrcJ : srcAlW j = pack4 (srcB' (4 - r + 4 * j)) (srcB' (4 - r + 4 * j + 1))
        (srcB' (4 - r + 4 * j + 2)) (srcB' (4 - r + 4 * j + 3)) := by
      dsimp only [srcAlW, srcAlB]; rw [leBytesToWord_eq_pack4]
      rw [Nat.add_assoc (4 - r), Nat.add_assoc (4 - r), Nat.add_assoc (4 - r)]
    cases j with
    | zero =>
      dsimp only [prevW, initT4]; rw [hSrcJ, leBytesToWord_eq_pack4]
      rcases hR123 with rfl | rfl | rfl
      · simp only [↓reduceIte]; rw [pack4_shift1]
      · simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; rw [pack4_shift2]
      · simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        rw [pack4_shift3]
    | succ k =>
      dsimp only [prevW]
      have hPrev : srcAlW k = pack4 (srcB' (4 - r + 4 * k)) (srcB' (4 - r + 4 * k + 1))
          (srcB' (4 - r + 4 * k + 2)) (srcB' (4 - r + 4 * k + 3)) := by
        dsimp only [srcAlW, srcAlB]; rw [leBytesToWord_eq_pack4]
        rw [Nat.add_assoc (4 - r), Nat.add_assoc (4 - r), Nat.add_assoc (4 - r)]
      rw [hPrev, hSrcJ, leBytesToWord_eq_pack4]
      have h4s : 4 * (k + 1) = 4 * k + 4 := Nat.mul_succ 4 k
      rcases hR123 with rfl | rfl | rfl
      · rw [pack4_shift1, h4s, Nat.add_comm 3 (4 * k), Nat.add_assoc (4 * k),
            Nat.add_assoc (4 * k), Nat.add_assoc (4 * k), Nat.add_comm 3 (4 * k + 4)]
      · rw [pack4_shift2, h4s, Nat.add_comm 2 (4 * k), Nat.add_assoc (4 * k),
            Nat.add_assoc (4 * k), Nat.add_comm 2 (4 * k + 4), Nat.add_assoc (4 * k + 4)]
      · rw [pack4_shift3, h4s, Nat.add_comm 1 (4 * k), Nat.add_assoc (4 * k),
            Nat.add_comm 1 (4 * k + 4), Nat.add_assoc (4 * k + 4), Nat.add_assoc (4 * k + 4)]
  let pLast := dstAl + BitVec.ofNat 32 (4 * (nW - 1))
  have hNWSub1 : nW - 1 + 1 = nW := Nat.sub_add_cancel h1LeNW
  have h4nWLt : 4 * nW < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ dstAl.toNat) hDstAlNW
  have hSpDstOut : (CryptoRegionV2.word dstAl nW outW).asSep =
      (CryptoRegionV2.word dstAl (nW - 1) (leBytesToWord srcB')).asSep ⋆
      (CryptoRegionV2.word pLast 1 (fun i => outW (nW - 1 + i))).asSep := by
    have h := wordRegionV2_split_at dstAl (nW - 1) 1 outW
      (by rw [hNWSub1]; exact Nat.le_of_lt h4nWLt)
    rw [hNWSub1] at h
    rw [h, wordRegionV2_congr dstAl (nW - 1) outW (leBytesToWord srcB') hOutEq]
  have hT0Last : s3.mach.data.regs.get .t0 =
      pack4 (srcB' (4 * nW - r - 4)) (srcB' (4 * nW - r - 3))
            (srcB' (4 * nW - r - 2)) (srcB' (4 * nW - r - 1)) := by
    rw [hT0_3]; dsimp only [srcAlW, srcAlB]; rw [leBytesToWord_eq_pack4]
    rw [show nW - 1 - 1 = nW - 2 from rfl,
        ← nat_sub_sub_add_eq hGe3 hRLt4.2 (by decide : 4 ≤ 4),
        ← nat_sub_sub_add_eq hGe3 hRLt4.2 (by decide : 3 ≤ 4),
        ← nat_sub_sub_add_eq hGe3 hRLt4.2 (by decide : 2 ≤ 4),
        ← nat_sub_sub_add_eq hGe3 hRLt4.2 (by decide : 1 ≤ 4),
        Nat.add_assoc (4 - r), Nat.add_assoc (4 - r), Nat.add_assoc (4 - r),
        Nat.sub_self, Nat.add_zero]
    rfl
  have hT2Last : s3.mach.data.regs.get .t2 = pSfx + (-4#32) := by
    rw [hT2_3]; dsimp only [srcAl, pSfx]; rw [BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (s0 + ·) (by
      rw [← BitVec.ofNat_add]
      have hAdd : 4 - r + 4 * (nW - 1 - 1) + 4 = 4 * nW - r := by
        have h := nat_sub_sub_add_eq hGe3 hRLt4.2 (by decide : 0 ≤ 4)
        rw [Nat.sub_zero, Nat.sub_zero] at h; exact h
      rw [← hAdd, BitVec.ofNat_add (4 - r + 4 * (nW - 1 - 1)) 4, BitVec.add_assoc,
          show BitVec.ofNat 32 4 + (-4#32) = 0#32 by decide, BitVec.add_zero])
  have hCal3 : rfCalleeRegs s3.mach.data.regs = rfCalleeRegs st.mach.data.regs :=
    hC3.trans ((mcCal hSn2).trans hC1)
  let pDstPre := (CryptoRegionV2.word dstAl (nW - 1) (leBytesToWord srcB')).asSep
  let pDstL0 := (CryptoRegionV2.word pLast 1 (fun i => outW (nW - 1 + i))).asSep
  let frLast := pW8' ⋆ pSp12 ⋆ pDstPre ⋆ pSPfx ⋆ pSAl ⋆ fr
  obtain ⟨k4, s4, b8', hB4, hL4, hP4, h1_4, h2_4, h3_4, h4_4, hR4, hSp4, hC4, hM4⟩ :=
    gmc_diff_last env (sp := spBase) (dst := dstAl) (s0 := s0) (nW := nW) (r := r) (rem := rem)
      (b8 := wordBytes stW1) (dstLast := fun i => outW (nW - 1 + i)) (srcB' := srcB') (fr := frLast)
      hGe3 hR123 hRem hSpAl hSpNW hDstAlMod hDstAlNW hS0NW hS0Mod hP3
      (hSp3.trans ((mcSp hSn2).trans hSp1))
      (hA2_3.trans ((mcA2 hSn2).trans hA2_1)) hA3_3
      (hA4_3.trans ((mcA4 hSn2).trans hA4_1)) hA6_3
      (hA7_3.trans ((mcA7 hSn2).trans hA7_1)) hT0Last hT1_3 hT2Last
      ((congrArg CalleeRegs.s0 hCal3).trans hS0) (by
        have hM3' : s3.mach.data.dmem =⋆
            (CryptoRegionV2.word dstAl nW outW).asSep ⋆ pSAl ⋆ frLp := hM3
        rw [hSpDstOut] at hM3'
        dsimp only [frLp, frLast, pDstPre] at hM3' ⊢
        rw [sep_diff_mod4_m3] at hM3'; exact hM3')
  obtain ⟨sw', hSw3, hSpGlue⟩ := word4_glue_8_12 spBase b8' w8' (fun i => stW1 (3 + i))
  have hGlueDst : pDstPre ⋆
      (CryptoRegionV2.word pLast 1 (fun _ => leBytesToWord srcB' (nW - 1))).asSep =
      (CryptoRegionV2.word dstAl nW (leBytesToWord srcB')).asSep := by
    have h := wordRegionV2_split_at dstAl (nW - 1) 1 (leBytesToWord srcB')
      (by rw [hNWSub1]; exact Nat.le_of_lt h4nWLt)
    rw [hNWSub1] at h; rw [h]
    exact congrArg (pDstPre ⋆ ·) (wordRegionV2_congr pLast 1 _ _
      fun i hi => by rw [Nat.lt_one_iff.mp hi, Nat.add_zero])
  have hM4g : s4.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 sw').asSep ⋆
      (CryptoRegionV2.word dstAl nW (leBytesToWord srcB')).asSep ⋆
      (CryptoRegionV2.byte s0 (4 * nW) srcB').asSep ⋆ fr := by
    rw [← hSpGlue, ← hGlueDst, hSplitSrcW]
    dsimp only [frLast] at hM4 ⊢
    rw [sep_diff_mod4_m4] at hM4; exact hM4
  exact ⟨_, s4, sw', hSw3, ((hB1.trans hB2).trans hB3).trans hB4,
    hL4.trans (hL3.trans (hL2.trans hL1)), hP4, h1_4, h2_4, h3_4, h4_4,
    hR4.trans (hR3.trans ((mcRa hSn2).trans hR1)), hSp4, hC4.trans hCal3, hM4g⟩

public section

private theorem gmc_epi (env : MmioEnv 32) {s : MmioState 32} {frame : Mem 32 → Prop}
    {spBase dst src ra : BitVec 32} {n : Nat} {sw : Nat → BitVec 32} {srcB : Nat → UInt8}
    {rf0 : RegFile 32}
    (hSw3 : sw 3 = rf0.get .s0) (hP : s.mach.pc = pc64 0x60013eee#32)
    (hSpS : s.mach.data.regs.get .sp = spBase) (hRaS : s.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0) (hSpAl : spBase.toNat % 4 = 0) (hSpNW : spBase.toNat + 16 < 2 ^ 32)
    (hCalS : { rfCalleeRegs s.mach.data.regs with s0 := rf0.get .s0 } = rfCalleeRegs rf0)
    (hMS : s.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw).asSep ⋆
      (CryptoRegionV2.byte dst n srcB).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) :
    ∃ k st' stackW', Boot0Steps env k s st' ∧ st'.mmioLog = s.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rf0.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.byte dst n srcB).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆
          frame) := by
  have hT1 := chk_g_tr1; have hB1 := chk_g_br1
  let frE := (CryptoRegionV2.byte dst n srcB).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆ frame
  let rE := mkCryptoRegsV2 s.mach.data.regs [(.sp, .ptr 0 spBase 0#32)]
  have hAgE : rE.agrees ⟨.word spBase 4 sw, .empty, .empty, .empty, .empty,
    .empty⟩ s.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, hSpS.trans (BitVec.add_zero _).symm, rfl⟩
  have hMS' : s.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw).asSep ⋆ frE := by
    dsimp only [frE]
    rw [sep_assoc (CryptoRegionV2.word spBase 4 sw).asSep,
        sep_assoc (CryptoRegionV2.word spBase 4 sw).asSep] at hMS
    exact hMS
  obtain ⟨sa, hBa, hLa, hPa, hMa, _, _, _, _, _, _, _, _, _, hRa', hSp', hCal'⟩ :=
    symV2_mk1_snap_pure env tr_g_epi hT1.2.2.2.2.2.2.2.2 (r0 := .word spBase 4 sw)
      (r1 := .word spBase 4 sw) (frame := frE) 0x60013ef2#32
      { rfAluSnap s.mach.data.regs with
        sp := spBase + (0#32 + 16#32), cal := { rfCalleeRegs s.mach.data.regs with s0 := sw 3 } }
      hP hAgE ⟨hSpAl, Nat.le_of_lt hSpNW⟩ hMS' rfl
  obtain ⟨sb, hSb, hLb, hPb, hRb, hDb⟩ :=
    boot0Step_ret env hPa (hRa'.trans hRaS) hRaAl hB1.2.2.2.2.2.2
  exact ⟨_, sb, sw, hBa.trans (boot0Steps_one hSb), hLb.trans hLa, hPb,
    by rw [hRb, hSp', BitVec.zero_add],
    calleeRegs_to_forall (cal_eq_of_rf hRb (hCal'.trans (by rw [hSw3]; exact hCalS))),
    (by rw [hDb]; dsimp only [frE] at hMa; rw [← sep_assoc, ← sep_assoc] at hMa; exact hMa)⟩

private theorem gmc_lt16_branch (env : MmioEnv 32) {s2 : MmioState 32} {frame : Mem 32 → Prop}
    {spBase dst src ra : BitVec 32} {n : Nat} {stW1 : Nat → BitVec 32}
    {dstInit srcB : Nat → UInt8} {rf0 : RegFile 32} (hSw3 : stW1 3 = rf0.get .s0)
    (hP2 : s2.mach.pc = pc64 0x60013ed4#32) (hSp2 : s2.mach.data.regs.get .sp = spBase)
    (hRa2 : s2.mach.data.regs.get .ra = ra)
    (hCal2 : rfCalleeRegs s2.mach.data.regs = rfCalleeRegs rf0)
    (hA0_2 : s2.mach.data.regs.get .a0 = dst) (hA1_2 : s2.mach.data.regs.get .a1 = src)
    (hA2_2 : s2.mach.data.regs.get .a2 = BitVec.ofNat 32 n) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpNW : spBase.toNat + 16 < 2 ^ 32)
    (hDstNW : dst.toNat + n < 2 ^ 32) (hSrcNW : src.toNat + n < 2 ^ 32)
    (hM2 : s2.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stW1).asSep ⋆
      (CryptoRegionV2.byte dst n dstInit).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) :
    ∃ k st' stackW', Boot0Steps env k s2 st' ∧ st'.mmioLog = s2.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rf0.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.byte dst n srcB).asSep ⋆
        (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) := by
  have hT1 := chk_g_tr1; have hB1 := chk_g_br1
  let rf2 := s2.mach.data.regs
  obtain ⟨s3, hB3, hL3, hP3, hD3, h0_3, h1_3, h2_3, h3_3, h4_3, _, _, _, _, hR_3, hSp_3,
    hC_3⟩ :=
    symV2_alu_snap_pure env tr_g_lt16 hT1.2.1 0x60013eda#32
      { rfAluSnap rf2 with a3 := 0#32 + rf2.X10, a4 := rf2.X10 + rf2.X12 } hP2 rfl
  obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bgeu env hP3 hB1.2.2.2.2.2.1 (by decide)
  have hGe0 : (!(s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .a4)) = decide (n = 0) := by
    rw [h0_3.trans hA0_2, h4_3]; change (!(dst.ult (rf2.get .a0 + rf2.get .a2))) = _
    rw [hA0_2, hA2_2]; exact bv32_ult_add_ofNat_eq hDstNW
  have hM4 : s4.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stW1).asSep ⋆
      (CryptoRegionV2.byte dst n dstInit).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆ frame :=
    hD4 ▸ hD3 ▸ hM2
  by_cases hn0 : n = 0
  · subst hn0; simp only [hGe0] at hP4
    rw [byteRegionV2_congr dst 0 dstInit srcB (fun _ h => absurd h (Nat.not_lt_zero _))] at hM4
    obtain ⟨kE, sE, swE, hBE, hLE, hPE, hSpE, hCE, hME⟩ :=
      gmc_epi env (frame := frame) (dst := dst) (src := src) (n := 0) (srcB := srcB) hSw3 hP4
        (get_eq_of_rf hR4 (hSp_3.trans hSp2))
        (get_eq_of_rf hR4 (hR_3.trans hRa2)) hRaAl hSpAl hSpNW
        (by rw [cal_eq_of_rf hR4 (hC_3.trans hCal2)]; rfl) hM4
    exact ⟨_, sE, swE, (hB3.trans (boot0Steps_one hS4)).trans hBE,
      hLE.trans (hL4.trans hL3), hPE, hSpE, hCE, hME⟩
  · simp only [hGe0, decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte] at hP4
    let frT := (CryptoRegionV2.word spBase 4 stW1).asSep ⋆ frame
    obtain ⟨k5, s5, hB5, hL5, hP5, hR5, hSp5, hC5, hM5⟩ :=
      gmc_tail_loop env (dst := dst) (src := src) (m := n) (dst0 := dstInit) (srcB := srcB)
        (fr := frT) (Nat.pos_of_ne_zero hn0) hDstNW (Nat.le_of_lt hSrcNW) hP4
        (get_eq_of_rf hR4 (h1_3.trans hA1_2)) (get_eq_of_rf hR4 (h2_3.trans hA2_2))
        (by rw [hR4, h3_3]; change 0#32 + rf2.get .a0 = dst; rw [hA0_2, BitVec.zero_add])
        (by dsimp only [frT]
            rw [sep_assoc (CryptoRegionV2.word spBase 4 stW1).asSep, sep_comm _ (_ ⋆ _),
                sep_assoc (_ ⋆ _)] at hM4
            exact hM4)
    obtain ⟨kE, sE, swE, hBE, hLE, hPE, hSpE, hCE, hME⟩ :=
      gmc_epi env (frame := frame) (dst := dst) (src := src) (n := n) (srcB := srcB) hSw3 hP5
        (hSp5.trans (get_eq_of_rf hR4 (hSp_3.trans hSp2)))
        (hR5.trans (get_eq_of_rf hR4 (hR_3.trans hRa2))) hRaAl hSpAl hSpNW
        (by rw [hC5, cal_eq_of_rf hR4 (hC_3.trans hCal2)]; rfl)
        (by dsimp only [frT] at hM5
            rw [← sep_assoc, sep_comm _ (CryptoRegionV2.word spBase 4 stW1).asSep,
                ← sep_assoc] at hM5
            exact hM5)
    exact ⟨_, sE, swE, ((hB3.trans (boot0Steps_one hS4)).trans hB5).trans hBE,
      hLE.trans (hL5.trans (hL4.trans hL3)), hPE, hSpE, hCE, hME⟩

/-- **Zero-Assumption Pure-M2 General `memcpy(dst, src, n)` (`0x6001_3df4`, ALL Alignments &
Lengths):** works for ANY `(dst, src, n)` across all 16 alignment pairs (`dst.toNat + n < 2^32`,
`src.toNat + n < 2^32`, `spBase.toNat % 4 = 0`, `spBase.toNat + 16 < 2^32`), preserving `mmioLog`,
all 12 `rvCalleeSaved`, `sp`, `srcB`, and arbitrary `frame` (NO `Bao1xMmioMemLayout` required!). -/
theorem bao1xBoot0_memcpy_any_pure (env : MmioEnv 32) (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase dst src ra : BitVec 32) (n : Nat) (stackW : Nat → BitVec 32)
    (dstInit srcB : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_MEMCPY) (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = src)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 n) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0) (hSpAl : spBase.toNat % 4 = 0) (hSpNW : spBase.toNat + 16 < 2 ^ 32)
    (hDstNW : dst.toNat + n < 2 ^ 32) (hSrcNW : src.toNat + n < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dst n dstInit).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.byte dst n srcB).asSep ⋆
        (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) := by
  have hT1 := chk_g_tr1; have hT3 := chk_g_tr3; have hB1 := chk_g_br1; have hB2 := chk_g_br2
  let rf0 := st.mach.data.regs; let cal0 := rfCalleeRegs rf0
  let stW1 : Nat → BitVec 32 := fun j => if j == 3 then rf0.get .s0 else stackW j
  have hEpi (s : MmioState 32) (sw : Nat → BitVec 32) (hSw3 : sw 3 = rf0.get .s0)
      (hP : s.mach.pc = pc64 0x60013eee#32) (hL : s.mmioLog = st.mmioLog)
      (hSpS : s.mach.data.regs.get .sp = spBase) (hRaS : s.mach.data.regs.get .ra = ra)
      (hCalS : { rfCalleeRegs s.mach.data.regs with s0 := rf0.get .s0 } = cal0)
      (hMS : s.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw).asSep ⋆
        (CryptoRegionV2.byte dst n srcB).asSep ⋆
        (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) :
      ∃ k st' stackW', Boot0Steps env k s st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 16#32 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rf0.get r) ∧
        (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
          (CryptoRegionV2.byte dst n srcB).asSep ⋆
          (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) := by
    obtain ⟨kE, sE, swE, hBE, hLE, hPE, hSpE, hCE, hME⟩ :=
      gmc_epi env hSw3 hP hSpS hRaS hRaAl hSpAl hSpNW hCalS hMS
    exact ⟨kE, sE, swE, hBE, hLE.trans hL, hPE, hSpE, hCE, hME⟩
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 spBase 16#32)]
  have hAg0 : r0.agrees ⟨.word spBase 4 stackW, .empty, .empty, .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, hSp, rfl⟩
  let frSp :=
    (CryptoRegionV2.byte dst n dstInit).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆ frame
  have hMemSp : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆ frSp := by
    dsimp only [frSp]
    rw [sep_assoc (CryptoRegionV2.word spBase 4 stackW).asSep,
        sep_assoc (CryptoRegionV2.word spBase 4 stackW).asSep] at hMem
    exact hMem
  obtain ⟨s1, hB1s, hL1s, hP1, hM1s, h0_1, h1_1, h2_1, h3_1, _, _, _, _, _, hR_1, hSp_1,
    hC_1⟩ :=
    symV2_mk1_snap_pure env tr_g_pre hT1.1 (r0 := .word spBase 4 stackW) (r1 := .word spBase 4 stW1)
      (frame := frSp) 0x60013e6e#32
      { rfAluSnap rf0 with a3 := 16#32, sp := spBase + (16#32 + (-16#32)) }
      hPc hAg0 ⟨hSpAl, Nat.le_of_lt hSpNW⟩ hMemSp rfl
  obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bltu env hP1 hB1.1 (by decide)
  have hNLt : n < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left n dst.toNat) hDstNW
  have hUlt16 : (s1.mach.data.regs.get .a2).ult (s1.mach.data.regs.get .a3) = decide (n < 16) := by
    rw [h2_1.trans hA2, h3_1, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNLt]; rfl
  have hB12 := hB1s.trans (boot0Steps_one hS2)
  have hL12 : s2.mmioLog = st.mmioLog := hL2.trans hL1s
  have hSp2 : s2.mach.data.regs.get .sp = spBase := by
    rw [hR2, hSp_1, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
  have hRa2 : s2.mach.data.regs.get .ra = ra := get_eq_of_rf hR2 (hR_1.trans hRa)
  have hCal2 : rfCalleeRegs s2.mach.data.regs = cal0 := cal_eq_of_rf hR2 hC_1
  have hA0_2 : s2.mach.data.regs.get .a0 = dst := get_eq_of_rf hR2 (h0_1.trans hA0)
  have hA1_2 : s2.mach.data.regs.get .a1 = src := get_eq_of_rf hR2 (h1_1.trans hA1)
  have hA2_2 : s2.mach.data.regs.get .a2 = BitVec.ofNat 32 n := get_eq_of_rf hR2 (h2_1.trans hA2)
  by_cases hLt16 : n < 16
  · simp only [hUlt16, decide_eq_true hLt16, ↓reduceIte] at hP2
    obtain ⟨kE, sE, swE, hBE, hLE, hPE, hSpE, hCE, hME⟩ :=
      gmc_lt16_branch env (frame := frame) (stW1 := stW1) (dstInit := dstInit) (srcB := srcB)
        (rf0 := rf0) rfl (hP2.trans (by decide)) hSp2 hRa2 hCal2 hA0_2 hA1_2 hA2_2 hRaAl hSpAl
        hSpNW hDstNW hSrcNW (by
          rw [hD2]; dsimp only [frSp] at hM1s; rw [← sep_assoc, ← sep_assoc] at hM1s; exact hM1s)
    exact ⟨_, sE, swE, hB12.trans hBE, hLE.trans hL12, hPE, hSpE, hCE, hME⟩
  · simp only [hUlt16, decide_eq_false hLt16, Bool.false_eq_true, ↓reduceIte] at hP2
    have hGe16 : 16 ≤ n := Nat.le_of_not_lt hLt16
    let head : Nat := (4 - dst.toNat % 4) % 4
    have hHeadLt : head < 4 := Nat.mod_lt _ (by decide)
    have hHeadLeN : head ≤ n := Nat.le_trans (Nat.le_of_lt hHeadLt) (Nat.le_trans (by decide) hGe16)
    let rem : Nat := n - head; let nW : Nat := rem / 4; let tail : Nat := rem % 4
    have h12LeRem : 12 ≤ rem :=
      Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hHeadLt) 12) hGe16)
    have hGe3 : 3 ≤ nW := Nat.div_le_div_right (c := 4) h12LeRem
    have hRemPart : 4 * nW + tail = rem := Nat.div_add_mod rem 4
    have hPart : head + (4 * nW + tail) = n := by rw [hRemPart]; exact Nat.add_sub_of_le hHeadLeN
    have h4nWLeRem : 4 * nW ≤ rem := hRemPart ▸ Nat.le_add_right _ tail
    have hRemLt : rem < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le n head) hNLt
    let dstAl : BitVec 32 := dst + BitVec.ofNat 32 head
    let s0 : BitVec 32 := src + BitVec.ofNat 32 head
    let dstEnd : BitVec 32 := dstAl + BitVec.ofNat 32 (4 * nW)
    let srcEnd : BitVec 32 := s0 + BitVec.ofNat 32 (4 * nW)
    let dstB' : Nat → UInt8 := fun i => dstInit (head + i)
    let srcB' : Nat → UInt8 := fun i => srcB (head + i)
    let dstTail0 : Nat → UInt8 := fun i => dstInit (head + 4 * nW + i)
    let srcTail : Nat → UInt8 := fun i => srcB (head + 4 * nW + i)
    have hDstHeadNW : dst.toNat + head < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hHeadLeN _) hDstNW
    have hSrcHeadNW : src.toNat + head < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hHeadLeN _) hSrcNW
    have hDstAlMod : dstAl.toNat % 4 = 0 := by
      dsimp only [dstAl]; rw [bv32_add_ofNat_toNat_vr hDstHeadNW]; exact nat_head_mod4 dst.toNat
    have hDstAlRem : dstAl.toNat + rem < 2 ^ 32 :=
      bv32_add_nw (by rw [Nat.add_sub_of_le hHeadLeN]; exact hDstNW)
    have hDstAlNW : dstAl.toNat + 4 * nW < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left h4nWLeRem _) hDstAlRem
    have hDstTailNW : dstEnd.toNat + tail < 2 ^ 32 :=
      bv32_add_nw (by rw [hRemPart]; exact hDstAlRem)
    have hS0NW : s0.toNat + rem < 2 ^ 32 :=
      bv32_add_nw (by rw [Nat.add_sub_of_le hHeadLeN]; exact hSrcNW)
    have hS04nWNW : s0.toNat + 4 * nW < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left h4nWLeRem _) hS0NW
    have hSplitDst : ∀ (f : Nat → UInt8),
        (CryptoRegionV2.byte dst n f).asSep =
          (CryptoRegionV2.byte dst head f).asSep ⋆
          (CryptoRegionV2.word dstAl nW (leBytesToWord (fun i => f (head + i)))).asSep ⋆
          (CryptoRegionV2.byte dstEnd tail (fun i => f (head + 4 * nW + i))).asSep := fun f => by
      have h1 := byteRegionV2_split_at dst head (4 * nW + tail) f (Nat.le_of_lt (hPart ▸ hNLt))
      rw [hPart] at h1
      have h2 := byteRegionV2_split_at dstAl (4 * nW) tail (fun i => f (head + i))
        (Nat.le_of_lt (hRemPart ▸ hRemLt))
      rw [h1, show dst + BitVec.ofNat 32 head = dstAl from rfl, h2,
          wordRegionV2_leBytesToWord_eq_byte dstAl nW (fun i => f (head + i)),
          byteRegionV2_congr dstEnd tail (fun i => f (head + (4 * nW + i)))
            (fun i => f (head + 4 * nW + i)) (fun i _ => congrArg f (Nat.add_assoc _ _ _).symm),
          ← sep_assoc]
    have hSplitSrc : (CryptoRegionV2.byte src n srcB).asSep =
        (CryptoRegionV2.byte src head srcB).asSep ⋆
        (CryptoRegionV2.byte s0 (4 * nW) srcB').asSep ⋆
        (CryptoRegionV2.byte srcEnd tail srcTail).asSep := by
      have h1 := byteRegionV2_split_at src head (4 * nW + tail) srcB (Nat.le_of_lt (hPart ▸ hNLt))
      rw [hPart] at h1
      have h2 := byteRegionV2_split_at s0 (4 * nW) tail srcB' (Nat.le_of_lt (hRemPart ▸ hRemLt))
      rw [h1, show src + BitVec.ofNat 32 head = s0 from rfl, h2,
          byteRegionV2_congr srcEnd tail (fun i => srcB' (4 * nW + i)) srcTail
            (fun i _ => by dsimp only [srcB', srcTail]; rw [Nat.add_assoc]),
          ← sep_assoc]
    let rf2 := s2.mach.data.regs
    obtain ⟨s3, hB3, hL3, hP3, hD3, h0_3, h1_3, h2_3, _, _, _, h6_3, _, ht6_3, hR_3, hSp_3,
      hC_3⟩ :=
      symV2_alu_snap_pure env tr_g_al hT1.2.2.1 0x60013e7e#32
        { rfAluSnap rf2 with
          a3 := 0#32 - rf2.X10, a6 := (0#32 - rf2.X10) &&& 3#32,
          t6 := rf2.X10 + ((0#32 - rf2.X10) &&& 3#32) } hP2 rfl
    have hA6_3 : s3.mach.data.regs.get .a6 = BitVec.ofNat 32 head := by
      rw [h6_3]; change (0#32 - rf2.get .a0) &&& 3#32 = _; rw [hA0_2]; exact bv32_neg_and3_eq dst
    have hT6_3 : s3.mach.data.regs.get .t6 = dstAl := by
      rw [ht6_3]; change rf2.get .a0 + ((0#32 - rf2.get .a0) &&& 3#32) = _
      rw [hA0_2, bv32_neg_and3_eq dst]
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bgeu env hP3 hB1.2.1 (by decide)
    have hGeHead : (!(s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .t6)) =
        decide (head = 0) := by
      rw [h0_3.trans hA0_2, hT6_3]; exact bv32_ult_add_ofNat_eq hDstHeadNW
    let pRestH := (CryptoRegionV2.byte dstEnd tail dstTail0).asSep ⋆
      (CryptoRegionV2.byte srcEnd tail srcTail).asSep ⋆ frame
    let frH := (CryptoRegionV2.word spBase 4 stW1).asSep ⋆
      (CryptoRegionV2.word dstAl nW (leBytesToWord dstB')).asSep ⋆
      (CryptoRegionV2.byte s0 (4 * nW) srcB').asSep ⋆ pRestH
    have hM4sp : s4.mach.data.dmem =⋆
        (CryptoRegionV2.byte dst head dstInit).asSep ⋆
        (CryptoRegionV2.byte src head srcB).asSep ⋆ frH := by
      have hm : s4.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stW1).asSep ⋆ frSp :=
        hD4 ▸ hD3 ▸ hD2 ▸ hM1s
      dsimp only [frSp] at hm; rw [hSplitDst dstInit, hSplitSrc] at hm
      dsimp only [frH, pRestH, dstB', dstTail0] at hm ⊢
      rw [sep_any_m4sp] at hm; exact hm
    have hAfterHead : ∃ kH sH, Boot0Steps env kH s4 sH ∧ sH.mmioLog = st.mmioLog ∧
        sH.mach.pc = pc64 0x60013e98#32 ∧ sH.mach.data.regs.get .a1 = src ∧
        sH.mach.data.regs.get .a2 = BitVec.ofNat 32 n ∧
        sH.mach.data.regs.get .a6 = BitVec.ofNat 32 head ∧ sH.mach.data.regs.get .t6 = dstAl ∧
        sH.mach.data.regs.get .ra = ra ∧ sH.mach.data.regs.get .sp = spBase ∧
        rfCalleeRegs sH.mach.data.regs = cal0 ∧
        (sH.mach.data.dmem =⋆ (CryptoRegionV2.byte dst head srcB).asSep ⋆
          (CryptoRegionV2.byte src head srcB).asSep ⋆ frH) := by
      by_cases hh : head = 0
      · simp only [hGeHead, decide_eq_true hh, ↓reduceIte] at hP4
        refine ⟨0, s4, .refl _, hL4.trans (hL3.trans hL12), hP4,
          get_eq_of_rf hR4 (h1_3.trans hA1_2), get_eq_of_rf hR4 (h2_3.trans hA2_2),
          get_eq_of_rf hR4 hA6_3, get_eq_of_rf hR4 hT6_3,
          get_eq_of_rf hR4 (hR_3.trans hRa2), get_eq_of_rf hR4 (hSp_3.trans hSp2),
          cal_eq_of_rf hR4 (hC_3.trans hCal2), ?_⟩
        rw [byteRegionV2_congr dst head dstInit srcB
          (fun _ h => absurd (hh ▸ h) (Nat.not_lt_zero _))] at hM4sp
        exact hM4sp
      · simp only [hGeHead, decide_eq_false hh, Bool.false_eq_true, ↓reduceIte] at hP4
        let rf4 := s4.mach.data.regs
        obtain ⟨s5, hB5, hL5, hP5, hD5, _, h1_5, h2_5, h3_5, h4_5, h5_5, h6_5, _, ht6_5,
          hR_5, hSp_5, hC_5⟩ :=
          symV2_alu_snap_pure env tr_g_hpre hT1.2.2.2.1 0x60013e88#32
            { rfAluSnap rf4 with
              a4 := 0#32 + rf4.X16, a3 := 0#32 + rf4.X10, a5 := 0#32 + rf4.X11 }
            hP4 rfl
        obtain ⟨k6, s6, hB6, hL6, hP6, h1_6, h2_6, h6_6, ht6_6, hR6, hSp6, hC6, hM6⟩ :=
          gmc_head_loop env (dst := dst) (src := src) (m := head) (dst0 := dstInit) (srcB := srcB)
            (fr := frH) (Nat.pos_of_ne_zero hh) hDstHeadNW (Nat.le_of_lt hSrcHeadNW) hP5
            (by rw [h3_5]; change 0#32 + s4.mach.data.regs.get .a0 = dst
                rw [hR4, h0_3.trans hA0_2, BitVec.zero_add])
            (by
              rw [h4_5]; change 0#32 + s4.mach.data.regs.get .a6 = _
              rw [hR4, hA6_3, BitVec.zero_add])
            (by rw [h5_5]; change 0#32 + s4.mach.data.regs.get .a1 = src
                rw [hR4, h1_3.trans hA1_2, BitVec.zero_add])
            (hD5 ▸ hM4sp)
        exact ⟨_, s6, hB5.trans hB6, hL6.trans (hL5.trans (hL4.trans (hL3.trans hL12))), hP6,
          h1_6.trans (h1_5.trans (get_eq_of_rf hR4 (h1_3.trans hA1_2))),
          h2_6.trans (h2_5.trans (get_eq_of_rf hR4 (h2_3.trans hA2_2))),
          h6_6.trans (h6_5.trans (get_eq_of_rf hR4 hA6_3)),
          ht6_6.trans (ht6_5.trans (get_eq_of_rf hR4 hT6_3)),
          hR6.trans (hR_5.trans (get_eq_of_rf hR4 (hR_3.trans hRa2))),
          hSp6.trans (hSp_5.trans (get_eq_of_rf hR4 (hSp_3.trans hSp2))),
          hC6.trans (hC_5.trans (cal_eq_of_rf hR4 (hC_3.trans hCal2))), hM6⟩
    obtain ⟨kH, sH, hBH, hLH, hPH, h1H, h2H, h6H, ht6H, hRH, hSpH, hCH, hMH⟩ := hAfterHead
    let r : Nat := s0.toNat % 4
    have hSubRem : BitVec.ofNat 32 n - BitVec.ofNat 32 head = BitVec.ofNat 32 rem := by
      have hSum : BitVec.ofNat 32 head + BitVec.ofNat 32 rem = BitVec.ofNat 32 n := by
        rw [← BitVec.ofNat_add, Nat.add_sub_of_le hHeadLeN]
      rw [← hSum, BitVec.add_comm, BitVec.add_sub_cancel]
    have hS0And3 : s0 &&& 3#32 = BitVec.ofNat 32 r := by
      have hRLt : r < 4 := Nat.mod_lt _ (by decide)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 3 from rfl, BitVec.toNat_ofNat,
          show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (Nat.lt_trans hRLt (by decide))]
    let m4bv := (-4 : Int64).toBitVec.setWidth 32
    let rfH := sH.mach.data.regs
    obtain ⟨s5, hB5, hL5, hP5, hD5, _, _, h2_5, h3_5, h4_5, _, _, h7_5, ht6_5, hR_5, hSp_5,
      hC_5⟩ :=
      symV2_alu_snap_pure env tr_g_mid hT1.2.2.2.2.1 0x60013eac#32
        { rfAluSnap rfH with
          a7 := rfH.X12 - rfH.X16, a4 := (rfH.X12 - rfH.X16) &&& m4bv,
          a2 := (rfH.X11 + rfH.X16) &&& 3#32,
          a3 := rfH.X31 + ((rfH.X12 - rfH.X16) &&& m4bv),
          cal := { rfCalleeRegs rfH with s0 := rfH.X11 + rfH.X16 } } hPH rfl
    have hA2_5 : s5.mach.data.regs.get .a2 = BitVec.ofNat 32 r := by
      rw [h2_5]; change (rfH.get .a1 + rfH.get .a6) &&& 3#32 = _; rw [h1H, h6H]; exact hS0And3
    have hA4_5 : s5.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW) := by
      rw [h4_5]; change (rfH.get .a2 - rfH.get .a6) &&& m4bv = _
      rw [h2H, h6H, hSubRem]; exact bv32_and_neg4_eq hRemLt
    have hA3_5 : s5.mach.data.regs.get .a3 = dstEnd := by
      rw [h3_5]; change rfH.get .t6 + ((rfH.get .a2 - rfH.get .a6) &&& m4bv) = _
      rw [ht6H, h2H, h6H, hSubRem, bv32_and_neg4_eq hRemLt]
    have hA7_5 : s5.mach.data.regs.get .a7 = BitVec.ofNat 32 rem := by
      rw [h7_5]; change rfH.get .a2 - rfH.get .a6 = _; rw [h2H, h6H]; exact hSubRem
    have hT6_5 : s5.mach.data.regs.get .t6 = dstAl := ht6_5.trans ht6H
    have hCal5 : rfCalleeRegs s5.mach.data.regs = { cal0 with s0 := s0 } := by
      rw [hC_5]; have hAdd : rfH.X11 + rfH.X16 = s0 := by
        change rfH.get .a1 + rfH.get .a6 = s0; rw [h1H, h6H]
      rw [hAdd, hCH]
    obtain ⟨s6, hS6, hL6, hP6, hR6, hD6⟩ := boot0Step_bne env hP5 hB1.2.2.1 (by decide)
    have hPref := (((hB12.trans hB3).trans (boot0Steps_one hS4)).trans hBH).trans
      (hB5.trans (boot0Steps_one hS6))
    have hLog6 : s6.mmioLog = st.mmioLog := hL6.trans (hL5.trans hLH)
    have hSp6 : s6.mach.data.regs.get .sp = spBase := get_eq_of_rf hR6 (hSp_5.trans hSpH)
    have hRa6 : s6.mach.data.regs.get .ra = ra := get_eq_of_rf hR6 (hR_5.trans hRH)
    have hCal6 : rfCalleeRegs s6.mach.data.regs = { cal0 with s0 := s0 } := cal_eq_of_rf hR6 hCal5
    let pHeadBoth := (CryptoRegionV2.byte dst head srcB).asSep ⋆
      (CryptoRegionV2.byte src head srcB).asSep
    have hFinishTail : ∀ (sT : MmioState 32) (sw : Nat → BitVec 32) (pcT : BitVec 32)
        (trJmp : McpTrace) (_hChkJ : boot0CheckTrace trJmp)
        (_hBrT : boot0FetchDecode pcT =
          some (4, ⟨.BLTU .a3 .a4 (.int64 (if pcT == 0x60013ece#32 then 16 else (-288)))⟩)),
        (pcT = 0x60013ece#32 ∧ trJmp = tr_g_epj ∨ pcT = 0x60013ffe#32 ∧ trJmp = tr_g_fjmp) →
        sw 3 = rf0.get .s0 → sT.mach.pc = pc64 pcT → sT.mmioLog = st.mmioLog →
        sT.mach.data.regs.get .a1 = srcEnd → sT.mach.data.regs.get .a2 = BitVec.ofNat 32 tail →
        sT.mach.data.regs.get .a3 = dstEnd →
        sT.mach.data.regs.get .a4 = dstEnd + BitVec.ofNat 32 tail →
        sT.mach.data.regs.get .ra = ra → sT.mach.data.regs.get .sp = spBase →
        { rfCalleeRegs sT.mach.data.regs with s0 := rf0.get .s0 } = cal0 →
        (sT.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw).asSep ⋆
          (CryptoRegionV2.word dstAl nW (leBytesToWord srcB')).asSep ⋆
          (CryptoRegionV2.byte s0 (4 * nW) srcB').asSep ⋆ pHeadBoth ⋆ pRestH) →
        ∃ k st' stackW', Boot0Steps env k sT st' ∧ st'.mmioLog = st.mmioLog ∧
          st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 16#32 ∧
          (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rf0.get r) ∧
          (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
            (CryptoRegionV2.byte dst n srcB).asSep ⋆
            (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) := by
      intro sT sw pcT trJmp hChkJ hBrT hCase hSw3 hPT hLT h1T h2T h3T h4T hRT hSpT hCT hMT
      have hPcBr : (pcT + (if pcT == 0x60013ece#32 then (16 : Int64) else
        (-288 : Int64)).toBitVec.setWidth 32).toNat % 2 = 0 := by
        rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      obtain ⟨sU, hSU, hLU, hPU, hRU, hDU⟩ := boot0Step_bltu env hPT hBrT hPcBr
      have hUltT : (sT.mach.data.regs.get .a3).ult (sT.mach.data.regs.get .a4) =
          decide (0 < tail) := by
        rw [h3T, h4T, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr hDstTailNW]
        cases htail : tail with
        | zero => rw [Nat.add_zero, decide_eq_false (Nat.lt_irrefl _)]; rfl
        | succ t =>
          rw [decide_eq_true (Nat.lt_add_of_pos_right (Nat.succ_pos t)),
              decide_eq_true (Nat.succ_pos t)]
      by_cases ht : 0 < tail
      · simp only [hUltT, decide_eq_true ht, ↓reduceIte] at hPU
        have hPU' : sU.mach.pc = pc64 0x60013ede#32 := by
          rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hPU
        let frTail := (CryptoRegionV2.word spBase 4 sw).asSep ⋆
          (CryptoRegionV2.word dstAl nW (leBytesToWord srcB')).asSep ⋆
          (CryptoRegionV2.byte s0 (4 * nW) srcB').asSep ⋆ pHeadBoth ⋆ frame
        have hSrcEndNW : srcEnd.toNat + tail ≤ 2 ^ 32 :=
          bv32_add_nw_le (by rw [hRemPart]; exact hS0NW)
        obtain ⟨kV, sV, hBV, hLV, hPV, hRV, hSpV, hCV, hMV⟩ :=
          gmc_tail_loop env (dst := dstEnd) (src := srcEnd) (m := tail) (dst0 := dstTail0)
            (srcB := srcTail) (fr := frTail) ht hDstTailNW hSrcEndNW hPU'
            (get_eq_of_rf hRU h1T) (get_eq_of_rf hRU h2T) (get_eq_of_rf hRU h3T)
            (by rw [hDU]; dsimp only [pRestH, frTail] at hMT ⊢
                rw [sep_any_to_tail] at hMT; exact hMT)
        have hMV' : sV.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw).asSep ⋆
            (CryptoRegionV2.byte dst n srcB).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆
              frame := by
          rw [hSplitDst srcB, hSplitSrc]
          dsimp only [frTail, pHeadBoth, srcB', srcTail] at hMV ⊢
          rw [← sep_any_to_tail, sep_any_glue_out] at hMV; exact hMV
        obtain ⟨kE, sE, swE, hBE, hLE, hPE, hSpE, hCE, hME⟩ :=
          hEpi sV sw hSw3 hPV (hLV.trans (hLU.trans hLT)) (hSpV.trans (get_eq_of_rf hRU hSpT))
            (hRV.trans (get_eq_of_rf hRU hRT))
            (by rw [hCV, cal_eq_of_rf hRU rfl]; exact hCT) hMV'
        exact ⟨_, sE, swE, ((boot0Steps_one hSU).trans hBV).trans hBE, hLE, hPE, hSpE, hCE, hME⟩
      · have ht0 : tail = 0 := Nat.eq_zero_of_not_pos ht
        simp only [hUltT, decide_eq_false ht, Bool.false_eq_true, ↓reduceIte] at hPU
        have hPUJ : ∃ sV, Boot0Steps env trJmp.length sU sV ∧ sV.mmioLog = sU.mmioLog ∧
            sV.mach.pc = pc64 0x60013eee#32 ∧ sV.mach.data.dmem = sU.mach.data.dmem ∧
            sV.mach.data.regs.get .ra = ra ∧ sV.mach.data.regs.get .sp = spBase ∧
            { rfCalleeRegs sV.mach.data.regs with s0 := rf0.get .s0 } = cal0 := by
          rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · obtain ⟨sV, hBV, hLV, hPV, hDV, _, _, _, _, _, _, _, _, _, hRV, hSpV, hCV⟩ :=
              symV2_alu_snap_pure env _ hChkJ 0x60013eee#32 (rfAluSnap sU.mach.data.regs) hPU rfl
            exact ⟨sV, hBV, hLV, hPV, hDV, hRV.trans (get_eq_of_rf hRU hRT),
              hSpV.trans (get_eq_of_rf hRU hSpT),
              by rw [hCV]; change { rfCalleeRegs sU.mach.data.regs with s0 := rf0.get .s0 } = cal0
                 rw [cal_eq_of_rf hRU rfl]; exact hCT⟩
        obtain ⟨sV, hBV, hLV, hPV, hDV, hRV, hSpV, hCV⟩ := hPUJ
        have hMV' : sV.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw).asSep ⋆
            (CryptoRegionV2.byte dst n srcB).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆
              frame := by
          rw [hDV, hDU, hSplitDst srcB, hSplitSrc]
          have hT0 : (CryptoRegionV2.byte dstEnd tail dstTail0).asSep =
              (CryptoRegionV2.byte dstEnd tail srcTail).asSep :=
            byteRegionV2_congr dstEnd tail dstTail0 srcTail
              (fun _ h => absurd (ht0 ▸ h) (Nat.not_lt_zero _))
          dsimp only [pRestH] at hMT; rw [hT0] at hMT
          dsimp only [pHeadBoth, srcB', srcTail] at hMT ⊢
          rw [sep_any_glue_out] at hMT; exact hMT
        obtain ⟨kE, sE, swE, hBE, hLE, hPE, hSpE, hCE, hME⟩ :=
          hEpi sV sw hSw3 hPV (hLV.trans (hLU.trans hLT)) hSpV hRV hCV hMV'
        exact ⟨_, sE, swE, ((boot0Steps_one hSU).trans hBV).trans hBE, hLE, hPE, hSpE, hCE, hME⟩
    by_cases hr0 : r = 0
    · -- Subpath 2A: `r = 0` (`same-mod4`)
      have hBr6 : (s5.mach.data.regs.get .a2 != s5.mach.data.regs.get .x0) = false := by
        rw [hA2_5, hr0]; rfl
      simp only [hBr6, Bool.false_eq_true, ↓reduceIte] at hP6
      obtain ⟨s7, hS7, hL7, hP7, hR7, hD7⟩ := boot0Step_bgeu env hP6 hB1.2.2.2.1 (by decide)
      have h4nWPos : 0 < 4 * nW :=
        Nat.lt_of_lt_of_le (by decide : 0 < 4 * 3) (Nat.mul_le_mul_left 4 hGe3)
      have hBr7 : (!(s6.mach.data.regs.get .t6).ult (s6.mach.data.regs.get .a3)) = false := by
        rw [get_eq_of_rf hR6 hT6_5, get_eq_of_rf hR6 hA3_5,
            bv32_ult_add_pos h4nWPos hDstAlNW]; rfl
      simp only [hBr7, Bool.false_eq_true, ↓reduceIte] at hP7
      let rf7 := s7.mach.data.regs
      obtain ⟨s8, hB8, hL8, hP8, hD8, _, _, h2_8, h3_8, h4_8, _, _, h7_8, ht6_8, hR_8,
        hSp_8, hC_8⟩ :=
        symV2_alu_snap_pure env tr_g_lp0 hT1.2.2.2.2.2.1 0x60013eb4#32
          { rfAluSnap rf7 with a2 := 0#32 + rf7.X8 } hP7 rfl
      let frW := (CryptoRegionV2.word spBase 4 stW1).asSep ⋆ pHeadBoth ⋆ pRestH
      have hM8 : s8.mach.data.dmem =⋆
          (CryptoRegionV2.word dstAl nW (leBytesToWord dstB')).asSep ⋆
          (CryptoRegionV2.word s0 nW (leBytesToWord srcB')).asSep ⋆ frW := by
        rw [hD8, hD7, hD6, hD5, wordRegionV2_leBytesToWord_eq_byte s0 nW srcB']
        dsimp only [frH, frW, pHeadBoth] at hMH ⊢
        rw [sep_any_mh_to_w] at hMH; exact hMH
      have hSrcV : (CryptoRegionV2.word s0 nW (leBytesToWord srcB')).Valid :=
        ⟨hr0, Nat.le_of_lt hS04nWNW⟩
      obtain ⟨k9, s9, hB9, hL9, hP9, h3_9, h4_9, h7_9, hR9, hSp9, hC9, hM9⟩ :=
        gmc_word_loop env (dst := dstAl) (src := s0) (nW := nW) (dst0 := leBytesToWord dstB')
          (srcW := leBytesToWord srcB') (fr := frW)
          (Nat.lt_of_lt_of_le (by decide : 0 < 3) hGe3) hDstAlMod hDstAlNW hSrcV hP8
          (by rw [h2_8]; have hs0 : rf7.X8 = s0 := congrArg CalleeRegs.s0 (cal_eq_of_rf hR7 hCal6)
              rw [hs0, BitVec.zero_add])
          (h3_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA3_5)))
          (ht6_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hT6_5))) hM8
      let rf9 := s9.mach.data.regs
      obtain ⟨s10, hB10, hL10, hP10, hD10, _, h1_10, h2_10, h3_10, h4_10, _, _, _, _,
        hR_10, hSp_10, hC_10⟩ :=
        symV2_alu_snap_pure env tr_g_ep1 hT1.2.2.2.2.2.2.1 0x60013ece#32
          { rfAluSnap rf9 with
            a1 := rf9.X8 + rf9.X14, a2 := rf9.X17 &&& 3#32, a4 := rf9.X13 + (rf9.X17 &&& 3#32) }
          hP9 rfl
      have hA4_9 : s9.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nW) :=
        h4_9.trans (h4_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA4_5)))
      have hA7_9 : s9.mach.data.regs.get .a7 = BitVec.ofNat 32 rem :=
        h7_9.trans (h7_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA7_5)))
      have hCal9 : rfCalleeRegs s9.mach.data.regs = { cal0 with s0 := s0 } :=
        hC9.trans (hC_8.trans (cal_eq_of_rf hR7 hCal6))
      have hTailEq : BitVec.ofNat 32 rem &&& 3#32 = BitVec.ofNat 32 tail := bv32_and3_eq hRemLt
      obtain ⟨kF, sF, swF, hBF, hLF, hPF, hSpF, hCF, hMF⟩ :=
        hFinishTail s10 stW1 0x60013ece#32 tr_g_epj hT1.2.2.2.2.2.2.2.1 hB1.2.2.2.2.1
          (Or.inl ⟨rfl, rfl⟩) rfl hP10 (hL10.trans (hL9.trans (hL8.trans (hL7.trans hLog6))))
          (by rw [h1_10]; change rf9.get .s0 + rf9.get .a4 = srcEnd
              rw [calS0 hCal9, hA4_9])
          (by rw [h2_10]; change rf9.get .a7 &&& 3#32 = _; rw [hA7_9]; exact hTailEq)
          (h3_10.trans h3_9)
          (by rw [h4_10]; change rf9.get .a3 + (rf9.get .a7 &&& 3#32) = _
              rw [h3_9, hA7_9, hTailEq])
          (hR_10.trans (hR9.trans (hR_8.trans (get_eq_of_rf hR7 hRa6))))
          (hSp_10.trans (hSp9.trans (hSp_8.trans (get_eq_of_rf hR7 hSp6))))
          (by rw [hC_10]; change { rfCalleeRegs s9.mach.data.regs with s0 := rf0.get .s0 } = cal0
              rw [hCal9]; rfl) (by
            rw [hD10]; rw [wordRegionV2_leBytesToWord_eq_byte s0 nW srcB'] at hM9
            dsimp only [frW] at hM9; rw [sep_any_w_to_fin] at hM9; exact hM9)
      exact ⟨_, sF, swF,
        ((((hPref.trans (boot0Steps_one hS7)).trans hB8).trans hB9).trans hB10).trans hBF,
        hLF, hPF, hSpF, hCF, hMF⟩
    · -- Subpath 2B: `r ∈ {1, 2, 3}` (`diff-mod4` via `gmc_diff_mod4`)
      have hRLt4 : r < 4 := Nat.mod_lt _ (by decide)
      have hR123 : r = 1 ∨ r = 2 ∨ r = 3 := nat_r123_of_lt4_ne0 hRLt4 hr0
      have hBr6 : (s5.mach.data.regs.get .a2 != s5.mach.data.regs.get .x0) = true := by
        rw [hA2_5]; rcases hR123 with h | h | h <;> (rw [h]; rfl)
      simp only [hBr6, ↓reduceIte] at hP6
      obtain ⟨k7, s7, sw7, hSw7, hB7, hL7, hP7, h1_7, h2_7, h3_7, h4_7, hR7, hSp7, hC7, hM7⟩ :=
        gmc_diff_mod4 env (spBase := spBase) (dstAl := dstAl) (s0 := s0) (nW := nW) (r := r)
          (rem := rem) (stW1 := stW1) (dstW0 := leBytesToWord dstB') (srcB' := srcB')
          (fr := pHeadBoth ⋆ pRestH) hGe3 hR123 h4nWLeRem hSpAl hSpNW hDstAlMod hDstAlNW hS0NW rfl
          hP6 hSp6 (get_eq_of_rf hR6 hA2_5) (get_eq_of_rf hR6 hA3_5)
          (get_eq_of_rf hR6 hA4_5) (get_eq_of_rf hR6 hA7_5) (get_eq_of_rf hR6 hT6_5)
          (congrArg CalleeRegs.s0 hCal6)
          (by rw [hD6, hD5]; dsimp only [frH, pHeadBoth] at hMH ⊢
              rw [sep_any_mh_to_diff] at hMH; exact hMH)
      obtain ⟨kF, sF, swF, hBF, hLF, hPF, hSpF, hCF, hMF⟩ :=
        hFinishTail s7 sw7 0x60013ffe#32 tr_g_fjmp hT3.2.2.2.2.2.2.2.2 hB2.2.2.2.2.2.2.2
          (Or.inr ⟨rfl, rfl⟩) hSw7 hP7 (hL7.trans hLog6) h1_7 h2_7 h3_7 h4_7 (hR7.trans hRa6) hSp7
          (by rw [hC7, hCal6]; rfl) (by rw [← sep_assoc] at hM7; exact hM7)
      exact ⟨_, sF, swF, (hPref.trans hB7).trans hBF, hLF, hPF, hSpF, hCF, hMF⟩

/-- **Zero-Assumption General `memcpy(dst, src, n)` (`0x6001_3df4`, ALL Alignments & Lengths):**
`Bao1xMmioMemLayout`-preserving corollary of `bao1xBoot0_memcpy_any_pure` when `spBase` and `dst`
lie in SRAM. -/
theorem bao1xBoot0_memcpy_any (env : MmioEnv 32) (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase dst src ra : BitVec 32) (n : Nat) (stackW : Nat → BitVec 32)
    (dstInit srcB : Nat → UInt8)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32) (hA0 : st.mach.data.regs.get .a0 = dst)
    (hA1 : st.mach.data.regs.get .a1 = src) (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSr : InSramSpan spBase 16) (hDstSr : InSramSpan dst n)
    (hSrcNW : src.toNat + n < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dst n dstInit).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.byte dst n srcB).asSep ⋆
        (CryptoRegionV2.byte src n srcB).asSep ⋆ frame) := by
  have hM0 : ((CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dst n dstInit).asSep ⋆
      ((CryptoRegionV2.byte src n srcB).asSep ⋆ frame)) st.mach.data.dmem := by
    rw [sep_assoc _ (CryptoRegionV2.byte src n srcB).asSep frame] at hMem; exact hMem
  rw [LeanQbe.T.sep_iff] at hM0
  rcases hM0 with ⟨mSD, mRest, hU0, hI0, hSD, hRest⟩
  have hM0Eq : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dst n dstInit).asSep ⋆ Eq mRest :=
    (LeanQbe.T.sep_iff ..).mpr ⟨mSD, mRest, hU0, hI0, hSD, rfl⟩
  rw [LeanQbe.T.sep_iff] at hRest
  rcases hRest with ⟨mSrc, mFr, hUr, hIr, hSrc, hFr⟩
  have hM0In : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dst n dstInit).asSep ⋆
      (CryptoRegionV2.byte src n srcB).asSep ⋆ Eq mFr := by
    have h1 : ((CryptoRegionV2.word spBase 4 stackW).asSep ⋆
        (CryptoRegionV2.byte dst n dstInit).asSep ⋆
        ((CryptoRegionV2.byte src n srcB).asSep ⋆ Eq mFr)) st.mach.data.dmem :=
      (LeanQbe.T.sep_iff ..).mpr ⟨mSD, mRest, hU0, hI0, hSD,
        (LeanQbe.T.sep_iff ..).mpr ⟨mSrc, mFr, hUr, hIr, hSrc, rfl⟩⟩
    rw [← sep_assoc] at h1; exact h1
  obtain ⟨k, st', sw', hB, hL, hP, hSp', hC, hM1⟩ :=
    bao1xBoot0_memcpy_any_pure env st (Eq mFr) spBase dst src ra n stackW dstInit srcB
      hPc hSp hA0 hA1 hA2 hRa hRaAl hSpAl (inSramSpan_noWrap hSpSr) (inSramSpan_noWrap hDstSr)
      hSrcNW hM0In
  have hM1' : ((CryptoRegionV2.word spBase 4 sw').asSep ⋆
      (CryptoRegionV2.byte dst n srcB).asSep ⋆
      ((CryptoRegionV2.byte src n srcB).asSep ⋆ Eq mFr)) st'.mach.data.dmem := by
    rw [sep_assoc _ (CryptoRegionV2.byte src n srcB).asSep (Eq mFr)] at hM1; exact hM1
  rw [LeanQbe.T.sep_iff] at hM1'
  rcases hM1' with ⟨mSD', mRest', hU1, hI1, hSD', hRest'⟩
  rw [LeanQbe.T.sep_iff] at hRest'
  rcases hRest' with ⟨mSrc', mFr', hUr', _, hSrc', rfl⟩
  have hSrcEq : mSrc' = mSrc := hSrc'.symm.trans hSrc
  have hRestEq : mRest' = mRest := by rw [← hUr', ← hUr, hSrcEq]
  have hM1Eq : st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw').asSep ⋆
      (CryptoRegionV2.byte dst n srcB).asSep ⋆ Eq mRest :=
    (LeanQbe.T.sep_iff ..).mpr ⟨mSD', mRest', hU1, hI1, hSD', hRestEq.symm⟩
  have hLay' := bao1xMmioMemLayout_of_sram_replace hLay hSpSr hDstSr hM0Eq hM1Eq
  have hM1Out : st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 sw').asSep ⋆
      (CryptoRegionV2.byte dst n srcB).asSep ⋆ (CryptoRegionV2.byte src n srcB).asSep ⋆ frame := by
    have h1 : ((CryptoRegionV2.word spBase 4 sw').asSep ⋆
        (CryptoRegionV2.byte dst n srcB).asSep ⋆
        ((CryptoRegionV2.byte src n srcB).asSep ⋆ frame)) st'.mach.data.dmem :=
      (LeanQbe.T.sep_iff ..).mpr ⟨mSD', mRest', hU1, hI1, hSD',
        (LeanQbe.T.sep_iff ..).mpr ⟨mSrc', mFr, hUr', by rw [hSrcEq]; exact hIr, hSrc', hFr⟩⟩
    rw [← sep_assoc] at h1; exact h1
  exact ⟨k, st', sw', hB, hL, hP, hSp', hC, hLay', hM1Out⟩

/-! ## 5. Specialized Unaligned Corollaries (`40_to3`, `40_from3`, `64_to1`) -/

/-- Alias matching `Boot0Ed25519SigTryFromProof` (`rfl`-identical to `wordBytes`). -/
@[expose] def stfWordBytes (w : Nat → BitVec 32) (i : Nat) : UInt8 :=
  (Int.toBytes 4 (w (i / 4)).toInt).getD (i % 4) 0

/-- Alias matching `Boot0Ed25519SigTryFromProof` (`rfl`-identical to `bytesWord`). -/
@[expose] def stfBytesWord (bs : Nat → UInt8) (i : Nat) : BitVec 32 :=
  BitVec.ofInt 32 (Int.ofBytes [bs (4 * i), bs (4 * i + 1), bs (4 * i + 2), bs (4 * i + 3)])

theorem stfWordRegionV2_eq_byteRegionV2 (base : BitVec 32) (n : Nat) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word base n w).asSep =
      (CryptoRegionV2.byte base (4 * n) (stfWordBytes w)).asSep :=
  wordRegionV2_eq_byteRegionV2 base n w

theorem stfByteRegionV2_eq_wordRegionV2 (base : BitVec 32) (n : Nat) (bs : Nat → UInt8) :
    (CryptoRegionV2.byte base (4 * n) bs).asSep =
      (CryptoRegionV2.word base n (stfBytesWord bs)).asSep :=
  byteRegionV2_eq_wordRegionV2 base n bs

/-- **Unaligned `memcpy(dstBase + 3, srcBase, 40)` (`0x6001_3df4`) on `bao1x-boot0.img`:**
Direct corollary of `bao1xBoot0_memcpy_any_pure`. Produces an 11-word staging buffer `stageW`
satisfying `Shifted3Words srcW stageW`, preserving `sp`, ALL 12 `rvCalleeSaved`, `srcW`, and
exact `frame`. -/
theorem bao1xBoot0_memcpy_unaligned_40_to3 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase dstBase srcBase ra : BitVec 32)
    (stackW dstInit srcW : Nat → BitVec 32) (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase + 3#32) (hA1 : st.mach.data.regs.get .a1 = srcBase)
    (hA2 : st.mach.data.regs.get .a2 = 40#32) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0) (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (_hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 44 < 2 ^ 32)
    (_hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 40 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.word dstBase 11 dstInit).asSep ⋆
      (CryptoRegionV2.word srcBase 10 srcW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' stageW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.word dstBase 11 stageW).asSep ⋆
        (CryptoRegionV2.word srcBase 10 srcW).asSep ⋆ frame) ∧ Shifted3Words srcW stageW := by
  have hDstSp : (CryptoRegionV2.word dstBase 11 dstInit).asSep =
      (CryptoRegionV2.byte dstBase 3 (wordBytes dstInit)).asSep ⋆
      (CryptoRegionV2.byte (dstBase + 3#32) 40 (fun i => wordBytes dstInit (3 + i))).asSep ⋆
      (CryptoRegionV2.byte (dstBase + 43#32) 1 (fun i => wordBytes dstInit (43 + i))).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 dstBase 11 dstInit,
        byteRegionV2_split_at dstBase 3 41 (wordBytes dstInit) (by decide),
        byteRegionV2_split_at (dstBase + BitVec.ofNat 32 3) 40 1 _ (by decide),
        show BitVec.ofNat 32 3 = 3#32 from rfl,
        show dstBase + 3#32 + BitVec.ofNat 32 40 = dstBase + 43#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_congr (dstBase + 43#32) 1 _ (fun i => wordBytes dstInit (43 + i))
          (fun i _ => congrArg (wordBytes dstInit) (Nat.add_assoc 3 40 i).symm),
        ← sep_assoc]
  rw [hDstSp, wordRegionV2_eq_byteRegionV2 srcBase 10 srcW] at hMem
  let fr1 := (CryptoRegionV2.byte dstBase 3 (wordBytes dstInit)).asSep ⋆
    (CryptoRegionV2.byte (dstBase + 43#32) 1 (fun i => wordBytes dstInit (43 + i))).asSep ⋆ frame
  have hDst3NW : (dstBase + 3#32).toNat + 40 < 2 ^ 32 :=
    bv32_add_nw (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 3 + 40 ≤ 44) _) hDstWrap)
  obtain ⟨k, st', sw', hB, hL, hP, hSp', hC, hM⟩ :=
    bao1xBoot0_memcpy_any_pure env st fr1 spBase (dstBase + 3#32) srcBase ra 40 stackW
      (fun i => wordBytes dstInit (3 + i)) (wordBytes srcW) hPc hSp hA0 hA1 hA2 hRa hRaAl hSpAl
      hSpWrap hDst3NW hSrcWrap (by dsimp only [fr1]; rw [sep_unaligned_split3] at hMem; exact hMem)
  let stageB : Nat → UInt8 := fun i =>
    if i < 3 then wordBytes dstInit i else if i < 43 then wordBytes srcW (i - 3)
    else wordBytes dstInit i
  let stageW : Nat → BitVec 32 := leBytesToWord stageB
  have hGlue : (CryptoRegionV2.word dstBase 11 stageW).asSep =
      (CryptoRegionV2.byte dstBase 3 (wordBytes dstInit)).asSep ⋆
      (CryptoRegionV2.byte (dstBase + 3#32) 40 (wordBytes srcW)).asSep ⋆
      (CryptoRegionV2.byte (dstBase + 43#32) 1 (fun i => wordBytes dstInit (43 + i))).asSep := by
    rw [wordRegionV2_leBytesToWord_eq_byte dstBase 11 stageB,
        byteRegionV2_split_at dstBase 3 41 stageB (by decide),
        byteRegionV2_split_at (dstBase + BitVec.ofNat 32 3) 40 1 _ (by decide),
        show BitVec.ofNat 32 3 = 3#32 from rfl,
        show dstBase + 3#32 + BitVec.ofNat 32 40 = dstBase + 43#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_congr dstBase 3 stageB (wordBytes dstInit) (fun i hi => by
          dsimp only [stageB]; simp only [hi, ↓reduceIte]),
        byteRegionV2_congr (dstBase + 3#32) 40 (fun i => stageB (3 + i)) (wordBytes srcW)
          (fun i hi => by
            dsimp only [stageB]
            simp only [Nat.not_lt.mpr (Nat.le_add_right 3 i), Nat.add_lt_add_left hi 3,
              ↓reduceIte, Nat.add_sub_cancel_left]),
        byteRegionV2_congr (dstBase + 43#32) 1 (fun i => stageB (3 + (40 + i)))
          (fun i => wordBytes dstInit (43 + i)) (fun i _ => by
            dsimp only [stageB]; rw [← Nat.add_assoc]
            simp only [Nat.not_lt.mpr (Nat.le_trans (by decide : 3 ≤ 43) (Nat.le_add_right 43 i)),
              Nat.not_lt.mpr (Nat.le_add_right 43 i), ↓reduceIte]),
        ← sep_assoc]
  have hSh : Shifted3Words srcW stageW := by
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · dsimp only [stageW]; rw [leBytesToWord_eq_pack4, pack4_ushr24]
      exact (wordBytes_shr_and srcW 0).1
    · dsimp only [stageW]; rw [leBytesToWord_eq_pack4]
      have hStageMid : ∀ d, d < 4 → stageB (4 * (j + 1) + d) = wordBytes srcW (4 * j + 1 + d) := by
        intro d hd
        have hGe3 : 3 ≤ 4 * (j + 1) + d :=
          Nat.le_trans (by decide : 3 ≤ 4)
            (Nat.le_trans (Nat.le_mul_of_pos_right 4 (Nat.succ_pos j)) (Nat.le_add_right _ d))
        have hLt43 : 4 * (j + 1) + d < 43 :=
          Nat.lt_of_le_of_lt
            (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hj)) (Nat.le_of_lt_succ hd))
            (by decide : 4 * 9 + 3 < 43)
        dsimp only [stageB]
        simp only [Nat.not_lt.mpr hGe3, hLt43, ↓reduceIte]
        rw [Nat.mul_succ, Nat.add_right_comm (4 * j) 4 d, Nat.add_sub_assoc (by decide : 3 ≤ 4),
            show (4 - 3 : Nat) = 1 from rfl, Nat.add_right_comm (4 * j) d 1]
      have hEq : pack4 (stageB (4 * (j + 1))) (stageB (4 * (j + 1) + 1))
          (stageB (4 * (j + 1) + 2)) (stageB (4 * (j + 1) + 3)) =
          pack4 (wordBytes srcW (4 * j + 1)) (wordBytes srcW (4 * j + 2))
            (wordBytes srcW (4 * j + 3)) (wordBytes srcW (4 * (j + 1))) := by
        have h0 := hStageMid 0 (by decide); rw [Nat.add_zero, Nat.add_zero] at h0
        have h1 := hStageMid 1 (by decide)
        have h2 := hStageMid 2 (by decide)
        have h3 := hStageMid 3 (by decide)
        rw [h0, h1, h2, h3, Nat.mul_succ]
      rw [hEq, ← pack4_shift1 (wordBytes srcW (4 * j)) (wordBytes srcW (4 * j + 1))
        (wordBytes srcW (4 * j + 2)) (wordBytes srcW (4 * j + 3))
        (wordBytes srcW (4 * (j + 1))) (wordBytes srcW (4 * (j + 1) + 1))
        (wordBytes srcW (4 * (j + 1) + 2)) (wordBytes srcW (4 * (j + 1) + 3)),
        pack4_wordBytes_eq srcW j, pack4_wordBytes_eq srcW (j + 1)]
    · dsimp only [stageW]; rw [leBytesToWord_eq_pack4]
      have hEq : pack4 (stageB 40) (stageB 41) (stageB 42) (stageB 43) =
          pack4 (wordBytes (fun _ => srcW 9) 1) (wordBytes (fun _ => srcW 9) 2)
            (wordBytes (fun _ => srcW 9) 3) (wordBytes dstInit 43) := by
        dsimp only [stageB, wordBytes]; rfl
      rw [hEq]; exact pack4_and_m24_of_word (srcW 9) (wordBytes dstInit 43)
  refine ⟨k, st', sw', stageW, hB, hL, hP, hSp', hC, ?_, hSh⟩
  rw [hGlue, wordRegionV2_eq_byteRegionV2 srcBase 10 srcW]
  dsimp only [fr1] at hM; rw [← sep_unaligned_split3] at hM; exact hM

/-- **Unaligned `memcpy(dstBase, srcBase + 3, 40)` (`0x6001_3df4`) on `bao1x-boot0.img`:**
Direct corollary of `bao1xBoot0_memcpy_any_pure`. Given an 11-word staging buffer `stageW`
satisfying `Shifted3Words origW stageW`, restores the exact 10-word `origW` at `dstBase`,
preserving `sp`, ALL 12 `rvCalleeSaved`, `stageW`, and exact `frame`. -/
theorem bao1xBoot0_memcpy_unaligned_40_from3 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase dstBase srcBase ra : BitVec 32)
    (stackW dstInit origW stageW : Nat → BitVec 32) (hShifted : Shifted3Words origW stageW)
    (hPc : st.mach.pc = pc64 PC_MEMCPY) (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase)
    (hA1 : st.mach.data.regs.get .a1 = srcBase + 3#32) (hA2 : st.mach.data.regs.get .a2 = 40#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (_hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 40 < 2 ^ 32)
    (_hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 44 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.word dstBase 10 dstInit).asSep ⋆
      (CryptoRegionV2.word srcBase 11 stageW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.word dstBase 10 origW).asSep ⋆
        (CryptoRegionV2.word srcBase 11 stageW).asSep ⋆ frame) := by
  have hSrcSp : (CryptoRegionV2.word srcBase 11 stageW).asSep =
      (CryptoRegionV2.byte srcBase 3 (wordBytes stageW)).asSep ⋆
      (CryptoRegionV2.byte (srcBase + 3#32) 40 (wordBytes origW)).asSep ⋆
      (CryptoRegionV2.byte (srcBase + 43#32) 1 (fun i => wordBytes stageW (43 + i))).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 srcBase 11 stageW,
        byteRegionV2_split_at srcBase 3 41 (wordBytes stageW) (by decide),
        byteRegionV2_split_at (srcBase + BitVec.ofNat 32 3) 40 1 _ (by decide),
        show BitVec.ofNat 32 3 = 3#32 from rfl,
        show srcBase + 3#32 + BitVec.ofNat 32 40 = srcBase + 43#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_congr (srcBase + 3#32) 40 (fun i => wordBytes stageW (3 + i)) (wordBytes origW)
          (shifted3Words_wordBytes_eq hShifted),
        byteRegionV2_congr (srcBase + 43#32) 1 _ (fun i => wordBytes stageW (43 + i))
          (fun i _ => congrArg (wordBytes stageW) (Nat.add_assoc 3 40 i).symm),
        ← sep_assoc]
  rw [hSrcSp, wordRegionV2_eq_byteRegionV2 dstBase 10 dstInit] at hMem
  let fr1 := (CryptoRegionV2.byte srcBase 3 (wordBytes stageW)).asSep ⋆
    (CryptoRegionV2.byte (srcBase + 43#32) 1 (fun i => wordBytes stageW (43 + i))).asSep ⋆ frame
  have hSrc3NW : (srcBase + 3#32).toNat + 40 < 2 ^ 32 :=
    bv32_add_nw (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 3 + 40 ≤ 44) _) hSrcWrap)
  obtain ⟨k, st', sw', hB, hL, hP, hSp', hC, hM⟩ :=
    bao1xBoot0_memcpy_any_pure env st fr1 spBase dstBase (srcBase + 3#32) ra 40 stackW
      (wordBytes dstInit) (wordBytes origW) hPc hSp hA0 hA1 hA2 hRa hRaAl hSpAl
      hSpWrap hDstWrap hSrc3NW (by dsimp only [fr1]; rw [sep_unaligned_src3] at hMem; exact hMem)
  refine ⟨k, st', sw', hB, hL, hP, hSp', hC, ?_⟩
  rw [hSrcSp, wordRegionV2_eq_byteRegionV2 dstBase 10 origW]
  dsimp only [fr1] at hM; rw [← sep_unaligned_src3] at hM; exact hM

/-- **Unaligned `memcpy(dstBase + 1, srcBase, 64)` (`0x6001_3df4`) on `bao1x-boot0.img`:**
Direct corollary of `bao1xBoot0_memcpy_any_pure`. Copies exact 64 bytes `stfWordBytes srcW 0..63`
into `dstBase[1..64]` while preserving `dstInit 0`, `sp`, ALL 12 `rvCalleeSaved`, `srcW`, and
exact `frame`, with ZERO MMIO events. -/
theorem bao1xBoot0_memcpy_unaligned_64_to1 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase dstBase srcBase ra : BitVec 32)
    (stackW srcW : Nat → BitVec 32) (dstInit : Nat → UInt8) (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase + 1#32) (hA1 : st.mach.data.regs.get .a1 = srcBase)
    (hA2 : st.mach.data.regs.get .a2 = 64#32) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0) (hSpAl : spBase.toNat % 4 = 0) (hSpW : spBase.toNat + 16 < 2 ^ 32)
    (_hDstAl : dstBase.toNat % 4 = 0) (hDstW : dstBase.toNat + 65 < 2 ^ 32)
    (_hSrcAl : srcBase.toNat % 4 = 0) (hSrcW : srcBase.toNat + 64 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dstBase 65 dstInit).asSep ⋆
      (CryptoRegionV2.word srcBase 16 srcW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (dstOut : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.byte dstBase 65 dstOut).asSep ⋆
        (CryptoRegionV2.word srcBase 16 srcW).asSep ⋆ frame) ∧
      dstOut 0 = dstInit 0 ∧ (∀ i < 64, dstOut (i + 1) = stfWordBytes srcW i) := by
  have hDstSp : (CryptoRegionV2.byte dstBase 65 dstInit).asSep =
      (CryptoRegionV2.byte dstBase 1 dstInit).asSep ⋆
      (CryptoRegionV2.byte (dstBase + 1#32) 64 (fun i => dstInit (1 + i))).asSep := by
    rw [byteRegionV2_split_at dstBase 1 64 dstInit (by decide)]
  rw [hDstSp, stfWordRegionV2_eq_byteRegionV2 srcBase 16 srcW] at hMem
  let fr1 := (CryptoRegionV2.byte dstBase 1 dstInit).asSep ⋆ frame
  have hDst1NW : (dstBase + 1#32).toNat + 64 < 2 ^ 32 := bv32_add_nw hDstW
  obtain ⟨k, st', sw', hB, hL, hP, hSp', hC, hM⟩ :=
    bao1xBoot0_memcpy_any_pure env st fr1 spBase (dstBase + 1#32) srcBase ra 64 stackW
      (fun i => dstInit (1 + i)) (stfWordBytes srcW) hPc hSp hA0 hA1 hA2 hRa hRaAl hSpAl
      hSpW hDst1NW hSrcW (by dsimp only [fr1]; rw [sep_unaligned_split2] at hMem; exact hMem)
  let dstOut : Nat → UInt8 := fun i => if i = 0 then dstInit 0 else stfWordBytes srcW (i - 1)
  have hGlue : (CryptoRegionV2.byte dstBase 65 dstOut).asSep =
      (CryptoRegionV2.byte dstBase 1 dstInit).asSep ⋆
      (CryptoRegionV2.byte (dstBase + 1#32) 64 (stfWordBytes srcW)).asSep := by
    rw [byteRegionV2_split_at dstBase 1 64 dstOut (by decide),
        show BitVec.ofNat 32 1 = 1#32 from rfl,
        byteRegionV2_congr dstBase 1 dstOut dstInit (fun i hi => by
          rw [Nat.lt_one_iff.mp hi]; rfl),
        byteRegionV2_congr (dstBase + 1#32) 64 (fun i => dstOut (1 + i)) (stfWordBytes srcW)
          (fun i _ => by
            dsimp only [dstOut]
            have hne : 1 + i ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 1) i)
            simp only [hne, ↓reduceIte, Nat.add_sub_cancel_left])]
  refine ⟨k, st', sw', dstOut, hB, hL, hP, hSp', hC, ?_, rfl, fun _ _ => rfl⟩
  rw [hGlue, stfWordRegionV2_eq_byteRegionV2 srcBase 16 srcW]
  dsimp only [fr1] at hM; rw [← sep_unaligned_split2] at hM; exact hM

/-- **Unaligned `memcpy(dstBase, srcBase + 1, 64)` (`0x6001_3df4`) on `bao1x-boot0.img`:**
Direct corollary of `bao1xBoot0_memcpy_any_pure`. Copies bytes `1..65` of a 68-byte buffer `srcB`
at `srcBase` into a 64-byte buffer at `dstBase`, preserving `sp`, ALL 12 `rvCalleeSaved`, `srcB`,
and exact `frame`, with ZERO MMIO events. -/
theorem bao1xBoot0_memcpy_unaligned_64_from1 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase dstBase srcBase ra : BitVec 32) (stackW : Nat → BitVec 32)
    (dstInitB srcB : Nat → UInt8) (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32) (hA0 : st.mach.data.regs.get .a0 = dstBase)
    (hA1 : st.mach.data.regs.get .a1 = srcBase + 1#32) (hA2 : st.mach.data.regs.get .a2 = 64#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (_hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 64 < 2 ^ 32)
    (_hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 68 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dstBase 64 dstInitB).asSep ⋆
      (CryptoRegionV2.byte srcBase 68 srcB).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.byte dstBase 64 (fun j => srcB (j + 1))).asSep ⋆
        (CryptoRegionV2.byte srcBase 68 srcB).asSep ⋆ frame) := by
  have hSrcSp : (CryptoRegionV2.byte srcBase 68 srcB).asSep =
      (CryptoRegionV2.byte srcBase 1 srcB).asSep ⋆
      (CryptoRegionV2.byte (srcBase + 1#32) 64 (fun j => srcB (j + 1))).asSep ⋆
      (CryptoRegionV2.byte (srcBase + 65#32) 3 (fun j => srcB (65 + j))).asSep := by
    rw [byteRegionV2_split_at srcBase 1 67 srcB (by decide),
        byteRegionV2_split_at (srcBase + BitVec.ofNat 32 1) 64 3 _ (by decide),
        show BitVec.ofNat 32 1 = 1#32 from rfl,
        show srcBase + 1#32 + BitVec.ofNat 32 64 = srcBase + 65#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_congr (srcBase + 1#32) 64 _ (fun j => srcB (j + 1))
          (fun j _ => congrArg srcB (Nat.add_comm 1 j)),
        byteRegionV2_congr (srcBase + 65#32) 3 _ (fun j => srcB (65 + j))
          (fun j _ => congrArg srcB (Nat.add_assoc 1 64 j).symm),
        ← sep_assoc]
  rw [hSrcSp] at hMem
  let fr1 := (CryptoRegionV2.byte srcBase 1 srcB).asSep ⋆
    (CryptoRegionV2.byte (srcBase + 65#32) 3 (fun j => srcB (65 + j))).asSep ⋆ frame
  have hSrc1NW : (srcBase + 1#32).toNat + 64 < 2 ^ 32 :=
    bv32_add_nw (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 + 64 ≤ 68) _) hSrcWrap)
  obtain ⟨k, st', sw', hB, hL, hP, hSp', hC, hM⟩ :=
    bao1xBoot0_memcpy_any_pure env st fr1 spBase dstBase (srcBase + 1#32) ra 64 stackW
      dstInitB (fun j => srcB (j + 1)) hPc hSp hA0 hA1 hA2 hRa hRaAl hSpAl
      hSpWrap hDstWrap hSrc1NW (by dsimp only [fr1]; rw [sep_unaligned_src3] at hMem; exact hMem)
  refine ⟨k, st', sw', hB, hL, hP, hSp', hC, ?_⟩
  rw [hSrcSp]
  dsimp only [fr1] at hM; rw [← sep_unaligned_src3] at hM; exact hM

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_any_pure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_any_pure

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_any'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_any

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_unaligned_40_to3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_unaligned_40_to3

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_unaligned_40_from3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_unaligned_40_from3

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_unaligned_64_to1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_unaligned_64_to1

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_unaligned_64_from1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_unaligned_64_from1

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
