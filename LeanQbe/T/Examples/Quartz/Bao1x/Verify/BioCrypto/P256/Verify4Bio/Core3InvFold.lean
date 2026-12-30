/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvFg

/-!
# Core 3 SafeGCD Modular Fold Subroutines (`P256.Verify4Bio.Core3InvFold`)

Exact `CoreIoExec 3` verification of the three shared `s10`-called modular reduction helpers
shared by `iv_update_de` and `shift_left_30_mod` (`p256_verify_mega_c3.S`):
1. `c3_fold_n_exec` (`0x7e4..0x878`): folds signed top limb `t0 *
  2^256` modulo `n256` via `const_KN`.
2. `c3_fold_p_exec` (`0x87c..0x8cc`): folds signed top limb `t0 *
  2^256` modulo `p256` via Solinas masks.
3. `c3_cond_adj_m_exec` (`0x8d0..0x91a`): conditional `+ M` (if `t0 < 0`) or `- M` (if `t0 > 0`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
     readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

private theorem c3fl_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3fl_dec_step (pc : Nat) (rd : Reg) (sz : Nat)
    (hdec : decodeMegaBlock 3 pc 1 = some [(pc, .imm .addi rd rd (-1), sz)])
    (hw : isWritableSReg rd = true) (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = w32 pc + w32 sz ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 rd = getSReg c0 rd + (-1 : Int64).toBitVec.setWidth 32 ∧
      ∀ r, r ≠ rd → getSReg c1 r = getSReg c0 r := by
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi rd rd (-1), sz)]
  let r := evalMegaBlock ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock 3 1 pc ops hdec c0 im0 [] hpc hnt hnp hld (by trivial)
  refine ⟨r.2.2.2, r.1, rfl, hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
    by change c0.pc + w32 sz = w32 pc + w32 sz; rw [hpc],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    by change getSReg { setSReg c0 rd (getSReg c0 rd + (-1 : Int64).toBitVec.setWidth 32)
         with pc := c0.pc + w32 sz } rd = _
       rw [getSReg_with_pc, getSReg_setSReg_same _ hw],
    fun reg hne => by
      change getSReg { setSReg c0 rd _ with pc := _ } reg = getSReg c0 reg
      rw [getSReg_with_pc, getSReg_setSReg_ne _ hne.symm]⟩

private theorem c3fl_dec_nat (k : Nat) :
    w32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 k := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem c3fl_addr_local (p : W32) (off : Nat) (_hlo : megaImageBytes 3 ≤ p.toNat)
    (h4 : p.toNat % 4 = 0) (hhi : p.toNat + 4 * off + 4 ≤ 0x1000) :
    isLocalWordAddr (p + w32 (4 * off)) := by
  have hn : (p + w32 (4 * off)).toNat = p.toNat + 4 * off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨by omega, by omega⟩

private theorem c3fl_addr_stack (p : W32) (off : Nat) (hlo : megaImageBytes 3 ≤ p.toNat)
    (h4 : p.toNat % 4 = 0) (hhi : p.toNat + 4 * off + 4 ≤ 0x1000) :
    isMegaStackWordAddr 3 (p + w32 (4 * off)) := by
  have hn : (p + w32 (4 * off)).toNat = p.toNat + 4 * off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨by omega, by omega, by omega⟩

/-! ## 1. Signed Single-Limb Carry-Step Lemmas -/

private theorem bv32_signed_mul_add_step (t0 k a c : W32)
    (ht : t0.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let pLo := t0 * k
    let pHi := rvMulhsu t0 k
    let s1 := a + pLo
    let c1 : W32 := if s1.ult pLo then 1#32 else 0#32
    let out := s1 + c
    let c2 : W32 := if out.ult c then 1#32 else 0#32
    let c' := c2 + c.sshiftRight 31 + pHi + c1
    (out.toNat : Int) + c'.toInt * 2 ^ 32 =
      (a.toNat : Int) + t0.toInt * (k.toNat : Int) + c.toInt ∧
    c'.toInt.natAbs ≤ 2 ^ 30 := by
  dsimp only
  have hm := bv32_mulhsu_exact t0 k
  have ha1 := bv32_add_carry a (t0 * k)
  have ha2 := bv32_add_carry (a + t0 * k) c
  have hsr := bv32_sshiftRight_31 c
  have hcEq := bv32_toInt_eq c
  have haLt := a.isLt
  have hkLt := k.isLt
  have hcLt := c.isLt
  have hpLt := (t0 * k).isLt
  have houtLt := (a + t0 * k + c).isLt
  let c1 : W32 := if (a + t0 * k).ult (t0 * k) then 1#32 else 0#32
  let c2 : W32 := if (a + t0 * k + c).ult c then 1#32 else 0#32
  have hc1B : c1.toInt = (c1.toNat : Int) ∧ (c1.toNat : Int) ≤ 1 := by
    dsimp only [c1]; split <;> decide
  have hc2B : c2.toInt = (c2.toNat : Int) ∧ (c2.toNat : Int) ≤ 1 := by
    dsimp only [c2]; split <;> decide
  have hc1n : c1.toNat = if (a + t0 * k).ult (t0 * k) then 1 else 0 := by
    dsimp only [c1]; split <;> rfl
  have hc2n : c2.toNat = if (a + t0 * k + c).ult c then 1 else 0 := by
    dsimp only [c2]; split <;> rfl
  have hmB : (t0.toInt * (k.toNat : Int)).natAbs ≤ 2 ^ 30 * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ht (by omega)
  have hadd1 := bv32_add_toInt (x := c2) (y := c.sshiftRight 31)
    (by rw [hc2B.1, hsr]; split <;> omega) (by rw [hc2B.1, hsr]; split <;> omega)
  have hadd2 := bv32_add_toInt (x := c2 + c.sshiftRight 31) (y := rvMulhsu t0 k)
    (by rw [hadd1, hc2B.1, hsr]; split <;> omega) (by rw [hadd1, hc2B.1, hsr]; split <;> omega)
  have hadd3 := bv32_add_toInt (x := c2 + c.sshiftRight 31 + rvMulhsu t0 k) (y := c1)
    (by rw [hadd2, hadd1, hc2B.1, hc1B.1, hsr]; split <;> omega)
    (by rw [hadd2, hadd1, hc2B.1, hc1B.1, hsr]; split <;> omega)
  have hc'Eq : (c2 + c.sshiftRight 31 + rvMulhsu t0 k + c1).toInt =
      (c2.toNat : Int) + (if c.toInt < 0 then -1 else 0) + (rvMulhsu t0 k).toInt +
      (c1.toNat : Int) := by
    rw [hadd3, hadd2, hadd1, hc2B.1, hc1B.1, hsr]
  have hcNat : (c.toNat : Int) + (if c.toInt < 0 then -1 else 0) * 2 ^ 32 = c.toInt := by
    split at hcEq <;> split <;> omega
  have ha1' : ((a + t0 * k).toNat : Int) + (c1.toNat : Int) * 2 ^ 32 =
      (a.toNat : Int) + ((t0 * k).toNat : Int) := by rw [hc1n]; omega
  have ha2' : ((a + t0 * k + c).toNat : Int) + (c2.toNat : Int) * 2 ^ 32 =
      ((a + t0 * k).toNat : Int) + (c.toNat : Int) := by rw [hc2n]; omega
  have hexact : ((a + t0 * k + c).toNat : Int) +
      (c2 + c.sshiftRight 31 + rvMulhsu t0 k + c1).toInt * 2 ^ 32 =
      (a.toNat : Int) + t0.toInt * (k.toNat : Int) + c.toInt := by
    rw [hc'Eq]
    grobner
  refine ⟨hexact, ?_⟩
  let P := t0.toInt * (k.toNat : Int)
  change P.natAbs ≤ 2 ^ 30 * (2 ^ 32 - 1) at hmB
  change ((a + t0 * k + c).toNat : Int) + _ * 2 ^ 32 = (a.toNat : Int) + P + c.toInt at hexact
  change (c2 + c.sshiftRight 31 + rvMulhsu t0 k + c1).toInt.natAbs ≤ 2 ^ 30
  omega

private theorem bv32_signed_add_carry_step (a c : W32) (_hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let out := a + c
    let c1 : W32 := if out.ult c then 1#32 else 0#32
    let c' := c1 + c.sshiftRight 31
    (out.toNat : Int) + c'.toInt * 2 ^ 32 = (a.toNat : Int) + c.toInt ∧
    c'.toInt.natAbs ≤ 1 := by
  dsimp only
  have ha := bv32_add_carry a c
  have hsr := bv32_sshiftRight_31 c
  have hcEq := bv32_toInt_eq c
  have haLt := a.isLt
  have hcLt := c.isLt
  have houtLt := (a + c).isLt
  let c1 : W32 := if (a + c).ult c then 1#32 else 0#32
  have hc1B : c1.toInt = (c1.toNat : Int) ∧ (c1.toNat : Int) ≤ 1 := by
    dsimp only [c1]; split <;> decide
  have hc1n : c1.toNat = if (a + c).ult c then 1 else 0 := by
    dsimp only [c1]; split <;> rfl
  have hadd := bv32_add_toInt (x := c1) (y := c.sshiftRight 31)
    (by rw [hc1B.1, hsr]; split <;> omega) (by rw [hc1B.1, hsr]; split <;> omega)
  have hcNat : (c.toNat : Int) + (if c.toInt < 0 then -1 else 0) * 2 ^ 32 = c.toInt := by
    split at hcEq <;> split <;> omega
  have ha' : ((a + c).toNat : Int) + (c1.toNat : Int) * 2 ^ 32 =
    (a.toNat : Int) + (c.toNat : Int) := by
    rw [hc1n]; omega
  have hexact : ((a + c).toNat : Int) + (c1 + c.sshiftRight 31).toInt * 2 ^ 32 =
      (a.toNat : Int) + c.toInt := by
    rw [hadd, hc1B.1, hsr]; omega
  refine ⟨hexact, ?_⟩
  change (c1 + c.sshiftRight 31).toInt.natAbs ≤ 1
  rw [hadd, hc1B.1, hsr]
  split <;> omega

private theorem bv32_signed_add2_step (a c s : W32)
    (hc : c.toInt.natAbs ≤ 2 ^ 30) (_hs : s.toInt.natAbs ≤ 2 ^ 30) :
    let s1 := a + c
    let c1 : W32 := if s1.ult c then 1#32 else 0#32
    let t1 := c1 + c.sshiftRight 31
    let out := s1 + s
    let c2 : W32 := if out.ult s then 1#32 else 0#32
    let c' := t1 + s.sshiftRight 31 + c2
    (out.toNat : Int) + c'.toInt * 2 ^ 32 = (a.toNat : Int) + c.toInt + s.toInt ∧
    c'.toInt.natAbs ≤ 2 := by
  dsimp only
  have h1 := bv32_signed_add_carry_step a c hc
  have ha2 := bv32_add_carry (a + c) s
  have hsr := bv32_sshiftRight_31 s
  have hsEq := bv32_toInt_eq s
  have hsLt := s.isLt
  have houtLt := (a + c + s).isLt
  let t1 := (if (a + c).ult c then 1#32 else 0#32) + c.sshiftRight 31
  let c2 : W32 := if (a + c + s).ult s then 1#32 else 0#32
  have hc2B : c2.toInt = (c2.toNat : Int) ∧ (c2.toNat : Int) ≤ 1 := by
    dsimp only [c2]; split <;> decide
  have hc2n : c2.toNat = if (a + c + s).ult s then 1 else 0 := by
    dsimp only [c2]; split <;> rfl
  have ht1B : t1.toInt.natAbs ≤ 1 := h1.2
  have hadd1 := bv32_add_toInt (x := t1) (y := s.sshiftRight 31)
    (by rw [hsr]; split <;> omega) (by rw [hsr]; split <;> omega)
  have hadd2 := bv32_add_toInt (x := t1 + s.sshiftRight 31) (y := c2)
    (by rw [hadd1, hc2B.1, hsr]; split <;> omega) (by rw [hadd1, hc2B.1, hsr]; split <;> omega)
  have hsNat : (s.toNat : Int) + (if s.toInt < 0 then -1 else 0) * 2 ^ 32 = s.toInt := by
    split at hsEq <;> split <;> omega
  have ha2' : ((a + c + s).toNat : Int) + (c2.toNat : Int) * 2 ^ 32 =
      ((a + c).toNat : Int) + (s.toNat : Int) := by rw [hc2n]; omega
  have hexact : ((a + c + s).toNat : Int) + (t1 + s.sshiftRight 31 + c2).toInt * 2 ^ 32 =
      (a.toNat : Int) + c.toInt + s.toInt := by
    rw [hadd2, hadd1, hc2B.1, hsr]
    have he1 : ((a + c).toNat : Int) + t1.toInt * 2 ^ 32 = (a.toNat : Int) + c.toInt := h1.1
    omega
  refine ⟨hexact, ?_⟩
  change (t1 + s.sshiftRight 31 + c2).toInt.natAbs ≤ 2
  rw [hadd2, hadd1, hc2B.1, hsr]
  split <;> omega

private theorem bv32_neg_toInt {x : W32} (hx : x.toInt.natAbs ≤ 2 ^ 30) :
    (0#32 - x).toInt = -x.toInt := by
  have h := bv32_sub_toInt (x := 0#32) (y := x) (by simp; omega) (by simp; omega)
  simpa using h

/-! ## 2. Mod-`N` Single Fold (`0x7e4..0x878`) -/

private noncomputable def c3FoldNInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7e4, .imm .auipc .x11 .x0 0, 4), (0x7e8, .imm .addi .x11 .x11 716, 4),
   (0x7ec, .bin .add .x12 .x0 .x10, 2), (0x7ee, .imm .addi .x6 .x0 0, 2),
   (0x7f0, .imm .addi .x13 .x0 4, 2)]

private noncomputable def c3FoldNLoop1Ops1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x7f2, .lw .x14 .x11 0, 2), (0x7f4, .bin .mul .x15 .x5 .x14, 4),
   (0x7f8, .bin .mulhsu .x3 .x5 .x14, 4), (0x7fc, .imm .srai .x4 .x6 31, 4),
   (0x800, .lw .x14 .x12 0, 2)]
private noncomputable def c3FoldNLoop1Ops2 : List (Nat × MegaMiniOp × Nat) :=
  [(0x802, .bin .add .x14 .x14 .x15, 2), (0x804, .bin .sltu .x15 .x14 .x15, 4),
   (0x808, .bin .add .x14 .x14 .x6, 2), (0x80a, .sw .x14 .x12 0, 2),
   (0x80c, .bin .sltu .x6 .x14 .x6, 4)]
private noncomputable def c3FoldNLoop1Ops3 : List (Nat × MegaMiniOp × Nat) :=
  [(0x810, .bin .add .x6 .x6 .x4, 2), (0x812, .bin .add .x6 .x6 .x3, 2),
   (0x814, .bin .add .x6 .x6 .x15, 2), (0x816, .imm .addi .x11 .x11 4, 2),
   (0x818, .imm .addi .x12 .x12 4, 2)]

private noncomputable def c3FoldNMidInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x81e, .imm .addi .x13 .x0 2, 2)]

private noncomputable def c3FoldNLoop2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x820, .imm .srai .x4 .x6 31, 4), (0x824, .lw .x14 .x12 0, 2),
   (0x826, .bin .add .x14 .x14 .x6, 2), (0x828, .bin .sltu .x6 .x14 .x6, 4),
   (0x82c, .bin .add .x6 .x6 .x4, 2), (0x82e, .sw .x14 .x12 0, 2),
   (0x830, .imm .addi .x12 .x12 4, 2)]

private noncomputable def c3FoldNTopOps1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x836, .bin .sub .x15 .x0 .x5, 4), (0x83a, .imm .srai .x4 .x15 31, 4),
   (0x83e, .imm .srai .x3 .x6 31, 4), (0x842, .lw .x14 .x12 0, 2),
   (0x844, .bin .add .x14 .x14 .x6, 2), (0x846, .bin .sltu .x6 .x14 .x6, 4)]
private noncomputable def c3FoldNTopOps2 : List (Nat × MegaMiniOp × Nat) :=
  [(0x84a, .bin .add .x6 .x6 .x3, 2), (0x84c, .bin .add .x14 .x14 .x15, 2),
   (0x84e, .bin .sltu .x15 .x14 .x15, 4), (0x852, .bin .add .x6 .x6 .x4, 2),
   (0x854, .bin .add .x6 .x6 .x15, 2), (0x856, .sw .x14 .x12 0, 2)]
private noncomputable def c3FoldNTopOps3 : List (Nat × MegaMiniOp × Nat) :=
  [(0x858, .imm .srai .x3 .x5 31, 4), (0x85c, .imm .srai .x4 .x6 31, 4),
   (0x860, .lw .x14 .x12 4, 2), (0x862, .bin .add .x14 .x14 .x6, 2),
   (0x864, .bin .sltu .x6 .x14 .x6, 4), (0x868, .bin .add .x6 .x6 .x4, 2)]
private noncomputable def c3FoldNTopOps4 : List (Nat × MegaMiniOp × Nat) :=
  [(0x86a, .bin .add .x14 .x14 .x5, 2), (0x86c, .bin .sltu .x15 .x14 .x5, 4),
   (0x870, .bin .add .x6 .x6 .x3, 2), (0x872, .bin .add .x5 .x6 .x15, 4),
   (0x876, .sw .x14 .x12 4, 2)]

private theorem cert_foldNInit : decodeMegaBlock 3 0x7e4 5 = some c3FoldNInitOps := by decide
private theorem cert_foldNL1_1 : decodeMegaBlock 3 0x7f2 5 = some c3FoldNLoop1Ops1 := by decide
private theorem cert_foldNL1_2 : decodeMegaBlock 3 0x802 5 = some c3FoldNLoop1Ops2 := by decide
private theorem cert_foldNL1_3 : decodeMegaBlock 3 0x810 5 = some c3FoldNLoop1Ops3 := by decide
private theorem cert_foldND1 :
    decodeMegaBlock 3 0x81a 1 = some [(0x81a, .imm .addi .x13 .x13 (-1), 2)] := by decide
private theorem cert_foldNBr1 : checkBranchAt 3 0x81c 1 .x13 .x0 (-42) 2 = true := by decide
private theorem cert_foldNMInit : decodeMegaBlock 3 0x81e 1 = some c3FoldNMidInitOps := by decide
private theorem cert_foldNL2 : decodeMegaBlock 3 0x820 7 = some c3FoldNLoop2Ops := by decide
private theorem cert_foldND2 :
    decodeMegaBlock 3 0x832 1 = some [(0x832, .imm .addi .x13 .x13 (-1), 2)] := by decide
private theorem cert_foldNBr2 : checkBranchAt 3 0x834 1 .x13 .x0 (-20) 2 = true := by decide
private theorem cert_foldNTop1 : decodeMegaBlock 3 0x836 6 = some c3FoldNTopOps1 := by decide
private theorem cert_foldNTop2 : decodeMegaBlock 3 0x84a 6 = some c3FoldNTopOps2 := by decide
private theorem cert_foldNTop3 : decodeMegaBlock 3 0x858 6 = some c3FoldNTopOps3 := by decide
private theorem cert_foldNTop4 : decodeMegaBlock 3 0x86a 5 = some c3FoldNTopOps4 := by decide
private theorem cert_foldNRet : checkJalrAt 3 0x878 .x26 = true := by decide

private theorem c3_fold_n_loop1_exec (n : Nat) (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    ∀ (c0 : CSt) (im0 : Imem) (pK pW t0 cIn : W32) (ks ws : L32),
      ks.length = n → ws.length = n →
      t0.toInt.natAbs ≤ 2 ^ 30 → cIn.toInt.natAbs ≤ 2 ^ 30 →
      c0.pc = 0x7f2#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x11 = pK → getSReg c0 .x12 = pW → getSReg c0 .x5 = t0 →
      getSReg c0 .x6 = cIn → getSReg c0 .x13 = w32 n →
      pK.toNat % 4 = 0 → pK.toNat + 4 * n ≤ 0x1000 → readWords im0 pK n = ks →
      megaImageBytes 3 ≤ pW.toNat → pW.toNat % 4 = 0 → pW.toNat + 4 * n ≤ 0x1000 →
      readWords im0 pW n = ws →
      (pW.toNat + 4 * n ≤ pK.toNat ∨ pK.toNat + 4 * n ≤ pW.toNat) →
      ∃ tr c1 im1 os cOut,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x81e#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pW.toNat / 4) (pW.toNat / 4 + n) ∧
        os.length = n ∧ readWords im1 pW n = os ∧
        getSReg c1 .x12 = pW + w32 (4 * n) ∧ getSReg c1 .x5 = t0 ∧ getSReg c1 .x6 = cOut ∧
        cOut.toInt.natAbs ≤ 2 ^ 30 ∧
        (words32Nat os : Int) + cOut.toInt * 2 ^ (32 * n) =
          (words32Nat ws : Int) + t0.toInt * (words32Nat ks : Int) + cIn.toInt ∧
        (∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
              r ≠ .x15 → getSReg c1 r = getSReg c0 r) := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction n with
  | zero => omega
  | succ m ih =>
    intro c0 im0 pK pW t0 cIn ks ws hksL hwsL ht hc hpc hnt hnp hld h11 h12 h5 h6 h13
      hk4 hkHi hkRd hwLo hw4' hwHi hwRd hdisj
    rcases ks with _ | ⟨k0, ksTl⟩; · simp at hksL
    rcases ws with _ | ⟨w0, wsTl⟩; · simp at hwsL
    have hksTlL : ksTl.length = m := by simpa using hksL
    have hwsTlL : wsTl.length = m := by simpa using hwsL
    have hk0Rd : im0.readWord (pK.extractLsb' 2 10) = k0 := by
      have h := congrArg List.head? hkRd; rw [readWords_cons im0 pK m (by omega)] at h;
        simpa using h
    have hw0Rd : im0.readWord (pW.extractLsb' 2 10) = w0 := by
      have h := congrArg List.head? hwRd; rw [readWords_cons im0 pW m (by omega)] at h;
        simpa using h
    have hkTlRd : readWords im0 (pK + 4#32) m = ksTl := by
      have h := congrArg List.tail hkRd; rw [readWords_cons im0 pK m (by omega)] at h; simpa using h
    have hwTlRd : readWords im0 (pW + 4#32) m = wsTl := by
      have h := congrArg List.tail hwRd; rw [readWords_cons im0 pW m (by omega)] at h; simpa using h
    have hkLoc : isLocalWordAddr pK := ⟨by omega, hk4⟩
    have hwLoc : isLocalWordAddr pW := by
      have h := c3fl_addr_local pW 0 hwLo hw4' (by omega); simpa using h
    have hwStk : isMegaStackWordAddr 3 pW := by
      have h := c3fl_addr_stack pW 0 hwLo hw4' (by omega); simpa using h
    let outW := w0 + t0 * k0 + cIn
    let c1w : W32 := if (w0 + t0 * k0).ult (t0 * k0) then 1#32 else 0#32
    let c2w : W32 := if outW.ult cIn then 1#32 else 0#32
    let cMid := c2w + cIn.sshiftRight 31 + rvMulhsu t0 k0 + c1w
    let im1 := im0.writeWord (pW.extractLsb' 2 10) outW
    have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    let rB1 := evalMegaBlock c3FoldNLoop1Ops1 c0 im0 []
    have hblkB1 := coreIoExec_of_megaBlock 3 5 0x7f2 c3FoldNLoop1Ops1 cert_foldNL1_1 c0 im0 []
      hpc hnt hnp hld (by simp only [c3FoldNLoop1Ops1, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
        getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero, hkLoc, hwLoc, and_self])
    dsimp only at hblkB1
    obtain ⟨cB1, hcB1⟩ : ∃ c, rB1.1 = c := ⟨_, rfl⟩
    have hpcB1 : cB1.pc = 0x802#32 := hcB1 ▸ by rw [evalMegaBlock_pc, hpc]; decide
    have hntB1 : cB1.trapped = false := hcB1 ▸ (evalMegaBlock_trapped ..).trans hnt
    have hnpB1 : cB1.pendingWb = none := hcB1 ▸ (evalMegaBlock_pendingWb ..).trans hnp
    have hregB1 : getSReg cB1 .x3 = rvMulhsu t0 k0 ∧ getSReg cB1 .x4 = cIn.sshiftRight 31 ∧
        getSReg cB1 .x5 = t0 ∧ getSReg cB1 .x6 = cIn ∧ getSReg cB1 .x11 = pK ∧
        getSReg cB1 .x12 = pW ∧ getSReg cB1 .x13 = w32 (m + 1) ∧
        getSReg cB1 .x14 = w0 ∧ getSReg cB1 .x15 = t0 * k0 := by
      rw [← hcB1]
      simp only [rB1, c3FoldNLoop1Ops1, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
        getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        h11, h12, h5, h6, h13, i64w (0 : Int64) 0#32, BitVec.add_zero, hk0Rd, hw0Rd, hsh31,
        and_self]
    have hfrB1 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x14 → r ≠ .x15 →
        getSReg cB1 r = getSReg c0 r := fun r h3 h4 h14n h15n => by
      rw [← hcB1]
      simp only [rB1, c3FoldNLoop1Ops1, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h3.symm, getSReg_setSReg_ne _ h4.symm,
        getSReg_setSReg_ne _ h14n.symm, getSReg_setSReg_ne _ h15n.symm]
    let rB2 := evalMegaBlock c3FoldNLoop1Ops2 cB1 im0 []
    have hblkB2 := coreIoExec_of_megaBlock 3 5 0x802 c3FoldNLoop1Ops2 cert_foldNL1_2 cB1 im0 []
      hpcB1 hntB1 hnpB1 hld (by simp only [c3FoldNLoop1Ops2, MegaBlockPre, MegaMiniPre,
        execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
        ↓reduceIte, hregB1.2.2.2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero, hwStk, and_self])
    dsimp only at hblkB2
    obtain ⟨cB2, hcB2⟩ : ∃ c, rB2.1 = c := ⟨_, rfl⟩
    have him1 : rB2.2.1 = im1 := by
      simp only [rB2, c3FoldNLoop1Ops2, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        hregB1.2.2.2.1, hregB1.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2,
        i64w (0 : Int64) 0#32, BitVec.add_zero, outW, im1]
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld hwStk
    have hpcB2 : cB2.pc = 0x810#32 := hcB2 ▸ by rw [evalMegaBlock_pc, hpcB1]; decide
    have hntB2 : cB2.trapped = false := hcB2 ▸ (evalMegaBlock_trapped ..).trans hntB1
    have hnpB2 : cB2.pendingWb = none := hcB2 ▸ (evalMegaBlock_pendingWb ..).trans hnpB1
    have hregB2 : getSReg cB2 .x3 = rvMulhsu t0 k0 ∧ getSReg cB2 .x4 = cIn.sshiftRight 31 ∧
        getSReg cB2 .x5 = t0 ∧ getSReg cB2 .x6 = c2w ∧ getSReg cB2 .x11 = pK ∧
        getSReg cB2 .x12 = pW ∧ getSReg cB2 .x13 = w32 (m + 1) ∧ getSReg cB2 .x15 = c1w := by
      rw [← hcB2]
      simp only [rB2, c3FoldNLoop1Ops2, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, hregB1.1, hregB1.2.1, hregB1.2.2.1, hregB1.2.2.2.1,
        hregB1.2.2.2.2.1, hregB1.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.1,
        hregB1.2.2.2.2.2.2.2.2, c1w, c2w, outW, and_self]
    have hfrB2 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
        getSReg cB2 r = getSReg c0 r := fun r h3 h4 h6n h14n h15n => by
      rw [← hcB2]
      simp only [rB2, c3FoldNLoop1Ops2, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h14n.symm,
        getSReg_setSReg_ne _ h15n.symm, hfrB1 r h3 h4 h14n h15n]
    let rB := evalMegaBlock c3FoldNLoop1Ops3 cB2 im1 []
    have hblkB3 := coreIoExec_of_megaBlock 3 5 0x810 c3FoldNLoop1Ops3 cert_foldNL1_3 cB2 im1 []
      hpcB2 hntB2 hnpB2 hld1 (by simp [c3FoldNLoop1Ops3, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkB3
    have hblkB : CoreIoExec 3 ((rB1.2.2.2 ++ rB2.2.2.2) ++ rB.2.2.2)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      ((hblkB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB1 ▸ h.1, h.2.1⟩)).trans
        (hblkB2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB2 ▸ h.1, him1 ▸ h.2.1⟩))).trans
        (hblkB3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
    have hcmB : commProj ((rB1.2.2.2 ++ rB2.2.2.2) ++ rB.2.2.2) = [] := by
      dsimp only [rB1, rB2, rB]
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3FoldNLoop1Ops1 (by decide),
        c3_commProj_evalMegaBlock_free c3FoldNLoop1Ops2 (by decide),
        c3_commProj_evalMegaBlock_free c3FoldNLoop1Ops3 (by decide), List.nil_append]
    have hag1 : imemAgreeOutside im0 im1 (pW.toNat / 4) (pW.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hpcB : rB.1.pc = 0x81a#32 := by rw [evalMegaBlock_pc, hpcB2]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB2
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB2
    have hregB : getSReg rB.1 .x5 = t0 ∧ getSReg rB.1 .x6 = cMid ∧
        getSReg rB.1 .x11 = pK + 4#32 ∧ getSReg rB.1 .x12 = pW + 4#32 ∧
        getSReg rB.1 .x13 = w32 (m + 1) := by
      simp only [rB, c3FoldNLoop1Ops3, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hregB2.1, hregB2.2.1,
        hregB2.2.2.1, hregB2.2.2.2.1, hregB2.2.2.2.2.1, hregB2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.1,
        hregB2.2.2.2.2.2.2.2, i64w (4 : Int64) 4#32, cMid, and_self]
    have hfrB : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
        r ≠ .x15 → getSReg rB.1 r = getSReg c0 r := fun r h3 h4 h6n h11n h12n _ h14n h15n => by
      simp only [rB, c3FoldNLoop1Ops3, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h11n.symm,
        getSReg_setSReg_ne _ h12n.symm, hfrB2 r h3 h4 h6n h14n h15n]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h13D, hfrD⟩ :=
      c3fl_dec_step 0x81a .x13 2 cert_foldND1 hw13 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x81c#32 := by rw [hpcD]; decide
    have h13D' : getSReg cD .x13 = w32 m := by rw [h13D, hregB.2.2.2.2, c3fl_dec_nat]
    have hbr := coreIoExec_branch_tgt 3 0x81c 1 .x13 .x0 (-42) 2 0x7f2#32 0x81e#32 cert_foldNBr1
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    have hstep := bv32_signed_mul_add_step t0 k0 w0 cIn ht hc
    cases m with
    | zero =>
      cases ksTl with
      | cons _ _ => simp at hksTlL
      | nil =>
        cases wsTl with
        | cons _ _ => simp at hwsTlL
        | nil =>
          have hcF : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = false := by
            rw [h13D', c3fl_getSReg_x0]; rfl
          have hbr' : CoreIoExec 3 [(0x81c#32, .pure)] (fun c im => c = cD ∧ im = im1)
              (fun c im => c = { cD with pc := 0x81e#32 } ∧ im = im1 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
          refine ⟨_, { cD with pc := 0x81e#32 }, im1, [outW], cMid, ?_,
            (hblkB.trans hexD).trans hbr',
            rfl, hntD, hnpD, hld1, hag1, rfl,
            by simp only [readWords, im1, WordMem.readWord_writeWord_same],
            by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.2.2.1],
            by rw [getSReg_with_pc, hfrD .x5 (by decide), hregB.1],
            by rw [getSReg_with_pc, hfrD .x6 (by decide), hregB.2.1], hstep.2,
            by simpa only [words32Nat, Nat.mul_zero, Nat.add_zero, Nat.mul_one] using hstep.1,
            fun r h3 h4 h6n h11n h12n h13n h14n h15n => by
              rw [getSReg_with_pc, hfrD r h13n, hfrB r h3 h4 h6n h11n h12n h13n h14n h15n]⟩
          simp only [commProj_append,
            hcmB, hcmD,
            show commProj [(0x81c#32, .pure)] = [] from rfl, List.nil_append]
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = true := by
        rw [h13D', c3fl_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
      have hbr' : CoreIoExec 3 [(0x81c#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x7f2#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hk4N : (pK + 4#32).toNat = pK.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hw4N : (pW + 4#32).toNat = pW.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hkTl1 : readWords im1 (pK + 4#32) (m' + 1) = ksTl :=
        (readWords_eq_of_agreeOutside hag1 (by omega) (by omega)
          (by rcases hdisj with h1 | h2; exact Or.inr (by omega); exact Or.inl (by omega))).trans
            hkTlRd
      have hwTl1 : readWords im1 (pW + 4#32) (m' + 1) = wsTl :=
        (readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega))).trans hwTlRd
      obtain ⟨trR, c1, imEnd, osTl, cOut, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hosTlL,
        hrdTl, h12_1, h5_1, h6_1, hcOutB, hlinR, hfrR⟩ :=
        ih (by omega) (by omega) { cD with pc := 0x7f2#32 } im1 (pK + 4#32) (pW + 4#32) t0 cMid
          ksTl wsTl hksTlL hwsTlL ht hstep.2 rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x11 (by decide), hregB.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x5 (by decide), hregB.1])
          (by rw [getSReg_with_pc, hfrD .x6 (by decide), hregB.2.1])
          (by rw [getSReg_with_pc]; exact h13D')
          (by omega) (by omega) hkTl1 (by omega) (by omega) (by omega) hwTl1
          (by rcases hdisj with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
      refine ⟨_, c1, imEnd, outW :: osTl, cOut, ?_,
        ((hblkB.trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagR (by omega) (by omega)),
        by simp [hosTlL],
        by rw [readWords_cons imEnd pW (m' + 1) (by omega), hrdTl]
           have h0 : imEnd.readWord (pW.extractLsb' 2 10) = outW := by
             rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega))]
             exact WordMem.readWord_writeWord_same ..
           rw [h0],
        by rw [h12_1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add,
          BitVec.toNat_ofNat]; omega,
        h5_1, h6_1, hcOutB, ?_,
        fun r h3 h4 h6n h11n h12n h13n h14n h15n => by
          rw [hfrR r h3 h4 h6n h11n h12n h13n h14n h15n, getSReg_with_pc, hfrD r h13n,
            hfrB r h3 h4 h6n h11n h12n h13n h14n h15n]⟩
      · simp only [commProj_append,
          hcmB, hcmD,
          show commProj [(0x81c#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [words32Nat_cons, words32Nat_cons, words32Nat_cons]
        have hp : (2 : Int) ^ (32 * (m' + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, Int.pow_add, Int.mul_comm]
        have hst1 := hstep.1
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl]
        rw [hp]
        grobner

private theorem c3_fold_n_loop2_exec (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    ∀ (c0 : CSt) (im0 : Imem) (pW cIn : W32) (ws : L32),
      ws.length = n → cIn.toInt.natAbs ≤ 2 ^ 30 →
      c0.pc = 0x820#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x12 = pW → getSReg c0 .x6 = cIn → getSReg c0 .x13 = w32 n →
      megaImageBytes 3 ≤ pW.toNat → pW.toNat % 4 = 0 → pW.toNat + 4 * n ≤ 0x1000 →
      readWords im0 pW n = ws →
      ∃ tr c1 im1 os cOut,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x836#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pW.toNat / 4) (pW.toNat / 4 + n) ∧
        os.length = n ∧ readWords im1 pW n = os ∧
        getSReg c1 .x12 = pW + w32 (4 * n) ∧ getSReg c1 .x6 = cOut ∧
        cOut.toInt.natAbs ≤ 1 ∧
        (words32Nat os : Int) + cOut.toInt * 2 ^ (32 * n) = (words32Nat ws : Int) + cIn.toInt ∧
        (∀ r, r ≠ .x4 → r ≠ .x6 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → getSReg c1 r = getSReg c0 r) :=
          by
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  induction n with
  | zero => omega
  | succ m ih =>
    intro c0 im0 pW cIn ws hwsL hc hpc hnt hnp hld h12 h6 h13 hwLo hw4' hwHi hwRd
    rcases ws with _ | ⟨w0, wsTl⟩; · simp at hwsL
    have hwsTlL : wsTl.length = m := by simpa using hwsL
    have hw0Rd : im0.readWord (pW.extractLsb' 2 10) = w0 := by
      have h := congrArg List.head? hwRd; rw [readWords_cons im0 pW m (by omega)] at h;
        simpa using h
    have hwTlRd : readWords im0 (pW + 4#32) m = wsTl := by
      have h := congrArg List.tail hwRd; rw [readWords_cons im0 pW m (by omega)] at h; simpa using h
    have hwLoc : isLocalWordAddr pW := by
      have h := c3fl_addr_local pW 0 hwLo hw4' (by omega); simpa using h
    have hwStk : isMegaStackWordAddr 3 pW := by
      have h := c3fl_addr_stack pW 0 hwLo hw4' (by omega); simpa using h
    let outW := w0 + cIn
    let cMid := (if outW.ult cIn then 1#32 else 0#32) + cIn.sshiftRight 31
    let rB := evalMegaBlock c3FoldNLoop2Ops c0 im0 []
    have hblkB := coreIoExec_of_megaBlock 3 7 0x820 c3FoldNLoop2Ops cert_foldNL2 c0 im0 []
      hpc hnt hnp hld (by simp only [c3FoldNLoop2Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw6,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h12, i64w (0 : Int64) 0#32,
        BitVec.add_zero, hwLoc, hwStk, and_self])
    dsimp only at hblkB
    let im1 := im0.writeWord (pW.extractLsb' 2 10) outW
    have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3FoldNLoop2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw6,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        h12, h6, i64w (0 : Int64) 0#32, BitVec.add_zero, hw0Rd, hsh31, outW, im1]
    have hag1 : imemAgreeOutside im0 im1 (pW.toNat / 4) (pW.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld hwStk
    have hpcB : rB.1.pc = 0x832#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregB : getSReg rB.1 .x6 = cMid ∧ getSReg rB.1 .x12 = pW + 4#32 ∧
        getSReg rB.1 .x13 = w32 (m + 1) := by
      simp only [rB, c3FoldNLoop2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw6,
        getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        h12, h6, h13, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, BitVec.add_zero,
        hw0Rd, hsh31, outW, cMid, and_self]
    have hfrB : ∀ r, r ≠ .x4 → r ≠ .x6 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
        getSReg rB.1 r = getSReg c0 r := fun r h4n h6n h12n _ h14n => by
      simp only [rB, c3FoldNLoop2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h4n.symm, getSReg_setSReg_ne _ h6n.symm,
        getSReg_setSReg_ne _ h12n.symm, getSReg_setSReg_ne _ h14n.symm]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h13D, hfrD⟩ :=
      c3fl_dec_step 0x832 .x13 2 cert_foldND2 hw13 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x834#32 := by rw [hpcD]; decide
    have h13D' : getSReg cD .x13 = w32 m := by rw [h13D, hregB.2.2, c3fl_dec_nat]
    have hbr := coreIoExec_branch_tgt 3 0x834 1 .x13 .x0 (-20) 2 0x820#32 0x836#32 cert_foldNBr2
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    have hstep := bv32_signed_add_carry_step w0 cIn hc
    have hblkB' : CoreIoExec 3 rB.2.2.2 (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = rB.1 ∧ im = im1) :=
      hblkB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)
    cases m with
    | zero =>
      cases wsTl
      · have hcF : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = false := by
          rw [h13D', c3fl_getSReg_x0]; rfl
        have hbr' : CoreIoExec 3 [(0x834#32, .pure)] (fun c im => c = cD ∧ im = im1)
            (fun c im => c = { cD with pc := 0x836#32 } ∧ im = im1 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
        refine ⟨_, { cD with pc := 0x836#32 }, im1, [outW], cMid, ?_,
          (hblkB'.trans hexD).trans hbr',
          rfl, hntD, hnpD, hld1, hag1, rfl,
          by simp only [readWords, im1, WordMem.readWord_writeWord_same],
          by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.1],
          by rw [getSReg_with_pc, hfrD .x6 (by decide), hregB.1], hstep.2,
          by simpa only [words32Nat, Nat.mul_zero, Nat.add_zero, Nat.mul_one] using hstep.1,
          fun r h4n h6n h12n h13n h14n => by
            rw [getSReg_with_pc, hfrD r h13n, hfrB r h4n h6n h12n h13n h14n]⟩
        simp only [rB, commProj_append,
          c3_commProj_evalMegaBlock_free c3FoldNLoop2Ops (by decide), hcmD,
          show commProj [(0x834#32, .pure)] = [] from rfl, List.nil_append]
      · simp at hwsTlL
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = true := by
        rw [h13D', c3fl_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
      have hbr' : CoreIoExec 3 [(0x834#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x820#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hw4N : (pW + 4#32).toNat = pW.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hwTl1 : readWords im1 (pW + 4#32) (m' + 1) = wsTl :=
        (readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega))).trans hwTlRd
      obtain ⟨trR, c1, imEnd, osTl, cOut, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hosTlL,
        hrdTl, h12_1, h6_1, hcOutB, hlinR, hfrR⟩ :=
        ih (by omega) (by omega) { cD with pc := 0x820#32 } im1 (pW + 4#32) cMid wsTl hwsTlL
          (Nat.le_trans hstep.2 (by decide)) rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.1])
          (by rw [getSReg_with_pc, hfrD .x6 (by decide), hregB.1])
          (by rw [getSReg_with_pc]; exact h13D') (by omega) (by omega) (by omega) hwTl1
      refine ⟨_, c1, imEnd, outW :: osTl, cOut, ?_,
        ((hblkB'.trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagR (by omega) (by omega)),
        by simp [hosTlL],
        by rw [readWords_cons imEnd pW (m' + 1) (by omega), hrdTl]
           have h0 : imEnd.readWord (pW.extractLsb' 2 10) = outW := by
             rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega))]
             exact WordMem.readWord_writeWord_same ..
           rw [h0],
        by rw [h12_1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add,
          BitVec.toNat_ofNat]; omega,
        h6_1, hcOutB, ?_,
        fun r h4n h6n h12n h13n h14n => by
          rw [hfrR r h4n h6n h12n h13n h14n, getSReg_with_pc, hfrD r h13n,
            hfrB r h4n h6n h12n h13n h14n]⟩
      · simp only [rB, commProj_append,
          c3_commProj_evalMegaBlock_free c3FoldNLoop2Ops (by decide), hcmD,
          show commProj [(0x834#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [words32Nat_cons, words32Nat_cons]
        have hp : (2 : Int) ^ (32 * (m' + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, Int.pow_add, Int.mul_comm]
        have hst1 := hstep.1
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl]
        rw [hp]
        grobner

theorem c3_fold_n_exec (c0 : CSt) (im0 : Imem) (pOut t0 retPc : W32) (ws : L32)
    (hwsL : ws.length = 8) (ht : t0.toInt.natAbs ≤ 2 ^ 30)
    (hpc : c0.pc = 0x7e4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (h10 : getSReg c0 .x10 = pOut) (h5 : getSReg c0 .x5 = t0)
    (h26 : getSReg c0 .x26 = retPc) (hretEv : retPc &&& ~~~1#32 = retPc)
    (hoLo : megaImageBytes 3 ≤ pOut.toNat) (ho4 : pOut.toNat % 4 = 0)
    (hoHi : pOut.toNat + 32 ≤ 0x1000) (hoRd : readWords im0 pOut 8 = ws) :
    ∃ tr c1 im1 os t1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = retPc ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + 8) ∧
      os.length = 8 ∧ readWords im1 pOut 8 = os ∧
      getSReg c1 .x10 = pOut ∧ getSReg c1 .x5 = t1 ∧
      t1.toInt.natAbs ≤ 1 ∧
      (words32Nat os : Int) + t1.toInt * 2 ^ 256 =
        (words32Nat ws : Int) + t0.toInt * ((2 ^ 256 : Int) - (n256 : Int)) ∧
      -(2 ^ 254 : Int) ≤ (words32Nat os : Int) + t1.toInt * 2 ^ 256 ∧
      (words32Nat os : Int) + t1.toInt * 2 ^ 256 < 2 ^ 256 + 2 ^ 254 ∧
      getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x7 = getSReg c0 .x7 ∧ getSReg c1 .x8 = getSReg c0 .x8 ∧
      getSReg c1 .x9 = getSReg c0 .x9 ∧ getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  -- 1. Init (`0x7e4..0x7f2`)
  let rI := evalMegaBlock c3FoldNInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 5 0x7e4 c3FoldNInitOps cert_foldNInit c0 im0 []
    hpc hnt hnp hld (by simp [c3FoldNInitOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x7f2#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregI : getSReg rI.1 .x11 = 0xab0#32 ∧ getSReg rI.1 .x12 = pOut ∧
      getSReg rI.1 .x5 = t0 ∧ getSReg rI.1 .x6 = 0#32 ∧ getSReg rI.1 .x13 = 4#32 := by
    simp only [rI, c3FoldNInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c3fl_getSReg_x0, BitVec.zero_add, hpc, h10, h5, i64w (0 : Int64) 0#32,
      i64w (4 : Int64) 4#32, i64w (716 : Int64) 716#32, and_self]
    decide
  have hfrI : ∀ r, r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → getSReg rI.1 r = getSReg c0 r :=
    fun r h6n h11n h12n h13n => by
      simp only [rI, c3FoldNInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h11n.symm,
        getSReg_setSReg_ne _ h12n.symm, getSReg_setSReg_ne _ h13n.symm]
  -- 2. Loop 1 (`ws[0..3] += t0 * const_KN[0..3]`)
  have hknRd : readWords im0 0xab0#32 4 = constKNWords := c3_rodata_const_KN hld
  have hknL : constKNWords.length = 4 := by decide
  have hw04 : readWords im0 pOut 4 = ws.take 4 := by
    have h := congrArg (List.take 4) hoRd
    rw [show (8 : Nat) = 4 + 4 by decide, readWords_append im0 pOut 4 4 (by omega)] at h
    simpa [List.take_left' (readWords_length im0 pOut 4)] using h
  have hw48 : readWords im0 (pOut + 16#32) 4 = ws.drop 4 := by
    have h := congrArg (List.drop 4) hoRd
    rw [show (8 : Nat) = 4 + 4 by decide, readWords_append im0 pOut 4 4 (by omega)] at h
    simpa [List.drop_left' (readWords_length im0 pOut 4)] using h
  obtain ⟨trL1, cL1, im1, os1, c1w, hcmL1, hexL1, hpcL1, hntL1, hnpL1, hld1, hag1, hos1L, hrd1,
    h12L1, h5L1, h6L1, hc1B, hlin1, hfrL1⟩ :=
    c3_fold_n_loop1_exec 4 (by decide) (by decide) rI.1 im0 0xab0#32 pOut t0 0#32 constKNWords
      (ws.take 4) hknL (by simp [hwsL]) ht (by decide) hpcI hntI hnpI hld hregI.1 hregI.2.1
      hregI.2.2.1 hregI.2.2.2.1 hregI.2.2.2.2 (by decide) (by decide) hknRd hoLo ho4 (by omega)
      hw04 (Or.inr (Nat.le_trans (by decide : (0xab0#32).toNat + 4 * 4 ≤ megaImageBytes 3) hoLo))
  -- 3. Mid init + Loop 2 (`ws[4..5] += c1w`)
  let rM := evalMegaBlock c3FoldNMidInitOps cL1 im1 []
  have hblkM := coreIoExec_of_megaBlock 3 1 0x81e c3FoldNMidInitOps cert_foldNMInit cL1 im1 []
    hpcL1 hntL1 hnpL1 hld1 (by simp [c3FoldNMidInitOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkM
  have hpcM : rM.1.pc = 0x820#32 := by rw [evalMegaBlock_pc, hpcL1]; decide
  have hntM : rM.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL1
  have hnpM : rM.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL1
  have h13M : getSReg rM.1 .x13 = 2#32 := by
    simp only [rM, c3FoldNMidInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, c3fl_getSReg_x0, BitVec.zero_add, i64w (2 : Int64) 2#32]
  have hfrM : ∀ r, r ≠ .x13 → getSReg rM.1 r = getSReg cL1 r := fun r h13n => by
    simp only [rM, c3FoldNMidInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ h13n.symm]
  have hp16N : (pOut + 16#32).toNat = pOut.toNat + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw46Rd : readWords im1 (pOut + 16#32) 2 = (ws.drop 4).take 2 := by
    have h1 : readWords im1 (pOut + 16#32) 4 = ws.drop 4 :=
      (readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega))).trans hw48
    have h2 := congrArg (List.take 2) h1
    rw [show (4 : Nat) = 2 + 2 by decide, readWords_append im1 (pOut + 16#32) 2 2 (by omega)] at h2
    simpa [List.take_left' (readWords_length im1 (pOut + 16#32) 2)] using h2
  obtain ⟨trL2, cL2, im2, os2, c2w, hcmL2, hexL2, hpcL2, hntL2, hnpL2, hld2, hag2, hos2L, hrd2,
    h12L2, h6L2, hc2B, hlin2, hfrL2⟩ :=
    c3_fold_n_loop2_exec 2 (by decide) (by decide) rM.1 im1 (pOut + 16#32) c1w ((ws.drop 4).take 2)
      (by simp [hwsL]) hc1B hpcM hntM hnpM hld1
      (by rw [hfrM .x12 (by decide), h12L1]) (by rw [hfrM .x6 (by decide), h6L1]) h13M
      (by omega) (by omega) (by omega) hw46Rd
  -- 4. Top limbs 6 and 7 (`0x836..0x878`)
  have hp24Eq : pOut + 16#32 + 8#32 = pOut + 24#32 := by rw [BitVec.add_assoc]; rfl
  have hp28Eq : pOut + 24#32 + 4#32 = pOut + 28#32 := by rw [BitVec.add_assoc]; rfl
  have hp24N : (pOut + 24#32).toNat = pOut.toNat + 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp28N : (pOut + 28#32).toNat = pOut.toNat + 28 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h12L2' : getSReg cL2 .x12 = pOut + 24#32 := by rw [h12L2, hp24Eq]
  have h5L2 : getSReg cL2 .x5 = t0 := by
    rw [hfrL2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hfrM .x5 (by decide), h5L1]
  have hw6Rd : im2.readWord ((pOut + 24#32).extractLsb' 2 10) = ws[6]'(by omega) := by
    have hidx : ((pOut + 24#32).extractLsb' 2 10).toNat = pOut.toNat / 4 + 6 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hp24N, Nat.shiftRight_eq_div_pow]; omega
    rw [hag2 _ (Or.inr (by omega)), hag1 _ (Or.inr (by omega))]
    have h0 := readWords_getElem im0 pOut 8 6 (by decide) (by omega)
    simp only [hoRd] at h0; exact h0.symm
  have hw7Rd : im2.readWord ((pOut + 24#32 + 4#32).extractLsb' 2 10) = ws[7]'(by omega) := by
    rw [hp28Eq]
    have hidx : ((pOut + 28#32).extractLsb' 2 10).toNat = pOut.toNat / 4 + 7 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hp28N, Nat.shiftRight_eq_div_pow]; omega
    rw [hag2 _ (Or.inr (by omega)), hag1 _ (Or.inr (by omega))]
    have h0 := readWords_getElem im0 pOut 8 7 (by decide) (by omega)
    simp only [hoRd] at h0; exact h0.symm
  have hl6Loc : isLocalWordAddr (pOut + 24#32) := c3fl_addr_local pOut 6 hoLo ho4 (by omega)
  have hl6Stk : isMegaStackWordAddr 3 (pOut + 24#32) := c3fl_addr_stack pOut 6 hoLo ho4 (by omega)
  have hl7Loc : isLocalWordAddr (pOut + 24#32 + 4#32) := by
    rw [hp28Eq]; exact c3fl_addr_local pOut 7 hoLo ho4 (by omega)
  have hl7Stk : isMegaStackWordAddr 3 (pOut + 24#32 + 4#32) := by
    rw [hp28Eq]; exact c3fl_addr_stack pOut 7 hoLo ho4 (by omega)
  let w6 := ws[6]'(by omega)
  let w7 := ws[7]'(by omega)
  let negT0 := 0#32 - t0
  let o6 := w6 + c2w + negT0
  let c6 := (if (w6 + c2w).ult c2w then 1#32 else 0#32) + c2w.sshiftRight 31 +
      negT0.sshiftRight 31 + (if o6.ult negT0 then 1#32 else 0#32)
  let o7 := w7 + c6 + t0
  let t1 := (if (w7 + c6).ult c6 then 1#32 else 0#32) + c6.sshiftRight 31 +
      t0.sshiftRight 31 + (if o7.ult t0 then 1#32 else 0#32)
  let im3a := im2.writeWord ((pOut + 24#32).extractLsb' 2 10) o6
  let imEnd := im3a.writeWord ((pOut + 24#32 + 4#32).extractLsb' 2 10) o7
  have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  let rT1 := evalMegaBlock c3FoldNTopOps1 cL2 im2 []
  have hblkT1 := coreIoExec_of_megaBlock 3 6 0x836 c3FoldNTopOps1 cert_foldNTop1 cL2 im2 []
    hpcL2 hntL2 hnpL2 hld2 (by simp only [c3FoldNTopOps1, MegaBlockPre, MegaMiniPre, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h12L2', i64w (0 : Int64) 0#32,
      BitVec.add_zero, hl6Loc, and_self])
  dsimp only at hblkT1
  obtain ⟨cT1, hcT1⟩ : ∃ c, rT1.1 = c := ⟨_, rfl⟩
  have hpcT1 : cT1.pc = 0x84a#32 := hcT1 ▸ by rw [evalMegaBlock_pc, hpcL2]; decide
  have hntT1 : cT1.trapped = false := hcT1 ▸ (evalMegaBlock_trapped ..).trans hntL2
  have hnpT1 : cT1.pendingWb = none := hcT1 ▸ (evalMegaBlock_pendingWb ..).trans hnpL2
  have hregT1 : getSReg cT1 .x3 = c2w.sshiftRight 31 ∧ getSReg cT1 .x4 = negT0.sshiftRight 31 ∧
      getSReg cT1 .x5 = t0 ∧ getSReg cT1 .x6 = (if (w6 + c2w).ult c2w then 1#32 else 0#32) ∧
      getSReg cT1 .x12 = pOut + 24#32 ∧ getSReg cT1 .x14 = w6 + c2w ∧
      getSReg cT1 .x15 = negT0 := by
    rw [← hcT1]
    simp only [rT1, c3FoldNTopOps1, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, c3fl_getSReg_x0, h12L2', h5L2, h6L2, i64w (0 : Int64) 0#32,
      BitVec.add_zero, hw6Rd, hsh31, w6, negT0, and_self]
  have hfrT1 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
      getSReg cT1 r = getSReg cL2 r := fun r h3 h4 h6n h14n h15n => by
    rw [← hcT1]
    simp only [rT1, c3FoldNTopOps1, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ h3.symm, getSReg_setSReg_ne _ h4.symm, getSReg_setSReg_ne _ h6n.symm,
      getSReg_setSReg_ne _ h14n.symm, getSReg_setSReg_ne _ h15n.symm]
  let rT2 := evalMegaBlock c3FoldNTopOps2 cT1 im2 []
  have hblkT2 := coreIoExec_of_megaBlock 3 6 0x84a c3FoldNTopOps2 cert_foldNTop2 cT1 im2 []
    hpcT1 hntT1 hnpT1 hld2 (by simp only [c3FoldNTopOps2, MegaBlockPre, MegaMiniPre, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hregT1.2.2.2.2.1,
      i64w (0 : Int64) 0#32, BitVec.add_zero, hl6Stk, and_self])
  dsimp only at hblkT2
  obtain ⟨cT2, hcT2⟩ : ∃ c, rT2.1 = c := ⟨_, rfl⟩
  have him3a : rT2.2.1 = im3a := by
    simp only [rT2, c3FoldNTopOps2, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, hregT1.2.2.2.2.1, hregT1.2.2.2.2.2.1, hregT1.2.2.2.2.2.2,
      i64w (0 : Int64) 0#32, BitVec.add_zero, o6, im3a]
  have hld3a : MegaImemLoaded 3 im3a := megaImemLoaded_writeWord_stack hld2 hl6Stk
  have hpcT2 : cT2.pc = 0x858#32 := hcT2 ▸ by rw [evalMegaBlock_pc, hpcT1]; decide
  have hntT2 : cT2.trapped = false := hcT2 ▸ (evalMegaBlock_trapped ..).trans hntT1
  have hnpT2 : cT2.pendingWb = none := hcT2 ▸ (evalMegaBlock_pendingWb ..).trans hnpT1
  have hregT2 : getSReg cT2 .x5 = t0 ∧ getSReg cT2 .x6 = c6 ∧ getSReg cT2 .x12 = pOut + 24#32 := by
    rw [← hcT2]
    simp only [rT2, c3FoldNTopOps2, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, hregT1.1, hregT1.2.1, hregT1.2.2.1, hregT1.2.2.2.1,
      hregT1.2.2.2.2.1, hregT1.2.2.2.2.2.1, hregT1.2.2.2.2.2.2, o6, c6, and_self]
  have hfrT2 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
      getSReg cT2 r = getSReg cL2 r := fun r h3 h4 h6n h14n h15n => by
    rw [← hcT2]
    simp only [rT2, c3FoldNTopOps2, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h14n.symm,
      getSReg_setSReg_ne _ h15n.symm, hfrT1 r h3 h4 h6n h14n h15n]
  have hag3a : imemAgreeOutside im2 im3a (pOut.toNat / 4 + 6) (pOut.toNat / 4 + 7) :=
    imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
  have hw7Rd3a : im3a.readWord ((pOut + 24#32 + 4#32).extractLsb' 2 10) = w7 := by
    rw [hag3a _ (Or.inr (by
      have hidx : ((pOut + 24#32 + 4#32).extractLsb' 2 10).toNat = pOut.toNat / 4 + 7 := by
        rw [hp28Eq]; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hp28N,
          Nat.shiftRight_eq_div_pow]; omega
      omega))]
    exact hw7Rd
  let rT3 := evalMegaBlock c3FoldNTopOps3 cT2 im3a []
  have hblkT3 := coreIoExec_of_megaBlock 3 6 0x858 c3FoldNTopOps3 cert_foldNTop3 cT2 im3a []
    hpcT2 hntT2 hnpT2 hld3a (by simp only [c3FoldNTopOps3, MegaBlockPre, MegaMiniPre, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4, reduceCtorEq,
      ↓reduceIte, hregT2.2.2, i64w (4 : Int64) 4#32, hl7Loc, and_self])
  dsimp only at hblkT3
  obtain ⟨cT3, hcT3⟩ : ∃ c, rT3.1 = c := ⟨_, rfl⟩
  have hpcT3 : cT3.pc = 0x86a#32 := hcT3 ▸ by rw [evalMegaBlock_pc, hpcT2]; decide
  have hntT3 : cT3.trapped = false := hcT3 ▸ (evalMegaBlock_trapped ..).trans hntT2
  have hnpT3 : cT3.pendingWb = none := hcT3 ▸ (evalMegaBlock_pendingWb ..).trans hnpT2
  have hregT3 : getSReg cT3 .x3 = t0.sshiftRight 31 ∧ getSReg cT3 .x5 = t0 ∧
      getSReg cT3 .x6 = (if (w7 + c6).ult c6 then 1#32 else 0#32) + c6.sshiftRight 31 ∧
      getSReg cT3 .x12 = pOut + 24#32 ∧ getSReg cT3 .x14 = w7 + c6 := by
    rw [← hcT3]
    simp only [rT3, c3FoldNTopOps3, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      hregT2.1, hregT2.2.1, hregT2.2.2, i64w (4 : Int64) 4#32, hw7Rd3a, hsh31, and_self]
  have hfrT3 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
      getSReg cT3 r = getSReg cL2 r := fun r h3 h4 h6n h14n h15n => by
    rw [← hcT3]
    simp only [rT3, c3FoldNTopOps3, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ h3.symm, getSReg_setSReg_ne _ h4.symm, getSReg_setSReg_ne _ h6n.symm,
      getSReg_setSReg_ne _ h14n.symm, hfrT2 r h3 h4 h6n h14n h15n]
  let rTop := evalMegaBlock c3FoldNTopOps4 cT3 im3a []
  have hblkT4 := coreIoExec_of_megaBlock 3 5 0x86a c3FoldNTopOps4 cert_foldNTop4 cT3 im3a []
    hpcT3 hntT3 hnpT3 hld3a (by simp only [c3FoldNTopOps4, MegaBlockPre, MegaMiniPre, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      hregT3.2.2.2.1, i64w (4 : Int64) 4#32, hl7Stk, and_self])
  dsimp only at hblkT4
  have himEnd : rTop.2.1 = imEnd := by
    simp only [rTop, c3FoldNTopOps4, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hregT3.2.1, hregT3.2.2.2.1,
      hregT3.2.2.2.2, i64w (4 : Int64) 4#32, o7, imEnd]
  have hblkTop : CoreIoExec 3 (((rT1.2.2.2 ++ rT2.2.2.2) ++ rT3.2.2.2) ++ rTop.2.2.2)
      (fun c im => c = cL2 ∧ im = im2) (fun c im => c = rTop.1 ∧ im = imEnd) :=
    (((hblkT1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcT1 ▸ h.1, h.2.1⟩)).trans
      (hblkT2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcT2 ▸ h.1, him3a ▸ h.2.1⟩))).trans
      (hblkT3.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcT3 ▸ h.1, h.2.1⟩))).trans
      (hblkT4.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEnd ▸ h.2.1⟩))
  have hcmTop : commProj (((rT1.2.2.2 ++ rT2.2.2.2) ++ rT3.2.2.2) ++ rTop.2.2.2) = [] := by
    dsimp only [rT1, rT2, rT3, rTop]
    simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3FoldNTopOps1 (by decide),
      c3_commProj_evalMegaBlock_free c3FoldNTopOps2 (by decide),
      c3_commProj_evalMegaBlock_free c3FoldNTopOps3 (by decide),
      c3_commProj_evalMegaBlock_free c3FoldNTopOps4 (by decide), List.nil_append]
  have hag3b : imemAgreeOutside im3a imEnd (pOut.toNat / 4 + 7) (pOut.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord_addr (by rw [hp28Eq]; omega) (by rw [hp28Eq]; omega)
      (by rw [hp28Eq]; omega)
  have hldEnd : MegaImemLoaded 3 imEnd := megaImemLoaded_writeWord_stack hld3a hl7Stk
  have hpcTop : rTop.1.pc = 0x878#32 := by rw [evalMegaBlock_pc, hpcT3]; decide
  have hntTop : rTop.1.trapped = false := (evalMegaBlock_trapped ..).trans hntT3
  have hnpTop : rTop.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpT3
  have h5Top : getSReg rTop.1 .x5 = t1 := by
    simp only [rTop, c3FoldNTopOps4, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hregT3.1, hregT3.2.1, hregT3.2.2.1,
      hregT3.2.2.2.2, o7, t1]
  have hfrTop : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
      getSReg rTop.1 r = getSReg cL2 r := fun r h3 h4 h5n h6n h14n h15n => by
    simp only [rTop, c3FoldNTopOps4, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ h5n.symm, getSReg_setSReg_ne _ h6n.symm,
      getSReg_setSReg_ne _ h14n.symm, getSReg_setSReg_ne _ h15n.symm, hfrT3 r h3 h4 h6n h14n h15n]
  have hfrAll : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      r ≠ .x14 → r ≠ .x15 → getSReg rTop.1 r = getSReg c0 r :=
    fun r h3 h4 h5n h6n h11n h12n h13n h14n h15n => by
      rw [hfrTop r h3 h4 h5n h6n h14n h15n, hfrL2 r h4 h6n h12n h13n h14n, hfrM r h13n,
        hfrL1 r h3 h4 h6n h11n h12n h13n h14n h15n, hfrI r h6n h11n h12n h13n]
  have h26Top : getSReg rTop.1 .x26 = retPc := by
    rw [hfrAll .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h26]
  have hret := coreIoExec_jalr 3 0x878 .x26 cert_foldNRet rTop.1 imEnd hpcTop hntTop hnpTop hldEnd
    (by rw [h26Top]; exact hretEv)
  have hret' : CoreIoExec 3 [(0x878#32, .pure)] (fun c im => c = rTop.1 ∧ im = imEnd)
      (fun c im => c = { rTop.1 with pc := retPc } ∧ im = imEnd ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h26Top] using hret
  -- 5. Assemble 8-word output and exact modular fold equation
  let os := os1 ++ os2 ++ [o6, o7]
  have hosL : os.length = 8 := by simp [os, hos1L, hos2L]
  have hrdOs : readWords imEnd pOut 8 = os := by
    rw [show (8 : Nat) = 4 + 4 by decide, readWords_append imEnd pOut 4 4 (by omega),
      show (4 : Nat) = 2 + 2 by decide, readWords_append imEnd (pOut + 16#32) 2 2 (by omega),
      hp24Eq]
    have hp1 : readWords imEnd pOut 4 = os1 :=
      (readWords_eq_of_agreeOutside hag3b (by omega) (by omega) (Or.inl (by omega))).trans
        ((readWords_eq_of_agreeOutside hag3a (by omega) (by omega) (Or.inl (by omega))).trans
          ((readWords_eq_of_agreeOutside hag2 (by omega) (by omega) (Or.inl (by omega))).trans
            hrd1))
    have hp2 : readWords imEnd (pOut + 16#32) 2 = os2 :=
      (readWords_eq_of_agreeOutside hag3b (by omega) (by omega) (Or.inl (by omega))).trans
        ((readWords_eq_of_agreeOutside hag3a (by omega) (by omega) (Or.inl (by omega))).trans hrd2)
    have hp3 : readWords imEnd (pOut + 24#32) 2 = [o6, o7] := by
      rw [readWords_cons imEnd (pOut + 24#32) 1 (by omega)]
      have h0 : imEnd.readWord ((pOut + 24#32).extractLsb' 2 10) = o6 := by
        rw [hag3b _ (Or.inl (by simp [BitVec.extractLsb', hp24N,
          Nat.shiftRight_eq_div_pow]; omega))]
        exact WordMem.readWord_writeWord_same ..
      have h1 : readWords imEnd (pOut + 24#32 + 4#32) 1 = [o7] := by
        simp only [readWords, imEnd, WordMem.readWord_writeWord_same]
      rw [h0, h1]
    rw [hp1, hp2, hp3]; simp [os]
  have hnegT0 : negT0.toInt = -t0.toInt := bv32_neg_toInt ht
  have hst6 := bv32_signed_add2_step w6 c2w negT0 (Nat.le_trans hc2B (by decide))
    (by rw [hnegT0]; omega)
  have hst7 := bv32_signed_add2_step w7 c6 t0 (Nat.le_trans hst6.2 (by decide)) ht
  have hknVal : (words32Nat constKNWords : Int) + 2 ^ 224 - 2 ^ 192 =
    (2 ^ 256 : Int) - (n256 : Int) := by
    decide
  have hwsSplit : words32Nat ws = words32Nat (ws.take 4) +
      2 ^ 128 * (words32Nat ((ws.drop 4).take 2) + 2 ^ 64 * (w6.toNat + 2 ^ 32 * w7.toNat)) := by
    have h8 : ws = ws.take 4 ++ ((ws.drop 4).take 2 ++ [w6, w7]) := by
      rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
        _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [w6, w7] at hwsL ⊢
    conv => lhs; rw [h8]
    rw [words32Nat_append, words32Nat_append]
    simp [hwsL, words32Nat]
  have hosSplit : words32Nat os = words32Nat os1 +
      2 ^ 128 * (words32Nat os2 + 2 ^ 64 * (o6.toNat + 2 ^ 32 * o7.toNat)) := by
    dsimp only [os]
    rw [List.append_assoc, words32Nat_append, words32Nat_append, hos1L, hos2L]
    simp [words32Nat]
  have hMainEq : (words32Nat os : Int) + t1.toInt * 2 ^ 256 =
      (words32Nat ws : Int) + t0.toInt * ((2 ^ 256 : Int) - (n256 : Int)) := by
    have h1 : (words32Nat os1 : Int) + c1w.toInt * 2 ^ 128 =
        (words32Nat (ws.take 4) : Int) + t0.toInt * (words32Nat constKNWords : Int) := by
      simpa using hlin1
    have h2 : (words32Nat os2 : Int) + c2w.toInt * 2 ^ 64 =
        (words32Nat ((ws.drop 4).take 2) : Int) + c1w.toInt := by
      simpa using hlin2
    have h6e : (o6.toNat : Int) + c6.toInt * 2 ^ 32 = (w6.toNat : Int) + c2w.toInt - t0.toInt := by
      have := hst6.1; rw [hnegT0] at this; exact this
    have h7e : (o7.toNat : Int) + t1.toInt * 2 ^ 32 = (w7.toNat : Int) + c6.toInt + t0.toInt :=
      hst7.1
    rw [← hknVal, hosSplit, hwsSplit]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]
    grobner
  have hRange : -(2 ^ 254 : Int) ≤ (words32Nat os : Int) + t1.toInt * 2 ^ 256 ∧
      (words32Nat os : Int) + t1.toInt * 2 ^ 256 < 2 ^ 256 + 2 ^ 254 := by
    rw [hMainEq]
    have hwLt : words32Nat ws < 2 ^ 256 := words32Nat_lt_pow256 hwsL
    have hdiff : (0 : Int) < (2 ^ 256 : Int) - (n256 : Int) ∧
        (2 ^ 256 : Int) - (n256 : Int) < 2 ^ 224 := by decide
    have hprod : (t0.toInt * ((2 ^ 256 : Int) - (n256 : Int))).natAbs < 2 ^ 254 := by
      rw [Int.natAbs_mul]
      have h1 : ((2 ^ 256 : Int) - (n256 : Int)).natAbs < 2 ^ 224 := by decide
      have h2 := Nat.mul_le_mul ht (Nat.le_of_lt h1)
      have h3 : (2 ^ 30 : Nat) * 2 ^ 224 = 2 ^ 254 := by decide
      by_cases ht0 : t0.toInt.natAbs = 0
      · rw [ht0]; decide
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (by omega)) (by omega)
    omega
  have ht1B : t1.toInt.natAbs ≤ 1 := by
    have hosLt : words32Nat os < 2 ^ 256 := words32Nat_lt_pow256 hosL
    omega
  refine ⟨_, { rTop.1 with pc := retPc }, imEnd, os, t1, ?_,
    (((((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hexL1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkM.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexL2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      hblkTop).trans hret',
    rfl, hntTop, hnpTop, hldEnd,
    imemAgreeOutside_trans
      (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
      (imemAgreeOutside_trans
        (imemAgreeOutside_mono hag2 (by omega) (by omega))
        (imemAgreeOutside_trans
          (imemAgreeOutside_mono hag3a (by omega) (by omega))
          (imemAgreeOutside_mono hag3b (by omega) (Nat.le_refl _)))),
    hosL, hrdOs,
    by rw [getSReg_with_pc, hfrAll .x10 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide), h10],
    by rw [getSReg_with_pc]; exact h5Top, ht1B, hMainEq, hRange.1, hRange.2,
    by rw [getSReg_with_pc]; exact hfrAll .x1 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrAll .x2 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrAll .x7 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrAll .x8 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrAll .x9 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrAll .x27 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3FoldNInitOps (by decide), hcmL1,
    c3_commProj_evalMegaBlock_free c3FoldNMidInitOps (by decide), hcmL2, hcmTop,
    show commProj [(0x878#32, .pure)] = [] from rfl, List.nil_append]

/-! ## 3. Mod-`P` Single Fold (`0x87c..0x8cc`) -/

private noncomputable def c3FoldPInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x87c, .bin .add .x12 .x0 .x10, 2), (0x87e, .imm .addi .x6 .x0 0, 2),
   (0x880, .imm .addi .x3 .x0 0x81, 4), (0x884, .imm .addi .x4 .x0 0x48, 4),
   (0x888, .imm .addi .x13 .x0 8, 2)]

private noncomputable def c3FoldPChk1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x88a, .imm .addi .x15 .x0 0, 2), (0x88c, .imm .andi .x14 .x3 1, 4)]
private noncomputable def c3FoldPPosOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x892, .bin .add .x15 .x0 .x5, 2)]
private noncomputable def c3FoldPChk2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x894, .imm .andi .x14 .x4 1, 4)]
private noncomputable def c3FoldPNegOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x89a, .bin .sub .x15 .x0 .x5, 4)]

private noncomputable def c3FoldPBody1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x89e, .imm .srai .x11 .x6 31, 4), (0x8a2, .lw .x14 .x12 0, 2),
   (0x8a4, .bin .add .x14 .x14 .x6, 2), (0x8a6, .bin .sltu .x6 .x14 .x6, 4),
   (0x8aa, .bin .add .x6 .x6 .x11, 2)]

private noncomputable def c3FoldPBody2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x8ac, .imm .srai .x11 .x15 31, 4), (0x8b0, .bin .add .x14 .x14 .x15, 2),
   (0x8b2, .bin .sltu .x15 .x14 .x15, 4), (0x8b6, .bin .add .x6 .x6 .x11, 2),
   (0x8b8, .bin .add .x6 .x6 .x15, 2)]

private noncomputable def c3FoldPBody3Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x8ba, .sw .x14 .x12 0, 2), (0x8bc, .imm .srli .x3 .x3 1, 4),
   (0x8c0, .imm .srli .x4 .x4 1, 4), (0x8c4, .imm .addi .x12 .x12 4, 2)]

private noncomputable def c3FoldPEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x8ca, .bin .add .x5 .x0 .x6, 2)]

private theorem cert_foldPInit : decodeMegaBlock 3 0x87c 5 = some c3FoldPInitOps := by decide
private theorem cert_foldPChk1 : decodeMegaBlock 3 0x88a 2 = some c3FoldPChk1Ops := by decide
private theorem cert_foldPBr1 : checkBranchAt 3 0x890 0 .x14 .x0 4 2 = true := by decide
private theorem cert_foldPPos : decodeMegaBlock 3 0x892 1 = some c3FoldPPosOps := by decide
private theorem cert_foldPChk2 : decodeMegaBlock 3 0x894 1 = some c3FoldPChk2Ops := by decide
private theorem cert_foldPBr2 : checkBranchAt 3 0x898 0 .x14 .x0 6 2 = true := by decide
private theorem cert_foldPNeg : decodeMegaBlock 3 0x89a 1 = some c3FoldPNegOps := by decide
private theorem cert_foldPBody1 : decodeMegaBlock 3 0x89e 5 = some c3FoldPBody1Ops := by decide
private theorem cert_foldPBody2 : decodeMegaBlock 3 0x8ac 5 = some c3FoldPBody2Ops := by decide
private theorem cert_foldPBody3 : decodeMegaBlock 3 0x8ba 4 = some c3FoldPBody3Ops := by decide
private theorem cert_foldPDec :
    decodeMegaBlock 3 0x8c6 1 = some [(0x8c6, .imm .addi .x13 .x13 (-1), 2)] := by decide
private theorem cert_foldPBr : checkBranchAt 3 0x8c8 1 .x13 .x0 (-62) 2 = true := by decide
private theorem cert_foldPEpi : decodeMegaBlock 3 0x8ca 1 = some c3FoldPEpiOps := by decide
private theorem cert_foldPRet : checkJalrAt 3 0x8cc .x26 = true := by decide

private def foldPPoly : Nat → W32 → W32 → Int
  | 0, _, _ => 0
  | n + 1, gp, tp =>
    let coeff : Int := (if gp &&& 1#32 = 1#32 then 1 else 0) -
                       (if tp &&& 1#32 = 1#32 then 1 else 0)
    coeff + 2 ^ 32 * foldPPoly n (gp.ushiftRight 1) (tp.ushiftRight 1)

private theorem foldPPoly_p256 :
    foldPPoly 8 0x81#32 0x48#32 = (2 ^ 256 : Int) - (p256 : Int) := by decide

private theorem c3_fold_p_loop_exec (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (pW t0 cIn gp tp : W32) (ws : L32),
      ws.length = n → t0.toInt.natAbs ≤ 2 ^ 30 → cIn.toInt.natAbs ≤ 2 →
      gp &&& tp = 0#32 →
      c0.pc = 0x88a#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x12 = pW → getSReg c0 .x5 = t0 → getSReg c0 .x6 = cIn →
      getSReg c0 .x3 = gp → getSReg c0 .x4 = tp → getSReg c0 .x13 = w32 n →
      megaImageBytes 3 ≤ pW.toNat → pW.toNat % 4 = 0 → pW.toNat + 4 * n ≤ 0x1000 →
      readWords im0 pW n = ws →
      ∃ tr c1 im1 os cOut,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x8ca#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pW.toNat / 4) (pW.toNat / 4 + n) ∧
        os.length = n ∧ readWords im1 pW n = os ∧
        getSReg c1 .x6 = cOut ∧ cOut.toInt.natAbs ≤ 2 ∧
        (words32Nat os : Int) + cOut.toInt * 2 ^ (32 * n) =
          (words32Nat ws : Int) + t0.toInt * foldPPoly n gp tp + cIn.toInt ∧
        (∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
              r ≠ .x15 → getSReg c1 r = getSReg c0 r) := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction n with
  | zero => omega
  | succ m ih =>
    intro c0 im0 pW t0 cIn gp tp ws hwsL ht hc hdisjM hpc hnt hnp hld
      h12 h5 h6 h3 h4 h13 hwLo hw4' hwHi hwRd
    rcases ws with _ | ⟨w0, wsTl⟩; · simp at hwsL
    have hwsTlL : wsTl.length = m := by simpa using hwsL
    have hw0Rd : im0.readWord (pW.extractLsb' 2 10) = w0 := by
      have h := congrArg List.head? hwRd; rw [readWords_cons im0 pW m (by omega)] at h;
        simpa using h
    have hwTlRd : readWords im0 (pW + 4#32) m = wsTl := by
      have h := congrArg List.tail hwRd; rw [readWords_cons im0 pW m (by omega)] at h; simpa using h
    have hwLoc : isLocalWordAddr pW := by
      have h := c3fl_addr_local pW 0 hwLo hw4' (by omega); simpa using h
    have hwStk : isMegaStackWordAddr 3 pW := by
      have h := c3fl_addr_stack pW 0 hwLo hw4' (by omega); simpa using h
    -- Part A: compute a5 (`0x88a..0x89e`)
    let sW : W32 := if tp &&& 1#32 = 1#32 then 0#32 - t0 else if gp &&& 1#32 =
      1#32 then t0 else 0#32
    have hbit01 : ∀ x : W32, x &&& 1#32 = 0#32 ∨ x &&& 1#32 = 1#32 := fun x => by
      have hlt : (x &&& 1#32).toNat < 2 := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 32 = 1 from rfl,
          Nat.and_one_is_mod]; omega
      rcases (by omega : (x &&& 1#32).toNat = 0 ∨ (x &&& 1#32).toNat = 1) with h0 | h1
      · left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
      · right; exact BitVec.eq_of_toNat_eq (by simpa using h1)
    have hnotBoth : ¬ (gp &&& 1#32 = 1#32 ∧ tp &&& 1#32 = 1#32) := by
      rintro ⟨hg1, ht1⟩
      have h0 : (gp &&& 1#32) &&& (tp &&& 1#32) = 0#32 := by
        have : (gp &&& 1#32) &&& (tp &&& 1#32) = (gp &&& tp) &&& 1#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm]
        rw [this, hdisjM]; rfl
      rw [hg1, ht1] at h0; exact absurd h0 (by decide)
    obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, h15A, hfrA⟩ :
        ∃ trA cA, commProj trA = [] ∧
          CoreIoExec 3 trA (fun c im => c = c0 ∧ im = im0) (fun c im => c = cA ∧ im = im0) ∧
          cA.pc = 0x89e#32 ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
          getSReg cA .x15 = sW ∧
          ∀ r, r ≠ .x14 → r ≠ .x15 → getSReg cA r = getSReg c0 r := by
      let rC1 := evalMegaBlock c3FoldPChk1Ops c0 im0 []
      have hblkC1 := coreIoExec_of_megaBlock 3 2 0x88a c3FoldPChk1Ops cert_foldPChk1 c0 im0 []
        hpc hnt hnp hld (by simp [c3FoldPChk1Ops, MegaBlockPre, MegaMiniPre])
      dsimp only at hblkC1
      have hpcC1 : rC1.1.pc = 0x890#32 := by rw [evalMegaBlock_pc, hpc]; decide
      have hntC1 : rC1.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
      have hnpC1 : rC1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
      have h14C1 : getSReg rC1.1 .x14 = gp &&& 1#32 := by
        simp only [rC1, c3FoldPChk1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h3,
          i64w (1 : Int64) 1#32]
      have h15C1 : getSReg rC1.1 .x15 = 0#32 := by
        simp only [rC1, c3FoldPChk1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_same _ hw15, reduceCtorEq, ↓reduceIte,
          c3fl_getSReg_x0, BitVec.zero_add, i64w (0 : Int64) 0#32]
      have hfrC1 : ∀ r, r ≠ .x14 → r ≠ .x15 → getSReg rC1.1 r = getSReg c0 r := fun r h14 h15 => by
        simp only [rC1, c3FoldPChk1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ne _ h14.symm, getSReg_setSReg_ne _ h15.symm]
      have hbr1 := coreIoExec_branch_tgt 3 0x890 0 .x14 .x0 4 2 0x894#32 0x892#32 cert_foldPBr1
        (by decide) (by decide) (by decide) rC1.1 im0 hpcC1 hntC1 hnpC1 hld
      obtain ⟨tr1, c1m, hcm1, hex1, hpc1m, hnt1m, hnp1m, h15_1m, hfr1m⟩ :
          ∃ tr1 c1m, commProj tr1 = [] ∧
            CoreIoExec 3 tr1 (fun c im => c = rC1.1 ∧ im = im0) (fun c im => c = c1m ∧ im = im0) ∧
            c1m.pc = 0x894#32 ∧ c1m.trapped = false ∧ c1m.pendingWb = none ∧
            getSReg c1m .x15 = (if gp &&& 1#32 = 1#32 then t0 else 0#32) ∧
            ∀ r, r ≠ .x14 → r ≠ .x15 → getSReg c1m r = getSReg c0 r := by
        rcases hbit01 gp with hg0 | hg1
        · have hcT : branchCond 0 (getSReg rC1.1 .x14) (getSReg rC1.1 .x0) = true := by
            rw [h14C1, hg0, c3fl_getSReg_x0]; rfl
          have hbr1a : CoreIoExec 3 [(0x890#32, .pure)] (fun c im => c = rC1.1 ∧ im = im0)
              (fun c im => c = { rC1.1 with pc := 0x894#32 } ∧ im = im0 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr1
          have hbr1' : CoreIoExec 3 [(0x890#32, .pure)] (fun c im => c = rC1.1 ∧ im = im0)
              (fun c im => c = { rC1.1 with pc := 0x894#32 } ∧ im = im0) :=
            hbr1a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
          exact ⟨_, { rC1.1 with pc := 0x894#32 }, rfl, hbr1', rfl, hntC1, hnpC1,
            by rw [getSReg_with_pc, h15C1, hg0]; simp,
            fun r h14 h15 => by rw [getSReg_with_pc, hfrC1 r h14 h15]⟩
        · have hcF : branchCond 0 (getSReg rC1.1 .x14) (getSReg rC1.1 .x0) = false := by
            rw [h14C1, hg1, c3fl_getSReg_x0]; decide
          have hbr1a : CoreIoExec 3 [(0x890#32, .pure)] (fun c im => c = rC1.1 ∧ im = im0)
              (fun c im => c = { rC1.1 with pc := 0x892#32 } ∧ im = im0 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr1
          have hbr1' : CoreIoExec 3 [(0x890#32, .pure)] (fun c im => c = rC1.1 ∧ im = im0)
              (fun c im => c = { rC1.1 with pc := 0x892#32 } ∧ im = im0) :=
            hbr1a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
          let rP := evalMegaBlock c3FoldPPosOps { rC1.1 with pc := 0x892#32 } im0 []
          have hblkP := coreIoExec_of_megaBlock 3 1 0x892 c3FoldPPosOps cert_foldPPos
            { rC1.1 with pc := 0x892#32 } im0 [] rfl hntC1 hnpC1 hld
            (by simp [c3FoldPPosOps, MegaBlockPre, MegaMiniPre])
          dsimp only at hblkP
          exact ⟨_, rP.1,
            by simp only [commProj_append, show commProj [(0x890#32, .pure)] = [] from rfl,
              c3_commProj_evalMegaBlock_free c3FoldPPosOps (by decide), List.nil_append],
            hbr1'.trans (hblkP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
            by rw [evalMegaBlock_pc]; dsimp only; decide,
            (evalMegaBlock_trapped ..).trans hntC1, (evalMegaBlock_pendingWb ..).trans hnpC1,
            by simp only [rP, c3FoldPPosOps, evalMegaBlock, execMegaMini, evalMegaBinOp,
                 getSReg_with_pc, getSReg_setSReg_same _ hw15, c3fl_getSReg_x0, BitVec.zero_add,
                 hfrC1 .x5 (by decide) (by decide), h5, hg1, ↓reduceIte],
            fun r h14 h15 => by
              simp only [rP, c3FoldPPosOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
                getSReg_setSReg_ne _ h15.symm, hfrC1 r h14 h15]⟩
      let rC2 := evalMegaBlock c3FoldPChk2Ops c1m im0 []
      have hblkC2 := coreIoExec_of_megaBlock 3 1 0x894 c3FoldPChk2Ops cert_foldPChk2 c1m im0 []
        hpc1m hnt1m hnp1m hld (by simp [c3FoldPChk2Ops, MegaBlockPre, MegaMiniPre])
      dsimp only at hblkC2
      have hpcC2 : rC2.1.pc = 0x898#32 := by rw [evalMegaBlock_pc, hpc1m]; decide
      have hntC2 : rC2.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt1m
      have hnpC2 : rC2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp1m
      have h14C2 : getSReg rC2.1 .x14 = tp &&& 1#32 := by
        simp only [rC2, c3FoldPChk2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw14, hfr1m .x4 (by decide) (by decide), h4, i64w (1 : Int64) 1#32]
      have h15C2 : getSReg rC2.1 .x15 = (if gp &&& 1#32 = 1#32 then t0 else 0#32) := by
        simp only [rC2, c3FoldPChk2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h15_1m]
      have hfrC2 : ∀ r, r ≠ .x14 → r ≠ .x15 → getSReg rC2.1 r = getSReg c0 r := fun r h14 h15 => by
        simp only [rC2, c3FoldPChk2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ne _ h14.symm, hfr1m r h14 h15]
      have hbr2 := coreIoExec_branch_tgt 3 0x898 0 .x14 .x0 6 2 0x89e#32 0x89a#32 cert_foldPBr2
        (by decide) (by decide) (by decide) rC2.1 im0 hpcC2 hntC2 hnpC2 hld
      rcases hbit01 tp with ht0 | ht1
      · have hcT : branchCond 0 (getSReg rC2.1 .x14) (getSReg rC2.1 .x0) = true := by
          rw [h14C2, ht0, c3fl_getSReg_x0]; rfl
        have hbr2a : CoreIoExec 3 [(0x898#32, .pure)] (fun c im => c = rC2.1 ∧ im = im0)
            (fun c im => c = { rC2.1 with pc := 0x89e#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr2
        have hbr2' : CoreIoExec 3 [(0x898#32, .pure)] (fun c im => c = rC2.1 ∧ im = im0)
            (fun c im => c = { rC2.1 with pc := 0x89e#32 } ∧ im = im0) :=
          hbr2a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
        refine ⟨_, { rC2.1 with pc := 0x89e#32 }, ?_,
          (((hblkC1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hex1).trans
            (hblkC2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hbr2',
          rfl, hntC2, hnpC2,
          by rw [getSReg_with_pc, h15C2]; dsimp only [sW]; rw [ht0]; simp,
          fun r h14 h15 => by rw [getSReg_with_pc, hfrC2 r h14 h15]⟩
        simp only [commProj_append,
          c3_commProj_evalMegaBlock_free c3FoldPChk1Ops (by decide), hcm1,
          c3_commProj_evalMegaBlock_free c3FoldPChk2Ops (by decide),
          show commProj [(0x898#32, .pure)] = [] from rfl, List.nil_append]
      · have hcF : branchCond 0 (getSReg rC2.1 .x14) (getSReg rC2.1 .x0) = false := by
          rw [h14C2, ht1, c3fl_getSReg_x0]; decide
        have hbr2a : CoreIoExec 3 [(0x898#32, .pure)] (fun c im => c = rC2.1 ∧ im = im0)
            (fun c im => c = { rC2.1 with pc := 0x89a#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr2
        have hbr2' : CoreIoExec 3 [(0x898#32, .pure)] (fun c im => c = rC2.1 ∧ im = im0)
            (fun c im => c = { rC2.1 with pc := 0x89a#32 } ∧ im = im0) :=
          hbr2a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
        let rN := evalMegaBlock c3FoldPNegOps { rC2.1 with pc := 0x89a#32 } im0 []
        have hblkN := coreIoExec_of_megaBlock 3 1 0x89a c3FoldPNegOps cert_foldPNeg
          { rC2.1 with pc := 0x89a#32 } im0 [] rfl hntC2 hnpC2 hld
          (by simp [c3FoldPNegOps, MegaBlockPre, MegaMiniPre])
        dsimp only at hblkN
        refine ⟨_, rN.1, ?_,
          ((((hblkC1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hex1).trans
            (hblkC2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hbr2').trans
            (hblkN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
          by rw [evalMegaBlock_pc]; dsimp only; decide,
          (evalMegaBlock_trapped ..).trans hntC2, (evalMegaBlock_pendingWb ..).trans hnpC2,
          by simp only [rN, c3FoldPNegOps, evalMegaBlock, execMegaMini, evalMegaBinOp,
               getSReg_with_pc, getSReg_setSReg_same _ hw15, c3fl_getSReg_x0,
               hfrC2 .x5 (by decide) (by decide), h5, sW, ht1, ↓reduceIte],
          fun r h14 h15 => by
            simp only [rN, c3FoldPNegOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
              getSReg_setSReg_ne _ h15.symm, hfrC2 r h14 h15]⟩
        simp only [commProj_append,
          c3_commProj_evalMegaBlock_free c3FoldPChk1Ops (by decide), hcm1,
          c3_commProj_evalMegaBlock_free c3FoldPChk2Ops (by decide),
          show commProj [(0x898#32, .pure)] = [] from rfl,
          c3_commProj_evalMegaBlock_free c3FoldPNegOps (by decide), List.nil_append]
    -- Part B: body `0x89e..0x8c8` (split 5 + 5 + 4)
    let outW := w0 + cIn + sW
    let cMid := (if (w0 + cIn).ult cIn then 1#32 else 0#32) + cIn.sshiftRight 31 +
        sW.sshiftRight 31 + (if outW.ult sW then 1#32 else 0#32)
    have hsh1 : (1 : Int64).toBitVec.toNat = 1 := rfl
    have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    let rB1 := evalMegaBlock c3FoldPBody1Ops cA im0 []
    have hblkB1 := coreIoExec_of_megaBlock 3 5 0x89e c3FoldPBody1Ops cert_foldPBody1 cA im0 []
      hpcA hntA hnpA hld (by simp only [c3FoldPBody1Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte,
        hfrA .x12 (by decide) (by decide), h12, i64w (0 : Int64) 0#32, BitVec.add_zero,
        hwLoc, and_self])
    dsimp only at hblkB1
    obtain ⟨cB1, hcB1⟩ : ∃ c, rB1.1 = c := ⟨_, rfl⟩
    have hpcB1 : cB1.pc = 0x8ac#32 := by rw [← hcB1, evalMegaBlock_pc, hpcA]; decide
    have hntB1 : cB1.trapped = false := by rw [← hcB1]; exact (evalMegaBlock_trapped ..).trans hntA
    have hnpB1 : cB1.pendingWb = none :=
      by rw [← hcB1]; exact (evalMegaBlock_pendingWb ..).trans hnpA
    have hregB1 : getSReg cB1 .x14 = w0 + cIn ∧
        getSReg cB1 .x6 = (if (w0 + cIn).ult cIn then 1#32 else 0#32) + cIn.sshiftRight 31 ∧
        getSReg cB1 .x15 = sW ∧ getSReg cB1 .x12 = pW ∧
        getSReg cB1 .x3 = gp ∧ getSReg cB1 .x4 = tp ∧ getSReg cB1 .x13 = w32 (m + 1) := by
      rw [← hcB1]
      simp only [rB1, c3FoldPBody1Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hfrA .x3 (by decide) (by decide), hfrA .x4 (by decide) (by decide),
        hfrA .x6 (by decide) (by decide), hfrA .x12 (by decide) (by decide),
        hfrA .x13 (by decide) (by decide), h3, h4, h6, h12, h13, h15A,
        i64w (0 : Int64) 0#32, BitVec.add_zero, hw0Rd, hsh31, and_self]
    have hfrB1 : ∀ r, r ≠ .x6 → r ≠ .x11 → r ≠ .x14 → r ≠ .x15 →
        getSReg cB1 r = getSReg c0 r := fun r h6n h11n h14n h15n => by
      rw [← hcB1]
      simp only [rB1, c3FoldPBody1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h11n.symm,
        getSReg_setSReg_ne _ h14n.symm, hfrA r h14n h15n]
    let rB2 := evalMegaBlock c3FoldPBody2Ops cB1 im0 []
    have hblkB2 := coreIoExec_of_megaBlock 3 5 0x8ac c3FoldPBody2Ops cert_foldPBody2 cB1 im0 []
      hpcB1 hntB1 hnpB1 hld (by simp [c3FoldPBody2Ops, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkB2
    obtain ⟨cB2, hcB2⟩ : ∃ c, rB2.1 = c := ⟨_, rfl⟩
    have hpcB2 : cB2.pc = 0x8ba#32 := by rw [← hcB2, evalMegaBlock_pc, hpcB1]; decide
    have hntB2 : cB2.trapped = false := by rw [← hcB2]; exact (evalMegaBlock_trapped ..).trans hntB1
    have hnpB2 : cB2.pendingWb = none :=
      by rw [← hcB2]; exact (evalMegaBlock_pendingWb ..).trans hnpB1
    have hregB2 : getSReg cB2 .x14 = outW ∧ getSReg cB2 .x6 = cMid ∧
        getSReg cB2 .x12 = pW ∧ getSReg cB2 .x3 = gp ∧ getSReg cB2 .x4 = tp ∧
        getSReg cB2 .x13 = w32 (m + 1) := by
      rw [← hcB2]
      simp only [rB2, c3FoldPBody2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        hregB1.1, hregB1.2.1, hregB1.2.2.1, hregB1.2.2.2.1, hregB1.2.2.2.2.1, hregB1.2.2.2.2.2.1,
        hregB1.2.2.2.2.2.2, hsh31, outW, cMid, and_self]
    have hfrB2 : ∀ r, r ≠ .x6 → r ≠ .x11 → r ≠ .x14 → r ≠ .x15 →
        getSReg cB2 r = getSReg c0 r := fun r h6n h11n h14n h15n => by
      rw [← hcB2]
      simp only [rB2, c3FoldPBody2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h11n.symm,
        getSReg_setSReg_ne _ h14n.symm, getSReg_setSReg_ne _ h15n.symm,
        hfrB1 r h6n h11n h14n h15n]
    let rB := evalMegaBlock c3FoldPBody3Ops cB2 im0 []
    have hblkB3 := coreIoExec_of_megaBlock 3 4 0x8ba c3FoldPBody3Ops cert_foldPBody3 cB2 im0 []
      hpcB2 hntB2 hnpB2 hld (by simp only [c3FoldPBody3Ops, MegaBlockPre, MegaMiniPre,
        hregB2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero, hwStk, and_self])
    dsimp only at hblkB3
    let im1 := im0.writeWord (pW.extractLsb' 2 10) outW
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3FoldPBody3Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        hregB2.1, hregB2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero, im1]
    have hag1 : imemAgreeOutside im0 im1 (pW.toNat / 4) (pW.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld hwStk
    have hpcB : rB.1.pc = 0x8c6#32 := by rw [evalMegaBlock_pc, hpcB2]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB2
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB2
    have hregB : getSReg rB.1 .x3 = gp.ushiftRight 1 ∧ getSReg rB.1 .x4 = tp.ushiftRight 1 ∧
        getSReg rB.1 .x6 = cMid ∧ getSReg rB.1 .x12 = pW + 4#32 ∧
        getSReg rB.1 .x13 = w32 (m + 1) := by
      simp only [rB, c3FoldPBody3Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        hregB2.2.1, hregB2.2.2.1, hregB2.2.2.2.1, hregB2.2.2.2.2.1, hregB2.2.2.2.2.2,
        i64w (4 : Int64) 4#32, hsh1, and_self]
    have hfrB : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
        r ≠ .x15 → getSReg rB.1 r = getSReg c0 r := fun r h3n h4n h6n h11n h12n _ h14n h15n => by
      simp only [rB, c3FoldPBody3Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h3n.symm, getSReg_setSReg_ne _ h4n.symm,
        getSReg_setSReg_ne _ h12n.symm, hfrB2 r h6n h11n h14n h15n]
    have hexB : CoreIoExec 3 (rB1.2.2.2 ++ rB2.2.2.2 ++ rB.2.2.2)
        (fun c im => c = cA ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      ((hblkB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB1 ▸ h.1, h.2.1⟩)).trans
        (hblkB2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB2 ▸ h.1, h.2.1⟩))).trans
        (hblkB3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩))
    have hcmB : commProj (rB1.2.2.2 ++ rB2.2.2.2 ++ rB.2.2.2) = [] := by
      dsimp only [rB1, rB2, rB]
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3FoldPBody1Ops (by decide),
        c3_commProj_evalMegaBlock_free c3FoldPBody2Ops (by decide),
        c3_commProj_evalMegaBlock_free c3FoldPBody3Ops (by decide), List.nil_append]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h13D, hfrD⟩ :=
      c3fl_dec_step 0x8c6 .x13 2 cert_foldPDec hw13 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x8c8#32 := by rw [hpcD]; decide
    have h13D' : getSReg cD .x13 = w32 m := by rw [h13D, hregB.2.2.2.2, c3fl_dec_nat]
    have hbr := coreIoExec_branch_tgt 3 0x8c8 1 .x13 .x0 (-62) 2 0x88a#32 0x8ca#32 cert_foldPBr
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    have hsWInt : sW.toInt = t0.toInt *
        ((if gp &&& 1#32 = 1#32 then 1 else 0) - (if tp &&& 1#32 = 1#32 then 1 else 0)) := by
      dsimp only [sW]
      by_cases ht1 : tp &&& 1#32 = 1#32
      · have hg0 : gp &&& 1#32 ≠ 1#32 := fun hg1 => hnotBoth ⟨hg1, ht1⟩
        simp only [ht1, hg0, ↓reduceIte, bv32_neg_toInt ht]; omega
      · by_cases hg1 : gp &&& 1#32 = 1#32
        · simp only [ht1, hg1, ↓reduceIte]; omega
        · simp only [ht1, hg1, ↓reduceIte]; simp
    have hsWB : sW.toInt.natAbs ≤ 2 ^ 30 := by
      rw [hsWInt]; split <;> split <;> omega
    have hstep := bv32_signed_add2_step w0 cIn sW (Nat.le_trans hc (by decide)) hsWB
    cases m with
    | zero =>
      cases wsTl
      · have hcF : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = false := by
          rw [h13D', c3fl_getSReg_x0]; rfl
        have hbr' : CoreIoExec 3 [(0x8c8#32, .pure)] (fun c im => c = cD ∧ im = im1)
            (fun c im => c = { cD with pc := 0x8ca#32 } ∧ im = im1 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
        refine ⟨_, { cD with pc := 0x8ca#32 }, im1, [outW], cMid, ?_,
          ((hexA.trans hexB).trans hexD).trans hbr',
          rfl, hntD, hnpD, hld1, hag1, rfl,
          by simp only [readWords, im1, WordMem.readWord_writeWord_same],
          by rw [getSReg_with_pc, hfrD .x6 (by decide), hregB.2.2.1], hstep.2, ?_,
          fun r h3n h4n h6n h11n h12n h13n h14n h15n => by
            rw [getSReg_with_pc, hfrD r h13n, hfrB r h3n h4n h6n h11n h12n h13n h14n h15n]⟩
        · simp only [commProj_append, hcmA, hcmB, hcmD,
            show commProj [(0x8c8#32, .pure)] = [] from rfl, List.nil_append]
        · have h1 := hstep.1
          rw [hsWInt] at h1
          simp only [words32Nat, foldPPoly, Nat.mul_zero, Nat.add_zero, Int.mul_zero, Int.add_zero,
            show (32 * (0 + 1) : Nat) = 32 from rfl]
          rw [Int.add_right_comm]
          exact h1
      · simp at hwsTlL
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = true := by
        rw [h13D', c3fl_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
      have hbr' : CoreIoExec 3 [(0x8c8#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x88a#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hw4N : (pW + 4#32).toNat = pW.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hwTl1 : readWords im1 (pW + 4#32) (m' + 1) = wsTl :=
        (readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega))).trans hwTlRd
      have hdisjShr : gp.ushiftRight 1 &&& tp.ushiftRight 1 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases hlt : 1 + i < 32
        · have h := congrArg (fun x => x.getLsbD (1 + i)) hdisjM
          simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero] using h
        · have hgp0 : gp.getLsbD (1 + i) = false := by
            simp only [BitVec.getLsbD]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le gp.isLt
              (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [BitVec.getLsbD_ushiftRight, hgp0]
      obtain ⟨trR, c1, imEnd, osTl, cOut, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hosTlL,
        hrdTl, h6_1, hcOutB, hlinR, hfrR⟩ :=
        ih (by omega) (by omega) { cD with pc := 0x88a#32 } im1 (pW + 4#32) t0 cMid
          (gp.ushiftRight 1) (tp.ushiftRight 1) wsTl hwsTlL ht hstep.2 hdisjShr rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x5 (by decide),
                hfrB .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide), h5])
          (by rw [getSReg_with_pc, hfrD .x6 (by decide), hregB.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x3 (by decide), hregB.1])
          (by rw [getSReg_with_pc, hfrD .x4 (by decide), hregB.2.1])
          (by rw [getSReg_with_pc]; exact h13D') (by omega) (by omega) (by omega) hwTl1
      refine ⟨_, c1, imEnd, outW :: osTl, cOut, ?_,
        (((hexA.trans hexB).trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagR (by omega) (by omega)),
        by simp [hosTlL],
        by rw [readWords_cons imEnd pW (m' + 1) (by omega), hrdTl]
           have h0 : imEnd.readWord (pW.extractLsb' 2 10) = outW := by
             rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega))]
             exact WordMem.readWord_writeWord_same ..
           rw [h0],
        h6_1, hcOutB, ?_,
        fun r h3n h4n h6n h11n h12n h13n h14n h15n => by
          rw [hfrR r h3n h4n h6n h11n h12n h13n h14n h15n, getSReg_with_pc, hfrD r h13n,
            hfrB r h3n h4n h6n h11n h12n h13n h14n h15n]⟩
      · simp only [commProj_append, hcmA, hcmB, hcmD,
          show commProj [(0x8c8#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [words32Nat_cons, words32Nat_cons, foldPPoly]
        have hp : (2 : Int) ^ (32 * (m' + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, Int.pow_add, Int.mul_comm]
        have h1 := hstep.1
        rw [hsWInt] at h1
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl]
        rw [hp]
        grobner

theorem c3_fold_p_exec (c0 : CSt) (im0 : Imem) (pOut t0 retPc : W32) (ws : L32)
    (hwsL : ws.length = 8) (ht : t0.toInt.natAbs ≤ 2 ^ 30)
    (hpc : c0.pc = 0x87c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (h10 : getSReg c0 .x10 = pOut) (h5 : getSReg c0 .x5 = t0)
    (h26 : getSReg c0 .x26 = retPc) (hretEv : retPc &&& ~~~1#32 = retPc)
    (hoLo : megaImageBytes 3 ≤ pOut.toNat) (ho4 : pOut.toNat % 4 = 0)
    (hoHi : pOut.toNat + 32 ≤ 0x1000) (hoRd : readWords im0 pOut 8 = ws) :
    ∃ tr c1 im1 os t1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = retPc ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + 8) ∧
      os.length = 8 ∧ readWords im1 pOut 8 = os ∧
      getSReg c1 .x10 = pOut ∧ getSReg c1 .x5 = t1 ∧
      t1.toInt.natAbs ≤ 1 ∧
      (words32Nat os : Int) + t1.toInt * 2 ^ 256 =
        (words32Nat ws : Int) + t0.toInt * ((2 ^ 256 : Int) - (p256 : Int)) ∧
      -(2 ^ 254 : Int) ≤ (words32Nat os : Int) + t1.toInt * 2 ^ 256 ∧
      (words32Nat os : Int) + t1.toInt * 2 ^ 256 < 2 ^ 256 + 2 ^ 254 ∧
      getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x7 = getSReg c0 .x7 ∧ getSReg c1 .x8 = getSReg c0 .x8 ∧
      getSReg c1 .x9 = getSReg c0 .x9 ∧ getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let rI := evalMegaBlock c3FoldPInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 5 0x87c c3FoldPInitOps cert_foldPInit c0 im0 []
    hpc hnt hnp hld (by simp [c3FoldPInitOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x88a#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregI : getSReg rI.1 .x12 = pOut ∧ getSReg rI.1 .x5 = t0 ∧ getSReg rI.1 .x6 = 0#32 ∧
      getSReg rI.1 .x3 = 0x81#32 ∧ getSReg rI.1 .x4 = 0x48#32 ∧ getSReg rI.1 .x13 = 8#32 := by
    simp only [rI, c3FoldPInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, c3fl_getSReg_x0, BitVec.zero_add, h10, h5,
      i64w (0 : Int64) 0#32, i64w (0x81 : Int64) 0x81#32, i64w (0x48 : Int64) 0x48#32,
      i64w (8 : Int64) 8#32, and_self]
  have hfrI : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x12 → r ≠ .x13 →
      getSReg rI.1 r = getSReg c0 r := fun r h3n h4n h6n h12n h13n => by
    simp only [rI, c3FoldPInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ h3n.symm, getSReg_setSReg_ne _ h4n.symm,
      getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h12n.symm,
      getSReg_setSReg_ne _ h13n.symm]
  obtain ⟨trL, cL, imEnd, os, t1, hcmL, hexL, hpcL, hntL, hnpL, hldEnd, hagL, hosL, hrdL,
    h6L, _, hlinL, hfrL⟩ :=
    c3_fold_p_loop_exec 8 (by decide) (by decide) rI.1 im0 pOut t0 0#32 0x81#32 0x48#32 ws
      hwsL ht (by decide) (by decide) hpcI hntI hnpI hld hregI.1 hregI.2.1 hregI.2.2.1
      hregI.2.2.2.1 hregI.2.2.2.2.1 hregI.2.2.2.2.2 hoLo ho4 hoHi hoRd
  let rE := evalMegaBlock c3FoldPEpiOps cL imEnd []
  have hblkE := coreIoExec_of_megaBlock 3 1 0x8ca c3FoldPEpiOps cert_foldPEpi cL imEnd []
    hpcL hntL hnpL hldEnd (by simp [c3FoldPEpiOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x8cc#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have h5E : getSReg rE.1 .x5 = t1 := by
    simp only [rE, c3FoldPEpiOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw5, c3fl_getSReg_x0, BitVec.zero_add, h6L]
  have hfrE : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      r ≠ .x14 → r ≠ .x15 → getSReg rE.1 r = getSReg c0 r :=
    fun r h3n h4n h5n h6n h11n h12n h13n h14n h15n => by
      simp only [rE, c3FoldPEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h5n.symm, hfrL r h3n h4n h6n h11n h12n h13n h14n h15n,
        hfrI r h3n h4n h6n h12n h13n]
  have h26E : getSReg rE.1 .x26 = retPc := by
    rw [hfrE .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h26]
  have hret := coreIoExec_jalr 3 0x8cc .x26 cert_foldPRet rE.1 imEnd hpcE hntE hnpE hldEnd
    (by rw [h26E]; exact hretEv)
  have hret' : CoreIoExec 3 [(0x8cc#32, .pure)] (fun c im => c = rE.1 ∧ im = imEnd)
      (fun c im => c = { rE.1 with pc := retPc } ∧ im = imEnd ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h26E] using hret
  have hMainEq : (words32Nat os : Int) + t1.toInt * 2 ^ 256 =
      (words32Nat ws : Int) + t0.toInt * ((2 ^ 256 : Int) - (p256 : Int)) := by
    rw [foldPPoly_p256] at hlinL; simpa using hlinL
  have hRange : -(2 ^ 254 : Int) ≤ (words32Nat os : Int) + t1.toInt * 2 ^ 256 ∧
      (words32Nat os : Int) + t1.toInt * 2 ^ 256 < 2 ^ 256 + 2 ^ 254 := by
    rw [hMainEq]
    have hwLt : words32Nat ws < 2 ^ 256 := words32Nat_lt_pow256 hwsL
    have hprod : (t0.toInt * ((2 ^ 256 : Int) - (p256 : Int))).natAbs < 2 ^ 254 := by
      rw [Int.natAbs_mul]
      have h1 : ((2 ^ 256 : Int) - (p256 : Int)).natAbs < 2 ^ 224 := by decide
      by_cases ht0 : t0.toInt.natAbs = 0
      · rw [ht0]; decide
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (by omega))
          (Nat.le_trans (Nat.mul_le_mul_right _ ht) (by decide))
    omega
  have ht1B : t1.toInt.natAbs ≤ 1 := by
    have hosLt : words32Nat os < 2 ^ 256 := words32Nat_lt_pow256 hosL
    omega
  refine ⟨_, { rE.1 with pc := retPc }, imEnd, os, t1, ?_,
    (((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hexL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
    rfl, hntE, hnpE, hldEnd, hagL, hosL, hrdL,
    by rw [getSReg_with_pc, hfrE .x10 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide), h10],
    by rw [getSReg_with_pc]; exact h5E, ht1B, hMainEq, hRange.1, hRange.2,
    by rw [getSReg_with_pc]; exact hfrE .x1 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrE .x2 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrE .x7 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrE .x8 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrE .x9 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [getSReg_with_pc]; exact hfrE .x27 (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3FoldPInitOps (by decide), hcmL,
    c3_commProj_evalMegaBlock_free c3FoldPEpiOps (by decide),
    show commProj [(0x8cc#32, .pure)] = [] from rfl, List.nil_append]

/-! ## 4. Conditional Add/Sub Modulus (`0x8d0..0x91a`) -/

private noncomputable def c3AdjInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x8d4, .bin .add .x11 .x0 .x10, 2), (0x8d6, .imm .addi .x6 .x0 0, 2),
   (0x8d8, .imm .addi .x13 .x0 8, 2)]

private noncomputable def c3AdjAdd1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x8de, .lw .x14 .x11 0, 2), (0x8e0, .lw .x15 .x12 0, 2),
   (0x8e2, .bin .add .x15 .x15 .x6, 2), (0x8e4, .bin .sltu .x3 .x15 .x6, 4),
   (0x8e8, .bin .add .x14 .x14 .x15, 2)]

private noncomputable def c3AdjAdd2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x8ea, .bin .sltu .x6 .x14 .x15, 4), (0x8ee, .sw .x14 .x11 0, 2),
   (0x8f0, .bin .add .x6 .x6 .x3, 2), (0x8f2, .imm .addi .x11 .x11 4, 2),
   (0x8f4, .imm .addi .x12 .x12 4, 2)]

private noncomputable def c3AdjSub1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x8fc, .lw .x14 .x11 0, 2), (0x8fe, .lw .x15 .x12 0, 2),
   (0x900, .bin .sltu .x3 .x14 .x6, 4), (0x904, .bin .sub .x14 .x14 .x6, 4),
   (0x908, .bin .sltu .x6 .x14 .x15, 4)]

private noncomputable def c3AdjSub2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x90c, .bin .sub .x14 .x14 .x15, 2), (0x90e, .sw .x14 .x11 0, 2),
   (0x910, .bin .add .x6 .x6 .x3, 2), (0x912, .imm .addi .x11 .x11 4, 2),
   (0x914, .imm .addi .x12 .x12 4, 2)]

private theorem cert_adjBrZero : checkBranchAt 3 0x8d0 0 .x5 .x0 74 4 = true := by decide
private theorem cert_adjInit : decodeMegaBlock 3 0x8d4 3 = some c3AdjInitOps := by decide
private theorem cert_adjBrPos : checkBranchAt 3 0x8da 2 .x0 .x5 34 4 = true := by decide
private theorem cert_adjAdd1 : decodeMegaBlock 3 0x8de 5 = some c3AdjAdd1Ops := by decide
private theorem cert_adjAdd2 : decodeMegaBlock 3 0x8ea 5 = some c3AdjAdd2Ops := by decide
private theorem cert_adjAddDec :
    decodeMegaBlock 3 0x8f6 1 = some [(0x8f6, .imm .addi .x13 .x13 (-1), 2)] := by decide
private theorem cert_adjAddBr : checkBranchAt 3 0x8f8 1 .x13 .x0 (-26) 2 = true := by decide
private theorem cert_adjAddRet : checkJalrAt 3 0x8fa .x26 = true := by decide
private theorem cert_adjSub1 : decodeMegaBlock 3 0x8fc 5 = some c3AdjSub1Ops := by decide
private theorem cert_adjSub2 : decodeMegaBlock 3 0x90c 5 = some c3AdjSub2Ops := by decide
private theorem cert_adjSubDec :
    decodeMegaBlock 3 0x916 1 = some [(0x916, .imm .addi .x13 .x13 (-1), 2)] := by decide
private theorem cert_adjSubBr : checkBranchAt 3 0x918 1 .x13 .x0 (-28) 2 = true := by decide
private theorem cert_adjSubRet : checkJalrAt 3 0x91a .x26 = true := by decide

private theorem bv32_add_carry2 (a0 m0 carry : W32) (hcar01 : carry = 0#32 ∨ carry = 1#32) :
    let s1 := m0 + carry
    let c1w : W32 := if s1.ult carry then 1#32 else 0#32
    let outW := a0 + s1
    let c2w : W32 := if outW.ult s1 then 1#32 else 0#32
    let cMid := c2w + c1w
    (cMid = 0#32 ∨ cMid = 1#32) ∧
      outW.toNat + cMid.toNat * 2 ^ 32 = a0.toNat + m0.toNat + carry.toNat := by
  intro s1 c1w outW c2w cMid
  have ha1 : s1.toNat + (if s1.ult carry then 1 else 0) * 2 ^ 32 = m0.toNat + carry.toNat :=
    bv32_add_carry m0 carry
  have ha2 : outW.toNat + (if outW.ult s1 then 1 else 0) * 2 ^ 32 = a0.toNat + s1.toNat :=
    bv32_add_carry a0 s1
  have hc1n : c1w.toNat = if s1.ult carry then 1 else 0 := by dsimp only [c1w]; split <;> rfl
  have hc2n : c2w.toNat = if outW.ult s1 then 1 else 0 := by dsimp only [c2w]; split <;> rfl
  have hc1v : c1w = 0#32 ∨ c1w = 1#32 := by dsimp only [c1w]; split <;> simp
  have hc2v : c2w = 0#32 ∨ c2w = 1#32 := by dsimp only [c2w]; split <;> simp
  have h0n : (0#32).toNat = 0 := rfl
  have h1n : (1#32).toNat = 1 := rfl
  have hne11 : ¬ (c1w = 1#32 ∧ c2w = 1#32) := by
    rintro ⟨h1, h2⟩
    have hcN : carry.toNat ≤ 1 := by rcases hcar01 with rfl | rfl <;> decide
    have ha0L := a0.isLt; have hm0L := m0.isLt
    rw [h1, h1n] at hc1n; rw [h2, h1n] at hc2n; omega
  rcases hc1v with h1 | h1 <;> rcases hc2v with h2 | h2
  · have hcm : cMid = 0#32 := by dsimp only [cMid]; rw [h1, h2]; rfl
    refine ⟨Or.inl hcm, ?_⟩
    rw [h1, h0n] at hc1n; rw [h2, h0n] at hc2n
    rw [← hc1n] at ha1; rw [← hc2n] at ha2; rw [hcm, h0n]; omega
  · have hcm : cMid = 1#32 := by dsimp only [cMid]; rw [h1, h2]; rfl
    refine ⟨Or.inr hcm, ?_⟩
    rw [h1, h0n] at hc1n; rw [h2, h1n] at hc2n
    rw [← hc1n] at ha1; rw [← hc2n] at ha2; rw [hcm, h1n]; omega
  · have hcm : cMid = 1#32 := by dsimp only [cMid]; rw [h1, h2]; rfl
    refine ⟨Or.inr hcm, ?_⟩
    rw [h1, h1n] at hc1n; rw [h2, h0n] at hc2n
    rw [← hc1n] at ha1; rw [← hc2n] at ha2; rw [hcm, h1n]; omega
  · exact absurd ⟨h1, h2⟩ hne11

private theorem adj_add_step_alg {o a m c0 c1 b2 oTl aTl mTl cOut P : Nat}
    (h1 : o + c1 * b2 = a + m + c0)
    (h2 : oTl + cOut * P = aTl + mTl + c1) :
    o + b2 * oTl + cOut * (b2 * P) = a + b2 * aTl + (m + b2 * mTl) + c0 := by
  have hL : o + b2 * oTl + cOut * (b2 * P) = o + b2 * (oTl + cOut * P) := by
    rw [Nat.mul_add, Nat.add_assoc]; congr 2; rw [Nat.mul_left_comm]
  rw [hL, h2, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc,
    show o + b2 * aTl + b2 * mTl + b2 * c1 = (o + c1 * b2) + b2 * aTl + b2 * mTl by
      rw [Nat.mul_comm c1 b2]; omega, h1]
  omega

private theorem adj_sub_step_alg {o a m b0 b1 b2 oTl aTl mTl bOut P : Nat}
    (h1 : o + m + b0 = a + b1 * b2)
    (h2 : oTl + mTl + b1 = aTl + bOut * P) :
    o + b2 * oTl + (m + b2 * mTl) + b0 = a + b2 * aTl + bOut * (b2 * P) := by
  have hR : a + b2 * aTl + bOut * (b2 * P) = a + b2 * (aTl + bOut * P) := by
    rw [Nat.mul_add, Nat.add_assoc]; congr 2; rw [Nat.mul_left_comm]
  rw [hR, ← h2, Nat.mul_add, Nat.mul_add,
    show a + (b2 * oTl + b2 * mTl + b2 * b1) = (a + b1 * b2) + b2 * oTl + b2 * mTl by
      rw [Nat.mul_comm b1 b2]; omega, ← h1]
  omega

private theorem c3_adj_add_loop_exec (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (pA pM carry : W32) (as ms : L32),
      as.length = n → ms.length = n → (carry = 0#32 ∨ carry = 1#32) →
      c0.pc = 0x8de#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x11 = pA → getSReg c0 .x12 = pM → getSReg c0 .x6 = carry →
      getSReg c0 .x13 = w32 n →
      megaImageBytes 3 ≤ pA.toNat → pA.toNat % 4 = 0 → pA.toNat + 4 * n ≤ 0x1000 →
      readWords im0 pA n = as →
      pM.toNat % 4 = 0 → pM.toNat + 4 * n ≤ 0x1000 → readWords im0 pM n = ms →
      (pA.toNat + 4 * n ≤ pM.toNat ∨ pM.toNat + 4 * n ≤ pA.toNat) →
      ∃ tr c1 im1 os cOut,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x8fa#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pA.toNat / 4) (pA.toNat / 4 + n) ∧
        os.length = n ∧ readWords im1 pA n = os ∧
        (cOut = 0#32 ∨ cOut = 1#32) ∧
        words32Nat os + cOut.toNat * 2 ^ (32 * n) = words32Nat as + words32Nat ms + carry.toNat ∧
        (∀ r, r ≠ .x3 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
              getSReg c1 r = getSReg c0 r) := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction n with
  | zero => omega
  | succ m ih =>
    intro c0 im0 pA pM carry as ms hasL hmsL hcar01 hpc hnt hnp hld h11 h12 h6 h13
      haLo ha4 haHi haRd hm4 hmHi hmRd hdisj
    rcases as with _ | ⟨a0, asTl⟩; · simp at hasL
    rcases ms with _ | ⟨m0, msTl⟩; · simp at hmsL
    have hasTlL : asTl.length = m := by simpa using hasL
    have hmsTlL : msTl.length = m := by simpa using hmsL
    have ha0Rd : im0.readWord (pA.extractLsb' 2 10) = a0 := by
      have h := congrArg List.head? haRd; rw [readWords_cons im0 pA m (by omega)] at h;
        simpa using h
    have hm0Rd : im0.readWord (pM.extractLsb' 2 10) = m0 := by
      have h := congrArg List.head? hmRd; rw [readWords_cons im0 pM m (by omega)] at h;
        simpa using h
    have haTlRd : readWords im0 (pA + 4#32) m = asTl := by
      have h := congrArg List.tail haRd; rw [readWords_cons im0 pA m (by omega)] at h; simpa using h
    have hmTlRd : readWords im0 (pM + 4#32) m = msTl := by
      have h := congrArg List.tail hmRd; rw [readWords_cons im0 pM m (by omega)] at h; simpa using h
    have haLoc : isLocalWordAddr pA := by
      have h := c3fl_addr_local pA 0 haLo ha4 (by omega); simpa using h
    have haStk : isMegaStackWordAddr 3 pA := by
      have h := c3fl_addr_stack pA 0 haLo ha4 (by omega); simpa using h
    have hmLoc : isLocalWordAddr pM := ⟨by omega, by omega⟩
    let s1 := m0 + carry
    let c1w : W32 := if s1.ult carry then 1#32 else 0#32
    let outW := a0 + s1
    let c2w : W32 := if outW.ult s1 then 1#32 else 0#32
    let cMid := c2w + c1w
    let rB1 := evalMegaBlock c3AdjAdd1Ops c0 im0 []
    have hblkB1 := coreIoExec_of_megaBlock 3 5 0x8de c3AdjAdd1Ops cert_adjAdd1 c0 im0 []
      hpc hnt hnp hld (by simp only [c3AdjAdd1Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero, haLoc, hmLoc, and_self])
    dsimp only at hblkB1
    obtain ⟨cB1, hcB1⟩ : ∃ c, rB1.1 = c := ⟨_, rfl⟩
    have hpcB1 : cB1.pc = 0x8ea#32 := by rw [← hcB1, evalMegaBlock_pc, hpc]; decide
    have hntB1 : cB1.trapped = false := by rw [← hcB1]; exact (evalMegaBlock_trapped ..).trans hnt
    have hnpB1 : cB1.pendingWb = none :=
      by rw [← hcB1]; exact (evalMegaBlock_pendingWb ..).trans hnp
    have hregB1 : getSReg cB1 .x14 = outW ∧ getSReg cB1 .x15 = s1 ∧
        getSReg cB1 .x3 = c1w ∧ getSReg cB1 .x11 = pA ∧ getSReg cB1 .x12 = pM ∧
        getSReg cB1 .x13 = w32 (m + 1) := by
      rw [← hcB1]
      simp only [rB1, c3AdjAdd1Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, h11, h12, h6, h13, i64w (0 : Int64) 0#32, BitVec.add_zero,
        ha0Rd, hm0Rd, s1, c1w, outW, and_self]
    have hfrB1 : ∀ r, r ≠ .x3 → r ≠ .x14 → r ≠ .x15 → getSReg cB1 r = getSReg c0 r :=
      fun r h3 h14n h15n => by
        rw [← hcB1]
        simp only [rB1, c3AdjAdd1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ne _ h3.symm, getSReg_setSReg_ne _ h14n.symm,
          getSReg_setSReg_ne _ h15n.symm]
    let rB := evalMegaBlock c3AdjAdd2Ops cB1 im0 []
    have hblkB2 := coreIoExec_of_megaBlock 3 5 0x8ea c3AdjAdd2Ops cert_adjAdd2 cB1 im0 []
      hpcB1 hntB1 hnpB1 hld (by simp only [c3AdjAdd2Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, reduceCtorEq, ↓reduceIte,
        hregB1.2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero, haStk, and_self])
    dsimp only at hblkB2
    let im1 := im0.writeWord (pA.extractLsb' 2 10) outW
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3AdjAdd2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, reduceCtorEq, ↓reduceIte, hregB1.1, hregB1.2.2.2.1,
        i64w (0 : Int64) 0#32, BitVec.add_zero, im1]
    have hag1 : imemAgreeOutside im0 im1 (pA.toNat / 4) (pA.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld haStk
    have hpcB : rB.1.pc = 0x8f6#32 := by rw [evalMegaBlock_pc, hpcB1]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB1
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB1
    have hregB : getSReg rB.1 .x6 = cMid ∧ getSReg rB.1 .x11 = pA + 4#32 ∧
        getSReg rB.1 .x12 = pM + 4#32 ∧ getSReg rB.1 .x13 = w32 (m + 1) := by
      simp only [rB, c3AdjAdd2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        hregB1.1, hregB1.2.1, hregB1.2.2.1, hregB1.2.2.2.1, hregB1.2.2.2.2.1, hregB1.2.2.2.2.2,
        i64w (4 : Int64) 4#32, c2w, cMid, and_self]
    have hfrB : ∀ r, r ≠ .x3 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        getSReg rB.1 r = getSReg c0 r := fun r h3 h6n h11n h12n _ h14n h15n => by
      simp only [rB, c3AdjAdd2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h11n.symm,
        getSReg_setSReg_ne _ h12n.symm, hfrB1 r h3 h14n h15n]
    have hexB : CoreIoExec 3 (rB1.2.2.2 ++ rB.2.2.2)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      (hblkB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB1 ▸ h.1, h.2.1⟩)).trans
        (hblkB2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩))
    have hcmB : commProj (rB1.2.2.2 ++ rB.2.2.2) = [] := by
      dsimp only [rB1, rB]
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3AdjAdd1Ops (by decide),
        c3_commProj_evalMegaBlock_free c3AdjAdd2Ops (by decide), List.nil_append]
    have hcar : (cMid = 0#32 ∨ cMid = 1#32) ∧
        outW.toNat + cMid.toNat * 2 ^ 32 = a0.toNat + m0.toNat + carry.toNat :=
      bv32_add_carry2 a0 m0 carry hcar01
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h13D, hfrD⟩ :=
      c3fl_dec_step 0x8f6 .x13 2 cert_adjAddDec hw13 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x8f8#32 := by rw [hpcD]; decide
    have h13D' : getSReg cD .x13 = w32 m := by rw [h13D, hregB.2.2.2, c3fl_dec_nat]
    have hbr := coreIoExec_branch_tgt 3 0x8f8 1 .x13 .x0 (-26) 2 0x8de#32 0x8fa#32 cert_adjAddBr
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    cases m with
    | zero =>
      cases asTl with
      | cons _ _ => simp at hasTlL
      | nil =>
        cases msTl with
        | cons _ _ => simp at hmsTlL
        | nil =>
          have hcF : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = false := by
            rw [h13D', c3fl_getSReg_x0]; rfl
          have hbr' : CoreIoExec 3 [(0x8f8#32, .pure)] (fun c im => c = cD ∧ im = im1)
              (fun c im => c = { cD with pc := 0x8fa#32 } ∧ im = im1 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
          refine ⟨_, { cD with pc := 0x8fa#32 }, im1, [outW], cMid, ?_,
            (hexB.trans hexD).trans hbr',
            rfl, hntD, hnpD, hld1, hag1, rfl,
            by simp only [readWords, im1, WordMem.readWord_writeWord_same],
            hcar.1, by simpa [words32Nat] using hcar.2,
            fun r h3 h6n h11n h12n h13n h14n h15n => by
              rw [getSReg_with_pc, hfrD r h13n, hfrB r h3 h6n h11n h12n h13n h14n h15n]⟩
          simp only [commProj_append, hcmB, hcmD,
            show commProj [(0x8f8#32, .pure)] = [] from rfl, List.nil_append]
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = true := by
        rw [h13D', c3fl_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
      have hbr' : CoreIoExec 3 [(0x8f8#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x8de#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hm4N : (pM + 4#32).toNat = pM.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have haTl1 : readWords im1 (pA + 4#32) (m' + 1) = asTl :=
        (readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega))).trans haTlRd
      have hmTl1 : readWords im1 (pM + 4#32) (m' + 1) = msTl :=
        (readWords_eq_of_agreeOutside hag1 (by omega) (by omega)
          (by rcases hdisj with h1 | h2; exact Or.inr (by omega); exact Or.inl (by omega))).trans
            hmTlRd
      obtain ⟨trR, c1, imEnd, osTl, cOut, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hosTlL,
        hrdTl, hcOut01, hsumR, hfrR⟩ :=
        ih (by omega) (by omega) { cD with pc := 0x8de#32 } im1 (pA + 4#32) (pM + 4#32) cMid
          asTl msTl hasTlL hmsTlL hcar.1 rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x11 (by decide), hregB.2.1])
          (by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x6 (by decide), hregB.1])
          (by rw [getSReg_with_pc]; exact h13D') (by omega) (by omega) (by omega) haTl1
          (by omega) (by omega) hmTl1
          (by rcases hdisj with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
      refine ⟨_, c1, imEnd, outW :: osTl, cOut, ?_,
        ((hexB.trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagR (by omega) (by omega)),
        by simp [hosTlL],
        by rw [readWords_cons imEnd pA (m' + 1) (by omega), hrdTl]
           have h0 : imEnd.readWord (pA.extractLsb' 2 10) = outW := by
             rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega))]
             exact WordMem.readWord_writeWord_same ..
           rw [h0],
        hcOut01, ?_,
        fun r h3 h6n h11n h12n h13n h14n h15n => by
          rw [hfrR r h3 h6n h11n h12n h13n h14n h15n, getSReg_with_pc, hfrD r h13n,
            hfrB r h3 h6n h11n h12n h13n h14n h15n]⟩
      · simp only [commProj_append, hcmB, hcmD,
          show commProj [(0x8f8#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [words32Nat_cons, words32Nat_cons, words32Nat_cons,
          show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by omega, Nat.pow_add]
        exact adj_add_step_alg hcar.2 hsumR

private theorem c3_adj_sub_loop_exec (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (pA pM bor : W32) (as ms : L32),
      as.length = n → ms.length = n → (bor = 0#32 ∨ bor = 1#32) →
      c0.pc = 0x8fc#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x11 = pA → getSReg c0 .x12 = pM → getSReg c0 .x6 = bor →
      getSReg c0 .x13 = w32 n →
      megaImageBytes 3 ≤ pA.toNat → pA.toNat % 4 = 0 → pA.toNat + 4 * n ≤ 0x1000 →
      readWords im0 pA n = as →
      pM.toNat % 4 = 0 → pM.toNat + 4 * n ≤ 0x1000 → readWords im0 pM n = ms →
      (pA.toNat + 4 * n ≤ pM.toNat ∨ pM.toNat + 4 * n ≤ pA.toNat) →
      ∃ tr c1 im1 os bOut,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x91a#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pA.toNat / 4) (pA.toNat / 4 + n) ∧
        os.length = n ∧ readWords im1 pA n = os ∧
        (bOut = 0#32 ∨ bOut = 1#32) ∧
        words32Nat os + words32Nat ms + bor.toNat = words32Nat as + bOut.toNat * 2 ^ (32 * n) ∧
        (∀ r, r ≠ .x3 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
              getSReg c1 r = getSReg c0 r) := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction n with
  | zero => omega
  | succ m ih =>
    intro c0 im0 pA pM bor as ms hasL hmsL hbor01 hpc hnt hnp hld h11 h12 h6 h13
      haLo ha4 haHi haRd hm4 hmHi hmRd hdisj
    rcases as with _ | ⟨a0, asTl⟩; · simp at hasL
    rcases ms with _ | ⟨m0, msTl⟩; · simp at hmsL
    have hasTlL : asTl.length = m := by simpa using hasL
    have hmsTlL : msTl.length = m := by simpa using hmsL
    have ha0Rd : im0.readWord (pA.extractLsb' 2 10) = a0 := by
      have h := congrArg List.head? haRd; rw [readWords_cons im0 pA m (by omega)] at h;
        simpa using h
    have hm0Rd : im0.readWord (pM.extractLsb' 2 10) = m0 := by
      have h := congrArg List.head? hmRd; rw [readWords_cons im0 pM m (by omega)] at h;
        simpa using h
    have haTlRd : readWords im0 (pA + 4#32) m = asTl := by
      have h := congrArg List.tail haRd; rw [readWords_cons im0 pA m (by omega)] at h; simpa using h
    have hmTlRd : readWords im0 (pM + 4#32) m = msTl := by
      have h := congrArg List.tail hmRd; rw [readWords_cons im0 pM m (by omega)] at h; simpa using h
    have haLoc : isLocalWordAddr pA := by
      have h := c3fl_addr_local pA 0 haLo ha4 (by omega); simpa using h
    have haStk : isMegaStackWordAddr 3 pA := by
      have h := c3fl_addr_stack pA 0 haLo ha4 (by omega); simpa using h
    have hmLoc : isLocalWordAddr pM := ⟨by omega, by omega⟩
    let b1w : W32 := if a0.ult bor then 1#32 else 0#32
    let d1 := a0 - bor
    let b2w : W32 := if d1.ult m0 then 1#32 else 0#32
    let outW := d1 - m0
    let bMid := b2w + b1w
    let rB1 := evalMegaBlock c3AdjSub1Ops c0 im0 []
    have hblkB1 := coreIoExec_of_megaBlock 3 5 0x8fc c3AdjSub1Ops cert_adjSub1 c0 im0 []
      hpc hnt hnp hld (by simp only [c3AdjSub1Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero, haLoc, hmLoc, and_self])
    dsimp only at hblkB1
    obtain ⟨cB1, hcB1⟩ : ∃ c, rB1.1 = c := ⟨_, rfl⟩
    have hpcB1 : cB1.pc = 0x90c#32 := by rw [← hcB1, evalMegaBlock_pc, hpc]; decide
    have hntB1 : cB1.trapped = false := by rw [← hcB1]; exact (evalMegaBlock_trapped ..).trans hnt
    have hnpB1 : cB1.pendingWb = none :=
      by rw [← hcB1]; exact (evalMegaBlock_pendingWb ..).trans hnp
    have hregB1 : getSReg cB1 .x14 = d1 ∧ getSReg cB1 .x15 = m0 ∧
        getSReg cB1 .x3 = b1w ∧ getSReg cB1 .x6 = b2w ∧ getSReg cB1 .x11 = pA ∧
        getSReg cB1 .x12 = pM ∧ getSReg cB1 .x13 = w32 (m + 1) := by
      rw [← hcB1]
      simp only [rB1, c3AdjSub1Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h11, h12, h6, h13,
        i64w (0 : Int64) 0#32, BitVec.add_zero, ha0Rd, hm0Rd, b1w, d1, b2w, and_self]
    have hfrB1 : ∀ r, r ≠ .x3 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 → getSReg cB1 r = getSReg c0 r :=
      fun r h3 h6n h14n h15n => by
        rw [← hcB1]
        simp only [rB1, c3AdjSub1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ne _ h3.symm, getSReg_setSReg_ne _ h6n.symm,
          getSReg_setSReg_ne _ h14n.symm, getSReg_setSReg_ne _ h15n.symm]
    let rB := evalMegaBlock c3AdjSub2Ops cB1 im0 []
    have hblkB2 := coreIoExec_of_megaBlock 3 5 0x90c c3AdjSub2Ops cert_adjSub2 cB1 im0 []
      hpcB1 hntB1 hnpB1 hld (by simp only [c3AdjSub2Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hregB1.2.2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero, haStk, and_self])
    dsimp only at hblkB2
    let im1 := im0.writeWord (pA.extractLsb' 2 10) outW
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3AdjSub2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hregB1.1, hregB1.2.1, hregB1.2.2.2.2.1,
        i64w (0 : Int64) 0#32, BitVec.add_zero, outW, im1]
    have hag1 : imemAgreeOutside im0 im1 (pA.toNat / 4) (pA.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld haStk
    have hpcB : rB.1.pc = 0x916#32 := by rw [evalMegaBlock_pc, hpcB1]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB1
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB1
    have hregB : getSReg rB.1 .x6 = bMid ∧ getSReg rB.1 .x11 = pA + 4#32 ∧
        getSReg rB.1 .x12 = pM + 4#32 ∧ getSReg rB.1 .x13 = w32 (m + 1) := by
      simp only [rB, c3AdjSub2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hregB1.1, hregB1.2.1, hregB1.2.2.1, hregB1.2.2.2.1, hregB1.2.2.2.2.1, hregB1.2.2.2.2.2.1,
        hregB1.2.2.2.2.2.2, i64w (4 : Int64) 4#32, bMid, and_self]
    have hfrB : ∀ r, r ≠ .x3 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        getSReg rB.1 r = getSReg c0 r := fun r h3 h6n h11n h12n _ h14n h15n => by
      simp only [rB, c3AdjSub2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h11n.symm,
        getSReg_setSReg_ne _ h12n.symm, getSReg_setSReg_ne _ h14n.symm,
        hfrB1 r h3 h6n h14n h15n]
    have hexB : CoreIoExec 3 (rB1.2.2.2 ++ rB.2.2.2)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      (hblkB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB1 ▸ h.1, h.2.1⟩)).trans
        (hblkB2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩))
    have hcmB : commProj (rB1.2.2.2 ++ rB.2.2.2) = [] := by
      dsimp only [rB1, rB]
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3AdjSub1Ops (by decide),
        c3_commProj_evalMegaBlock_free c3AdjSub2Ops (by decide), List.nil_append]
    have hbor : (bMid = 0#32 ∨ bMid = 1#32) ∧
        outW.toNat + m0.toNat + bor.toNat = a0.toNat + bMid.toNat * 2 ^ 32 := by
      have hs1 : d1.toNat + bor.toNat = a0.toNat + (if a0.ult bor then 1 else 0) * 2 ^ 32 :=
        bv32_sub_borrow a0 bor
      have hs2 : outW.toNat + m0.toNat = d1.toNat + (if d1.ult m0 then 1 else 0) * 2 ^ 32 :=
        bv32_sub_borrow d1 m0
      have hb1n : b1w.toNat = if a0.ult bor then 1 else 0 := by dsimp only [b1w]; split <;> rfl
      have hb2n : b2w.toNat = if d1.ult m0 then 1 else 0 := by dsimp only [b2w]; split <;> rfl
      have hb1v : b1w = 0#32 ∨ b1w = 1#32 := by dsimp only [b1w]; split <;> simp
      have hb2v : b2w = 0#32 ∨ b2w = 1#32 := by dsimp only [b2w]; split <;> simp
      have hne11 : ¬ (b1w = 1#32 ∧ b2w = 1#32) := by
        rintro ⟨h1, h2⟩
        have hbN : bor.toNat ≤ 1 := by rcases hbor01 with rfl | rfl <;> decide
        have ha0L := a0.isLt; have hm0L := m0.isLt
        rw [h1] at hb1n; rw [h2] at hb2n
        have : (if a0.ult bor then 1 else 0) = 1 := by simpa using hb1n.symm
        have : (if d1.ult m0 then 1 else 0) = 1 := by simpa using hb2n.symm
        omega
      have h0n : (0#32).toNat = 0 := rfl
      have h1n : (1#32).toNat = 1 := rfl
      rcases hb1v with h1 | h1 <;> rcases hb2v with h2 | h2
      · have hbm : bMid = 0#32 := by dsimp only [bMid]; rw [h1, h2]; rfl
        refine ⟨Or.inl hbm, ?_⟩
        rw [h1, h0n] at hb1n; rw [h2, h0n] at hb2n; rw [hbm, h0n]; omega
      · have hbm : bMid = 1#32 := by dsimp only [bMid]; rw [h1, h2]; rfl
        refine ⟨Or.inr hbm, ?_⟩
        rw [h1, h0n] at hb1n; rw [h2, h1n] at hb2n; rw [hbm, h1n]; omega
      · have hbm : bMid = 1#32 := by dsimp only [bMid]; rw [h1, h2]; rfl
        refine ⟨Or.inr hbm, ?_⟩
        rw [h1, h1n] at hb1n; rw [h2, h0n] at hb2n; rw [hbm, h1n]; omega
      · exact absurd ⟨h1, h2⟩ hne11
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h13D, hfrD⟩ :=
      c3fl_dec_step 0x916 .x13 2 cert_adjSubDec hw13 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x918#32 := by rw [hpcD]; decide
    have h13D' : getSReg cD .x13 = w32 m := by rw [h13D, hregB.2.2.2, c3fl_dec_nat]
    have hbr := coreIoExec_branch_tgt 3 0x918 1 .x13 .x0 (-28) 2 0x8fc#32 0x91a#32 cert_adjSubBr
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    cases m with
    | zero =>
      cases asTl with
      | cons _ _ => simp at hasTlL
      | nil =>
        cases msTl with
        | cons _ _ => simp at hmsTlL
        | nil =>
          have hcF : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = false := by
            rw [h13D', c3fl_getSReg_x0]; rfl
          have hbr' : CoreIoExec 3 [(0x918#32, .pure)] (fun c im => c = cD ∧ im = im1)
              (fun c im => c = { cD with pc := 0x91a#32 } ∧ im = im1 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
          refine ⟨_, { cD with pc := 0x91a#32 }, im1, [outW], bMid, ?_,
            (hexB.trans hexD).trans hbr',
            rfl, hntD, hnpD, hld1, hag1, rfl,
            by simp only [readWords, im1, WordMem.readWord_writeWord_same],
            hbor.1, by simpa [words32Nat] using hbor.2,
            fun r h3 h6n h11n h12n h13n h14n h15n => by
              rw [getSReg_with_pc, hfrD r h13n, hfrB r h3 h6n h11n h12n h13n h14n h15n]⟩
          simp only [commProj_append, hcmB, hcmD,
            show commProj [(0x918#32, .pure)] = [] from rfl, List.nil_append]
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x13) (getSReg cD .x0) = true := by
        rw [h13D', c3fl_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
      have hbr' : CoreIoExec 3 [(0x918#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x8fc#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hm4N : (pM + 4#32).toNat = pM.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have haTl1 : readWords im1 (pA + 4#32) (m' + 1) = asTl :=
        (readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega))).trans haTlRd
      have hmTl1 : readWords im1 (pM + 4#32) (m' + 1) = msTl :=
        (readWords_eq_of_agreeOutside hag1 (by omega) (by omega)
          (by rcases hdisj with h1 | h2; exact Or.inr (by omega); exact Or.inl (by omega))).trans
            hmTlRd
      obtain ⟨trR, c1, imEnd, osTl, bOut, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hosTlL,
        hrdTl, hbOut01, hsumR, hfrR⟩ :=
        ih (by omega) (by omega) { cD with pc := 0x8fc#32 } im1 (pA + 4#32) (pM + 4#32) bMid
          asTl msTl hasTlL hmsTlL hbor.1 rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x11 (by decide), hregB.2.1])
          (by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x6 (by decide), hregB.1])
          (by rw [getSReg_with_pc]; exact h13D') (by omega) (by omega) (by omega) haTl1
          (by omega) (by omega) hmTl1
          (by rcases hdisj with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
      refine ⟨_, c1, imEnd, outW :: osTl, bOut, ?_,
        ((hexB.trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagR (by omega) (by omega)),
        by simp [hosTlL],
        by rw [readWords_cons imEnd pA (m' + 1) (by omega), hrdTl]
           have h0 : imEnd.readWord (pA.extractLsb' 2 10) = outW := by
             rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega))]
             exact WordMem.readWord_writeWord_same ..
           rw [h0],
        hbOut01, ?_,
        fun r h3 h6n h11n h12n h13n h14n h15n => by
          rw [hfrR r h3 h6n h11n h12n h13n h14n h15n, getSReg_with_pc, hfrD r h13n,
            hfrB r h3 h6n h11n h12n h13n h14n h15n]⟩
      · simp only [commProj_append, hcmB, hcmD,
          show commProj [(0x918#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [words32Nat_cons, words32Nat_cons, words32Nat_cons,
          show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by omega, Nat.pow_add]
        exact adj_sub_step_alg hbor.2 hsumR

theorem c3_cond_adj_m_exec (c0 : CSt) (im0 : Imem) (pOut pM t0 retPc : W32) (ws ms : L32)
    (hwsL : ws.length = 8) (hmsL : ms.length = 8)
    (_ht : t0.toInt.natAbs ≤ 1)
    (hmLo : 2 ^ 254 < words32Nat ms) (hmHi : words32Nat ms < 2 ^ 256)
    (hRange : -(2 ^ 254 : Int) ≤ (words32Nat ws : Int) + t0.toInt * 2 ^ 256 ∧
              (words32Nat ws : Int) + t0.toInt * 2 ^ 256 < 2 ^ 256 + 2 ^ 254)
    (hpc : c0.pc = 0x8d0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (h10 : getSReg c0 .x10 = pOut) (h12 : getSReg c0 .x12 = pM) (h5 : getSReg c0 .x5 = t0)
    (h26 : getSReg c0 .x26 = retPc) (hretEv : retPc &&& ~~~1#32 = retPc)
    (hoLo : megaImageBytes 3 ≤ pOut.toNat) (ho4 : pOut.toNat % 4 = 0)
    (hoHi : pOut.toNat + 32 ≤ 0x1000) (hoRd : readWords im0 pOut 8 = ws)
    (hm4 : pM.toNat % 4 = 0) (hmHiP : pM.toNat + 32 ≤ 0x1000) (hmRd : readWords im0 pM 8 = ms)
    (hdisj : pOut.toNat + 32 ≤ pM.toNat ∨ pM.toNat + 32 ≤ pOut.toNat) :
    ∃ tr c1 im1 os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = retPc ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + 8) ∧
      os.length = 8 ∧ readWords im1 pOut 8 = os ∧
      (words32Nat os : Int) % (words32Nat ms : Int) =
        ((words32Nat ws : Int) + t0.toInt * 2 ^ 256) % (words32Nat ms : Int) ∧
      getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x7 = getSReg c0 .x7 ∧ getSReg c1 .x8 = getSReg c0 .x8 ∧
      getSReg c1 .x9 = getSReg c0 .x9 ∧ getSReg c1 .x10 = pOut ∧
      getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hbrZ := coreIoExec_branch_tgt 3 0x8d0 0 .x5 .x0 74 4 0x91a#32 0x8d4#32 cert_adjBrZero
    (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  by_cases ht0 : t0.toInt = 0
  · have ht0w : t0 = 0#32 := by
      have h := bv32_toInt_ofInt_eq ht0; simpa using h
    have hcT : branchCond 0 (getSReg c0 .x5) (getSReg c0 .x0) = true := by
      rw [h5, ht0w, c3fl_getSReg_x0]; rfl
    have hbrZ' : CoreIoExec 3 [(0x8d0#32, .pure)] (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = { c0 with pc := 0x91a#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrZ
    have hret := coreIoExec_jalr 3 0x91a .x26 cert_adjSubRet { c0 with pc := 0x91a#32 } im0
      rfl hnt hnp hld (by rw [getSReg_with_pc, h26]; exact hretEv)
    have hret' : CoreIoExec 3 [(0x91a#32, .pure)] (fun c im => c = { c0 with pc := 0x91a#32 } ∧
      im = im0)
        (fun c im => c = { c0 with pc := retPc } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [getSReg_with_pc, h26] using hret
    refine ⟨_, { c0 with pc := retPc }, im0, ws, ?_,
      (hbrZ'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hret',
      rfl, hnt, hnp, hld, fun _ _ => rfl, hwsL, hoRd, by rw [ht0]; simp,
      rfl, rfl, rfl, rfl, rfl, h10, rfl⟩
    simp only [commProj_append, show commProj [(0x8d0#32, .pure)] = [] from rfl,
      show commProj [(0x91a#32, .pure)] = [] from rfl, List.nil_append]
  · have hcF : branchCond 0 (getSReg c0 .x5) (getSReg c0 .x0) = false := by
      rw [h5, c3fl_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]
      intro h0; exact ht0 (by rw [h0]; rfl)
    have hbrZ' : CoreIoExec 3 [(0x8d0#32, .pure)] (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = { c0 with pc := 0x8d4#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrZ
    let rI := evalMegaBlock c3AdjInitOps { c0 with pc := 0x8d4#32 } im0 []
    have hblkI := coreIoExec_of_megaBlock 3 3 0x8d4 c3AdjInitOps cert_adjInit
      { c0 with pc := 0x8d4#32 } im0 [] rfl hnt hnp hld
      (by simp [c3AdjInitOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkI
    have hpcI : rI.1.pc = 0x8da#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregI : getSReg rI.1 .x11 = pOut ∧ getSReg rI.1 .x6 = 0#32 ∧ getSReg rI.1 .x13 = 8#32 := by
      simp only [rI, c3AdjInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c3fl_getSReg_x0, BitVec.zero_add,
        h10, i64w (0 : Int64) 0#32, i64w (8 : Int64) 8#32, and_self]
    have hfrI : ∀ r, r ≠ .x6 → r ≠ .x11 → r ≠ .x13 → getSReg rI.1 r = getSReg c0 r :=
      fun r h6n h11n h13n => by
        simp only [rI, c3AdjInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ne _ h6n.symm, getSReg_setSReg_ne _ h11n.symm,
          getSReg_setSReg_ne _ h13n.symm]
    have hbrP := coreIoExec_branch_tgt 3 0x8da 2 .x0 .x5 34 4 0x8fc#32 0x8de#32 cert_adjBrPos
      (by decide) (by decide) (by decide) rI.1 im0 hpcI hntI hnpI hld
    have hwLt := words32Nat_lt_pow256 hwsL
    by_cases htPos : 0 < t0.toInt
    · have ht1 : t0.toInt = 1 := by omega
      have hcT : branchCond 2 (getSReg rI.1 .x0) (getSReg rI.1 .x5) = true := by
        rw [c3fl_getSReg_x0, hfrI .x5 (by decide) (by decide) (by decide), h5]
        simp only [branchCond, BitVec.slt, BitVec.toInt_zero, ht1]; decide
      have hbrP' : CoreIoExec 3 [(0x8da#32, .pure)] (fun c im => c = rI.1 ∧ im = im0)
          (fun c im => c = { rI.1 with pc := 0x8fc#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrP
      obtain ⟨trS, cS, imEnd, os, bOut, hcmS, hexS, hpcS, hntS, hnpS, hldEnd, hagS, hosL, hrdS,
        hbOut01, hsumS, hfrS⟩ :=
        c3_adj_sub_loop_exec 8 (by decide) (by decide) { rI.1 with pc := 0x8fc#32 } im0 pOut pM
          0#32 ws ms hwsL hmsL (Or.inl rfl) rfl hntI hnpI hld
          (by rw [getSReg_with_pc]; exact hregI.1)
          (by rw [getSReg_with_pc, hfrI .x12 (by decide) (by decide) (by decide), h12])
          (by rw [getSReg_with_pc]; exact hregI.2.1)
          (by rw [getSReg_with_pc]; exact hregI.2.2) hoLo ho4 hoHi hoRd hm4 hmHiP hmRd hdisj
      have hfrAll : ∀ r, r ≠ .x3 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          getSReg cS r = getSReg c0 r := fun r h3 h6n h11n h12n h13n h14n h15n => by
        rw [hfrS r h3 h6n h11n h12n h13n h14n h15n, getSReg_with_pc, hfrI r h6n h11n h13n]
      have h26S : getSReg cS .x26 = retPc := by
        rw [hfrAll .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h26]
      have hret := coreIoExec_jalr 3 0x91a .x26 cert_adjSubRet cS imEnd hpcS hntS hnpS hldEnd
        (by rw [h26S]; exact hretEv)
      have hret' : CoreIoExec 3 [(0x91a#32, .pure)] (fun c im => c = cS ∧ im = imEnd)
          (fun c im => c = { cS with pc := retPc } ∧ im = imEnd ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h26S] using hret
      have hmodEq : (words32Nat os : Int) % (words32Nat ms : Int) =
          ((words32Nat ws : Int) + t0.toInt * 2 ^ 256) % (words32Nat ms : Int) := by
        have hb1 : bOut.toNat = 1 := by
          rcases hbOut01 with rfl | rfl
          · simp at hsumS; omega
          · decide
        rw [hb1] at hsumS
        have heq : (words32Nat os : Int) + (words32Nat ms : Int) =
            (words32Nat ws : Int) + t0.toInt * 2 ^ 256 := by
          rw [ht1]; simp at hsumS; omega
        rw [← heq, Int.add_emod_right]
      refine ⟨_, { cS with pc := retPc }, imEnd, os, ?_,
        ((((hbrZ'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hbrP'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
        rfl, hntS, hnpS, hldEnd, hagS, hosL, hrdS, hmodEq,
        (by rw [getSReg_with_pc]
            exact hfrAll .x1 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc]
            exact hfrAll .x2 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc]
            exact hfrAll .x7 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc]
            exact hfrAll .x8 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc]
            exact hfrAll .x9 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc, hfrAll .x10 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), h10]),
        (by rw [getSReg_with_pc]
            exact hfrAll .x27 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide))⟩
      simp only [commProj_append, show commProj [(0x8d0#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3AdjInitOps (by decide),
        show commProj [(0x8da#32, .pure)] = [] from rfl, hcmS,
        show commProj [(0x91a#32, .pure)] = [] from rfl, List.nil_append]
    · have htM1 : t0.toInt = -1 := by omega
      have hcF : branchCond 2 (getSReg rI.1 .x0) (getSReg rI.1 .x5) = false := by
        rw [c3fl_getSReg_x0, hfrI .x5 (by decide) (by decide) (by decide), h5]
        simp only [branchCond, BitVec.slt, BitVec.toInt_zero, htM1]; decide
      have hbrP' : CoreIoExec 3 [(0x8da#32, .pure)] (fun c im => c = rI.1 ∧ im = im0)
          (fun c im => c = { rI.1 with pc := 0x8de#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrP
      obtain ⟨trA, cA, imEnd, os, cOut, hcmA, hexA, hpcA, hntA, hnpA, hldEnd, hagA, hosL, hrdA,
        hcOut01, hsumA, hfrA⟩ :=
        c3_adj_add_loop_exec 8 (by decide) (by decide) { rI.1 with pc := 0x8de#32 } im0 pOut pM
          0#32 ws ms hwsL hmsL (Or.inl rfl) rfl hntI hnpI hld
          (by rw [getSReg_with_pc]; exact hregI.1)
          (by rw [getSReg_with_pc, hfrI .x12 (by decide) (by decide) (by decide), h12])
          (by rw [getSReg_with_pc]; exact hregI.2.1)
          (by rw [getSReg_with_pc]; exact hregI.2.2) hoLo ho4 hoHi hoRd hm4 hmHiP hmRd hdisj
      have hfrAll : ∀ r, r ≠ .x3 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          getSReg cA r = getSReg c0 r := fun r h3 h6n h11n h12n h13n h14n h15n => by
        rw [hfrA r h3 h6n h11n h12n h13n h14n h15n, getSReg_with_pc, hfrI r h6n h11n h13n]
      have h26A : getSReg cA .x26 = retPc := by
        rw [hfrAll .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h26]
      have hret := coreIoExec_jalr 3 0x8fa .x26 cert_adjAddRet cA imEnd hpcA hntA hnpA hldEnd
        (by rw [h26A]; exact hretEv)
      have hret' : CoreIoExec 3 [(0x8fa#32, .pure)] (fun c im => c = cA ∧ im = imEnd)
          (fun c im => c = { cA with pc := retPc } ∧ im = imEnd ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h26A] using hret
      have hmodEq : (words32Nat os : Int) % (words32Nat ms : Int) =
          ((words32Nat ws : Int) + t0.toInt * 2 ^ 256) % (words32Nat ms : Int) := by
        have hosLt := words32Nat_lt_pow256 hosL
        have hc1 : cOut.toNat = 1 := by
          rcases hcOut01 with rfl | rfl
          · simp at hsumA; omega
          · decide
        rw [hc1] at hsumA
        have heq : (words32Nat os : Int) =
            ((words32Nat ws : Int) + t0.toInt * 2 ^ 256) + (words32Nat ms : Int) := by
          rw [htM1]; simp at hsumA; omega
        rw [heq, Int.add_emod_right]
      refine ⟨_, { cA with pc := retPc }, imEnd, os, ?_,
        ((((hbrZ'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hbrP'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
        rfl, hntA, hnpA, hldEnd, hagA, hosL, hrdA, hmodEq,
        (by rw [getSReg_with_pc]
            exact hfrAll .x1 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc]
            exact hfrAll .x2 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc]
            exact hfrAll .x7 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc]
            exact hfrAll .x8 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc]
            exact hfrAll .x9 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)),
        (by rw [getSReg_with_pc, hfrAll .x10 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), h10]),
        (by rw [getSReg_with_pc]
            exact hfrAll .x27 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide))⟩
      simp only [commProj_append, show commProj [(0x8d0#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3AdjInitOps (by decide),
        show commProj [(0x8da#32, .pure)] = [] from rfl, hcmA,
        show commProj [(0x8fa#32, .pure)] = [] from rfl, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
