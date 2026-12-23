/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof

/-!
# Phase-2B Tier-1 `fe2625_reduce` Tight-Bound & `to_bytes` Proofs in `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1BytesProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom RV32IMC machine-code proofs:
1. `fe2625_reduce_tight_and_s8_11` (`0x6000_f326`): unconditional `Fe2625TightBound`
   (`even < 2^26`, `odd < 3 * 2^24`), `(outW 9).toNat < 2^25`, and `s8..s11` preservation.
2. `bao1xBoot0_fe2625_to_bytes_correct` (`0x6000_f124`, 358 `Boot0Steps` → canonical 32B LE).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Unconditional Tight Bound & `s8..s11` Preservation for `fe2625_reduce` (`0x6000_f326`) -/

private theorem fin10_cases {P : Fin 10 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) (h8 : P ⟨8, by decide⟩)
    (h9 : P ⟨9, by decide⟩) : ∀ i : Fin 10, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7 | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9
  | ⟨k + 10, hk⟩ => absurd hk (Nat.not_lt.mpr (Nat.le_add_left 10 k))

private theorem u64Lo_pair_tb (lo hi : BitVec 32) :
    u64Lo ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; unfold u64Lo
  change (((hi.setWidth 64 <<< 32) ||| lo.setWidth 64).extractLsb' 0 32).getLsbD k = lo.getLsbD k
  have hk64 : k < 64 := Nat.lt_trans hk (by decide)
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, Nat.zero_add, hk, hk64, decide_true, Bool.true_and,
    Bool.not_true, Bool.false_and, Bool.false_or]

private theorem u64Hi_pair_tb (lo hi : BitVec 32) :
    u64Hi ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; unfold u64Hi
  change (((hi.setWidth 64 <<< 32) ||| lo.setWidth 64).extractLsb' 32 32).getLsbD k = hi.getLsbD k
  have hk64 : 32 + k < 64 := Nat.add_lt_add_left hk 32
  have hge32 : 32 ≤ 32 + k := Nat.le_add_right 32 k
  have hnot32 : ¬(32 + k < 32) := Nat.not_lt.mpr hge32
  have hLoF : lo.getLsbD (32 + k) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) hge32))
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hk, hk64, Nat.lt_trans hk (by decide : 32 < 64), hnot32, hLoF,
    decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.or_false,
    Nat.add_sub_cancel_left]

private theorem mem_cal_s8 : Reg.s8 ∈ rvCalleeSaved :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
private theorem mem_cal_s9 : Reg.s9 ∈ rvCalleeSaved :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _)))))))))
private theorem mem_cal_s10 : Reg.s10 ∈ rvCalleeSaved :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
private theorem mem_cal_s11 : Reg.s11 ∈ rvCalleeSaved :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))

/-- **Unconditional Tight Output Bound & `s8..s11` Preservation for `fe2625_reduce`
(`0x6000_f326`):**
Derived directly from `bao1xBoot0_fe2625_reduce_raw`, `dalekReduceSpec_tight`,
`dalekReduceSpec_limb9_lt`, and `boot0Steps_det_v2`. -/
public theorem fe2625_reduce_tight_and_s8_11 (env : MmioEnv 32) (st stEnd : MmioState 32)
    (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
    (stackW outInit inW stackW' outW inW' : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hM0 : (CryptoMemV2.mk (.word spBase 8 stackW) (.word pOut 10 outInit) (.word pIn 20 inW)
      .empty .empty .empty).Matches frame st.mach.data.dmem)
    (hSteps : Boot0Steps env 178 st stEnd)
    (_hBnd26 : ∀ i < 10, (outW i).toNat < 2 ^ 26)
    (hMEnd : (CryptoMemV2.mk (.word spBase 8 stackW') (.word pOut 10 outW) (.word pIn 20 inW')
      .empty .empty .empty).Matches frame stEnd.mach.data.dmem) :
    Fe2625TightBound (fun i => outW i.val) ∧ (outW 9).toNat < 2 ^ 25 ∧
      stEnd.mach.data.regs.get .s8 = st.mach.data.regs.get .s8 ∧
      stEnd.mach.data.regs.get .s9 = st.mach.data.regs.get .s9 ∧
      stEnd.mach.data.regs.get .s10 = st.mach.data.regs.get .s10 ∧
      stEnd.mach.data.regs.get .s11 = st.mach.data.regs.get .s11 := by
  let L : Fin 10 → BitVec 64 := fun i =>
    ((inW (2 * i.val + 1)).zeroExtend 64 <<< 32) ||| (inW (2 * i.val)).zeroExtend 64
  rcases bao1xBoot0_fe2625_reduce_raw env st frame spBase pOut pIn stackW outInit inW L ra
      hPc hSp hA0 hA1 hRa hRaAl
      (fun i => (u64Lo_pair_tb _ _).symm) (fun i => (u64Hi_pair_tb _ _).symm)
      (cryptoMemV2_eq_v1_word3.mpr hM0)
    with ⟨st5, w0_4, w1_4, w2_4, hB5, _, _, _, hCal5, hM5V1, hOut5⟩
  have hEqSt : st5 = stEnd := boot0Steps_det_v2 hB5 hSteps
  subst hEqSt
  have hSep4 : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word pOut 10 w1_4).asSep ⋆
      ((CryptoRegionV2.word spBase 8 w0_4).asSep ⋆ (CryptoRegionV2.word pIn 20 w2_4).asSep ⋆
        frame) := by
    have hm := (cryptoMemV2_mk3_unmatch (cryptoMemV2_eq_v1_word3.mp hM5V1)).2.2.2
    rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at hm
    rw [Std.ExtHashMap.sep_comm_l] at hm
    rw [← Std.ExtHashMap.sep_assoc (CryptoRegionV2.word spBase 8 w0_4).asSep] at hm; exact hm
  have hSepE : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word pOut 10 outW).asSep ⋆
      ((CryptoRegionV2.word spBase 8 stackW').asSep ⋆ (CryptoRegionV2.word pIn 20 inW').asSep ⋆
        frame) := by
    have hm := (cryptoMemV2_mk3_unmatch hMEnd).2.2.2
    rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at hm
    rw [Std.ExtHashMap.sep_comm_l] at hm
    rw [← Std.ExtHashMap.sep_assoc (CryptoRegionV2.word spBase 8 stackW').asSep] at hm; exact hm
  have hLoad : ∀ idx < 10, outW idx = w1_4 idx := fun idx hi =>
    wordRegionV2_load_eq hi (by decide) hSepE hSep4
  have hOutFn : (fun i : Fin 10 => outW i.val) = dalekReduceSpec L :=
    funext fun i => (hLoad i.val i.isLt).trans (hOut5 i)
  exact ⟨by rw [hOutFn]; exact dalekReduceSpec_tight L,
    by rw [hLoad 9 (by decide), hOut5 ⟨9, by decide⟩]; exact dalekReduceSpec_limb9_lt L,
    hCal5 .s8 mem_cal_s8, hCal5 .s9 mem_cal_s9, hCal5 .s10 mem_cal_s10, hCal5 .s11 mem_cal_s11⟩

/-! ## 2. `FieldElement2625::to_bytes` (`0x6000_f124`, 358 `Boot0Steps` → Canonical 32B LE) -/

/-! ### Pure Canonicalization & 32-Byte Packing Algebra (`<= std3`, Direct Arithmetic) -/

private theorem nat_div_pow_add (a b k m : Nat) :
    (a + b * 2 ^ k) / 2 ^ (k + m) = (b + a / 2 ^ k) / 2 ^ m := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
      Nat.add_comm]

private theorem nat_mod_mul_split (m n k : Nat) :
    m % (n * k) = m % n + n * (m / n % k) := by
  by_cases hn : n = 0
  · subst hn; simp only [Nat.zero_mul, Nat.mod_zero, Nat.add_zero]
  · by_cases hk : k = 0
    · subst hk; simp only [Nat.mul_zero, Nat.mod_zero]
      rw [Nat.add_comm]; exact (Nat.div_add_mod m n).symm
    · have h2 := Nat.div_add_mod (m % (n * k)) n
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h2
      rw [← h2, Nat.add_comm]

private theorem nat_carry_mod_pow (a b k m : Nat) :
    a % 2 ^ k + ((b + a / 2 ^ k) % 2 ^ m) * 2 ^ k = (a + b * 2 ^ k) % 2 ^ (k + m) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.pow_add, nat_mod_mul_split, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ hpos, Nat.add_comm (a / 2 ^ k) b, Nat.mul_comm (2 ^ k)]

private theorem fe2625Val_lt_two_p25519 (h : Fin 10 → BitVec 32)
    (hb : ∀ i : Fin 10, (h i).toNat < 2 ^ 26) (hb9 : (h ⟨9, by decide⟩).toNat < 2 ^ 25) :
    fe2625Val h < 2 * p25519 := by
  have hMul : ∀ (x s : Nat), x < 2 ^ 26 → x * 2 ^ s < 2 ^ (26 + s) := fun x s hx => by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos s)
  have hLe : ∀ (a b : Nat), a ≤ b → 2 ^ a ≤ 2 ^ b :=
    fun a b hab => Nat.pow_le_pow_right (by decide) hab
  have t0 : (h ⟨0, by decide⟩).toNat < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hb ⟨0, by decide⟩) (hLe 26 230 (by decide))
  have t1 : (h ⟨1, by decide⟩).toNat * 2 ^ 26 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 26 (hb ⟨1, by decide⟩)) (hLe 52 230 (by decide))
  have t2 : (h ⟨2, by decide⟩).toNat * 2 ^ 51 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 51 (hb ⟨2, by decide⟩)) (hLe 77 230 (by decide))
  have t3 : (h ⟨3, by decide⟩).toNat * 2 ^ 77 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 77 (hb ⟨3, by decide⟩)) (hLe 103 230 (by decide))
  have t4 : (h ⟨4, by decide⟩).toNat * 2 ^ 102 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 102 (hb ⟨4, by decide⟩)) (hLe 128 230 (by decide))
  have t5 : (h ⟨5, by decide⟩).toNat * 2 ^ 128 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 128 (hb ⟨5, by decide⟩)) (hLe 154 230 (by decide))
  have t6 : (h ⟨6, by decide⟩).toNat * 2 ^ 153 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 153 (hb ⟨6, by decide⟩)) (hLe 179 230 (by decide))
  have t7 : (h ⟨7, by decide⟩).toNat * 2 ^ 179 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 179 (hb ⟨7, by decide⟩)) (hLe 205 230 (by decide))
  have t8 : (h ⟨8, by decide⟩).toNat * 2 ^ 204 < 2 ^ 230 := hMul _ 204 (hb ⟨8, by decide⟩)
  have t9 : (h ⟨9, by decide⟩).toNat * 2 ^ 230 < 2 ^ 255 := by
    rw [show (255 : Nat) = 25 + 230 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hb9 (Nat.two_pow_pos 230)
  have hSumLt : fe2625Val h < 9 * 2 ^ 230 + 2 ^ 255 := by
    unfold fe2625Val
    have h8 : (h ⟨0, by decide⟩).toNat + (h ⟨1, by decide⟩).toNat * 2 ^ 26 +
        (h ⟨2, by decide⟩).toNat * 2 ^ 51 + (h ⟨3, by decide⟩).toNat * 2 ^ 77 +
        (h ⟨4, by decide⟩).toNat * 2 ^ 102 + (h ⟨5, by decide⟩).toNat * 2 ^ 128 +
        (h ⟨6, by decide⟩).toNat * 2 ^ 153 + (h ⟨7, by decide⟩).toNat * 2 ^ 179 +
        (h ⟨8, by decide⟩).toNat * 2 ^ 204 < 9 * 2 ^ 230 := by
      have h9eq : 9 * 2 ^ 230 = 2 ^ 230 + 2 ^ 230 + 2 ^ 230 + 2 ^ 230 + 2 ^ 230 + 2 ^ 230 +
          2 ^ 230 + 2 ^ 230 + 2 ^ 230 := by
        simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
      rw [h9eq]
      exact Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add
        (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add t0 t1) t2) t3) t4) t5) t6) t7) t8
    exact Nat.add_lt_add h8 t9
  have hBound : 9 * 2 ^ 230 + 2 ^ 255 ≤ 2 * p25519 := by
    have hp : p25519 + 19 = 2 ^ 255 := beq_iff_eq.mp (by decide)
    have h2p : 2 * p25519 + 38 = 2 ^ 255 + 2 ^ 255 := by
      rw [Nat.two_mul, show (38 : Nat) = 19 + 19 from rfl,
          show p25519 + p25519 + (19 + 19) = (p25519 + 19) + (p25519 + 19) by ac_rfl, hp]
    have h9 : 9 * 2 ^ 230 + 38 ≤ 2 ^ 255 := by
      have h10 : 10 * 2 ^ 230 ≤ 2 ^ 255 := by
        rw [show (255 : Nat) = 25 + 230 from rfl, Nat.pow_add]
        exact Nat.mul_le_mul_right _ (by decide : 10 ≤ 2 ^ 25)
      have h38 : 38 ≤ 2 ^ 230 := Nat.le_trans (by decide : 38 ≤ 2 ^ 6) (hLe 6 230 (by decide))
      have hsplit : 10 * 2 ^ 230 = 9 * 2 ^ 230 + 2 ^ 230 := Nat.succ_mul 9 _
      exact Nat.le_trans (Nat.add_le_add_left h38 _) (hsplit ▸ h10)
    have hTot : 9 * 2 ^ 230 + 2 ^ 255 + 38 ≤ 2 * p25519 + 38 := by
      rw [h2p, Nat.add_right_comm]
      exact Nat.add_le_add_right h9 _
    exact Nat.le_of_add_le_add_right hTot
  exact Nat.lt_of_lt_of_le hSumLt hBound

private theorem canon_mod_p25519 (v : Nat) (hv : v < 2 * p25519) :
    (v + 19 * ((v + 19) / 2 ^ 255)) % 2 ^ 255 = v % p25519 ∧
    (v + 19 * ((v + 19) / 2 ^ 255)) % 2 ^ 255 < p25519 := by
  have hpEq : p25519 + 19 = 2 ^ 255 := beq_iff_eq.mp (by decide)
  have hpLt : p25519 < 2 ^ 255 := by rw [← hpEq]; exact Nat.lt_add_of_pos_right (by decide)
  by_cases hlt : v < p25519
  · have h19 : v + 19 < 2 ^ 255 := by rw [← hpEq]; exact Nat.add_lt_add_right hlt 19
    rw [Nat.div_eq_of_lt h19, Nat.mul_zero, Nat.add_zero,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt hpLt), Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, hlt⟩
  · have hge : p25519 ≤ v := Nat.le_of_not_lt hlt
    let r := v - p25519
    have hvEq : v = r + p25519 := (Nat.sub_add_cancel hge).symm
    have hrLt : r < p25519 := by
      rw [Nat.two_mul] at hv; exact Nat.sub_lt_left_of_lt_add hge hv
    have hrLt255 : r < 2 ^ 255 := Nat.lt_trans hrLt hpLt
    have h19 : v + 19 = r + 1 * 2 ^ 255 := by
      rw [hvEq, Nat.add_assoc, hpEq, Nat.one_mul]
    rw [h19, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 255), Nat.div_eq_of_lt hrLt255,
        Nat.zero_add, Nat.mul_one, h19, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLt255,
        hvEq, show r + p25519 = r + 1 * p25519 by rw [Nat.one_mul],
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLt]
    exact ⟨rfl, hrLt⟩

private theorem bv32_shr_byte (x : BitVec 32) (s : Nat) :
    ((x >>> s).setWidth 8).toNat = (x.toNat / 2 ^ s) % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_shl_shr_toNat (x : BitVec 32) (k r : Nat) (hk : k ≤ 32) (hkr : k ≤ r) :
    ((x <<< k) >>> r).toNat = (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h32 : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have hrk : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hkr]
  rw [h32, Nat.mul_mod_mul_right, hrk, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.two_pow_pos k)]

private theorem bv32_shl_shr_byte (x : BitVec 32) (k r : Nat) (hk : k ≤ 32) (hkr : k ≤ r)
    (hr : r ≤ 32) (h8 : 32 - r ≤ 8) :
    (((x <<< k) >>> r).setWidth 8).toNat = (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) := by
  rw [BitVec.toNat_setWidth, bv32_shl_shr_toNat x k r hk hkr]
  have hlt : (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) < 256 := by
    have h1 : x.toNat % 2 ^ (32 - k) < 2 ^ (32 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : 2 ^ (32 - k) = 2 ^ (32 - r) * 2 ^ (r - k) := by
      rw [← Nat.pow_add, Nat.sub_add_sub_cancel hr hkr]
    have h3 : (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) < 2 ^ (32 - r) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_eq h1 h2)
    exact Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) h8)
  exact Nat.mod_eq_of_lt hlt

private theorem bv32_join_byte (x y : BitVec 32) (k r m : Nat) (hk : k ≤ 32) (hkr : k ≤ r)
    (hr : r ≤ 32) (hm : m = 32 - r) (hm8 : m ≤ 8) :
    ((((x <<< k) >>> r) ||| (y <<< m)).setWidth 8).toNat =
      (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) + (y.toNat % 2 ^ (8 - m)) * 2 ^ m := by
  have ha := bv32_shl_shr_toNat x k r hk hkr
  have hm32 : m ≤ 32 := Nat.le_trans hm8 (by decide)
  have haLt : ((x <<< k) >>> r).toNat < 2 ^ m := by
    rw [ha]; have h1 := Nat.mod_lt x.toNat (Nat.two_pow_pos (32 - k))
    have h2 : 2 ^ (32 - k) = 2 ^ m * 2 ^ (r - k) := by
      rw [hm, ← Nat.pow_add, Nat.sub_add_sub_cancel hr hkr]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_eq h1 h2)
  have hb : (y <<< m).toNat = (y.toNat % 2 ^ (32 - m)) * 2 ^ m := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h32 : 2 ^ 32 = 2 ^ (32 - m) * 2 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel hm32]
    rw [h32, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, Nat.or_comm, hb, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt haLt, Nat.shiftLeft_eq, ha]
  have h8 : 2 ^ 8 = 2 ^ m * 2 ^ (8 - m) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hm8]
  have h32m : 2 ^ (8 - m) ∣ 2 ^ (32 - m) :=
    Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right (by decide : 8 ≤ 32) m)
  have haLt' : (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) < 2 ^ m := ha ▸ haLt
  rw [Nat.add_comm, h8, nat_mod_mul_split,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haLt',
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt haLt', Nat.zero_add,
      Nat.mod_mod_of_dvd _ h32m, Nat.mul_comm (2 ^ m)]

private def le16 (f : Nat → Nat) : Nat :=
  f 0 + 256 * (f 1 + 256 * (f 2 + 256 * (f 3 + 256 * (f 4 + 256 * (f 5 + 256 * (f 6 +
  256 * (f 7 + 256 * (f 8 + 256 * (f 9 + 256 * (f 10 + 256 * (f 11 + 256 * (f 12 +
  256 * (f 13 + 256 * (f 14 + 256 * f 15))))))))))))))

private theorem leBytesToNat_nil : leBytesToNat [] = 0 := rfl
private theorem leBytesToNat_cons (b : UInt8) (bs : List UInt8) :
    leBytesToNat (b :: bs) = b.toNat + 256 * leBytesToNat bs := rfl

private theorem leBytesToNat_append_v2 : ∀ (l1 l2 : List UInt8),
    leBytesToNat (l1 ++ l2) = leBytesToNat l1 + 256 ^ l1.length * leBytesToNat l2
  | [], l2 => by
    rw [List.nil_append, leBytesToNat_nil, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | b :: bs, l2 => by
    rw [List.cons_append, List.length_cons, leBytesToNat_cons, leBytesToNat_cons,
        leBytesToNat_append_v2 bs l2, Nat.mul_add, Nat.pow_succ,
        Nat.mul_comm (256 ^ bs.length) 256, Nat.mul_assoc, Nat.add_assoc]

private theorem leBytesToNat_32_split (b : Nat → UInt8) :
    leBytesToNat ((List.range 32).map b) =
      le16 (fun i => (b i).toNat) + 2 ^ 128 * le16 (fun i => (b (16 + i)).toNat) := by
  have h16 : ∀ f : Nat → UInt8,
      leBytesToNat ((List.range 16).map f) = le16 (fun i => (f i).toNat) := fun f => by
    have hL : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
    rw [hL]
    change (f 0).toNat + 256 * ((f 1).toNat + 256 * ((f 2).toNat + 256 * ((f 3).toNat +
      256 * ((f 4).toNat + 256 * ((f 5).toNat + 256 * ((f 6).toNat + 256 * ((f 7).toNat +
      256 * ((f 8).toNat + 256 * ((f 9).toNat + 256 * ((f 10).toNat + 256 * ((f 11).toNat +
      256 * ((f 12).toNat + 256 * ((f 13).toNat + 256 * ((f 14).toNat + 256 * ((f 15).toNat +
      256 * 0))))))))))))))) = _
    rw [Nat.mul_zero, Nat.add_zero]; rfl
  have hR : List.range 32 = List.range 16 ++ (List.range 16).map (16 + ·) := by
    change List.range (16 + 16) = _; exact List.range_add
  have hP : 256 ^ 16 = 2 ^ 128 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [hR, List.map_append, List.map_map, leBytesToNat_append_v2, h16]
  have hC : (b ∘ fun x => 16 + x) = fun i => b (16 + i) := rfl
  rw [hC, h16, List.length_map, List.length_range, hP]

private theorem nat_div_mod_chain (d k : Nat) :
    d % k + k * (d / k % 256 + 256 * (d / (k * 256) % 256 + 256 * (d / (k * 65536)))) = d := by
  have h1 : d / (k * 256) % 256 + 256 * (d / (k * 65536)) = d / (k * 256) := by
    rw [show k * 65536 = (k * 256) * 256 from (Nat.mul_assoc k 256 256).symm,
        ← Nat.div_div_eq_div_mul d (k * 256) 256, Nat.add_comm]
    exact Nat.div_add_mod (d / (k * 256)) 256
  have h2 : d / k % 256 + 256 * (d / (k * 256)) = d / k := by
    rw [← Nat.div_div_eq_div_mul, Nat.add_comm]
    exact Nat.div_add_mod (d / k) 256
  rw [h1, h2, Nat.add_comm]
  exact Nat.div_add_mod d k

private theorem nat_pack_limb_step (d e r k m1 m2 s2 : Nat)
    (hmk : k * 65536 * m1 = 2 ^ s2) (hm12 : m1 * m2 = 256) :
    d % k + k * (d / k % 256 + 256 * (d / (k * 256) % 256 +
      256 * (d / (k * 65536) + e % m2 * m1 + 256 * r))) =
    d + 2 ^ s2 * (e % m2 + m2 * r) := by
  have hDist :
      d % k + k * (d / k % 256 + 256 * (d / (k * 256) % 256 +
        256 * (d / (k * 65536) + (e % m2 * m1 + 256 * r)))) =
      (d % k + k * (d / k % 256 + 256 * (d / (k * 256) % 256 + 256 * (d / (k * 65536))))) +
        k * 65536 * (e % m2 * m1 + 256 * r) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
    rw [show k * 256 * 256 = k * 65536 from Nat.mul_assoc k 256 256]
  rw [Nat.add_assoc (d / (k * 65536)), hDist, nat_div_mod_chain]
  have hTail : k * 65536 * (e % m2 * m1 + 256 * r) = 2 ^ s2 * (e % m2 + m2 * r) := by
    rw [← hm12, Nat.mul_add, Nat.mul_comm (e % m2) m1, ← Nat.mul_assoc, ← Nat.mul_assoc,
        ← Nat.mul_assoc, hmk, Nat.mul_assoc, Nat.mul_add]
  rw [hTail]

private theorem nat_pack_last_lt (d : Nat) (hd : d < 2 ^ 26) :
    d % 4 + 4 * (d / 4 % 256 + 256 * (d / 1024 % 256 + 256 * (d / 262144 % 256))) = d := by
  have hlt : d / 262144 < 256 := Nat.div_lt_of_lt_mul (by
    rw [show 262144 * 256 = 2 ^ 26 from rfl]; exact hd)
  rw [Nat.mod_eq_of_lt hlt]
  exact nat_div_mod_chain d 4

private theorem pack5_lo_eq (d0 d1 d2 d3 d4 : Nat) (h4 : d4 < 2 ^ 26) :
    d0 % 256 + 256 * (d0 / 256 % 256 + 256 * (d0 / 2 ^ 16 % 256 + 256 * (d0 / 2 ^ 24 +
      d1 % 2 ^ 6 * 4 + 256 * (d1 / 2 ^ 6 % 256 + 256 * (d1 / 2 ^ 14 % 256 + 256 * (d1 / 2 ^ 22 +
      d2 % 2 ^ 5 * 8 + 256 * (d2 / 2 ^ 5 % 256 + 256 * (d2 / 2 ^ 13 % 256 + 256 * (d2 / 2 ^ 21 +
      d3 % 2 ^ 3 * 32 + 256 * (d3 / 2 ^ 3 % 256 + 256 * (d3 / 2 ^ 11 % 256 + 256 * (d3 / 2 ^ 19 +
      d4 % 2 ^ 2 * 64 + 256 * (d4 / 2 ^ 2 % 256 + 256 * (d4 / 2 ^ 10 % 256 +
      256 * (d4 / 2 ^ 18 % 256))))))))))))))) =
    d0 + d1 * 2 ^ 26 + d2 * 2 ^ 51 + d3 * 2 ^ 77 + d4 * 2 ^ 102 := by
  have g0 := fun r => nat_pack_limb_step d0 d1 r 256 4 64 26 rfl rfl
  have g1 := fun r => nat_pack_limb_step d1 d2 r 64 8 32 25 rfl rfl
  have g2 := fun r => nat_pack_limb_step d2 d3 r 32 32 8 26 rfl rfl
  have g3 := fun r => nat_pack_limb_step d3 d4 r 8 64 4 25 rfl rfl
  rw [g0, g1, g2, g3, nat_pack_last_lt d4 h4]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  rw [Nat.mul_comm (2 ^ 26) d1, show 2 ^ 26 * 2 ^ 25 = 2 ^ 51 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 51) d2, show 2 ^ 51 * 2 ^ 26 = 2 ^ 77 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 77) d3, show 2 ^ 77 * 2 ^ 25 = 2 ^ 102 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 102) d4]

private theorem pack5_hi_eq (d5 d6 d7 d8 d9 : Nat) :
    d5 % 256 + 256 * (d5 / 256 % 256 + 256 * (d5 / 2 ^ 16 % 256 + 256 * (d5 / 2 ^ 24 +
      d6 % 2 ^ 7 * 2 + 256 * (d6 / 2 ^ 7 % 256 + 256 * (d6 / 2 ^ 15 % 256 + 256 * (d6 / 2 ^ 23 +
      d7 % 2 ^ 5 * 8 + 256 * (d7 / 2 ^ 5 % 256 + 256 * (d7 / 2 ^ 13 % 256 + 256 * (d7 / 2 ^ 21 +
      d8 % 2 ^ 4 * 16 + 256 * (d8 / 2 ^ 4 % 256 + 256 * (d8 / 2 ^ 12 % 256 + 256 * (d8 / 2 ^ 20 +
      d9 % 2 ^ 2 * 64 + 256 * (d9 / 2 ^ 2 % 256 + 256 * (d9 / 2 ^ 10 % 256 +
      256 * (d9 / 2 ^ 18))))))))))))))) =
    d5 + d6 * 2 ^ 25 + d7 * 2 ^ 51 + d8 * 2 ^ 76 + d9 * 2 ^ 102 := by
  have g5 := fun r => nat_pack_limb_step d5 d6 r 256 2 128 25 rfl rfl
  have g6 := fun r => nat_pack_limb_step d6 d7 r 128 8 32 26 rfl rfl
  have g7 := fun r => nat_pack_limb_step d7 d8 r 32 16 16 25 rfl rfl
  have g8 := fun r => nat_pack_limb_step d8 d9 r 16 64 4 26 rfl rfl
  rw [g5, g6, g7, g8, nat_div_mod_chain d9 4]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  rw [Nat.mul_comm (2 ^ 25) d6, show 2 ^ 25 * 2 ^ 26 = 2 ^ 51 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 51) d7, show 2 ^ 51 * 2 ^ 25 = 2 ^ 76 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 76) d8, show 2 ^ 76 * 2 ^ 26 = 2 ^ 102 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 102) d9]

private theorem boot0_to_bytes_ret_f324 :
    boot0FetchDecode 0x6000f324#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private abbrev Bytes4 := UInt8 × UInt8 × UInt8 × UInt8
private abbrev Bytes8 := Bytes4 × Bytes4
private abbrev Words4 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
private abbrev Words12 := Words4 × Words4 × Words4

private noncomputable def getBytes8 (off : Nat) (r : CryptoRegionV2) : Bytes8 :=
  ((byteAtIdx off r, byteAtIdx (off + 1) r, byteAtIdx (off + 2) r, byteAtIdx (off + 3) r),
   (byteAtIdx (off + 4) r, byteAtIdx (off + 5) r, byteAtIdx (off + 6) r, byteAtIdx (off + 7) r))

private abbrev Pre1Ckpt := Words4 × Words4 × Words4
private abbrev ToBytesQCkpt := Words4 × Words4 × Words4
private abbrev ToBytesQCkpt2 := BitVec 32 × BitVec 32 × CalleeRegs × CryptoMemV2
private abbrev Pre2Hdr :=
  (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) ×
  CalleeRegs × Option (BitVec 32 × Nat) × CryptoRegionV2 × CryptoRegionV2 × Bool × Bool × Bool
private abbrev ToBytesPk1Ckpt :=
  (Words4 × Words4 × BitVec 32) × CalleeRegs × Bytes8 × Bytes8
private abbrev ToBytesPk2Ckpt :=
  (BitVec 32 × BitVec 32 × BitVec 32) × CalleeRegs × (Bytes8 × Bytes8) × (Bytes8 × Bytes8) ×
  Option (BitVec 32 × Nat)

private abbrev u64Lo_zext32 := @u64Lo_zext32_v2
private abbrev u64Hi_zext32 := @u64Hi_zext32_v2
private abbrev zext64_toNat := @zext64_toNat_v2

private theorem add_front10 (x a1 a2 a3 a4 a5 a6 a7 a8 a9 c : Nat) :
    (x + c) + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 =
      (x + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) + c := by ac_rfl

private theorem q_carry_step {q h : BitVec 32} (s : Nat)
    (hq : q.toNat < 4) (hh : h.toNat < 2 ^ 26) (hs : 25 ≤ s) :
    ((q + h) >>> s).toNat = (h.toNat + q.toNat) / 2 ^ s ∧ ((q + h) >>> s).toNat < 4 := by
  have hSum : q.toNat + h.toNat < 2 ^ 27 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add hq hh) (by decide : 4 + 2 ^ 26 ≤ 2 ^ 27)
  have hAdd : (q + h).toNat = q.toNat + h.toNat :=
    bv32_add_toNat_noWrap q h (Nat.lt_trans hSum (by decide))
  have hEq : ((q + h) >>> s).toNat = (h.toNat + q.toNat) / 2 ^ s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hAdd, Nat.add_comm]
  have hLt : ((q + h) >>> s).toNat < 4 := by
    rw [hEq, Nat.add_comm]
    have hPow : 2 ^ 25 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    exact Nat.lt_of_le_of_lt (Nat.div_le_div_left hPow (by decide))
      (Nat.div_lt_of_lt_mul (by rw [show 2 ^ 25 * 4 = 2 ^ 27 from rfl]; exact hSum))
  exact ⟨hEq, hLt⟩

private theorem c_carry_step_r {prev h : BitVec 32} (s : Nat)
    (hp : prev.toNat < 2 ^ 27) (hh : h.toNat < 2 ^ 26) (hs : 25 ≤ s) :
    (h + (prev >>> s)).toNat = h.toNat + prev.toNat / 2 ^ s ∧
    (h + (prev >>> s)).toNat < 2 ^ 27 := by
  have hShr : (prev >>> s).toNat = prev.toNat / 2 ^ s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hPow : 2 ^ 25 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hDivLt : prev.toNat / 2 ^ s < 4 :=
    Nat.lt_of_le_of_lt (Nat.div_le_div_left hPow (by decide))
      (Nat.div_lt_of_lt_mul (by rw [show 2 ^ 25 * 4 = 2 ^ 27 from rfl]; exact hp))
  have hSum : h.toNat + prev.toNat / 2 ^ s < 2 ^ 27 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add hh hDivLt) (by decide : 2 ^ 26 + 4 ≤ 2 ^ 27)
  have hAdd : (h + (prev >>> s)).toNat = h.toNat + prev.toNat / 2 ^ s := by
    rw [bv32_add_toNat_noWrap h (prev >>> s) (by rw [hShr]; exact Nat.lt_trans hSum (by decide)),
        hShr]
  exact ⟨hAdd, hAdd ▸ hSum⟩

private theorem c_carry_step_l {prev h : BitVec 32} (s : Nat)
    (hp : prev.toNat < 2 ^ 27) (hh : h.toNat < 2 ^ 26) (hs : 25 ≤ s) :
    ((prev >>> s) + h).toNat = h.toNat + prev.toNat / 2 ^ s ∧
    ((prev >>> s) + h).toNat < 2 ^ 27 := by
  rw [BitVec.add_comm]; exact c_carry_step_r s hp hh hs

private theorem toBytes_canon_pack (h : Fin 10 → BitVec 32)
    (hb : ∀ i : Fin 10, (h i).toNat < 2 ^ 26) (hb9 : (h ⟨9, by decide⟩).toNat < 2 ^ 25)
    (outB : Nat → UInt8) :
    let h0 := h ⟨0, by decide⟩; let h1 := h ⟨1, by decide⟩; let h2 := h ⟨2, by decide⟩
    let h3 := h ⟨3, by decide⟩; let h4 := h ⟨4, by decide⟩; let h5 := h ⟨5, by decide⟩
    let h6 := h ⟨6, by decide⟩; let h7 := h ⟨7, by decide⟩; let h8 := h ⟨8, by decide⟩
    let h9 := h ⟨9, by decide⟩
    let q := (((((((((((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25)
      + h4) >>> 26) + h5) >>> 25) + h6) >>> 26) + h7) >>> 25) + h8) >>> 26) + h9) >>> 25
    let c0 := q * 19#32 + h0; let c1 := h1 + (c0 >>> 26); let c2 := h2 + (c1 >>> 25)
    let c3 := h3 + (c2 >>> 26); let c4 := (c3 >>> 25) + h4; let c5 := (c4 >>> 26) + h5
    let c6 := (c5 >>> 25) + h6; let c7 := (c6 >>> 26) + h7; let c8 := (c7 >>> 25) + h8
    let c9 := (c8 >>> 26) + h9
    (outB 0 = UInt8.ofBitVec (c0.setWidth 8) ∧
     outB 1 = UInt8.ofBitVec ((c0 >>> 8).setWidth 8) ∧
     outB 2 = UInt8.ofBitVec ((c0 >>> 16).setWidth 8) ∧
     outB 3 = UInt8.ofBitVec (((c1 <<< 2) ||| ((c0 <<< 6) >>> 30)).setWidth 8) ∧
     outB 4 = UInt8.ofBitVec ((c1 >>> 6).setWidth 8) ∧
     outB 5 = UInt8.ofBitVec ((c1 >>> 14).setWidth 8) ∧
     outB 6 = UInt8.ofBitVec ((((c1 <<< 7) >>> 29) ||| (c2 <<< 3)).setWidth 8) ∧
     outB 7 = UInt8.ofBitVec ((c2 >>> 5).setWidth 8) ∧
     outB 8 = UInt8.ofBitVec ((c2 >>> 13).setWidth 8) ∧
     outB 9 = UInt8.ofBitVec ((((c2 <<< 6) >>> 27) ||| (c3 <<< 5)).setWidth 8) ∧
     outB 10 = UInt8.ofBitVec ((c3 >>> 3).setWidth 8) ∧
     outB 11 = UInt8.ofBitVec ((c3 >>> 11).setWidth 8) ∧
     outB 12 = UInt8.ofBitVec ((((c3 <<< 7) >>> 26) ||| (c4 <<< 6)).setWidth 8) ∧
     outB 13 = UInt8.ofBitVec ((c4 >>> 2).setWidth 8) ∧
     outB 14 = UInt8.ofBitVec ((c4 >>> 10).setWidth 8) ∧
     outB 15 = UInt8.ofBitVec ((c4 >>> 18).setWidth 8)) →
    (outB 16 = UInt8.ofBitVec (c5.setWidth 8) ∧
     outB 17 = UInt8.ofBitVec ((c5 >>> 8).setWidth 8) ∧
     outB 18 = UInt8.ofBitVec ((c5 >>> 16).setWidth 8) ∧
     outB 19 = UInt8.ofBitVec ((((c5 <<< 7) >>> 31) ||| (c6 <<< 1)).setWidth 8) ∧
     outB 20 = UInt8.ofBitVec ((c6 >>> 7).setWidth 8) ∧
     outB 21 = UInt8.ofBitVec ((c6 >>> 15).setWidth 8) ∧
     outB 22 = UInt8.ofBitVec ((((c6 <<< 6) >>> 29) ||| (c7 <<< 3)).setWidth 8) ∧
     outB 23 = UInt8.ofBitVec ((c7 >>> 5).setWidth 8) ∧
     outB 24 = UInt8.ofBitVec ((c7 >>> 13).setWidth 8) ∧
     outB 25 = UInt8.ofBitVec ((((c7 <<< 7) >>> 28) ||| (c8 <<< 4)).setWidth 8) ∧
     outB 26 = UInt8.ofBitVec ((c8 >>> 4).setWidth 8) ∧
     outB 27 = UInt8.ofBitVec ((c8 >>> 12).setWidth 8) ∧
     outB 28 = UInt8.ofBitVec (((c9 <<< 6) ||| ((c8 <<< 6) >>> 26)).setWidth 8) ∧
     outB 29 = UInt8.ofBitVec ((c9 >>> 2).setWidth 8) ∧
     outB 30 = UInt8.ofBitVec ((c9 >>> 10).setWidth 8) ∧
     outB 31 = UInt8.ofBitVec (((c9 <<< 7) >>> 25).setWidth 8)) →
    leBytesToNat ((List.range 32).map outB) = fe2625Val h % p25519 ∧
    leBytesToNat ((List.range 32).map outB) < p25519 := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 q c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 hLo hHi
  have l0 : h0.toNat < 2 ^ 26 := hb ⟨0, by decide⟩; have l1 : h1.toNat < 2 ^ 26 := hb ⟨1, by decide⟩
  have l2 : h2.toNat < 2 ^ 26 := hb ⟨2, by decide⟩; have l3 : h3.toNat < 2 ^ 26 := hb ⟨3, by decide⟩
  have l4 : h4.toNat < 2 ^ 26 := hb ⟨4, by decide⟩; have l5 : h5.toNat < 2 ^ 26 := hb ⟨5, by decide⟩
  have l6 : h6.toNat < 2 ^ 26 := hb ⟨6, by decide⟩; have l7 : h7.toNat < 2 ^ 26 := hb ⟨7, by decide⟩
  have l8 : h8.toNat < 2 ^ 26 := hb ⟨8, by decide⟩
  have l9 : h9.toNat < 2 ^ 26 := Nat.lt_trans hb9 (by decide)
  -- 1. Linear-size carry chain for q.toNat = (fe2625Val h + 19) / 2^255 and q.toNat < 4
  let q0 := (h0 + 19#32) >>> 26
  let q1 := (q0 + h1) >>> 25; let q2 := (q1 + h2) >>> 26; let q3 := (q2 + h3) >>> 25
  let q4 := (q3 + h4) >>> 26; let q5 := (q4 + h5) >>> 25; let q6 := (q5 + h6) >>> 26
  let q7 := (q6 + h7) >>> 25; let q8 := (q7 + h8) >>> 26
  have h19N : (19#32 : BitVec 32).toNat = 19 := rfl
  have hq0Sum : h0.toNat + 19 < 2 ^ 27 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right l0 19) (by decide : 2 ^ 26 + 19 ≤ 2 ^ 27)
  have hq0 : q0.toNat = (h0.toNat + 19) / 2 ^ 26 := by
    dsimp only [q0]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        bv32_add_toNat_noWrap h0 19#32 (by rw [h19N]; exact Nat.lt_trans hq0Sum (by decide)), h19N]
  have hq0Lt : q0.toNat < 4 := by
    rw [hq0]; exact Nat.div_lt_of_lt_mul (Nat.lt_trans hq0Sum (by decide : 2 ^ 27 < 2 ^ 26 * 4))
  rcases q_carry_step 25 hq0Lt l1 (by decide) with ⟨hq1, hq1Lt⟩
  rcases q_carry_step 26 hq1Lt l2 (by decide) with ⟨hq2, hq2Lt⟩
  rcases q_carry_step 25 hq2Lt l3 (by decide) with ⟨hq3, hq3Lt⟩
  rcases q_carry_step 26 hq3Lt l4 (by decide) with ⟨hq4, hq4Lt⟩
  rcases q_carry_step 25 hq4Lt l5 (by decide) with ⟨hq5, hq5Lt⟩
  rcases q_carry_step 26 hq5Lt l6 (by decide) with ⟨hq6, hq6Lt⟩
  rcases q_carry_step 25 hq6Lt l7 (by decide) with ⟨hq7, hq7Lt⟩
  rcases q_carry_step 26 hq7Lt l8 (by decide) with ⟨hq8, hq8Lt⟩
  rcases q_carry_step 25 hq8Lt l9 (by decide) with ⟨hq9, hq9Lt⟩
  -- 2. Exact Nat values of c0..c9 (zero 32-bit wrap)
  have hq19 : (q * 19#32).toNat = 19 * q.toNat := by
    have hMulLt : q.toNat * 19 < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hq9Lt (by decide)) (by decide)
    rw [BitVec.toNat_mul, h19N, Nat.mod_eq_of_lt hMulLt, Nat.mul_comm]
  have hc0Sum : 19 * q.toNat + h0.toNat < 2 ^ 27 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hq9Lt (by decide)) l0)
      (by decide : 19 * 4 + 2 ^ 26 ≤ 2 ^ 27)
  have hc0 : c0.toNat = h0.toNat + 19 * q.toNat := by
    dsimp only [c0]
    rw [bv32_add_toNat_noWrap _ _ (by rw [hq19]; exact Nat.lt_trans hc0Sum (by decide)),
        hq19, Nat.add_comm]
  have hc0Lt : c0.toNat < 2 ^ 27 := by rw [hc0, Nat.add_comm]; exact hc0Sum
  rcases c_carry_step_r 26 hc0Lt l1 (by decide) with ⟨hc1, hc1Lt⟩
  rcases c_carry_step_r 25 hc1Lt l2 (by decide) with ⟨hc2, hc2Lt⟩
  rcases c_carry_step_r 26 hc2Lt l3 (by decide) with ⟨hc3, hc3Lt⟩
  rcases c_carry_step_l 25 hc3Lt l4 (by decide) with ⟨hc4, hc4Lt⟩
  rcases c_carry_step_l 26 hc4Lt l5 (by decide) with ⟨hc5, hc5Lt⟩
  rcases c_carry_step_l 25 hc5Lt l6 (by decide) with ⟨hc6, hc6Lt⟩
  rcases c_carry_step_l 26 hc6Lt l7 (by decide) with ⟨hc7, hc7Lt⟩
  rcases c_carry_step_l 25 hc7Lt l8 (by decide) with ⟨hc8, hc8Lt⟩
  rcases c_carry_step_l 26 hc8Lt l9 (by decide) with ⟨hc9, _⟩
  -- Telescope q.toNat = (fe2625Val h + 19) / 2 ^ 255
  have hValFold : fe2625Val h + 19 =
      (h0.toNat + 19) + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 51 + h3.toNat * 2 ^ 77 +
      h4.toNat * 2 ^ 102 + h5.toNat * 2 ^ 128 + h6.toNat * 2 ^ 153 + h7.toNat * 2 ^ 179 +
      h8.toNat * 2 ^ 204 + h9.toNat * 2 ^ 230 := by
    unfold fe2625Val; dsimp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    exact (add_front10 _ _ _ _ _ _ _ _ _ _ 19).symm
  have hqExact : q.toNat = (fe2625Val h + 19) / 2 ^ 255 := by
    change ((q8 + h9) >>> 25).toNat = _
    rw [hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, hq0, hValFold,
        show (255 : Nat) = 230 + 25 from rfl, nat_div_pow_add,
        show (230 : Nat) = 204 + 26 from rfl, nat_div_pow_add,
        show (204 : Nat) = 179 + 25 from rfl, nat_div_pow_add,
        show (179 : Nat) = 153 + 26 from rfl, nat_div_pow_add,
        show (153 : Nat) = 128 + 25 from rfl, nat_div_pow_add,
        show (128 : Nat) = 102 + 26 from rfl, nat_div_pow_add,
        show (102 : Nat) = 77 + 25 from rfl, nat_div_pow_add,
        show (77 : Nat) = 51 + 26 from rfl, nat_div_pow_add,
        show (51 : Nat) = 26 + 25 from rfl, nat_div_pow_add]
  -- 3. Match outB 0..31 to pack5_lo_eq / pack5_hi_eq on d_i = c_i.toNat % 2^w_i
  let d0 := c0.toNat % 2 ^ 26; let d1 := c1.toNat % 2 ^ 25; let d2 := c2.toNat % 2 ^ 26
  let d3 := c3.toNat % 2 ^ 25; let d4 := c4.toNat % 2 ^ 26; let d5 := c5.toNat % 2 ^ 25
  let d6 := c6.toNat % 2 ^ 26; let d7 := c7.toNat % 2 ^ 25; let d8 := c8.toNat % 2 ^ 26
  let d9 := c9.toNat % 2 ^ 25
  have hModDiv : ∀ (n k s : Nat), s + 8 ≤ k → (n / 2 ^ s) % 256 = ((n % 2 ^ k) / 2 ^ s) % 256 := by
    intro n k s hsk
    have h1 : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right s 8) hsk)]
    have h2 : 2 ^ 8 ∣ 2 ^ (k - s) := Nat.pow_dvd_pow 2 (Nat.le_sub_of_add_le' hsk)
    rw [h1, nat_mod_mul_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos s)), Nat.zero_add,
        Nat.mod_mod_of_dvd _ h2]
  have hModMod : ∀ (n k m : Nat), m ≤ k → n % 2 ^ m = (n % 2 ^ k) % 2 ^ m := fun n k m hmk =>
    (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 hmk)).symm
  have hU8 : ∀ x : BitVec 8, (UInt8.ofBitVec x).toNat = x.toNat := fun _ => rfl
  rcases hLo with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9', hb10, hb11, hb12, hb13,
    hb14, hb15⟩
  rcases hHi with ⟨hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28,
    hb29, hb30, hb31⟩
  have hLoEq : le16 (fun i => (outB i).toNat) = d0 + d1 * 2 ^ 26 + d2 * 2 ^ 51 + d3 * 2 ^ 77 +
      d4 * 2 ^ 102 := by
    rw [← pack5_lo_eq d0 d1 d2 d3 d4 (Nat.mod_lt _ (by decide))]; unfold le16; dsimp only
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9', hb10, hb11, hb12, hb13, hb14, hb15]
    simp only [hU8]
    rw [BitVec.or_comm (c1 <<< 2),
        BitVec.toNat_setWidth, bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c0 c1 6 30 2 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c1 c2 7 29 3 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c2 c3 6 27 5 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c3 c4 7 26 6 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte, bv32_shr_byte]
    dsimp only [d0, d1, d2, d3, d4]
    rw [hModMod c0.toNat 26 8 (by decide), hModDiv c0.toNat 26 8 (by decide),
        hModDiv c0.toNat 26 16 (by decide), hModMod c1.toNat 25 6 (by decide),
        hModDiv c1.toNat 25 6 (by decide), hModDiv c1.toNat 25 14 (by decide),
        hModMod c2.toNat 26 5 (by decide), hModDiv c2.toNat 26 5 (by decide),
        hModDiv c2.toNat 26 13 (by decide), hModMod c3.toNat 25 3 (by decide),
        hModDiv c3.toNat 25 3 (by decide), hModDiv c3.toNat 25 11 (by decide),
        hModMod c4.toNat 26 2 (by decide), hModDiv c4.toNat 26 2 (by decide),
        hModDiv c4.toNat 26 10 (by decide), hModDiv c4.toNat 26 18 (by decide)]
  have hHiEq : le16 (fun i => (outB (16 + i)).toNat) = d5 + d6 * 2 ^ 25 + d7 * 2 ^ 51 +
      d8 * 2 ^ 76 + d9 * 2 ^ 102 := by
    rw [← pack5_hi_eq d5 d6 d7 d8 d9]; unfold le16; dsimp only
    rw [hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29,
        hb30, hb31]
    simp only [hU8]
    rw [BitVec.or_comm (c9 <<< 6),
        BitVec.toNat_setWidth, bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c5 c6 7 31 1 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c6 c7 6 29 3 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c7 c8 7 28 4 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c8 c9 6 26 6 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_shl_shr_byte c9 7 25 (by decide) (by decide) (by decide) (by decide)]
    dsimp only [d5, d6, d7, d8, d9]
    rw [hModMod c5.toNat 25 8 (by decide), hModDiv c5.toNat 25 8 (by decide),
        hModDiv c5.toNat 25 16 (by decide), hModMod c6.toNat 26 7 (by decide),
        hModDiv c6.toNat 26 7 (by decide), hModDiv c6.toNat 26 15 (by decide),
        hModMod c7.toNat 25 5 (by decide), hModDiv c7.toNat 25 5 (by decide),
        hModDiv c7.toNat 25 13 (by decide), hModMod c8.toNat 26 4 (by decide),
        hModDiv c8.toNat 26 4 (by decide), hModDiv c8.toNat 26 12 (by decide),
        hModMod c9.toNat 25 2 (by decide), hModDiv c9.toNat 25 2 (by decide),
        hModDiv c9.toNat 25 10 (by decide)]
  -- 4. Combine halves and telescope carry chain mod 2^255 -> canonical mod p25519
  have hPack : leBytesToNat ((List.range 32).map outB) =
      (fe2625Val h + 19 * q.toNat) % 2 ^ 255 := by
    rw [leBytesToNat_32_split, hLoEq, hHiEq]
    have hDist : d0 + d1 * 2 ^ 26 + d2 * 2 ^ 51 + d3 * 2 ^ 77 + d4 * 2 ^ 102 +
        2 ^ 128 * (d5 + d6 * 2 ^ 25 + d7 * 2 ^ 51 + d8 * 2 ^ 76 + d9 * 2 ^ 102) =
        d0 + d1 * 2 ^ 26 + d2 * 2 ^ 51 + d3 * 2 ^ 77 + d4 * 2 ^ 102 +
        d5 * 2 ^ 128 + d6 * 2 ^ 153 + d7 * 2 ^ 179 + d8 * 2 ^ 204 + d9 * 2 ^ 230 := by
      simp only [Nat.mul_add, ← Nat.add_assoc]
      rw [Nat.mul_comm (2 ^ 128) d5,
          show 2 ^ 128 * (d6 * 2 ^ 25) = d6 * 2 ^ 153 by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 128) d6, Nat.mul_assoc, ← Nat.pow_add],
          show 2 ^ 128 * (d7 * 2 ^ 51) = d7 * 2 ^ 179 by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 128) d7, Nat.mul_assoc, ← Nat.pow_add],
          show 2 ^ 128 * (d8 * 2 ^ 76) = d8 * 2 ^ 204 by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 128) d8, Nat.mul_assoc, ← Nat.pow_add],
          show 2 ^ 128 * (d9 * 2 ^ 102) = d9 * 2 ^ 230 by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 128) d9, Nat.mul_assoc, ← Nat.pow_add]]
    rw [hDist]; dsimp only [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]
    have hTele : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Nat),
        let y0 := x0; let y1 := x1 + y0 / 2 ^ 26; let y2 := x2 + y1 / 2 ^ 25
        let y3 := x3 + y2 / 2 ^ 26; let y4 := x4 + y3 / 2 ^ 25; let y5 := x5 + y4 / 2 ^ 26
        let y6 := x6 + y5 / 2 ^ 25; let y7 := x7 + y6 / 2 ^ 26; let y8 := x8 + y7 / 2 ^ 25
        let y9 := x9 + y8 / 2 ^ 26
        y0 % 2 ^ 26 + y1 % 2 ^ 25 * 2 ^ 26 + y2 % 2 ^ 26 * 2 ^ 51 + y3 % 2 ^ 25 * 2 ^ 77 +
        y4 % 2 ^ 26 * 2 ^ 102 + y5 % 2 ^ 25 * 2 ^ 128 + y6 % 2 ^ 26 * 2 ^ 153 +
        y7 % 2 ^ 25 * 2 ^ 179 + y8 % 2 ^ 26 * 2 ^ 204 + y9 % 2 ^ 25 * 2 ^ 230 =
        (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
         x6 * 2 ^ 153 + x7 * 2 ^ 179 + x8 * 2 ^ 204 + x9 * 2 ^ 230) % 2 ^ 255 := by
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9
      have step1 : y0 % 2 ^ 26 + y1 % 2 ^ 25 * 2 ^ 26 = (x0 + x1 * 2 ^ 26) % 2 ^ 51 := by
        rw [show (51 : Nat) = 26 + 25 from rfl]; exact nat_carry_mod_pow x0 x1 26 25
      have d1' : y1 / 2 ^ 25 = (x0 + x1 * 2 ^ 26) / 2 ^ 51 := by
        dsimp only [y1, y0]; rw [show (51 : Nat) = 26 + 25 from rfl]
        exact (nat_div_pow_add x0 x1 26 25).symm
      have step2 : (x0 + x1 * 2 ^ 26) % 2 ^ 51 + y2 % 2 ^ 26 * 2 ^ 51 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51) % 2 ^ 77 := by
        dsimp only [y2]; rw [d1', show (77 : Nat) = 51 + 26 from rfl]
        exact nat_carry_mod_pow _ x2 51 26
      have d2' : y2 / 2 ^ 26 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51) / 2 ^ 77 := by
        dsimp only [y2]; rw [d1', show (77 : Nat) = 51 + 26 from rfl]
        exact (nat_div_pow_add _ x2 51 26).symm
      have step3 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51) % 2 ^ 77 + y3 % 2 ^ 25 * 2 ^ 77 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77) % 2 ^ 102 := by
        dsimp only [y3]; rw [d2', show (102 : Nat) = 77 + 25 from rfl]
        exact nat_carry_mod_pow _ x3 77 25
      have d3' : y3 / 2 ^ 25 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77) / 2 ^ 102 := by
        dsimp only [y3]; rw [d2', show (102 : Nat) = 77 + 25 from rfl]
        exact (nat_div_pow_add _ x3 77 25).symm
      have step4 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77) % 2 ^ 102 +
          y4 % 2 ^ 26 * 2 ^ 102 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102) % 2 ^ 128 := by
        dsimp only [y4]; rw [d3', show (128 : Nat) = 102 + 26 from rfl]
        exact nat_carry_mod_pow _ x4 102 26
      have d4' : y4 / 2 ^ 26 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 +
          x4 * 2 ^ 102) / 2 ^ 128 := by
        dsimp only [y4]; rw [d3', show (128 : Nat) = 102 + 26 from rfl]
        exact (nat_div_pow_add _ x4 102 26).symm
      have step5 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102) % 2 ^ 128 +
          y5 % 2 ^ 25 * 2 ^ 128 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
            x5 * 2 ^ 128) % 2 ^ 153 := by
        dsimp only [y5]; rw [d4', show (153 : Nat) = 128 + 25 from rfl]
        exact nat_carry_mod_pow _ x5 128 25
      have d5' : y5 / 2 ^ 25 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128) / 2 ^ 153 := by
        dsimp only [y5]; rw [d4', show (153 : Nat) = 128 + 25 from rfl]
        exact (nat_div_pow_add _ x5 128 25).symm
      have step6 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128) % 2 ^ 153 + y6 % 2 ^ 26 * 2 ^ 153 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
            x6 * 2 ^ 153) % 2 ^ 179 := by
        dsimp only [y6]; rw [d5', show (179 : Nat) = 153 + 26 from rfl]
        exact nat_carry_mod_pow _ x6 153 26
      have d6' : y6 / 2 ^ 26 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128 + x6 * 2 ^ 153) / 2 ^ 179 := by
        dsimp only [y6]; rw [d5', show (179 : Nat) = 153 + 26 from rfl]
        exact (nat_div_pow_add _ x6 153 26).symm
      have step7 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
          x6 * 2 ^ 153) % 2 ^ 179 + y7 % 2 ^ 25 * 2 ^ 179 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
           x6 * 2 ^ 153 + x7 * 2 ^ 179) % 2 ^ 204 := by
        dsimp only [y7]; rw [d6', show (204 : Nat) = 179 + 25 from rfl]
        exact nat_carry_mod_pow _ x7 179 25
      have d7' : y7 / 2 ^ 25 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128 + x6 * 2 ^ 153 + x7 * 2 ^ 179) / 2 ^ 204 := by
        dsimp only [y7]; rw [d6', show (204 : Nat) = 179 + 25 from rfl]
        exact (nat_div_pow_add _ x7 179 25).symm
      have step8 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
          x6 * 2 ^ 153 + x7 * 2 ^ 179) % 2 ^ 204 + y8 % 2 ^ 26 * 2 ^ 204 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
           x6 * 2 ^ 153 + x7 * 2 ^ 179 + x8 * 2 ^ 204) % 2 ^ 230 := by
        dsimp only [y8]; rw [d7', show (230 : Nat) = 204 + 26 from rfl]
        exact nat_carry_mod_pow _ x8 204 26
      have d8' : y8 / 2 ^ 26 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128 + x6 * 2 ^ 153 + x7 * 2 ^ 179 + x8 * 2 ^ 204) / 2 ^ 230 := by
        dsimp only [y8]; rw [d7', show (230 : Nat) = 204 + 26 from rfl]
        exact (nat_div_pow_add _ x8 204 26).symm
      rw [step1, step2, step3, step4, step5, step6, step7, step8]
      dsimp only [y9]; rw [d8', show (255 : Nat) = 230 + 25 from rfl]
      exact nat_carry_mod_pow _ x9 230 25
    rw [hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0]
    rw [hTele (h0.toNat + 19 * q.toNat) h1.toNat h2.toNat h3.toNat h4.toNat h5.toNat h6.toNat
      h7.toNat h8.toNat h9.toNat]
    apply congrArg (· % 2 ^ 255)
    unfold fe2625Val; dsimp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    exact add_front10 _ _ _ _ _ _ _ _ _ _ (19 * q.toNat)
  rw [hPack, hqExact]
  exact canon_mod_p25519 (fe2625Val h) (fe2625Val_lt_two_p25519 h hb hb9)

private theorem bv32_add_toNat_tb {base : BitVec 32} {total off : Nat}
    (hFit : base.toNat + total ≤ 2 ^ 32) (hLt : off < total) :
    (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
  have hSum : base.toNat + off < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hLt base.toNat) hFit
  have hOffLt : off < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left off base.toNat) hSum
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hSum]

private theorem word_valid_off_tb {base : BitVec 32} {total off n : Nat} {w : Nat → BitVec 32}
    (hAl : base.toNat % 4 = 0) (hFit : base.toNat + total ≤ 2 ^ 32)
    (hoff4 : off % 4 = 0) (hnPos : 0 < n) (hBnd : off + 4 * n ≤ total) :
    (CryptoRegionV2.word (base + BitVec.ofNat 32 off) n w).Valid := by
  have hOffLt : off < total :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hnPos)) hBnd
  have hAdd := bv32_add_toNat_tb hFit hOffLt
  refine ⟨by rw [hAdd, Nat.add_mod, hAl, hoff4], ?_⟩
  rw [hAdd, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hBnd base.toNat) hFit

private theorem fe2625_to_bytes_pro1 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW inW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_FE2625_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpVal : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hOutVal : (CryptoRegionV2.byte pOut 32 outInit).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    let spF := spBase + 32#32
    ∃ (st1b : MmioState 32) (fW1b : Nat → BitVec 32),
      Boot0Steps env 24 st st1b ∧ st1b.mmioLog = st.mmioLog ∧
      st1b.mach.pc = pc64 0x6000f15c#32 ∧ st1b.mach.data.regs.get .sp = spF ∧
      st1b.mach.data.regs.get .a1 = inW 9 ∧ st1b.mach.data.regs.get .a6 = inW 5 ∧
      st1b.mach.data.regs.get .a7 = inW 6 ∧ st1b.mach.data.regs.get .t0 = inW 7 ∧
      st1b.mach.data.regs.get .t1 = inW 8 ∧
      rfCalleeRegs st1b.mach.data.regs = { rfCalleeRegs st.mach.data.regs with s0 := pOut } ∧
      fW1b 10 = inW 0 ∧ fW1b 11 = 0#32 ∧ fW1b 12 = inW 1 ∧ fW1b 13 = 0#32 ∧
      fW1b 14 = inW 2 ∧ fW1b 15 = 0#32 ∧ fW1b 16 = inW 3 ∧ fW1b 17 = 0#32 ∧
      fW1b 18 = inW 4 ∧ fW1b 19 = 0#32 ∧ fW1b 30 = st.mach.data.regs.X8 ∧ fW1b 31 = ra ∧
      (CryptoMemV2.mk (.word spF 32 fW1b) (.word pIn 10 inW) (.byte pOut 32 outInit)
        .empty .empty .empty).Matches
        ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame) st1b.mach.data.dmem := by
  intro spF
  let rf0 := st.mach.data.regs
  have hSpFVal : ∀ w, (CryptoRegionV2.word spF 32 w).Valid := fun _ =>
    word_valid_off_tb hSpVal.1 hSpVal.2 (by decide) (by decide) (by decide)
  have hSpAdd : spF + 128#32 = spBase + 160#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSplit40 := wordRegionV2_split_at spBase 8 32 stackW (by decide)
  rw [hSplit40] at hMem
  let frameC : Mem 32 → Prop := (CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame
  let fW0 : Nat → BitVec 32 := fun i => stackW (8 + i)
  let m0 : CryptoMemV2 :=
    ⟨.word spF 32 fW0, .word pIn 10 inW, .byte pOut 32 outInit, .empty, .empty, .empty⟩
  have hM0 : m0.Matches frameC st.mach.data.dmem := by
    apply cryptoMemV2_mk3_matches (hSpFVal fW0) hInVal hOutVal
    dsimp only [frameC]; simp only [Std.ExtHashMap.sep_assoc] at hMem ⊢
    rw [Std.ExtHashMap.sep_comm_l (CryptoRegionV2.word spBase 8 stackW).asSep,
        Std.ExtHashMap.sep_comm_l (CryptoRegionV2.word spBase 8 stackW).asSep,
        Std.ExtHashMap.sep_comm_l (CryptoRegionV2.word spBase 8 stackW).asSep,
        Std.ExtHashMap.sep_comm_l (CryptoRegionV2.byte pOut 32 outInit).asSep] at hMem
    exact hMem
  -- 1a. tr_fe_to_bytes_pre1 (14 insns: sp-=128, sw ra/s0, load 10 input limbs)
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 128#32), (.a0, .val pOut), (.a1, .ptr 1 pIn 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp.trans hSpAdd.symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hA1.trans (BitVec.add_zero pIn).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let sum1 (cs : CryptoSymStateV2) : Pre1Ckpt ×
      (CalleeRegs × Option (BitVec 32 × Nat) × BitVec 32 × BitVec 32 ×
        CryptoRegionV2 × CryptoRegionV2 × Bool × Bool × Bool) :=
    (((cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval),
      ((cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a4).eval,
       (cs.regs.get .a5).eval),
      ((cs.regs.get .a6).eval, (cs.regs.get .a7).eval, (cs.regs.get .t0).eval,
       (cs.regs.get .t1).eval)),
     (getCalleeRegs cs.regs, wordRegMeta cs.mem.r0, wordAtIdx 30 cs.mem.r0, wordAtIdx 31 cs.mem.r0,
      cs.mem.r1, cs.mem.r2, isEmptyReg cs.mem.r3, isEmptyReg cs.mem.r4, isEmptyReg cs.mem.r5))
  rcases cryptoSymRunV2_checkpoint env 14 ⟨PC_FE2625_TO_BYTES, r0, m0⟩ frameC st sum1
      (((0x6000f148#32, spF + 0#32, inW 0, inW 9),
        (inW 1, inW 2, inW 3, inW 4),
        (inW 5, inW 6, inW 7, inW 8)),
       ({ rfCalleeRegs rf0 with s0 := 0#32 + pOut }, some (spF, 32), rf0.X8, ra,
        CryptoRegionV2.word pIn 10 inW, CryptoRegionV2.byte pOut 32 outInit, true, true, true))
      ⟨hPc, hAg0, hM0⟩ rfl
    with ⟨cs1a, st1a, hB1a, hL1a, ⟨hP1a, hR1a, hM1a⟩, hE1a⟩
  have h1ah := congrArg Prod.fst hE1a; have h1ab := congrArg Prod.snd hE1a
  have h1a0 := congrArg Prod.fst h1ah
  have h1a1 := congrArg (fun t => t.2.1) h1ah
  have h1a2 := congrArg (fun t => t.2.2) h1ah
  rcases exists_word_of_meta (congrArg (fun t => t.2.1) h1ab) with ⟨fW1a, hfW1a⟩
  have hm1aEq : cs1a.mem = ⟨.word spF 32 fW1a, .word pIn 10 inW, .byte pOut 32 outInit,
      .empty, .empty, .empty⟩ := by
    have hr1 : cs1a.mem.r1 = .word pIn 10 inW := congrArg (fun t => t.2.2.2.2.1) h1ab
    have hr2 : cs1a.mem.r2 = .byte pOut 32 outInit := congrArg (fun t => t.2.2.2.2.2.1) h1ab
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2.1) h1ab)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2.2.1) h1ab)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2.2.2) h1ab)
    cases hm : cs1a.mem; simp only [hm] at hfW1a hr1 hr2 hr3 hr4 hr5
    rw [hfW1a, hr1, hr2, hr3, hr4, hr5]
  have h1aW30 : fW1a 30 = rf0.X8 := by
    have h := congrArg (fun t => t.2.2.1) h1ab; dsimp only [sum1] at h; rw [hfW1a] at h; exact h
  have h1aW31 : fW1a 31 = ra := by
    have h := congrArg (fun t => t.2.2.2.1) h1ab; dsimp only [sum1] at h; rw [hfW1a] at h; exact h
  have h1aCal : rfCalleeRegs st1a.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } := by
    have hc := calleeRegs_rf_eq hR1a (congrArg Prod.fst h1ab)
    dsimp only at hc; rw [BitVec.zero_add] at hc; exact hc
  -- 1b. tr_fe_to_bytes_pre2a (10 insns: first 10 zero-ext stores for limbs 0..4)
  let m1a : CryptoMemV2 :=
    ⟨.word spF 32 fW1a, .word pIn 10 inW, .byte pOut 32 outInit, .empty, .empty, .empty⟩
  let r1a := mkCryptoRegsV2 st1a.mach.data.regs
    [(.sp, .ptr 0 spF 0#32), (.a0, .val (inW 0)), (.a1, .val (inW 9)), (.a2, .val (inW 1)),
     (.a3, .val (inW 2)), (.a4, .val (inW 3)), (.a5, .val (inW 4)), (.a6, .val (inW 5)),
     (.a7, .val (inW 6)), (.t0, .val (inW 7)), (.t1, .val (inW 8))]
  have hAg1a : r1a.agrees m1a st1a.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hR1a .sp).1.trans (congrArg (fun t => t.2.1) h1a0), rfl⟩
    · exact ⟨Reg.noConfusion, (hR1a .a0).1.trans (congrArg (fun t => t.2.2.1) h1a0), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a1).1.trans (congrArg (fun t => t.2.2.2) h1a0), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a2).1.trans (congrArg Prod.fst h1a1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a3).1.trans (congrArg (fun t => t.2.1) h1a1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a4).1.trans (congrArg (fun t => t.2.2.1) h1a1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a5).1.trans (congrArg (fun t => t.2.2.2) h1a1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a6).1.trans (congrArg Prod.fst h1a2), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a7).1.trans (congrArg (fun t => t.2.1) h1a2), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .t0).1.trans (congrArg (fun t => t.2.2.1) h1a2), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .t1).1.trans (congrArg (fun t => t.2.2.2) h1a2), trivial⟩
  let sum2a (cs : CryptoSymStateV2) : Pre1Ckpt × Words12 ×
      (CalleeRegs × Option (BitVec 32 × Nat) × CryptoRegionV2 × CryptoRegionV2 ×
        Bool × Bool × Bool) :=
    (((cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval),
      ((cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a4).eval,
       (cs.regs.get .a5).eval),
      ((cs.regs.get .a6).eval, (cs.regs.get .a7).eval, (cs.regs.get .t0).eval,
       (cs.regs.get .t1).eval)),
     ((wordAtIdx 10 cs.mem.r0, wordAtIdx 11 cs.mem.r0,
       wordAtIdx 12 cs.mem.r0, wordAtIdx 13 cs.mem.r0),
      (wordAtIdx 14 cs.mem.r0, wordAtIdx 15 cs.mem.r0,
       wordAtIdx 16 cs.mem.r0, wordAtIdx 17 cs.mem.r0),
      (wordAtIdx 18 cs.mem.r0, wordAtIdx 19 cs.mem.r0,
       wordAtIdx 30 cs.mem.r0, wordAtIdx 31 cs.mem.r0)),
     (getCalleeRegs cs.regs, wordRegMeta cs.mem.r0, cs.mem.r1, cs.mem.r2,
      isEmptyReg cs.mem.r3, isEmptyReg cs.mem.r4, isEmptyReg cs.mem.r5))
  rcases cryptoSymRunV2_checkpoint env 10 ⟨0x6000f148#32, r1a, m1a⟩ frameC st1a sum2a
      (((0x6000f15c#32, spF + 0#32, inW 0, inW 9),
        (inW 1, inW 2, inW 3, inW 4),
        (inW 5, inW 6, inW 7, inW 8)),
       ((inW 0, 0#32, inW 1, 0#32),
        (inW 2, 0#32, inW 3, 0#32),
        (inW 4, 0#32, fW1a 30, fW1a 31)),
       (rfCalleeRegs st1a.mach.data.regs, some (spF, 32), CryptoRegionV2.word pIn 10 inW,
        CryptoRegionV2.byte pOut 32 outInit, true, true, true))
      ⟨hP1a.trans (congrArg pc64 (congrArg Prod.fst h1a0)),
       hAg1a, mem_matches_cast hm1aEq hM1a⟩ rfl
    with ⟨cs1b, st1b, hB1b, hL1b, ⟨hP1b, hR1b, hM1b⟩, hE1b⟩
  have h2ah := congrArg Prod.fst hE1b
  have h2a0 := congrArg Prod.fst h2ah
  have h2a2 := congrArg (fun t => t.2.2) h2ah
  have h2aw := congrArg (fun t => t.2.1) hE1b
  have h2w0 := congrArg Prod.fst h2aw
  have h2w1 := congrArg (fun t => t.2.1) h2aw
  have h2w2 := congrArg (fun t => t.2.2) h2aw
  have h2am := congrArg (fun t => t.2.2) hE1b
  rcases exists_word_of_meta (congrArg (fun t => t.2.1) h2am) with ⟨fW1b, hfW1b⟩
  have hm1bEq : cs1b.mem = ⟨.word spF 32 fW1b, .word pIn 10 inW, .byte pOut 32 outInit,
      .empty, .empty, .empty⟩ := by
    have hr1 : cs1b.mem.r1 = .word pIn 10 inW := congrArg (fun t => t.2.2.1) h2am
    have hr2 : cs1b.mem.r2 = .byte pOut 32 outInit := congrArg (fun t => t.2.2.2.1) h2am
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.1) h2am)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.1) h2am)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2) h2am)
    cases hm : cs1b.mem; simp only [hm] at hfW1b hr1 hr2 hr3 hr4 hr5
    rw [hfW1b, hr1, hr2, hr3, hr4, hr5]
  have hW1bEq : ∀ k, wordAtIdx k cs1b.mem.r0 = fW1b k := fun k => by rw [hfW1b]; rfl
  have h1bCal : rfCalleeRegs st1b.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } :=
    (calleeRegs_rf_eq hR1b (congrArg Prod.fst h2am)).trans h1aCal
  exact ⟨st1b, fW1b, hB1a.trans hB1b, hL1b.trans hL1a,
    hP1b.trans (congrArg pc64 (congrArg Prod.fst h2a0)),
    ((hR1b .sp).1.trans (congrArg (fun t => t.2.1) h2a0)).trans (BitVec.add_zero spF),
    (hR1b .a1).1.trans (congrArg (fun t => t.2.2.2) h2a0),
    (hR1b .a6).1.trans (congrArg Prod.fst h2a2),
    (hR1b .a7).1.trans (congrArg (fun t => t.2.1) h2a2),
    (hR1b .t0).1.trans (congrArg (fun t => t.2.2.1) h2a2),
    (hR1b .t1).1.trans (congrArg (fun t => t.2.2.2) h2a2), h1bCal,
    (hW1bEq 10).symm.trans (congrArg Prod.fst h2w0),
    (hW1bEq 11).symm.trans (congrArg (fun t => t.2.1) h2w0),
    (hW1bEq 12).symm.trans (congrArg (fun t => t.2.2.1) h2w0),
    (hW1bEq 13).symm.trans (congrArg (fun t => t.2.2.2) h2w0),
    (hW1bEq 14).symm.trans (congrArg Prod.fst h2w1),
    (hW1bEq 15).symm.trans (congrArg (fun t => t.2.1) h2w1),
    (hW1bEq 16).symm.trans (congrArg (fun t => t.2.2.1) h2w1),
    (hW1bEq 17).symm.trans (congrArg (fun t => t.2.2.2) h2w1),
    (hW1bEq 18).symm.trans (congrArg Prod.fst h2w2),
    (hW1bEq 19).symm.trans (congrArg (fun t => t.2.1) h2w2),
    ((hW1bEq 30).symm.trans (congrArg (fun t => t.2.2.1) h2w2)).trans h1aW30,
    ((hW1bEq 31).symm.trans (congrArg (fun t => t.2.2.2) h2w2)).trans h1aW31,
    mem_matches_cast hm1bEq hM1b⟩

private theorem fe2625_to_bytes_prologue (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW inW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_FE2625_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpVal : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hOutVal : (CryptoRegionV2.byte pOut 32 outInit).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    let spF := spBase + 32#32
    let L : Fin 10 → BitVec 64 := fun i => (inW i.val).zeroExtend 64
    ∃ (st1 : MmioState 32) (w1 : Nat → BitVec 32),
      Boot0Steps env 38 st st1 ∧ st1.mmioLog = st.mmioLog ∧
      st1.mach.pc = pc64 PC_FE2625_REDUCE ∧ st1.mach.data.regs.get .sp = spBase + 32#32 ∧
      st1.mach.data.regs.get .a0 = spF ∧ st1.mach.data.regs.get .a1 = spF + 40#32 ∧
      st1.mach.data.regs.get .ra = 0x6000f17c#32 ∧
      rfCalleeRegs st1.mach.data.regs = { rfCalleeRegs st.mach.data.regs with s0 := pOut } ∧
      w1 30 = st.mach.data.regs.X8 ∧ w1 31 = ra ∧
      (∀ i : Fin 10, w1 (10 + 2 * i.val) = u64Lo (L i)) ∧
      (∀ i : Fin 10, w1 (10 + (2 * i.val + 1)) = u64Hi (L i)) ∧
      (CryptoMemV2.mk (.word spBase 8 stackW) (.word spF 10 w1)
        (.word (spF + 40#32) 20 (fun i => w1 (10 + i))) .empty .empty .empty).Matches
        ((CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep ⋆
         (CryptoRegionV2.word pIn 10 inW).asSep ⋆
         (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆ frame) st1.mach.data.dmem := by
  intro spF L
  let rf0 := st.mach.data.regs
  have hSpCVal : ∀ w, (CryptoRegionV2.word spBase 8 w).Valid := fun _ =>
    ⟨hSpVal.1, Nat.le_trans (Nat.add_le_add_left (by decide : 4 * 8 ≤ 4 * 40) _) hSpVal.2⟩
  let frameC : Mem 32 → Prop := (CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame
  rcases fe2625_to_bytes_pro1 env st frame spBase pOut pIn ra stackW inW outInit
      hPc hSp hA0 hA1 hRa hSpVal hOutVal hInVal hMem
    with ⟨st1b, fW1b, hB1ab, hL1ab, hP1b, hSp1b, hA1_1b, hA6_1b, hA7_1b, hT0_1b, hT1_1b, h1bCal,
      h1b10, h1b11, h1b12, h1b13, h1b14, h1b15, h1b16, h1b17, h1b18, h1b19, h1b30, h1b31, hM1b⟩
  -- 1c. tr_fe_to_bytes_pre2b (14 insns: last 10 zero-ext stores + call fe2625_reduce)
  let m1b : CryptoMemV2 :=
    ⟨.word spF 32 fW1b, .word pIn 10 inW, .byte pOut 32 outInit, .empty, .empty, .empty⟩
  let r1b := mkCryptoRegsV2 st1b.mach.data.regs
    [(.sp, .ptr 0 spF 0#32), (.a1, .val (inW 9)), (.a6, .val (inW 5)), (.a7, .val (inW 6)),
     (.t0, .val (inW 7)), (.t1, .val (inW 8))]
  have hAg1b : r1b.agrees m1b st1b.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp1b.trans (BitVec.add_zero spF).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA1_1b, trivial⟩
    · exact ⟨Reg.noConfusion, hA6_1b, trivial⟩
    · exact ⟨Reg.noConfusion, hA7_1b, trivial⟩
    · exact ⟨Reg.noConfusion, hT0_1b, trivial⟩
    · exact ⟨Reg.noConfusion, hT1_1b, trivial⟩
  let sumPre (cs : CryptoSymStateV2) : Pre2Hdr × Words12 × Words12 :=
    (((cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
       (cs.regs.get .ra).eval),
      getCalleeRegs cs.regs, wordRegMeta cs.mem.r0, cs.mem.r1, cs.mem.r2,
      isEmptyReg cs.mem.r3, isEmptyReg cs.mem.r4, isEmptyReg cs.mem.r5),
     ((wordAtIdx 10 cs.mem.r0, wordAtIdx 11 cs.mem.r0,
       wordAtIdx 12 cs.mem.r0, wordAtIdx 13 cs.mem.r0),
      (wordAtIdx 14 cs.mem.r0, wordAtIdx 15 cs.mem.r0,
       wordAtIdx 16 cs.mem.r0, wordAtIdx 17 cs.mem.r0),
      (wordAtIdx 18 cs.mem.r0, wordAtIdx 19 cs.mem.r0,
       wordAtIdx 30 cs.mem.r0, wordAtIdx 31 cs.mem.r0)),
     ((wordAtIdx 20 cs.mem.r0, wordAtIdx 21 cs.mem.r0,
       wordAtIdx 22 cs.mem.r0, wordAtIdx 23 cs.mem.r0),
      (wordAtIdx 24 cs.mem.r0, wordAtIdx 25 cs.mem.r0,
       wordAtIdx 26 cs.mem.r0, wordAtIdx 27 cs.mem.r0),
      (wordAtIdx 28 cs.mem.r0, wordAtIdx 29 cs.mem.r0, 0#32, 0#32)))
  let expPre : Pre2Hdr × Words12 × Words12 :=
    (((PC_FE2625_REDUCE, spF + 0#32, spF + 0#32, spF + 40#32, 0x6000f17c#32),
      rfCalleeRegs st1b.mach.data.regs, some (spF, 32), CryptoRegionV2.word pIn 10 inW,
      CryptoRegionV2.byte pOut 32 outInit, true, true, true),
     ((fW1b 10, fW1b 11, fW1b 12, fW1b 13),
      (fW1b 14, fW1b 15, fW1b 16, fW1b 17),
      (fW1b 18, fW1b 19, fW1b 30, fW1b 31)),
     ((inW 5, 0#32, inW 6, 0#32),
      (inW 7, 0#32, inW 8, 0#32),
      (inW 9, 0#32, 0#32, 0#32)))
  rcases cryptoSymRunV2_checkpoint env 14 ⟨0x6000f15c#32, r1b, m1b⟩ frameC st1b
      sumPre expPre ⟨hP1b, hAg1b, hM1b⟩ rfl
    with ⟨cs1, st1, hB1c, hL1c, ⟨hP1, hR1, hM1⟩, hE1⟩
  have hE1h := congrArg Prod.fst hE1
  have hE1p := congrArg Prod.fst hE1h
  have hE1m := congrArg Prod.snd hE1h
  have hE1a := congrArg (fun t => t.2.1) hE1; have hE1b := congrArg (fun t => t.2.2) hE1
  have hA0 := congrArg Prod.fst hE1a
  have hA1 := congrArg (fun t => t.2.1) hE1a
  have hA2 := congrArg (fun t => t.2.2) hE1a
  have hB0 := congrArg Prod.fst hE1b
  have hB1 := congrArg (fun t => t.2.1) hE1b
  have hB2 := congrArg (fun t => t.2.2) hE1b
  have h1Pc : st1.mach.pc = pc64 PC_FE2625_REDUCE :=
    hP1.trans (congrArg pc64 (congrArg Prod.fst hE1p))
  have h1Sp : st1.mach.data.regs.get .sp = spBase + 32#32 :=
    ((hR1 .sp).1.trans (congrArg (fun t => t.2.1) hE1p)).trans (BitVec.add_zero spF)
  have h1A0 : st1.mach.data.regs.get .a0 = spF :=
    ((hR1 .a0).1.trans (congrArg (fun t => t.2.2.1) hE1p)).trans (BitVec.add_zero spF)
  have h1A1 : st1.mach.data.regs.get .a1 = spF + 40#32 :=
    (hR1 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE1p)
  have h1Ra : st1.mach.data.regs.get .ra = 0x6000f17c#32 :=
    (hR1 .ra).1.trans (congrArg (fun t => t.2.2.2.2) hE1p)
  have h1Cal : rfCalleeRegs st1.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } :=
    (calleeRegs_rf_eq hR1 (congrArg Prod.fst hE1m)).trans h1bCal
  rcases exists_word_of_meta (congrArg (fun t => t.2.1) hE1m) with ⟨w1, hw1⟩
  have hm1Eq : cs1.mem = ⟨.word spF 32 w1, .word pIn 10 inW, .byte pOut 32 outInit,
      .empty, .empty, .empty⟩ := by
    have hr1 : cs1.mem.r1 = .word pIn 10 inW := congrArg (fun t => t.2.2.1) hE1m
    have hr2 : cs1.mem.r2 = .byte pOut 32 outInit := congrArg (fun t => t.2.2.2.1) hE1m
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.1) hE1m)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.1) hE1m)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2) hE1m)
    cases hm : cs1.mem; simp only [hm] at hw1 hr1 hr2 hr3 hr4 hr5
    rw [hw1, hr1, hr2, hr3, hr4, hr5]
  have hW1Eq : ∀ k, wordAtIdx k cs1.mem.r0 = w1 k := fun k => by rw [hw1]; rfl
  have hW30 : w1 30 = rf0.X8 :=
    ((hW1Eq 30).symm.trans (congrArg (fun t => t.2.2.1) hA2)).trans h1b30
  have hW31 : w1 31 = ra :=
    ((hW1Eq 31).symm.trans (congrArg (fun t => t.2.2.2) hA2)).trans h1b31
  have hInLo : ∀ i : Fin 10, w1 (10 + 2 * i.val) = u64Lo (L i) :=
    fin10_cases
      (((hW1Eq 10).symm.trans (congrArg Prod.fst hA0)).trans (h1b10.trans (u64Lo_zext32 _).symm))
      (((hW1Eq 12).symm.trans (congrArg (fun t => t.2.2.1) hA0)).trans
        (h1b12.trans (u64Lo_zext32 _).symm))
      (((hW1Eq 14).symm.trans (congrArg Prod.fst hA1)).trans (h1b14.trans (u64Lo_zext32 _).symm))
      (((hW1Eq 16).symm.trans (congrArg (fun t => t.2.2.1) hA1)).trans
        (h1b16.trans (u64Lo_zext32 _).symm))
      (((hW1Eq 18).symm.trans (congrArg Prod.fst hA2)).trans (h1b18.trans (u64Lo_zext32 _).symm))
      ((hW1Eq 20).symm.trans ((congrArg Prod.fst hB0).trans (u64Lo_zext32 _).symm))
      ((hW1Eq 22).symm.trans ((congrArg (fun t => t.2.2.1) hB0).trans (u64Lo_zext32 _).symm))
      ((hW1Eq 24).symm.trans ((congrArg Prod.fst hB1).trans (u64Lo_zext32 _).symm))
      ((hW1Eq 26).symm.trans ((congrArg (fun t => t.2.2.1) hB1).trans (u64Lo_zext32 _).symm))
      ((hW1Eq 28).symm.trans ((congrArg Prod.fst hB2).trans (u64Lo_zext32 _).symm))
  have hInHi : ∀ i : Fin 10, w1 (10 + (2 * i.val + 1)) = u64Hi (L i) :=
    fin10_cases
      (((hW1Eq 11).symm.trans (congrArg (fun t => t.2.1) hA0)).trans
        (h1b11.trans (u64Hi_zext32 _).symm))
      (((hW1Eq 13).symm.trans (congrArg (fun t => t.2.2.2) hA0)).trans
        (h1b13.trans (u64Hi_zext32 _).symm))
      (((hW1Eq 15).symm.trans (congrArg (fun t => t.2.1) hA1)).trans
        (h1b15.trans (u64Hi_zext32 _).symm))
      (((hW1Eq 17).symm.trans (congrArg (fun t => t.2.2.2) hA1)).trans
        (h1b17.trans (u64Hi_zext32 _).symm))
      (((hW1Eq 19).symm.trans (congrArg (fun t => t.2.1) hA2)).trans
        (h1b19.trans (u64Hi_zext32 _).symm))
      ((hW1Eq 21).symm.trans ((congrArg (fun t => t.2.1) hB0).trans (u64Hi_zext32 _).symm))
      ((hW1Eq 23).symm.trans ((congrArg (fun t => t.2.2.2) hB0).trans (u64Hi_zext32 _).symm))
      ((hW1Eq 25).symm.trans ((congrArg (fun t => t.2.1) hB1).trans (u64Hi_zext32 _).symm))
      ((hW1Eq 27).symm.trans ((congrArg (fun t => t.2.2.2) hB1).trans (u64Hi_zext32 _).symm))
      ((hW1Eq 29).symm.trans ((congrArg (fun t => t.2.1) hB2).trans (u64Hi_zext32 _).symm))
  have hRedSep : (CryptoMemV2.mk (.word spBase 8 stackW) (.word spF 10 w1)
      (.word (spF + 40#32) 20 (fun i => w1 (10 + i))) .empty .empty .empty).Matches
      ((CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep ⋆
       (CryptoRegionV2.word pIn 10 inW).asSep ⋆
       (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆ frame) st1.mach.data.dmem := by
    have hm := (cryptoMemV2_mk3_unmatch (mem_matches_cast hm1Eq hM1)).2.2.2
    rw [wordRegionV2_split_at spF 10 22 w1 (by decide),
        wordRegionV2_split_at (spF + 40#32) 20 2 (fun i => w1 (10 + i)) (by decide)] at hm
    have hOff120 : (spF + 40#32) + BitVec.ofNat 32 (4 * 20) = spF + 120#32 := by
      rw [BitVec.add_assoc]; rfl
    rw [hOff120] at hm
    rw [wordRegionV2_congr (spF + 120#32) 2 (fun i => w1 (10 + (20 + i)))
      (fun i => w1 (30 + i)) (fun i _ => congrArg w1 (Nat.add_assoc 10 20 i).symm)] at hm
    have hV10 : (CryptoRegionV2.word spF 10 w1).Valid :=
      word_valid_off_tb hSpVal.1 hSpVal.2 (by decide) (by decide) (by decide)
    have hV20 : (CryptoRegionV2.word (spF + 40#32) 20 (fun i => w1 (10 + i))).Valid := by
      have h72 : spF + 40#32 = spBase + BitVec.ofNat 32 72 := by
        dsimp only [spF]; rw [BitVec.add_assoc]; rfl
      rw [h72]
      exact word_valid_off_tb hSpVal.1 hSpVal.2 (by decide) (by decide) (by decide)
    apply cryptoMemV2_mk3_matches (hSpCVal stackW) hV10 hV20
    simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
    let S := (CryptoRegionV2.word spBase 8 stackW).asSep
    let A := (CryptoRegionV2.word spF 10 w1).asSep
    let B := (CryptoRegionV2.word (spF + 40#32) 20 (fun i => w1 (10 + i))).asSep
    let C := (CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep
    let D := (CryptoRegionV2.word pIn 10 inW).asSep
    let E := (CryptoRegionV2.byte pOut 32 outInit).asSep
    change (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (S ⋆ frame)))))) st1.mach.data.dmem at hm
    change (S ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ frame)))))) st1.mach.data.dmem
    rw [Std.ExtHashMap.sep_comm_l E S, Std.ExtHashMap.sep_comm_l D S,
        Std.ExtHashMap.sep_comm_l C S, Std.ExtHashMap.sep_comm_l B S,
        Std.ExtHashMap.sep_comm_l A S] at hm
    exact hm
  exact ⟨st1, w1, hB1ab.trans hB1c, hL1c.trans hL1ab,
    h1Pc, h1Sp, h1A0, h1A1, h1Ra, h1Cal, hW30, hW31, hInLo, hInHi, hRedSep⟩

private theorem fe2625_to_bytes_pre_reduce (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW inW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_FE2625_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpVal : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hOutVal : (CryptoRegionV2.byte pOut 32 outInit).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    let spF := spBase + 32#32
    ∃ (st2 : MmioState 32) (stackW2 spPost hW : Nat → BitVec 32),
      Boot0Steps env 216 st st2 ∧ st2.mmioLog = st.mmioLog ∧
      st2.mach.pc = pc64 0x6000f17c#32 ∧ st2.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st2.mach.data.regs = { rfCalleeRegs st.mach.data.regs with s0 := pOut } ∧
      (∀ i < 10, spPost i = hW i) ∧ spPost 30 = st.mach.data.regs.X8 ∧ spPost 31 = ra ∧
      (∀ i < 10, (hW i).toNat < 2 ^ 26) ∧ (hW 9).toNat < 2 ^ 25 ∧
      fe2625Val (fun i => hW i.val) % p25519 = fe2625Val (fun i => inW i.val) % p25519 ∧
      (CryptoMemV2.mk (.word spF 32 spPost) (.byte pOut 32 outInit)
        .empty .empty .empty .empty).Matches
        ((CryptoRegionV2.word spBase 8 stackW2).asSep ⋆
         (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) st2.mach.data.dmem := by
  intro spF
  let rf0 := st.mach.data.regs
  let L : Fin 10 → BitVec 64 := fun i => (inW i.val).zeroExtend 64
  have hSpFVal : ∀ w, (CryptoRegionV2.word spF 32 w).Valid := fun _ =>
    word_valid_off_tb hSpVal.1 hSpVal.2 (by decide) (by decide) (by decide)
  rcases fe2625_to_bytes_prologue env st frame spBase pOut pIn ra stackW inW outInit
      hPc hSp hA0 hA1 hRa hSpVal hOutVal hInVal hMem
    with ⟨st1, w1, hB1, hL1, h1Pc, h1Sp, h1A0, h1A1, h1Ra, h1Cal, hW30, hW31, hInLo, hInHi,
      hRedSep⟩
  rcases bao1xBoot0_fe2625_reduce_mod_p25519 env st1 _ spBase spF (spF + 40#32) stackW w1
      (fun i => w1 (10 + i)) L 0x6000f17c#32 h1Pc h1Sp h1A0 h1A1 h1Ra (by decide)
      hInLo hInHi (fun i => by rw [zext64_toNat]; exact Nat.lt_trans (inW i.val).isLt (by decide))
      (cryptoMemV2_eq_v1_word3.mpr hRedSep)
    with ⟨st2, stackW2, hW, inW2, hB2, hL2, h2Pc, h2Sp, h2S07, hM2V1, _, h2Mod, h2Bnd⟩
  have hM2V2 := cryptoMemV2_eq_v1_word3.mp hM2V1
  rcases fe2625_reduce_tight_and_s8_11 env st1 st2 _
      spBase spF (spF + 40#32) 0x6000f17c#32 stackW w1 (fun i => w1 (10 + i)) stackW2 hW inW2
      h1Pc h1Sp h1A0 h1A1 h1Ra (by decide) hRedSep hB2 h2Bnd hM2V2
    with ⟨_, h2Bnd9, h2S8, h2S9, h2S10, h2S11⟩
  have h2Cal : rfCalleeRegs st2.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } := by
    have hEq21 : rfCalleeRegs st2.mach.data.regs = rfCalleeRegs st1.mach.data.regs := by
      unfold rfCalleeRegs
      change CalleeRegs.mk (st2.mach.data.regs.get .s0) (st2.mach.data.regs.get .s1)
        (st2.mach.data.regs.get .s2) (st2.mach.data.regs.get .s3) (st2.mach.data.regs.get .s4)
        (st2.mach.data.regs.get .s5) (st2.mach.data.regs.get .s6) (st2.mach.data.regs.get .s7)
        (st2.mach.data.regs.get .s8) (st2.mach.data.regs.get .s9) (st2.mach.data.regs.get .s10)
        (st2.mach.data.regs.get .s11) = _
      rw [h2S07 .s0 (List.Mem.head _),
          h2S07 .s1 (List.Mem.tail _ (List.Mem.head _)),
          h2S07 .s2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
          h2S07 .s3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
          h2S07 .s4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.head _))))),
          h2S07 .s5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.head _)))))),
          h2S07 .s6 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))),
          h2S07 .s7 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))),
          h2S8, h2S9, h2S10, h2S11]; rfl
    exact hEq21.trans h1Cal
  let spPost : Nat → BitVec 32 := fun i =>
    if i < 10 then hW i else if i < 30 then inW2 (i - 10) else w1 i
  have hM2 : (CryptoMemV2.mk (.word spF 32 spPost) (.byte pOut 32 outInit)
      .empty .empty .empty .empty).Matches
      ((CryptoRegionV2.word spBase 8 stackW2).asSep ⋆
       (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) st2.mach.data.dmem := by
    apply cryptoMemV2_mk2_matches (hSpFVal spPost) hOutVal
    have hm := (cryptoMemV2_mk3_unmatch hM2V2).2.2.2
    have hC0 := wordRegionV2_congr spF 10 spPost hW (fun i hi => by
      dsimp only [spPost]; simp only [hi, ↓reduceIte])
    have hC1 := wordRegionV2_congr (spF + 40#32) 20 (fun i => spPost (10 + i)) inW2 (fun i hi => by
      dsimp only [spPost]
      have hge : ¬(10 + i < 10) := Nat.not_lt.mpr (Nat.le_add_right 10 i)
      have hlt : 10 + i < 30 := Nat.add_lt_add_left hi 10
      simp only [hge, hlt, ↓reduceIte, Nat.add_sub_cancel_left])
    have hC2 := wordRegionV2_congr (spF + 120#32) 2 (fun i => spPost (10 + (20 + i)))
      (fun i => w1 (30 + i)) (fun i _ => by
        dsimp only [spPost]; rw [← Nat.add_assoc]
        have hge30 : ¬(30 + i < 30) := Nat.not_lt.mpr (Nat.le_add_right 30 i)
        have hge10 : ¬(30 + i < 10) :=
          Nat.not_lt.mpr (Nat.le_trans (by decide : 10 ≤ 30) (Nat.le_add_right 30 i))
        simp only [hge10, hge30, ↓reduceIte])
    have hRe : (CryptoRegionV2.word spF 32 spPost).asSep =
        (CryptoRegionV2.word spF 10 hW).asSep ⋆
        (CryptoRegionV2.word (spF + 40#32) 20 inW2).asSep ⋆
        (CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep := by
      have hOff120 : (spF + 40#32) + BitVec.ofNat 32 (4 * 20) = spF + 120#32 := by
        rw [BitVec.add_assoc]; rfl
      rw [wordRegionV2_split_at spF 10 22 spPost (by decide),
          wordRegionV2_split_at (spF + 40#32) 20 2 (fun i => spPost (10 + i)) (by decide),
          hOff120, ← Std.ExtHashMap.sep_assoc, hC0, hC1, hC2]
    rw [hRe]; simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
    let S := (CryptoRegionV2.word spBase 8 stackW2).asSep
    let A := (CryptoRegionV2.word spF 10 hW).asSep
    let B := (CryptoRegionV2.word (spF + 40#32) 20 inW2).asSep
    let C := (CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep
    let D := (CryptoRegionV2.word pIn 10 inW).asSep
    let E := (CryptoRegionV2.byte pOut 32 outInit).asSep
    change (S ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ frame)))))) st2.mach.data.dmem at hm
    change (A ⋆ (B ⋆ (C ⋆ (E ⋆ (S ⋆ (D ⋆ frame)))))) st2.mach.data.dmem
    rw [Std.ExtHashMap.sep_comm_l S A, Std.ExtHashMap.sep_comm_l S B,
        Std.ExtHashMap.sep_comm_l S C, Std.ExtHashMap.sep_comm_l D E,
        Std.ExtHashMap.sep_comm_l S E] at hm
    exact hm
  have hVal64Eq : fe2625Val64 L = fe2625Val (fun i => inW i.val) := by
    unfold fe2625Val64 fe2625Val; dsimp only [L]; simp only [zext64_toNat]
  exact ⟨st2, stackW2, spPost, hW, hB1.trans hB2, hL2.trans hL1, h2Pc, h2Sp, h2Cal,
    fun i hi => by dsimp only [spPost]; simp only [hi, ↓reduceIte],
    hW30, hW31, h2Bnd, h2Bnd9, h2Mod.trans (congrArg (· % p25519) hVal64Eq), hM2⟩

private theorem fe2625_to_bytes_post_pack (env : MmioEnv 32)
    (st2 : MmioState 32) (frame2 : Mem 32 → Prop)
    (spF pOut ra : BitVec 32) (rf0 : RegFile 32)
    (spPost hW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (h2Pc : st2.mach.pc = pc64 0x6000f17c#32)
    (h2Sp : st2.mach.data.regs.get .sp = spF)
    (h2Cal : rfCalleeRegs st2.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut })
    (hRaAl : ra.toNat % 2 = 0)
    (hPostH : ∀ i < 10, spPost i = hW i) (hPost30 : spPost 30 = rf0.X8) (hPost31 : spPost 31 = ra)
    (h2Bnd : ∀ i < 10, (hW i).toNat < 2 ^ 26) (h2Bnd9 : (hW 9).toNat < 2 ^ 25)
    (hM2 : (CryptoMemV2.mk (.word spF 32 spPost) (.byte pOut 32 outInit)
      .empty .empty .empty .empty).Matches frame2 st2.mach.data.dmem) :
    ∃ (st6 : MmioState 32) (outB : Nat → UInt8),
      Boot0Steps env 142 st2 st6 ∧ st6.mmioLog = st2.mmioLog ∧ st6.mach.pc = pc64 ra ∧
      st6.mach.data.regs.get .sp = spF + 128#32 ∧
      (∀ r ∈ rvCalleeSaved, st6.mach.data.regs.get r = rf0.get r) ∧
      (st6.mach.data.dmem =⋆
        (CryptoRegionV2.word spF 32 spPost).asSep ⋆
        (CryptoRegionV2.byte pOut 32 outB).asSep ⋆ frame2) ∧
      leBytesToNat ((List.range 32).map outB) = fe2625Val (fun i => hW i.val) % p25519 ∧
      leBytesToNat ((List.range 32).map outB) < p25519 := by
  let m2 : CryptoMemV2 :=
    ⟨.word spF 32 spPost, .byte pOut 32 outInit, .empty, .empty, .empty, .empty⟩
  have h2S0 : st2.mach.data.regs.get .s0 = pOut := congrArg CalleeRegs.s0 h2Cal
  let h0 := hW 0; let h1 := hW 1; let h2 := hW 2; let h3 := hW 3; let h4 := hW 4
  let h5 := hW 5; let h6 := hW 6; let h7 := hW 7; let h8 := hW 8; let h9 := hW 9
  let q := (((((((((((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25)
    + h4) >>> 26) + h5) >>> 25) + h6) >>> 26) + h7) >>> 25) + h8) >>> 26) + h9) >>> 25
  let c0 := q * 19#32 + h0; let c1 := h1 + (c0 >>> 26); let c2 := h2 + (c1 >>> 25)
  let r2 := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .ptr 0 spF 0#32), (.s0, .ptr 1 pOut 0#32)]
  have hAg2 : r2.agrees m2 st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨Reg.noConfusion, h2Sp.trans (BitVec.add_zero spF).symm, rfl⟩
    · exact ⟨Reg.noConfusion, h2S0.trans (BitVec.add_zero pOut).symm, rfl⟩
  let sumQ (cs : CryptoSymStateV2) : ToBytesQCkpt × ToBytesQCkpt2 :=
    (((cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval),
      ((cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a4).eval,
       (cs.regs.get .a5).eval),
      ((cs.regs.get .a6).eval, (cs.regs.get .a7).eval, (cs.regs.get .t0).eval,
       (cs.regs.get .t1).eval)),
     ((cs.regs.get .t2).eval, (cs.regs.get .t3).eval, getCalleeRegs cs.regs, cs.mem))
  let expQ : ToBytesQCkpt × ToBytesQCkpt2 :=
    (((0x6000f1de#32, spF + 0#32, h3, c0),
      (c2, c1, (c1 <<< 2) ||| ((c0 <<< 6) >>> 30), c0 >>> 8),
      (h9, h8, h7, h6)),
     (h5, h4, { rfCalleeRegs rf0 with s0 := pOut }, m2))
  rcases cryptoSymRunV2_checkpoint env 42 ⟨0x6000f17c#32, r2, m2⟩ frame2 st2
      sumQ expQ ⟨h2Pc, hAg2, hM2⟩ (by
        let p0 := spPost 0; let p1 := spPost 1; let p2 := spPost 2; let p3 := spPost 3
        let p4 := spPost 4; let p5 := spPost 5; let p6 := spPost 6; let p7 := spPost 7
        let p8 := spPost 8; let p9 := spPost 9
        let qp := (((((((((((((((((((p0 + 19#32) >>> 26) + p1) >>> 25) + p2) >>> 26) + p3) >>> 25)
          + p4) >>> 26) + p5) >>> 25) + p6) >>> 26) + p7) >>> 25) + p8) >>> 26) + p9) >>> 25
        let cp0 := qp * 19#32 + p0; let cp1 := p1 + (cp0 >>> 26); let cp2 := p2 + (cp1 >>> 25)
        have hRunQ : (cryptoSymRunV2 42 ⟨0x6000f17c#32, r2, m2⟩).map sumQ =
            some (((0x6000f1de#32, spF + 0#32, p3, cp0),
                   (cp2, cp1, (cp1 <<< 2) ||| ((cp0 <<< 6) >>> 30), cp0 >>> 8),
                   (p9, p8, p7, p6)),
                  (p5, p4, { rfCalleeRegs st2.mach.data.regs with s0 := pOut + 0#32 }, m2)) := rfl
        rw [hRunQ, h2Cal, BitVec.add_zero pOut]
        dsimp only [expQ, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, qp, cp0, cp1, cp2,
                    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, q, c0, c1, c2]
        rw [hPostH 0 (by decide), hPostH 1 (by decide), hPostH 2 (by decide), hPostH 3 (by decide),
            hPostH 4 (by decide), hPostH 5 (by decide), hPostH 6 (by decide), hPostH 7 (by decide),
            hPostH 8 (by decide), hPostH 9 (by decide)])
    with ⟨_, st3, hB3, hL3, ⟨hP3, hR3, hM3⟩, hE3⟩
  have hE3a := congrArg Prod.fst hE3; have hE3b := congrArg Prod.snd hE3
  have hE3a0 := congrArg Prod.fst hE3a
  have hE3a1 := congrArg (fun t => t.2.1) hE3a
  have hE3a2 := congrArg (fun t => t.2.2) hE3a
  have h3Pc : st3.mach.pc = pc64 0x6000f1de#32 :=
    hP3.trans (congrArg pc64 (congrArg Prod.fst hE3a0))
  have h3M : m2.Matches frame2 st3.mach.data.dmem :=
    mem_matches_cast (congrArg (fun t => t.2.2.2) hE3b) hM3
  have h3Cal : rfCalleeRegs st3.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } :=
    calleeRegs_rf_eq hR3 (congrArg (fun t => t.2.2.1) hE3b)
  let c3 := h3 + (c2 >>> 26); let c4 := (c3 >>> 25) + h4
  let c5 := (c4 >>> 26) + h5; let c6 := (c5 >>> 25) + h6
  let r3 := mkCryptoRegsV2 st3.mach.data.regs
    [(.sp, .ptr 0 spF 0#32), (.s0, .ptr 1 pOut 0#32), (.a0, .val h3), (.a1, .val c0),
     (.a2, .val c2), (.a3, .val c1), (.a4, .val ((c1 <<< 2) ||| ((c0 <<< 6) >>> 30))),
     (.a5, .val (c0 >>> 8)), (.a6, .val h9), (.a7, .val h8), (.t0, .val h7), (.t1, .val h6),
     (.t2, .val h5), (.t3, .val h4)]
  have hAg3 : r3.agrees m2 st3.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hR3 .sp).1.trans (congrArg (fun t => t.2.1) hE3a0), rfl⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s0 h3Cal).trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨Reg.noConfusion, (hR3 .a0).1.trans (congrArg (fun t => t.2.2.1) hE3a0), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a1).1.trans (congrArg (fun t => t.2.2.2) hE3a0), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a2).1.trans (congrArg Prod.fst hE3a1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a3).1.trans (congrArg (fun t => t.2.1) hE3a1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a4).1.trans (congrArg (fun t => t.2.2.1) hE3a1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a5).1.trans (congrArg (fun t => t.2.2.2) hE3a1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a6).1.trans (congrArg Prod.fst hE3a2), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a7).1.trans (congrArg (fun t => t.2.1) hE3a2), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .t0).1.trans (congrArg (fun t => t.2.2.1) hE3a2), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .t1).1.trans (congrArg (fun t => t.2.2.2) hE3a2), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .t2).1.trans (congrArg Prod.fst hE3b), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .t3).1.trans (congrArg (fun t => t.2.1) hE3b), trivial⟩
  let expLo0 : Bytes8 :=
    ((UInt8.ofBitVec (c0.setWidth 8), UInt8.ofBitVec ((c0 >>> 8).setWidth 8),
      UInt8.ofBitVec ((c0 >>> 16).setWidth 8),
      UInt8.ofBitVec (((c1 <<< 2) ||| ((c0 <<< 6) >>> 30)).setWidth 8)),
     (UInt8.ofBitVec ((c1 >>> 6).setWidth 8), UInt8.ofBitVec ((c1 >>> 14).setWidth 8),
      UInt8.ofBitVec ((((c1 <<< 7) >>> 29) ||| (c2 <<< 3)).setWidth 8),
      UInt8.ofBitVec ((c2 >>> 5).setWidth 8)))
  let expLo1 : Bytes8 :=
    ((UInt8.ofBitVec ((c2 >>> 13).setWidth 8),
      UInt8.ofBitVec ((((c2 <<< 6) >>> 27) ||| (c3 <<< 5)).setWidth 8),
      UInt8.ofBitVec ((c3 >>> 3).setWidth 8), UInt8.ofBitVec ((c3 >>> 11).setWidth 8)),
     (UInt8.ofBitVec ((((c3 <<< 7) >>> 26) ||| (c4 <<< 6)).setWidth 8),
      UInt8.ofBitVec ((c4 >>> 2).setWidth 8), UInt8.ofBitVec ((c4 >>> 10).setWidth 8),
      UInt8.ofBitVec ((c4 >>> 18).setWidth 8)))
  let sumPk1 (cs : CryptoSymStateV2) : ToBytesPk1Ckpt ×
      (CryptoRegionV2 × Option (BitVec 32 × Nat) × Bool × Bool × Bool × Bool) :=
    ((((cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval),
       ((cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a6).eval,
        (cs.regs.get .a7).eval),
       (cs.regs.get .t0).eval),
      getCalleeRegs cs.regs, getBytes8 0 cs.mem.r1, getBytes8 8 cs.mem.r1),
     (cs.mem.r0, byteRegMeta cs.mem.r1, isEmptyReg cs.mem.r2, isEmptyReg cs.mem.r3,
      isEmptyReg cs.mem.r4, isEmptyReg cs.mem.r5))
  rcases cryptoSymRunV2_checkpoint env 49 ⟨0x6000f1de#32, r3, m2⟩ frame2 st3
      sumPk1
      ((((0x6000f282#32, spF + 0#32, c6, c5),
         ((c5 <<< 7) >>> 31, c6 >>> 26, h9, h8), h7),
        { rfCalleeRegs rf0 with s0 := pOut }, expLo0, expLo1),
       (.word spF 32 spPost, some (pOut, 32), true, true, true, true))
      ⟨h3Pc, hAg3, h3M⟩ (by
        have hRun1 : (cryptoSymRunV2 49 ⟨0x6000f1de#32, r3, m2⟩).map sumPk1 =
            some ((((0x6000f282#32, spF + 0#32, c6, c5),
                    ((c5 <<< 7) >>> 31, c6 >>> 26, h9, h8), h7),
                   { rfCalleeRegs st3.mach.data.regs with s0 := pOut + 0#32 }, expLo0, expLo1),
                  (.word spF 32 spPost, some (pOut, 32), true, true, true, true)) := rfl
        rw [hRun1, h3Cal, BitVec.add_zero pOut])
    with ⟨cs4, st4, hB4, hL4, ⟨hP4, hR4, hM4⟩, hE4⟩
  have hE4a := congrArg Prod.fst hE4; have hE4b := congrArg Prod.snd hE4
  have hE4r := congrArg Prod.fst hE4a
  have hE4r0 := congrArg Prod.fst hE4r
  have hE4r1 := congrArg (fun t => t.2.1) hE4r
  rcases exists_byte_of_meta (congrArg (fun t => t.2.1) hE4b) with ⟨b4, hb4⟩
  have hm4Eq : cs4.mem = ⟨.word spF 32 spPost, .byte pOut 32 b4, .empty, .empty, .empty,
      .empty⟩ := by
    have hr0 : cs4.mem.r0 = .word spF 32 spPost := congrArg Prod.fst hE4b
    have hr2 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.1) hE4b)
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.1) hE4b)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.1) hE4b)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2) hE4b)
    cases hm : cs4.mem; simp only [hm] at hr0 hb4 hr2 hr3 hr4 hr5
    rw [hr0, hb4, hr2, hr3, hr4, hr5]
  have h4Lo0 : getBytes8 0 (.byte pOut 32 b4) = expLo0 := by
    rw [← hb4]; exact congrArg (fun t => t.2.2.1) hE4a
  have h4Lo1 : getBytes8 8 (.byte pOut 32 b4) = expLo1 := by
    rw [← hb4]; exact congrArg (fun t => t.2.2.2) hE4a
  have h4Cal : rfCalleeRegs st4.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } :=
    calleeRegs_rf_eq hR4 (congrArg (fun t => t.2.1) hE4a)
  let c7 := (c6 >>> 26) + h7; let c8 := (c7 >>> 25) + h8; let c9 := (c8 >>> 26) + h9
  let m4 : CryptoMemV2 := ⟨.word spF 32 spPost, .byte pOut 32 b4, .empty, .empty, .empty, .empty⟩
  let r4 := mkCryptoRegsV2 st4.mach.data.regs
    [(.sp, .ptr 0 spF 0#32), (.s0, .ptr 1 pOut 0#32), (.a0, .val c6), (.a1, .val c5),
     (.a2, .val ((c5 <<< 7) >>> 31)), (.a3, .val (c6 >>> 26)), (.a6, .val h9), (.a7, .val h8),
     (.t0, .val h7)]
  have hAg4 : r4.agrees m4 st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hR4 .sp).1.trans (congrArg (fun t => t.2.1) hE4r0), rfl⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s0 h4Cal).trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨Reg.noConfusion, (hR4 .a0).1.trans (congrArg (fun t => t.2.2.1) hE4r0), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a1).1.trans (congrArg (fun t => t.2.2.2) hE4r0), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a2).1.trans (congrArg Prod.fst hE4r1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a3).1.trans (congrArg (fun t => t.2.1) hE4r1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a6).1.trans (congrArg (fun t => t.2.2.1) hE4r1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a7).1.trans (congrArg (fun t => t.2.2.2) hE4r1), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .t0).1.trans (congrArg (fun t => t.2.2) hE4r), trivial⟩
  let expHi0 : Bytes8 :=
    ((UInt8.ofBitVec (c5.setWidth 8), UInt8.ofBitVec ((c5 >>> 8).setWidth 8),
      UInt8.ofBitVec ((c5 >>> 16).setWidth 8),
      UInt8.ofBitVec ((((c5 <<< 7) >>> 31) ||| (c6 <<< 1)).setWidth 8)),
     (UInt8.ofBitVec ((c6 >>> 7).setWidth 8), UInt8.ofBitVec ((c6 >>> 15).setWidth 8),
      UInt8.ofBitVec ((((c6 <<< 6) >>> 29) ||| (c7 <<< 3)).setWidth 8),
      UInt8.ofBitVec ((c7 >>> 5).setWidth 8)))
  let expHi1 : Bytes8 :=
    ((UInt8.ofBitVec ((c7 >>> 13).setWidth 8),
      UInt8.ofBitVec ((((c7 <<< 7) >>> 28) ||| (c8 <<< 4)).setWidth 8),
      UInt8.ofBitVec ((c8 >>> 4).setWidth 8), UInt8.ofBitVec ((c8 >>> 12).setWidth 8)),
     (UInt8.ofBitVec (((c9 <<< 6) ||| ((c8 <<< 6) >>> 26)).setWidth 8),
      UInt8.ofBitVec ((c9 >>> 2).setWidth 8), UInt8.ofBitVec ((c9 >>> 10).setWidth 8),
      UInt8.ofBitVec (((c9 <<< 7) >>> 25).setWidth 8)))
  let sumPk2 (cs : CryptoSymStateV2) : ToBytesPk2Ckpt ×
      (CryptoRegionV2 × Bool × Bool × Bool × Bool) :=
    (((cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .ra).eval),
      getCalleeRegs cs.regs,
      (getBytes8 0 cs.mem.r1, getBytes8 8 cs.mem.r1),
      (getBytes8 16 cs.mem.r1, getBytes8 24 cs.mem.r1),
      byteRegMeta cs.mem.r1),
     (cs.mem.r0, isEmptyReg cs.mem.r2, isEmptyReg cs.mem.r3, isEmptyReg cs.mem.r4,
      isEmptyReg cs.mem.r5))
  rcases cryptoSymRunV2_checkpoint env 50 ⟨0x6000f282#32, r4, m4⟩ frame2 st4
      sumPk2
      (((0x6000f324#32, spF + 128#32, ra), rfCalleeRegs rf0,
        (expLo0, expLo1), (expHi0, expHi1), some (pOut, 32)),
       (.word spF 32 spPost, true, true, true, true))
      ⟨hP4.trans (congrArg pc64 (congrArg Prod.fst hE4r0)), hAg4,
        mem_matches_cast hm4Eq hM4⟩ (by
        have hRun2 : (cryptoSymRunV2 50 ⟨0x6000f282#32, r4, m4⟩).map sumPk2 =
            some (((0x6000f324#32, spF + 128#32, spPost 31),
                   { rfCalleeRegs st4.mach.data.regs with s0 := spPost 30 },
                   (getBytes8 0 (.byte pOut 32 b4), getBytes8 8 (.byte pOut 32 b4)),
                   (expHi0, expHi1), some (pOut, 32)),
                  (.word spF 32 spPost, true, true, true, true)) := rfl
        rw [hRun2, hPost30, hPost31, h4Cal, h4Lo0, h4Lo1]; rfl)
    with ⟨cs5, st5, hB5, hL5, ⟨hP5, hR5, hM5⟩, hE5⟩
  have hE5a := congrArg Prod.fst hE5; have hE5b := congrArg Prod.snd hE5
  have hE5p := congrArg Prod.fst hE5a
  rcases exists_byte_of_meta (congrArg (fun t => t.2.2.2.2) hE5a) with ⟨outB, houtB⟩
  have hm5Eq : cs5.mem = ⟨.word spF 32 spPost, .byte pOut 32 outB, .empty, .empty, .empty,
      .empty⟩ := by
    have hr0 : cs5.mem.r0 = .word spF 32 spPost := congrArg Prod.fst hE5b
    have hr2 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.1) hE5b)
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.1) hE5b)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.1) hE5b)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2) hE5b)
    cases hm : cs5.mem; simp only [hm] at hr0 houtB hr2 hr3 hr4 hr5
    rw [hr0, houtB, hr2, hr3, hr4, hr5]
  rcases boot0Step_ret env
      (hP5.trans (congrArg pc64 (congrArg Prod.fst hE5p)))
      ((hR5 .ra).1.trans (congrArg (fun t => t.2.2) hE5p)) hRaAl boot0_to_bytes_ret_f324
    with ⟨st6, hRet, hL6, hPc6, hR6, hD6⟩
  have hOutB0 : getBytes8 0 (.byte pOut 32 outB) = expLo0 := by
    rw [← houtB]; exact congrArg (fun t => t.2.2.1.1) hE5a
  have hOutB1 : getBytes8 8 (.byte pOut 32 outB) = expLo1 := by
    rw [← houtB]; exact congrArg (fun t => t.2.2.1.2) hE5a
  have hOutB2 : getBytes8 16 (.byte pOut 32 outB) = expHi0 := by
    rw [← houtB]; exact congrArg (fun t => t.2.2.2.1.1) hE5a
  have hOutB3 : getBytes8 24 (.byte pOut 32 outB) = expHi1 := by
    rw [← houtB]; exact congrArg (fun t => t.2.2.2.1.2) hE5a
  have hB0a := congrArg Prod.fst hOutB0; have hB0b := congrArg Prod.snd hOutB0
  have hB1a := congrArg Prod.fst hOutB1; have hB1b := congrArg Prod.snd hOutB1
  have hB2a := congrArg Prod.fst hOutB2; have hB2b := congrArg Prod.snd hOutB2
  have hB3a := congrArg Prod.fst hOutB3; have hB3b := congrArg Prod.snd hOutB3
  have hPack := toBytes_canon_pack (fun i => hW i.val) (fun i => h2Bnd i.val i.isLt) h2Bnd9 outB
    ⟨congrArg Prod.fst hB0a, congrArg (fun t => t.2.1) hB0a,
     congrArg (fun t => t.2.2.1) hB0a, congrArg (fun t => t.2.2.2) hB0a,
     congrArg Prod.fst hB0b, congrArg (fun t => t.2.1) hB0b,
     congrArg (fun t => t.2.2.1) hB0b, congrArg (fun t => t.2.2.2) hB0b,
     congrArg Prod.fst hB1a, congrArg (fun t => t.2.1) hB1a,
     congrArg (fun t => t.2.2.1) hB1a, congrArg (fun t => t.2.2.2) hB1a,
     congrArg Prod.fst hB1b, congrArg (fun t => t.2.1) hB1b,
     congrArg (fun t => t.2.2.1) hB1b, congrArg (fun t => t.2.2.2) hB1b⟩
    ⟨congrArg Prod.fst hB2a, congrArg (fun t => t.2.1) hB2a,
     congrArg (fun t => t.2.2.1) hB2a, congrArg (fun t => t.2.2.2) hB2a,
     congrArg Prod.fst hB2b, congrArg (fun t => t.2.1) hB2b,
     congrArg (fun t => t.2.2.1) hB2b, congrArg (fun t => t.2.2.2) hB2b,
     congrArg Prod.fst hB3a, congrArg (fun t => t.2.1) hB3a,
     congrArg (fun t => t.2.2.1) hB3a, congrArg (fun t => t.2.2.2) hB3a,
     congrArg Prod.fst hB3b, congrArg (fun t => t.2.1) hB3b,
     congrArg (fun t => t.2.2.1) hB3b, congrArg (fun t => t.2.2.2) hB3b⟩
  refine ⟨st6, outB, ((hB3.trans hB4).trans hB5).trans (boot0Steps_one hRet),
    hL6.trans (hL5.trans (hL4.trans hL3)), hPc6,
    by rw [hR6]; exact (hR5 .sp).1.trans (congrArg (fun t => t.2.1) hE5p),
    fun r hr => by
      rw [hR6]
      exact calleeRegs_eq_of_agrees hR5 (congrArg (fun t => t.2.1) hE5a) r hr,
    by rw [hD6]; exact (cryptoMemV2_mk2_unmatch (mem_matches_cast hm5Eq hM5)).2.2,
    hPack.1, hPack.2⟩

/-- **Machine-Code Proof of `FieldElement2625::to_bytes` (`0x6000_f124`) Directly on
`bao1x-boot0.img`:**
Executes `358` branchless `Boot0Steps` (composing `bao1xBoot0_fe2625_reduce_mod_p25519` +
canonical `q ∈ {0, 1}` reduction + 32-byte little-endian bit packing) with ZERO MMIO events,
restores `sp` and ALL callee-saved registers `s0..s11`, returns to `ra`, and writes `outB` to
`[pOut, pOut + 32)` with `leBytesToNat ((List.range 32).map outB) = fe2625Val inW % p25519`
and `leBytesToNat ((List.range 32).map outB) < p25519`. -/
public theorem bao1xBoot0_fe2625_to_bytes_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW inW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_FE2625_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hOutVal : (CryptoRegionV2.byte pOut 32 outInit).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    ∃ (st' : MmioState 32) (stackW' : Nat → BitVec 32) (outB : Nat → UInt8),
      Boot0Steps env 358 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 160#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 40 stackW').asSep ⋆
        (CryptoRegionV2.byte pOut 32 outB).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
      leBytesToNat ((List.range 32).map outB) = fe2625Val (fun i => inW i.val) % p25519 ∧
      leBytesToNat ((List.range 32).map outB) < p25519 := by
  let spF := spBase + 32#32
  have hSpAdd : spF + 128#32 = spBase + 160#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  rcases fe2625_to_bytes_pre_reduce env st frame spBase pOut pIn ra stackW inW outInit
      hPc hSp hA0 hA1 hRa hSpVal hOutVal hInVal hMem
    with ⟨st2, stackW2, spPost, hW, hB12, hL12, h2Pc, h2Sp, h2Cal, hPostH, hPost30, hPost31,
      h2Bnd, h2Bnd9, h2Mod, hM2⟩
  rcases fe2625_to_bytes_post_pack env st2 _ spF pOut ra st.mach.data.regs spPost hW outInit
      h2Pc h2Sp h2Cal hRaAl hPostH hPost30 hPost31 h2Bnd h2Bnd9 hM2
    with ⟨st6, outB, hB36, hL36, hPc6, hSp6, hCal6, hM6, hPack1, hPack2⟩
  let stackW' : Nat → BitVec 32 := fun i => if i < 8 then stackW2 i else spPost (i - 8)
  have hOutSep : st6.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW').asSep ⋆
      (CryptoRegionV2.byte pOut 32 outB).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame := by
    have hC0 := wordRegionV2_congr spBase 8 stackW' stackW2 (fun i hi => by
      dsimp only [stackW']; simp only [hi, ↓reduceIte])
    have hC1 := wordRegionV2_congr spF 32 (fun i => stackW' (8 + i)) spPost (fun i _ => by
      dsimp only [stackW']
      simp only [Nat.not_lt.mpr (Nat.le_add_right 8 i), ↓reduceIte, Nat.add_sub_cancel_left])
    have hRe40 : (CryptoRegionV2.word spBase 40 stackW').asSep =
        (CryptoRegionV2.word spBase 8 stackW2).asSep ⋆
          (CryptoRegionV2.word spF 32 spPost).asSep := by
      rw [wordRegionV2_split_at spBase 8 32 stackW' (by decide), hC0, hC1]
    rw [hRe40]; simp only [Std.ExtHashMap.sep_assoc] at hM6 ⊢
    rw [Std.ExtHashMap.sep_comm_l (CryptoRegionV2.byte pOut 32 outB).asSep
          (CryptoRegionV2.word spBase 8 stackW2).asSep,
        Std.ExtHashMap.sep_comm_l (CryptoRegionV2.word spF 32 spPost).asSep
          (CryptoRegionV2.word spBase 8 stackW2).asSep] at hM6
    exact hM6
  exact ⟨st6, stackW', outB, hB12.trans hB36, hL36.trans hL12, hPc6, hSp6.trans hSpAdd,
    hCal6, hOutSep, hPack1.trans h2Mod, hPack2⟩

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
