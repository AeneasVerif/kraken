/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1BytesProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1PointsProof

/-!
# Phase-2B Tier-1 Machine-Code Verification of Ed25519 Primitives in `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1Proof`)

End-to-end, zero-assumption, strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`),
zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom RV32IMC machine-code
proofs directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. `bao1xBoot0_memset_aligned_correct` (`0x6001_3dfc`, re-exported from `Tier1MemProof`)
2. `bao1xBoot0_memcpy_aligned_correct` (`0x6001_3df4`, re-exported from `Tier1MemProof`)
3. `bao1xBoot0_fe2625_to_bytes_correct` (`0x6000_f124`, re-exported from `Tier1BytesProof`)
4. `bao1xBoot0_fe2625_ct_eq_correct` (`0x6000_f0ac`, re-exported from `Tier1PointsProof`)
5. `bao1xBoot0_completedPoint_as_projective_correct` (`0x6001_0db8`, re-exported)
6. `bao1xBoot0_completedPoint_as_extended_correct` (`0x6001_0f6a`, re-exported)
7. `bao1xBoot0_fe2625_pow2k_correct` (`0x6001_0578`, `k ≥ 2`, concrete via `square_internal`)
8. `bao1xBoot0_fe2625_pow22501_correct` (`0x6001_03ee`, `(x^(2^250 - 1), x^11) mod p25519`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Modular Exponentiation, `fe2625_reduce_tight`, & 18-Slot Frame Helpers -/

private theorem sep_mp {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hm : m =⋆ P) :
    m =⋆ Q := h ▸ hm

private theorem nat_lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne

private theorem nat_sub_eq_succ_t1 {a b : Nat} (h : b < a) : a - b = a - (b + 1) + 1 := by
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]

private theorem bv32_bne_zero_t1 {k : Nat} (hp : 0 < k) (hlt : k < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]; intro heq
  have h0 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mod_eq_of_lt hlt] at h0
  exact Nat.ne_of_gt hp h0

private theorem bv32_add_ofNat_toNat_t1 {base : BitVec 32} {total off : Nat}
    (hFit : base.toNat + total ≤ 2 ^ 32) (hLt : off < total) :
    (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
  have hSum : base.toNat + off < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hLt base.toNat) hFit
  have hOffLt : off < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left off base.toNat) hSum
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hSum]

private theorem word_valid_off {base : BitVec 32} {total off n : Nat} {w : Nat → BitVec 32}
    (hAl : base.toNat % 4 = 0) (hFit : base.toNat + total ≤ 2 ^ 32)
    (hoff4 : off % 4 = 0) (hnPos : 0 < n) (hBnd : off + 4 * n ≤ total) :
    (CryptoRegionV2.word (base + BitVec.ofNat 32 off) n w).Valid := by
  have hOffLt : off < total :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hnPos)) hBnd
  have hAdd : (base + BitVec.ofNat 32 off).toNat = base.toNat + off :=
    bv32_add_ofNat_toNat_t1 hFit hOffLt
  refine ⟨by rw [hAdd, Nat.add_mod, hAl, hoff4], ?_⟩
  rw [hAdd, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hBnd base.toNat) hFit

private theorem word_valid_off2 {base : BitVec 32} {total d off n : Nat} {w : Nat → BitVec 32}
    (hAl : base.toNat % 4 = 0) (hFit : base.toNat + total ≤ 2 ^ 32)
    (hd4 : d % 4 = 0) (hoff4 : off % 4 = 0) (hnPos : 0 < n) (hBnd : d + off + 4 * n ≤ total) :
    (CryptoRegionV2.word (base + BitVec.ofNat 32 d + BitVec.ofNat 32 off) n w).Valid := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact word_valid_off hAl hFit (by rw [Nat.add_mod, hd4, hoff4]) hnPos hBnd

private theorem nat_mul_mod_congr {a b a' b' m : Nat}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a * b) % m = (a' * b') % m := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

private theorem nat_pow_mod_congr {a a' e m : Nat} (ha : a % m = a' % m) :
    a ^ e % m = a' ^ e % m := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]; exact nat_mul_mod_congr ih ha

private theorem nat_sq_pow_mod {x a e m : Nat} (h : a % m = x ^ e % m) :
    (a * a) % m = x ^ (2 * e) % m := by
  rw [nat_mul_mod_congr h h, ← Nat.pow_add, Nat.two_mul]

private theorem nat_mul_pow_mod {x a b e1 e2 m : Nat}
    (ha : a % m = x ^ e1 % m) (hb : b % m = x ^ e2 % m) :
    (a * b) % m = x ^ (e1 + e2) % m := by
  rw [nat_mul_mod_congr ha hb, ← Nat.pow_add]

private theorem nat_pow2k_pow_mod {x a e k m : Nat} (h : a % m = x ^ e % m) :
    a ^ (2 ^ k) % m = x ^ (e * 2 ^ k) % m := by
  rw [nat_pow_mod_congr h, ← Nat.pow_mul]

private theorem nat_exp_chain (a b : Nat) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hle : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a)
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, ← Nat.sub_add_comm hle,
      ← Nat.add_sub_assoc hb, Nat.sub_right_comm, Nat.add_sub_cancel]

private theorem nat_exp_step (a b c : Nat) (h : a + b = c) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ c - 1 := by
  rw [← h]; exact nat_exp_chain a b

/-- Framed `fe2625_reduce` (`0x6000_f326`, 178 `Boot0Steps`) restoring ALL 12 callee-saved
registers `s0..s11` and establishing `Fe2625TightBound` on `outW`. -/
private theorem fe2625_reduce_tight (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outInit inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpV : (CryptoRegionV2.word spBase 8 stackW).Valid)
    (hOutV : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hInV : (CryptoRegionV2.word pIn 20 inW).Valid)
    (hLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hBnd60 : ∀ i : Fin 10, (L i).toNat < 2 ^ 60)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 20 inW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 178 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pIn 20 inW').asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 = fe2625Val64 L % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) := by
  have hM0V2 := cryptoMemV2_mk3_matches hSpV hOutV hInV hMem
  rcases bao1xBoot0_fe2625_reduce_mod_p25519 env st frame spBase pOut pIn stackW outInit inW L ra
      hPc hSp hA0 hA1 hRa hRaAl hLo hHi hBnd60 (cryptoMemV2_eq_v1_word3.mpr hM0V2)
    with ⟨st', stackW', outW, inW', hB, hLog, hPc', hSp', hS07, hM1V1, _, hMod, hBnd26⟩
  have hM1V2 := cryptoMemV2_eq_v1_word3.mp hM1V1
  rcases fe2625_reduce_tight_and_s8_11 env st st' frame
      spBase pOut pIn ra stackW outInit inW stackW' outW inW'
      hPc hSp hA0 hA1 hRa hRaAl hM0V2 hB hBnd26 hM1V2
    with ⟨hTight, _, hS8, hS9, hS10, hS11⟩
  have hCal : ∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r := by
    intro r hr
    simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hS07 .s0 (List.Mem.head _)
    · exact hS07 .s1 (List.Mem.tail _ (List.Mem.head _))
    · exact hS07 .s2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · exact hS07 .s3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    · exact hS07 .s4
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    · exact hS07 .s5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _))))))
    · exact hS07 .s6 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
    · exact hS07 .s7 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
    · exact hS8
    · exact hS9
    · exact hS10
    · exact hS11
  exact ⟨st', stackW', outW, inW', hB, hLog, hPc', hSp', hCal,
    (cryptoMemV2_mk3_unmatch hM1V2).2.2.2, hMod, hTight⟩

/-- Concrete `square_internal` (`0x6001_05d2`, 579 `Boot0Steps`, 68-word stack) wrapper. -/
private theorem fe2625_sq_internal_step (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut64 pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_SQ_INTERNAL)
    (hSp : st.mach.data.regs.get .sp = spBase + 272#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut64) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 68 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut64 20 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hTight : Fe2625TightBound (fun i => inW i.val))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 68 stackW).asSep ⋆
      (CryptoRegionV2.word pOut64 20 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32) (L : Fin 10 → BitVec 64),
      Boot0Steps env 579 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 272#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 68 stackW').asSep ⋆
        (CryptoRegionV2.word pOut64 20 outW).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW (2 * i.val) = u64Lo (L i)) ∧
      (∀ i : Fin 10, outW (2 * i.val + 1) = u64Hi (L i)) ∧
      (∀ i : Fin 10, (L i).toNat < 2 ^ 60) ∧
      fe2625Val64 L % p25519 =
        (fe2625Val (fun i => inW i.val) * fe2625Val (fun i => inW i.val)) % p25519 := by
  rcases bao1xBoot0_fe2625_square_internal_tight env st frame spBase pOut64 pIn stackW outInit inW
      ra hPc hSp hA0 hA1 hRa hRaAl hV0 hV1 hV2 hTight hMem
    with ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hLo, hHi, hBnd60, hMod⟩
  exact ⟨st', stackW', outW, dalekSqInternalSpec (fun i => inW i.val),
    hB, hLog, hPc', hSp', hCal, hMem', hLo, hHi, hBnd60, hMod⟩

/-- Separating conjunction of `n` consecutive 10-word `FieldElement2625` slots at `base`. -/
private def feSlotsSep (base : BitVec 32) : (n : Nat) → (Nat → Nat → BitVec 32) → (Mem 32 → Prop)
  | 0, _ => (CryptoRegionV2.word base 0 (fun _ => 0#32)).asSep
  | n + 1, arr =>
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * n)) 10 (arr n)).asSep ⋆
      feSlotsSep base n arr

private theorem feSlotsSep_congr (base : BitVec 32) : ∀ (n : Nat) (a b : Nat → Nat → BitVec 32),
    (∀ j < n, a j = b j) → feSlotsSep base n a = feSlotsSep base n b
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    dsimp only [feSlotsSep]
    rw [h n (Nat.lt_succ_self n),
        feSlotsSep_congr base n a b (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]

private theorem feSlotsSep_of_word (base : BitVec 32) : ∀ (n : Nat) (w : Nat → BitVec 32),
    40 * n ≤ 2 ^ 32 →
    (CryptoRegionV2.word base (10 * n) w).asSep = feSlotsSep base n (fun k i => w (10 * k + i))
  | 0, w, _ => by
    dsimp only [feSlotsSep]
    exact wordRegionV2_congr base 0 w (fun _ => 0#32) (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1, w, hSz => by
    have h40n : 40 * n ≤ 2 ^ 32 := Nat.le_trans (Nat.mul_le_mul_left 40 (Nat.le_succ n)) hSz
    have h4x : 4 * (10 * n + 10) ≤ 2 ^ 32 := by
      rw [← Nat.mul_succ, ← Nat.mul_assoc]; exact hSz
    rw [Nat.mul_succ 10 n, wordRegionV2_split_at base (10 * n) 10 w h4x,
        feSlotsSep_of_word base n w h40n]
    dsimp only [feSlotsSep]
    rw [← Nat.mul_assoc 4 10 n, Std.ExtHashMap.sep_comm]

private theorem feSlotsSep_to_word (base : BitVec 32) : ∀ (n : Nat) (arr : Nat → Nat → BitVec 32),
    40 * n ≤ 2 ^ 32 → ∃ w : Nat → BitVec 32, feSlotsSep base n arr =
      (CryptoRegionV2.word base (10 * n) w).asSep
  | 0, _, _ => ⟨fun _ => 0#32, rfl⟩
  | n + 1, arr, hSz => by
    have h40n : 40 * n ≤ 2 ^ 32 := Nat.le_trans (Nat.mul_le_mul_left 40 (Nat.le_succ n)) hSz
    have h4x : 4 * (10 * n + 10) ≤ 2 ^ 32 := by
      rw [← Nat.mul_succ, ← Nat.mul_assoc]; exact hSz
    rcases feSlotsSep_to_word base n arr h40n with ⟨w0, hw0⟩
    let w : Nat → BitVec 32 := fun i => if i < 10 * n then w0 i else arr n (i - 10 * n)
    refine ⟨w, ?_⟩
    dsimp only [feSlotsSep]
    rw [hw0, Std.ExtHashMap.sep_comm, show 40 * n = 4 * (10 * n) from Nat.mul_assoc 4 10 n,
        wordRegionV2_merge base (10 * n) 10 w0 (arr n) h4x, ← Nat.mul_succ 10 n]

private theorem feSlotsSep_pull1 (base : BitVec 32) :
    ∀ (n k : Nat), k < n → ∀ (arr : Nat → Nat → BitVec 32),
      ∃ rest : Mem 32 → Prop, ∀ w : Nat → BitVec 32,
        feSlotsSep base n (fun j => if j = k then w else arr j) =
          (CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * k)) 10 w).asSep ⋆ rest
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, arr => by
    by_cases hkn : k = n
    · subst hkn
      refine ⟨feSlotsSep base k arr, fun w => ?_⟩
      dsimp only [feSlotsSep]; simp only [↓reduceIte]
      rw [feSlotsSep_congr base k (fun j => if j = k then w else arr j) arr
            (fun j hj => by rw [ite_eq_right (Nat.ne_of_lt hj)])]
    · rcases feSlotsSep_pull1 base n k (nat_lt_of_lt_succ_ne hk hkn) arr with ⟨rest0, hrest0⟩
      refine ⟨(CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * n)) 10 (arr n)).asSep ⋆ rest0,
        fun w => ?_⟩
      dsimp only [feSlotsSep]
      rw [ite_eq_right (Ne.symm hkn), hrest0 w]; ac_rfl

private theorem feSlotsSep_pull2 (base : BitVec 32) :
    ∀ (n k1 k2 : Nat), k1 < n → k2 < n → k1 ≠ k2 → ∀ (arr : Nat → Nat → BitVec 32),
      ∃ rest : Mem 32 → Prop, ∀ w1 : Nat → BitVec 32,
        feSlotsSep base n (fun j => if j = k1 then w1 else arr j) =
          (CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * k1)) 10 w1).asSep ⋆
          (CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * k2)) 10 (arr k2)).asSep ⋆ rest
  | 0, _, _, hk1, _, _, _ => absurd hk1 (Nat.not_lt_zero _)
  | n + 1, k1, k2, hk1, hk2, hne, arr => by
    by_cases h1 : k1 = n
    · subst h1
      rcases feSlotsSep_pull1 base k1 k2 (nat_lt_of_lt_succ_ne hk2 (Ne.symm hne)) arr with ⟨r2, hr2⟩
      refine ⟨r2, fun w1 => ?_⟩
      dsimp only [feSlotsSep]; simp only [↓reduceIte]
      have hArr : feSlotsSep base k1 (fun j => if j = k1 then w1 else arr j) =
          feSlotsSep base k1 (fun j => if j = k2 then arr k2 else arr j) :=
        feSlotsSep_congr base k1 _ _ (fun j hj => by
          rw [ite_eq_right (Nat.ne_of_lt hj)]
          by_cases hjk : j = k2
          · subst hjk; simp only [↓reduceIte]
          · rw [ite_eq_right hjk])
      rw [hArr, hr2 (arr k2)]; ac_rfl
    · by_cases h2 : k2 = n
      · subst h2
        rcases feSlotsSep_pull1 base k2 k1 (nat_lt_of_lt_succ_ne hk1 h1) arr with ⟨r1, hr1⟩
        refine ⟨r1, fun w1 => ?_⟩
        dsimp only [feSlotsSep]; rw [ite_eq_right (Ne.symm h1), hr1 w1]; ac_rfl
      · rcases feSlotsSep_pull2 base n k1 k2 (nat_lt_of_lt_succ_ne hk1 h1)
          (nat_lt_of_lt_succ_ne hk2 h2) hne arr with ⟨r0, hr0⟩
        refine ⟨(CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * n)) 10 (arr n)).asSep ⋆ r0,
          fun w1 => ?_⟩
        dsimp only [feSlotsSep]; rw [ite_eq_right (Ne.symm h1), hr0 w1]; ac_rfl

private theorem feSlotsSep_pull3 (base : BitVec 32) :
    ∀ (n k1 k2 k3 : Nat), k1 < n → k2 < n → k3 < n → k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
      ∀ (arr : Nat → Nat → BitVec 32),
      ∃ rest : Mem 32 → Prop, ∀ w1 : Nat → BitVec 32,
        feSlotsSep base n (fun j => if j = k1 then w1 else arr j) =
          (CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * k1)) 10 w1).asSep ⋆
          (CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * k2)) 10 (arr k2)).asSep ⋆
          (CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * k3)) 10 (arr k3)).asSep ⋆ rest
  | 0, _, _, _, hk1, _, _, _, _, _, _ => absurd hk1 (Nat.not_lt_zero _)
  | n + 1, k1, k2, k3, hk1, hk2, hk3, h12, h13, h23, arr => by
    by_cases e1 : k1 = n
    · subst e1
      rcases feSlotsSep_pull2 base k1 k2 k3 (nat_lt_of_lt_succ_ne hk2 (Ne.symm h12))
          (nat_lt_of_lt_succ_ne hk3 (Ne.symm h13)) h23 arr with ⟨r, hr⟩
      refine ⟨r, fun w1 => ?_⟩
      dsimp only [feSlotsSep]; simp only [↓reduceIte]
      have hArr : feSlotsSep base k1 (fun j => if j = k1 then w1 else arr j) =
          feSlotsSep base k1 (fun j => if j = k2 then arr k2 else arr j) :=
        feSlotsSep_congr base k1 _ _ (fun j hj => by
          rw [ite_eq_right (Nat.ne_of_lt hj)]
          by_cases hjk : j = k2
          · subst hjk; simp only [↓reduceIte]
          · rw [ite_eq_right hjk])
      rw [hArr, hr (arr k2)]; ac_rfl
    · by_cases e2 : k2 = n
      · subst e2
        rcases feSlotsSep_pull2 base k2 k1 k3 (nat_lt_of_lt_succ_ne hk1 e1)
            (nat_lt_of_lt_succ_ne hk3 (Ne.symm h23)) h13 arr with ⟨r, hr⟩
        refine ⟨r, fun w1 => ?_⟩
        dsimp only [feSlotsSep]; rw [ite_eq_right (Ne.symm e1), hr w1]; ac_rfl
      · by_cases e3 : k3 = n
        · subst e3
          rcases feSlotsSep_pull2 base k3 k1 k2 (nat_lt_of_lt_succ_ne hk1 e1)
              (nat_lt_of_lt_succ_ne hk2 e2) h12 arr with ⟨r, hr⟩
          refine ⟨r, fun w1 => ?_⟩
          dsimp only [feSlotsSep]; rw [ite_eq_right (Ne.symm e1), hr w1]; ac_rfl
        · rcases feSlotsSep_pull3 base n k1 k2 k3 (nat_lt_of_lt_succ_ne hk1 e1)
              (nat_lt_of_lt_succ_ne hk2 e2) (nat_lt_of_lt_succ_ne hk3 e3) h12 h13 h23 arr
            with ⟨r0, hr0⟩
          refine ⟨(CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * n)) 10 (arr n)).asSep ⋆ r0,
            fun w1 => ?_⟩
          dsimp only [feSlotsSep]; rw [ite_eq_right (Ne.symm e1), hr0 w1]; ac_rfl

private theorem bv32_ofNat_dec (m : Nat) :
    BitVec.ofNat 32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 m := by
  rw [BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 32 1 + (-1 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      BitVec.add_zero]

private theorem feSlot_valid {base : BitVec 32} {n k : Nat} {w : Nat → BitVec 32}
    (hAl : base.toNat % 4 = 0) (hFit : base.toNat + 40 * n ≤ 2 ^ 32) (hk : k < n) :
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (40 * k)) 10 w).Valid :=
  word_valid_off hAl hFit
    (by rw [show 40 * k = 4 * (10 * k) from Nat.mul_assoc 4 10 k]; exact Nat.mul_mod_right 4 _)
    (by decide) (by rw [show 4 * 10 = 40 from rfl, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 40 hk)

/-! ## 2. `FieldElement2625::pow2k` (`0x6001_0578`, `k ≥ 2`, Concrete `Boot0Steps`) -/

private theorem boot0_pow2k_bnez_105b6 :
    boot0FetchDecode 0x600105b6#32 = some (2, ⟨.BNE .s1 .x0 (.int64 (-26))⟩) := by decide
private theorem boot0_pow2k_ret_105d0 :
    boot0FetchDecode 0x600105d0#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem pow2k_loop_step (env : MmioEnv 32)
    (loopFrame : Mem 32 → Prop) (spBase pOut : BitVec 32) (rf0 : RegFile 32)
    (k i : Nat) (inW stW curW tmpW : Nat → BitVec 32) (s : MmioState 32)
    (_hKGe : 2 ≤ k) (hKLt : k < 2 ^ 32) (hi : i < k - 1)
    (hSpVal : (CryptoRegionV2.word spBase 104 stW).Valid)
    (hPcs : s.mach.pc = pc64 0x6001059c#32)
    (hSps : s.mach.data.regs.get .sp = spBase + 272#32)
    (hCals : rfCalleeRegs s.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 (k - 1 - i) })
    (hCurT : Fe2625TightBound (fun j => curW j.val))
    (hCurMod : fe2625Val (fun j => curW j.val) % p25519 =
      (fe2625Val (fun j => inW j.val)) ^ (2 ^ (i + 1)) % p25519)
    (hMems : s.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 68 stW).asSep ⋆
      (CryptoRegionV2.word (spBase + 272#32 + 8#32) 10 curW).asSep ⋆
      (CryptoRegionV2.word (spBase + 272#32 + 48#32) 20 tmpW).asSep ⋆ loopFrame) :
    let spF := spBase + 272#32
    ∃ (n : Nat) (s' : MmioState 32) (stW' curW' tmpW' : Nat → BitVec 32),
      Boot0Steps env n s s' ∧ s'.mmioLog = s.mmioLog ∧
      s'.mach.pc = pc64 (if i + 1 < k - 1 then 0x6001059c#32 else 0x600105b8#32) ∧
      s'.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs s'.mach.data.regs =
        { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 (k - 1 - (i + 1)) } ∧
      Fe2625TightBound (fun j => curW' j.val) ∧
      fe2625Val (fun j => curW' j.val) % p25519 =
        (fe2625Val (fun j => inW j.val)) ^ (2 ^ (i + 2)) % p25519 ∧
      (s'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 68 stW').asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 10 curW').asSep ⋆
        (CryptoRegionV2.word (spF + 48#32) 20 tmpW').asSep ⋆ loopFrame) := by
  intro spF
  have hSpAl : spBase.toNat % 4 = 0 := hSpVal.1
  have hSpFit : spBase.toNat + 416 ≤ 2 ^ 32 := hSpVal.2
  have hSt68V : ∀ w, (CryptoRegionV2.word spBase 68 w).Valid := fun _ =>
    ⟨hSpAl, Nat.le_trans (Nat.add_le_add_left (by decide : 4 * 68 ≤ 416) _) hSpFit⟩
  have hCurV : ∀ w, (CryptoRegionV2.word (spF + 8#32) 10 w).Valid := fun _ =>
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have hTmpV : ∀ w, (CryptoRegionV2.word (spF + 48#32) 20 w).Valid := fun _ =>
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have hRedStV : ∀ w, (CryptoRegionV2.word (spBase + 240#32) 8 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hRedSp : (spBase + 240#32) + 32#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  -- 1. tr_pow2k_l1 -> square_internal(spF+48, spF+8)
  rcases symV2_run env 4
      (cs0 := ⟨0x6001059c#32, CryptoRegsV2.ofRegFile s.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_SQ_INTERNAL, s.mach.data.regs.X2, s.mach.data.regs.X2 + 48#32,
       s.mach.data.regs.X2 + 8#32, 0x600105a8#32, rfCalleeRegs s.mach.data.regs, mEmpV2)
      ⟨hPcs, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches s.mach.data.dmem⟩ rfl
    with ⟨_, sa, hBa, hLa, ⟨hPa, hRa, hMa⟩, hEa⟩
  have hDa : sa.mach.data.dmem = s.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2) hEa) hMa)
  have hCala : rfCalleeRegs sa.mach.data.regs = rfCalleeRegs s.mach.data.regs :=
    calleeRegs_rf_eq hRa (congrArg (fun t => t.2.2.2.2.2.1) hEa)
  rcases fe2625_sq_internal_step env sa loopFrame spBase (spF + 48#32) (spF + 8#32) stW tmpW curW
      0x600105a8#32
      (hPa.trans (congrArg pc64 (congrArg Prod.fst hEa)))
      ((hRa .sp).1.trans ((congrArg (fun t => t.2.1) hEa).trans hSps))
      ((hRa .a0).1.trans ((congrArg (fun t => t.2.2.1) hEa).trans
        (by rw [show s.mach.data.regs.X2 = spF from hSps])))
      ((hRa .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hEa).trans
        (by rw [show s.mach.data.regs.X2 = spF from hSps])))
      ((hRa .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hEa)) (by decide)
      (hSt68V stW) (hTmpV tmpW) (hCurV curW) hCurT
      (by rw [hDa]; exact sep_mp (by dsimp only [spF]; ac_rfl) hMems)
    with ⟨sb, stW1, tmp1, L, hBb, hLb, hPb, hSpb, hCalbF, hMb, hLo, hHi, hBnd60, hSqMod⟩
  have hCalb : rfCalleeRegs sb.mach.data.regs = rfCalleeRegs s.mach.data.regs :=
    (calleeRegs_eq_of_forall hCalbF).trans hCala
  -- 2. tr_pow2k_l2 -> fe2625_reduce(spF+8, spF+48) on top 8 words [spBase+240..spF)
  rcases symV2_run env 4
      (cs0 := ⟨0x600105a8#32, CryptoRegsV2.ofRegFile sb.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_REDUCE, sb.mach.data.regs.X2, sb.mach.data.regs.X2 + 8#32,
       sb.mach.data.regs.X2 + 48#32, 0x600105b4#32, rfCalleeRegs sb.mach.data.regs, mEmpV2)
      ⟨hPb, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches sb.mach.data.dmem⟩ rfl
    with ⟨_, sc, hBc, hLc, ⟨hPc, hRc, hMc⟩, hEc⟩
  have hDc : sc.mach.data.dmem = sb.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2) hEc) hMc)
  have hCalc : rfCalleeRegs sc.mach.data.regs = rfCalleeRegs s.mach.data.regs :=
    (calleeRegs_rf_eq hRc (congrArg (fun t => t.2.2.2.2.2.1) hEc)).trans hCalb
  rw [wordRegionV2_split_at spBase 60 8 stW1 (by decide),
      show BitVec.ofNat 32 (4 * 60) = 240#32 from rfl] at hMb
  let fRed : Mem 32 → Prop := (CryptoRegionV2.word spBase 60 stW1).asSep ⋆ loopFrame
  rcases fe2625_reduce_tight env sc fRed (spBase + 240#32) (spF + 8#32) (spF + 48#32) 0x600105b4#32
      (fun j => stW1 (60 + j)) curW tmp1 L
      (hPc.trans (congrArg pc64 (congrArg Prod.fst hEc)))
      ((hRc .sp).1.trans ((congrArg (fun t => t.2.1) hEc).trans (hSpb.trans hRedSp.symm)))
      ((hRc .a0).1.trans ((congrArg (fun t => t.2.2.1) hEc).trans
        (by rw [show sb.mach.data.regs.X2 = spF from hSpb])))
      ((hRc .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hEc).trans
        (by rw [show sb.mach.data.regs.X2 = spF from hSpb])))
      ((hRc .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hEc)) (by decide)
      (hRedStV _) (hCurV curW) (hTmpV tmp1) hLo hHi hBnd60
      (by rw [hDc]; exact sep_mp (by dsimp only [fRed]; ac_rfl) hMb)
    with ⟨sd, stW8', curW', tmpW', hBd, hLd, hPd, hSpd, hCaldF, hMd, hRedMod, hCurT'⟩
  have hCald : rfCalleeRegs sd.mach.data.regs = rfCalleeRegs s.mach.data.regs :=
    (calleeRegs_eq_of_forall hCaldF).trans hCalc
  -- 3. tr_pow2k_dec2 (s1 -= 1) + BNEZ
  rcases symV2_run env 1
      (cs0 := ⟨0x600105b4#32, CryptoRegsV2.ofRegFile sd.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, getCalleeRegs cs.regs, cs.mem))
      (0x600105b6#32, sd.mach.data.regs.X2,
       { rfCalleeRegs sd.mach.data.regs with
           s1 := sd.mach.data.regs.X9 + (-1 : Int64).toBitVec.setWidth 32 }, mEmpV2)
      ⟨hPd, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches sd.mach.data.dmem⟩ rfl
    with ⟨_, se, hBe, hLe, ⟨hPe, hRe, hMe⟩, hEe⟩
  have hDe : se.mach.data.dmem = sd.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2) hEe) hMe)
  have hDec : BitVec.ofNat 32 (k - 1 - i) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (k - 1 - (i + 1)) := by
    rw [nat_sub_eq_succ_t1 hi]; exact bv32_ofNat_dec _
  have hCale : rfCalleeRegs se.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 (k - 1 - (i + 1)) } := by
    have h := calleeRegs_rf_eq hRe (congrArg (fun t => t.2.2.1) hEe); dsimp only at h
    have hs1d : sd.mach.data.regs.X9 = BitVec.ofNat 32 (k - 1 - i) :=
      congrArg CalleeRegs.s1 (hCald.trans hCals)
    rw [hCald, hCals, hs1d, hDec] at h; exact h
  have hPe' : se.mach.pc = pc64 0x600105b6#32 := hPe.trans (congrArg pc64 (congrArg Prod.fst hEe))
  rcases boot0Step_bne env hPe' boot0_pow2k_bnez_105b6 (by decide)
    with ⟨sf, hSf, hLf, hPf, hRf, hDf⟩
  have hBr : (se.mach.data.regs.get .s1 != se.mach.data.regs.get .x0) = decide (i + 1 < k - 1) := by
    rw [show se.mach.data.regs.get .s1 = BitVec.ofNat 32 (k - 1 - (i + 1)) from
          congrArg CalleeRegs.s1 hCale,
        show se.mach.data.regs.get .x0 = 0#32 from rfl]
    by_cases hlt : i + 1 < k - 1
    · rw [decide_eq_true hlt]
      exact bv32_bne_zero_t1 (Nat.sub_pos_of_lt hlt)
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hKLt)
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt), decide_eq_false hlt]; rfl
  rw [hBr] at hPf
  have hPf' : sf.mach.pc = pc64 (if i + 1 < k - 1 then 0x6001059c#32 else 0x600105b8#32) := by
    by_cases hlt : i + 1 < k - 1 <;>
      simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hPf ⊢ <;>
      exact hPf
  let stW' : Nat → BitVec 32 := fun j => if j < 60 then stW1 j else stW8' (j - 60)
  have hMemF : sf.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 68 stW').asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 10 curW').asSep ⋆
      (CryptoRegionV2.word (spF + 48#32) 20 tmpW').asSep ⋆ loopFrame := by
    rw [hDf, hDe, ← wordRegionV2_merge spBase 60 8 stW1 stW8' (by decide),
        show BitVec.ofNat 32 (4 * 60) = 240#32 from rfl]
    exact sep_mp (by dsimp only [fRed]; ac_rfl) hMd
  have hModF : fe2625Val (fun j => curW' j.val) % p25519 =
      (fe2625Val (fun j => inW j.val)) ^ (2 ^ (i + 2)) % p25519 := by
    rw [hRedMod, hSqMod, nat_sq_pow_mod hCurMod,
        show 2 * 2 ^ (i + 1) = 2 ^ (i + 2) by rw [Nat.mul_comm, ← Nat.pow_succ]]
  exact ⟨_, sf, stW', curW', tmpW',
    ((((hBa.trans hBb).trans hBc).trans hBd).trans hBe).trans (boot0Steps_one hSf),
    hLf.trans (hLe.trans (hLd.trans (hLc.trans (hLb.trans hLa)))), hPf',
    by rw [hRf]
       exact (hRe .sp).1.trans ((congrArg (fun t => t.2.1) hEe).trans (hSpd.trans hRedSp)),
    by rw [hRf]; exact hCale, hCurT', hModF, hMemF⟩

/-- **Machine-Code Proof of `FieldElement2625::pow2k` (`0x6001_0578`, `k ≥ 2`) Directly on
`bao1x-boot0.img`:**
Executes `k` iterations of `square_internal` + `fe2625_reduce` followed by aligned `memcpy(40)`
with ZERO MMIO events, restores `sp` and ALL callee-saved registers `s0..s11`, returns to `ra`,
and writes `outW` with `fe2625Val outW % p25519 = (fe2625Val inW) ^ (2 ^ k) % p25519` and
`Fe2625TightBound outW`. -/
public theorem bao1xBoot0_fe2625_pow2k_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32) (k : Nat)
    (stackW outInit inW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_POW2K)
    (hSp : st.mach.data.regs.get .sp = spBase + 416#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 k)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hKGe : 2 ≤ k) (hKLt : k < 2 ^ 32)
    (hSpVal : (CryptoRegionV2.word spBase 104 stackW).Valid)
    (hOutAl : pOut.toNat % 4 = 0) (hOutNoWrap : pOut.toNat + 40 < 2 ^ 32)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hInT : Fe2625TightBound (fun i => inW i.val))
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 104 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    ∃ (n : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 416#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 104 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => inW i.val)) ^ (2 ^ k) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) := by
  let rf0 := st.mach.data.regs
  let spF := spBase + 272#32
  have hSpAl : spBase.toNat % 4 = 0 := hSpVal.1
  have hSpFit : spBase.toNat + 416 ≤ 2 ^ 32 := hSpVal.2
  have hSpAdd : spF + 144#32 = spBase + 416#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSpFVal : ∀ w, (CryptoRegionV2.word spF 36 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hSt68V : ∀ w, (CryptoRegionV2.word spBase 68 w).Valid := fun _ =>
    ⟨hSpAl, Nat.le_trans (Nat.add_le_add_left (by decide : 4 * 68 ≤ 416) _) hSpFit⟩
  have hCurV : ∀ w, (CryptoRegionV2.word (spF + 8#32) 10 w).Valid := fun _ =>
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have hTmpV : ∀ w, (CryptoRegionV2.word (spF + 48#32) 20 w).Valid := fun _ =>
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have hSaveV : ∀ w, (CryptoRegionV2.word (spF + 132#32) 3 w).Valid := fun _ =>
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have hRedStV : ∀ w, (CryptoRegionV2.word (spBase + 240#32) 8 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hRedSp : (spBase + 240#32) + 32#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  rw [wordRegionV2_split_at spBase 68 36 stackW (by decide),
      show BitVec.ofNat 32 (4 * 68) = 272#32 from rfl] at hMem
  let fW0 : Nat → BitVec 32 := fun i => stackW (68 + i)
  let rest0 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 68 stackW).asSep ⋆
    (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame
  have hM0 : (CryptoMemV2.mk (.word spF 36 fW0) .empty .empty .empty .empty .empty).Matches
      rest0 st.mach.data.dmem :=
    cryptoMemV2_mk1_matches (hSpFVal fW0) (sep_mp (by dsimp only [rest0, spF, fW0]; ac_rfl) hMem)
  -- 1. tr_pow2k_p1 -> square_internal(spF+48, pIn)
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 144#32), (.a0, .val pOut), (.a1, .val pIn),
     (.a2, .val (BitVec.ofNat 32 k)), (.ra, .val ra)]
  have hAg0 : r0.agrees ⟨.word spF 36 fW0, .empty, .empty, .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp.trans hSpAdd.symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hA1, trivial⟩
    · exact ⟨Reg.noConfusion, hA2, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let sumP1 (cs : CryptoSymStateV2) :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
     (cs.regs.get .ra).eval, getCalleeRegs cs.regs, getMem1Ok cs.mem,
     wordAtIdx 33 cs.mem.r0, wordAtIdx 34 cs.mem.r0, wordAtIdx 35 cs.mem.r0)
  rcases symV2_run env 9
      (cs0 := ⟨PC_FE2625_POW2K, r0, ⟨.word spF 36 fW0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      sumP1
      (PC_FE2625_SQ_INTERNAL, spF + 0#32, spF + 48#32, pIn, 0x6001058e#32,
       { rfCalleeRegs rf0 with s0 := 0#32 + pOut, s1 := 0#32 + BitVec.ofNat 32 k },
       ⟨some (spF, 36), true, true, true, true, true⟩, rf0.X9, rf0.X8, ra)
      ⟨hPc, hAg0, hM0⟩ rfl
    with ⟨cs1, st1, hB1, hL1, ⟨hP1, hR1, hM1⟩, hE1⟩
  rcases mem1_unpack (congrArg (fun t => t.2.2.2.2.2.2.1) hE1) with ⟨fW1, hfW1⟩
  have h1S1 : fW1 33 = rf0.X9 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.1) hE1; dsimp only [sumP1] at h
    rw [hfW1] at h; exact h
  have h1S0 : fW1 34 = rf0.X8 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hE1; dsimp only [sumP1] at h
    rw [hfW1] at h; exact h
  have h1RaS : fW1 35 = ra := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.2) hE1; dsimp only [sumP1] at h
    rw [hfW1] at h; exact h
  have h1Cal : rfCalleeRegs st1.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 k } := by
    have h := calleeRegs_rf_eq hR1 (congrArg (fun t => t.2.2.2.2.2.1) hE1)
    dsimp only at h; rw [BitVec.zero_add, BitVec.zero_add] at h; exact h
  -- Split 36w spF into: 2w pad + 10w cur + 20w tmp + 1w pad + 3w save [132..144)
  have hm1Sep := (cryptoMemV2_mk1_unmatch (mem_matches_cast hfW1 hM1)).2
  rw [wordRegionV2_split_at spF 2 34 fW1 (by decide),
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      wordRegionV2_split_at (spF + 8#32) 10 24 (fun j => fW1 (2 + j)) (by decide),
      show (spF + 8#32) + BitVec.ofNat 32 (4 * 10) = spF + 48#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_split_at (spF + 48#32) 20 4 (fun j => fW1 (2 + (10 + j))) (by decide),
      show (spF + 48#32) + BitVec.ofNat 32 (4 * 20) = spF + 128#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_split_at (spF + 128#32) 1 3 (fun j => fW1 (2 + (10 + (20 + j)))) (by decide),
      show (spF + 128#32) + BitVec.ofNat 32 (4 * 1) = spF + 132#32 by
        rw [BitVec.add_assoc]; rfl] at hm1Sep
  let cur0 : Nat → BitVec 32 := fun j => fW1 (2 + j)
  let tmp0 : Nat → BitVec 32 := fun j => fW1 (2 + (10 + j))
  let pad1 : Nat → BitVec 32 := fun j => fW1 (2 + (10 + (20 + j)))
  let saveW : Nat → BitVec 32 := fun j => fW1 (2 + (10 + (20 + (1 + j))))
  let padFrame : Mem 32 → Prop :=
    (CryptoRegionV2.word spF 2 fW1).asSep ⋆ (CryptoRegionV2.word (spF + 128#32) 1 pad1).asSep ⋆
    (CryptoRegionV2.word (spF + 132#32) 3 saveW).asSep ⋆
    (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ frame
  let fSq1 : Mem 32 → Prop := (CryptoRegionV2.word (spF + 8#32) 10 cur0).asSep ⋆ padFrame
  rcases fe2625_sq_internal_step env st1 fSq1 spBase (spF + 48#32) pIn stackW tmp0 inW 0x6001058e#32
      (hP1.trans (congrArg pc64 (congrArg Prod.fst hE1)))
      (((hR1 .sp).1.trans (congrArg (fun t => t.2.1) hE1)).trans (BitVec.add_zero spF))
      ((hR1 .a0).1.trans (congrArg (fun t => t.2.2.1) hE1))
      ((hR1 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE1))
      ((hR1 .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hE1)) (by decide)
      (hSt68V stackW) (hTmpV tmp0) hInVal hInT
      (sep_mp (by dsimp only [rest0, fSq1, padFrame, cur0, tmp0, pad1, saveW]; ac_rfl) hm1Sep)
    with ⟨st2, stW2, tmp1, L1, hB2, hL2, h2Pc, h2Sp, h2CalF, hM2, hLo1, hHi1, hBnd60, hSq1Mod⟩
  have h2Cal : rfCalleeRegs st2.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 k } :=
    (calleeRegs_eq_of_forall h2CalF).trans h1Cal
  -- 2. tr_pow2k_p2 -> fe2625_reduce(spF+8, spF+48) -> cur1 = x^2
  rcases symV2_run env 4
      (cs0 := ⟨0x6001058e#32, CryptoRegsV2.ofRegFile st2.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_REDUCE, st2.mach.data.regs.X2, st2.mach.data.regs.X2 + 8#32,
       st2.mach.data.regs.X2 + 48#32, 0x6001059a#32, rfCalleeRegs st2.mach.data.regs, mEmpV2)
      ⟨h2Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st2.mach.data.dmem⟩ rfl
    with ⟨_, st3, hB3, hL3, ⟨hP3, hR3, hM3⟩, hE3⟩
  have hD3 : st3.mach.data.dmem = st2.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2) hE3) hM3)
  have h3Cal : rfCalleeRegs st3.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 k } :=
    (calleeRegs_rf_eq hR3 (congrArg (fun t => t.2.2.2.2.2.1) hE3)).trans h2Cal
  rw [wordRegionV2_split_at spBase 60 8 stW2 (by decide),
      show BitVec.ofNat 32 (4 * 60) = 240#32 from rfl] at hM2
  let fRed1 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 60 stW2).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ padFrame
  rcases fe2625_reduce_tight env st3 fRed1 (spBase + 240#32) (spF + 8#32) (spF + 48#32)
      0x6001059a#32 (fun j => stW2 (60 + j)) cur0 tmp1 L1
      (hP3.trans (congrArg pc64 (congrArg Prod.fst hE3)))
      ((hR3 .sp).1.trans ((congrArg (fun t => t.2.1) hE3).trans (h2Sp.trans hRedSp.symm)))
      ((hR3 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE3).trans
        (by rw [show st2.mach.data.regs.X2 = spF from h2Sp])))
      ((hR3 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE3).trans
        (by rw [show st2.mach.data.regs.X2 = spF from h2Sp])))
      ((hR3 .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hE3)) (by decide)
      (hRedStV _) (hCurV cur0) (hTmpV tmp1) hLo1 hHi1 hBnd60
      (by rw [hD3]; exact sep_mp (by dsimp only [fSq1, fRed1]; ac_rfl) hM2)
    with ⟨st4, stW8', cur1, tmp2, hB4, hL4, h4Pc, h4Sp, h4CalF, hM4, hRed1Mod, hCur1T⟩
  have h4Cal : rfCalleeRegs st4.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 k } :=
    (calleeRegs_eq_of_forall h4CalF).trans h3Cal
  -- 3. tr_pow2k_dec1 (s1 = k - 1) + (k - 1)-iteration squaring loop
  rcases symV2_run env 1
      (cs0 := ⟨0x6001059a#32, CryptoRegsV2.ofRegFile st4.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, getCalleeRegs cs.regs, cs.mem))
      (0x6001059c#32, st4.mach.data.regs.X2,
       { rfCalleeRegs st4.mach.data.regs with
           s1 := st4.mach.data.regs.X9 + (-1 : Int64).toBitVec.setWidth 32 }, mEmpV2)
      ⟨h4Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st4.mach.data.dmem⟩ rfl
    with ⟨_, st5, hB5, hL5, ⟨hP5, hR5, hM5⟩, hE5⟩
  have hD5 : st5.mach.data.dmem = st4.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2) hE5) hM5)
  have hkGe1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hKGe
  have hkSubPos : 0 < k - 1 := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hKGe)
  have hDec0 : BitVec.ofNat 32 k + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (k - 1) := by
    rw [← Nat.sub_add_cancel hkGe1]; exact bv32_ofNat_dec _
  have h5Cal : rfCalleeRegs st5.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 (k - 1) } := by
    have h := calleeRegs_rf_eq hR5 (congrArg (fun t => t.2.2.1) hE5); dsimp only at h
    rw [h4Cal, show st4.mach.data.regs.X9 = BitVec.ofNat 32 k from congrArg CalleeRegs.s1 h4Cal,
        hDec0] at h; exact h
  let loopFrame : Mem 32 → Prop := (CryptoRegionV2.word pIn 10 inW).asSep ⋆ padFrame
  let Inv : Nat → MmioState 32 → Prop := fun i s =>
    i ≤ k - 1 ∧ s.mach.pc = pc64 (if i < k - 1 then 0x6001059c#32 else 0x600105b8#32) ∧
    s.mach.data.regs.get .sp = spF ∧
    rfCalleeRegs s.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 (k - 1 - i) } ∧
    ∃ stW curW tmpW : Nat → BitVec 32,
      Fe2625TightBound (fun j => curW j.val) ∧
      fe2625Val (fun j => curW j.val) % p25519 =
        (fe2625Val (fun j => inW j.val)) ^ (2 ^ (i + 1)) % p25519 ∧
      (s.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 68 stW).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 10 curW).asSep ⋆
        (CryptoRegionV2.word (spF + 48#32) 20 tmpW).asSep ⋆ loopFrame)
  let stW4 : Nat → BitVec 32 := fun j => if j < 60 then stW2 j else stW8' (j - 60)
  have hInv0 : Inv 0 st5 := by
    refine ⟨Nat.zero_le _, by rw [ite_eq_left hkSubPos]
                              exact hP5.trans (congrArg pc64 (congrArg Prod.fst hE5)),
      (hR5 .sp).1.trans ((congrArg (fun t => t.2.1) hE5).trans (h4Sp.trans hRedSp)),
      by rw [Nat.sub_zero]; exact h5Cal, stW4, cur1, tmp2, hCur1T,
      by rw [hRed1Mod, hSq1Mod, show (2 : Nat) ^ (0 + 1) = 2 from rfl, Nat.pow_two], ?_⟩
    rw [hD5, ← wordRegionV2_merge spBase 60 8 stW2 stW8' (by decide),
        show BitVec.ofNat 32 (4 * 60) = 240#32 from rfl]
    exact sep_mp (by dsimp only [fRed1, loopFrame]; ac_rfl) hM4
  have hStep : ∀ i s, Inv i s → i < k - 1 →
      ∃ n s', Boot0Steps env n s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hPcs, hSps, hCals, stW, curW, tmpW, hCT, hCM, hMs⟩ hi
    rw [ite_eq_left hi] at hPcs
    rcases pow2k_loop_step env loopFrame spBase pOut rf0 k i inW stW curW tmpW s hKGe hKLt hi
        ⟨hSpAl, hSpFit⟩ hPcs hSps hCals hCT hCM hMs
      with ⟨n, s', stW', curW', tmpW', hB, hL, hP', hSp', hC', hCT', hCM', hM'⟩
    exact ⟨n, s', hB, hL, hi, hP', hSp', hC', stW', curW', tmpW', hCT', hCM', hM'⟩
  rcases boot0Steps_loop_bdd (k - 1) Inv hStep (k - 1) 0 st5
      (by rw [Nat.zero_add]; exact Nat.le_refl _) hInv0
    with ⟨nL, st6, hBL, hLL, _, h6Pc, h6Sp, h6Cal, stW6, curF, tmpF, hCurFT, hCurFMod, hM6⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self] at h6Pc h6Cal
  rw [Nat.zero_add, Nat.sub_add_cancel hkGe1] at hCurFMod
  -- 4. tr_pow2k_cp -> memcpy(pOut, spF+8, 40) on top 4 words [spBase+256..spF)
  rcases symV2_run env 5
      (cs0 := ⟨0x600105b8#32, CryptoRegsV2.ofRegFile st6.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_MEMCPY, st6.mach.data.regs.X2, 0#32 + st6.mach.data.regs.X8,
       st6.mach.data.regs.X2 + 8#32, 40#32, 0x600105c8#32, rfCalleeRegs st6.mach.data.regs, mEmpV2)
      ⟨h6Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st6.mach.data.dmem⟩ rfl
    with ⟨_, st7, hB7, hL7, ⟨hP7, hR7, hM7⟩, hE7⟩
  have hD7 : st7.mach.data.dmem = st6.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE7) hM7)
  have h7Cal : rfCalleeRegs st7.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 0 } :=
    (calleeRegs_rf_eq hR7 (congrArg (fun t => t.2.2.2.2.2.2.1) hE7)).trans h6Cal
  have hMcSp : (spBase + 256#32) + 16#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have h256V : (CryptoRegionV2.word (spBase + 256#32) 4 stW6).Valid :=
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have h256Lt : (spBase + 256#32).toNat + 16 < 2 ^ 32 := by
    rw [bv32_add_ofNat_toNat_t1 hSpFit (by decide : 256 < 416), Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 256 + 16 < 416) _) hSpFit
  have hCurLt : (spF + 8#32).toNat + 40 < 2 ^ 32 := by
    dsimp only [spF]; rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      bv32_add_ofNat_toNat_t1 hSpFit (by decide : 272 + 8 < 416), Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 272 + 8 + 40 < 416) _) hSpFit
  rw [wordRegionV2_split_at spBase 64 4 stW6 (by decide),
      show BitVec.ofNat 32 (4 * 64) = 256#32 from rfl] at hM6
  let fCp : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 64 stW6).asSep ⋆ (CryptoRegionV2.word (spF + 48#32) 20 tmpF).asSep ⋆
    (CryptoRegionV2.word pIn 10 inW).asSep ⋆ (CryptoRegionV2.word spF 2 fW1).asSep ⋆
    (CryptoRegionV2.word (spF + 128#32) 1 pad1).asSep ⋆
    (CryptoRegionV2.word (spF + 132#32) 3 saveW).asSep ⋆ frame
  rcases bao1xBoot0_memcpy_aligned_correct env st7 fCp (spBase + 256#32) pOut (spF + 8#32)
      0x600105c8#32 10 (fun j => stW6 (64 + j)) outInit curF
      (hP7.trans (congrArg pc64 (congrArg Prod.fst hE7)))
      ((hR7 .sp).1.trans ((congrArg (fun t => t.2.1) hE7).trans (h6Sp.trans hMcSp.symm)))
      ((hR7 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE7).trans
        (by rw [show st6.mach.data.regs.X8 = pOut from congrArg CalleeRegs.s0 h6Cal]
            exact BitVec.zero_add _)))
      ((hR7 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE7).trans
        (by rw [show st6.mach.data.regs.X2 = spF from h6Sp])))
      ((hR7 .a2).1.trans (congrArg (fun t => t.2.2.2.2.1) hE7))
      ((hR7 .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE7)) (by decide) (by decide)
      h256V.1 h256Lt hOutAl hOutNoWrap (hCurV curF).1 hCurLt
      (by rw [hD7]; exact sep_mp (by dsimp only [loopFrame, padFrame, fCp]; ac_rfl) hM6)
    with ⟨n8, st8, stW4', hB8, hL8, h8Pc, _, h8Sp, h8CalF, hM8⟩
  have h8Cal : rfCalleeRegs st8.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := BitVec.ofNat 32 0 } :=
    (calleeRegs_eq_of_forall h8CalF).trans h7Cal
  -- 5. tr_pow2k_epil + ret -> restores ra, s0, s1, sp = spBase + 416
  let m8 : CryptoMemV2 := ⟨.word (spF + 132#32) 3 saveW, .empty, .empty, .empty, .empty, .empty⟩
  let fEpil : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 64 stW6).asSep ⋆
    (CryptoRegionV2.word (spBase + 256#32) 4 stW4').asSep ⋆
    (CryptoRegionV2.word spF 2 fW1).asSep ⋆ (CryptoRegionV2.word (spF + 8#32) 10 curF).asSep ⋆
    (CryptoRegionV2.word (spF + 48#32) 20 tmpF).asSep ⋆
    (CryptoRegionV2.word (spF + 128#32) 1 pad1).asSep ⋆
    (CryptoRegionV2.word pOut 10 curF).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame
  have hM8' : m8.Matches fEpil st8.mach.data.dmem :=
    cryptoMemV2_mk1_matches (hSaveV saveW) (sep_mp (by dsimp only [fCp, fEpil]; ac_rfl) hM8)
  let r8 := mkCryptoRegsV2 st8.mach.data.regs
    [(.sp, .ptr 0 (spF + 132#32) ((-132 : Int64).toBitVec.setWidth 32))]
  have hAg8 : r8.agrees m8 st8.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl
    refine ⟨Reg.noConfusion, ?_, rfl⟩
    have hBack : (spF + 132#32) + (-132 : Int64).toBitVec.setWidth 32 = spF := by
      rw [BitVec.add_assoc spF 132#32,
          show (132#32 : BitVec 32) + (-132 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
    exact (h8Sp.trans hMcSp).trans hBack.symm
  rcases symV2_run env 4 (cs0 := ⟨0x600105c8#32, r8, m8⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .ra).eval,
        getCalleeRegs cs.regs, cs.mem))
      (0x600105d0#32, (spF + 132#32) + 12#32, saveW 2,
       { rfCalleeRegs st8.mach.data.regs with s0 := saveW 1, s1 := saveW 0 }, m8)
      ⟨h8Pc, hAg8, hM8'⟩ rfl
    with ⟨_, st9, hB9, hL9, ⟨hP9, hR9, hM9⟩, hE9⟩
  have h9Cal : rfCalleeRegs st9.mach.data.regs = rfCalleeRegs rf0 := by
    have h := calleeRegs_rf_eq hR9 (congrArg (fun t => t.2.2.2.1) hE9); dsimp only at h
    rw [h8Cal, show saveW 1 = rf0.X8 from h1S0, show saveW 0 = rf0.X9 from h1S1] at h; exact h
  have h9Sp : st9.mach.data.regs.get .sp = spBase + 416#32 := by
    rw [(hR9 .sp).1.trans (congrArg (fun t => t.2.1) hE9)]; dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rcases boot0Step_ret env
      (hP9.trans (congrArg pc64 (congrArg Prod.fst hE9)))
      ((hR9 .ra).1.trans ((congrArg (fun t => t.2.2.1) hE9).trans h1RaS)) hRaAl
      boot0_pow2k_ret_105d0
    with ⟨st10, hRet, hL10, h10Pc, h10R, h10D⟩
  -- Reassemble 104-word stack [spBase..spBase+416)
  let st68F : Nat → BitVec 32 := fun j => if j < 64 then stW6 j else stW4' (j - 64)
  let fr12 : Nat → BitVec 32 := fun j => if j < 2 then fW1 j else curF (j - 2)
  let fr32 : Nat → BitVec 32 := fun j => if j < 12 then fr12 j else tmpF (j - 12)
  let fr33 : Nat → BitVec 32 := fun j => if j < 32 then fr32 j else pad1 (j - 32)
  let fr36 : Nat → BitVec 32 := fun j => if j < 33 then fr33 j else saveW (j - 33)
  let stackW' : Nat → BitVec 32 := fun j => if j < 68 then st68F j else fr36 (j - 68)
  have hFinalMem : st10.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 104 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 10 curF).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame := by
    have hm9 := (cryptoMemV2_mk1_unmatch
      (mem_matches_cast (congrArg (fun t => t.2.2.2.2) hE9) hM9)).2
    rw [h10D]
    have hM68 := wordRegionV2_merge spBase 64 4 stW6 stW4' (by decide)
    have hM12 := wordRegionV2_merge spF 2 10 fW1 curF (by decide)
    have hM32 := wordRegionV2_merge spF 12 20 fr12 tmpF (by decide)
    have hM33 := wordRegionV2_merge spF 32 1 fr32 pad1 (by decide)
    have hM36 := wordRegionV2_merge spF 33 3 fr33 saveW (by decide)
    have hM104 := wordRegionV2_merge spBase 68 36 st68F fr36 (by decide)
    rw [show BitVec.ofNat 32 (4 * 64) = 256#32 from rfl] at hM68
    rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl] at hM12
    rw [show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl] at hM32
    rw [show BitVec.ofNat 32 (4 * 32) = 128#32 from rfl] at hM33
    rw [show BitVec.ofNat 32 (4 * 33) = 132#32 from rfl] at hM36
    rw [show BitVec.ofNat 32 (4 * 68) = 272#32 from rfl] at hM104
    rw [← hM104, ← hM68, ← hM36, ← hM33, ← hM32, ← hM12]
    exact sep_mp (by dsimp only [fEpil]; ac_rfl) hm9
  exact ⟨_, st10, stackW', curF,
    (((((((hB1.trans hB2).trans hB3).trans hB4).trans hB5).trans hBL).trans hB7).trans hB8).trans
      (hB9.trans (boot0Steps_one hRet)),
    hL10.trans (hL9.trans (hL8.trans (hL7.trans (hLL.trans (hL5.trans (hL4.trans (hL3.trans
      (hL2.trans hL1)))))))),
    h10Pc, by rw [h10R]; exact h9Sp,
    fun r hr => by rw [h10R]; exact calleeRegs_to_forall h9Cal r hr,
    hFinalMem, hCurFMod, hCurFT⟩

/-! ## 3. `FieldElement2625::pow22501` (`0x6001_03ee`, `(x^(2^250 - 1), x^11) mod p25519`) -/

private theorem boot0_pow22501_ret_10576 :
    boot0FetchDecode 0x60010576#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem p2501_slot_valid {spBase : BitVec 32} {k : Nat} {w : Nat → BitVec 32}
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 1712 ≤ 2 ^ 32) (hk : k < 18) :
    (CryptoRegionV2.word (spBase + 896#32 + BitVec.ofNat 32 (40 * k)) 10 w).Valid := by
  have hSpF : (spBase + 896#32).toNat = spBase.toNat + 896 :=
    bv32_add_ofNat_toNat_t1 hSpFit (by decide : 896 < 1712)
  exact feSlot_valid (by rw [hSpF, Nat.add_mod, hSpAl])
    (by rw [hSpF, Nat.add_assoc]
        exact Nat.le_trans (Nat.add_le_add_left (by decide : 896 + 40 * 18 ≤ 1712) _) hSpFit) hk

/-- Generic `square_internal` + `fe2625_reduce` step on 2 distinct slots of `feSlotsSep spF 18`. -/
private theorem p2501_sq_red (env : MmioEnv 32) (nSq nRed : Nat)
    (pc0 pcMid pcEnd : BitVec 32) (hMidAl : pcMid.toNat % 2 = 0) (hEndAl : pcEnd.toNat % 2 = 0)
    (spBase : BitVec 32) (kOut kIn : Nat) (hkOut : kOut < 18) (hkIn : kIn < 18)
    (hNe : kOut ≠ kIn) (st : MmioState 32) (extFrame : Mem 32 → Prop)
    (stW tmpW : Nat → BitVec 32) (arr : Nat → Nat → BitVec 32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 1712 ≤ 2 ^ 32)
    (hPc : st.mach.pc = pc64 pc0) (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hInT : Fe2625TightBound (fun i => arr kIn i.val))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW).asSep ⋆
      feSlotsSep (spBase + 896#32) 18 arr ⋆
      (CryptoRegionV2.word (spBase + 896#32 + 720#32) 20 tmpW).asSep ⋆ extFrame)
    (hRunSq : ∀ (rf : RegFile 32),
      (cryptoSymRunV2 nSq ⟨pc0, CryptoRegsV2.ofRegFile rf, mEmpV2⟩).map
        (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval,
          (cs.regs.get .a1).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem)) =
      some (PC_FE2625_SQ_INTERNAL, rf.X2, rf.X2 + 720#32,
        (if kIn = 0 then 0#32 + rf.X2 else rf.X2 + BitVec.ofNat 32 (40 * kIn)),
        pcMid, rfCalleeRegs rf, mEmpV2))
    (hRunRed : ∀ (rf : RegFile 32),
      (cryptoSymRunV2 nRed ⟨pcMid, CryptoRegsV2.ofRegFile rf, mEmpV2⟩).map
        (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval,
          (cs.regs.get .a1).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem)) =
      some (PC_FE2625_REDUCE, rf.X2,
        (if kOut = 0 then 0#32 + rf.X2 else rf.X2 + BitVec.ofNat 32 (40 * kOut)),
        rf.X2 + 720#32, pcEnd, rfCalleeRegs rf, mEmpV2)) :
    let spF := spBase + 896#32
    ∃ (n : Nat) (st' : MmioState 32) (stW' tmpW' outW : Nat → BitVec 32),
      Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pcEnd ∧
      st'.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      Fe2625TightBound (fun i => outW i.val) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => arr kIn i.val) * fe2625Val (fun i => arr kIn i.val)) % p25519 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stW').asSep ⋆
        feSlotsSep spF 18 (fun j => if j = kOut then outW else arr j) ⋆
        (CryptoRegionV2.word (spF + 720#32) 20 tmpW').asSep ⋆ extFrame) := by
  intro spF
  have hTmpV : ∀ w, (CryptoRegionV2.word (spF + 720#32) 20 w).Valid := fun _ =>
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have hSqStV : ∀ w, (CryptoRegionV2.word (spBase + 624#32) 68 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hRedStV : ∀ w, (CryptoRegionV2.word (spBase + 864#32) 8 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hSqSp : (spBase + 624#32) + 272#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hRedSp : (spBase + 864#32) + 32#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSlotAddr : ∀ k, (if k = 0 then 0#32 + spF else spF + BitVec.ofNat 32 (40 * k)) =
      spF + BitVec.ofNat 32 (40 * k) := fun k => by
    by_cases h0 : k = 0
    · subst h0; simp only [↓reduceIte, Nat.mul_zero]
      rw [BitVec.zero_add]; exact (BitVec.add_zero _).symm
    · rw [ite_eq_right h0]
  rcases feSlotsSep_pull2 spF 18 kOut kIn hkOut hkIn hNe arr with ⟨slotRest, hPull⟩
  have hArrEq : arr = (fun j => if j = kOut then arr kOut else arr j) := by
    funext j; by_cases h : j = kOut <;> simp only [h, ↓reduceIte]
  rw [hArrEq, hPull (arr kOut)] at hMem
  -- 1. trSq -> square_internal
  rcases symV2_run env nSq
      (cs0 := ⟨pc0, CryptoRegsV2.ofRegFile st.mach.data.regs, mEmpV2⟩) _ _
      ⟨hPc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st.mach.data.dmem⟩
      (hRunSq st.mach.data.regs)
    with ⟨_, st1, hB1, hL1, ⟨hP1, hR1, hM1⟩, hE1⟩
  have hD1 : st1.mach.data.dmem = st.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2) hE1) hM1)
  have h1Cal : rfCalleeRegs st1.mach.data.regs = rfCalleeRegs st.mach.data.regs :=
    calleeRegs_rf_eq hR1 (congrArg (fun t => t.2.2.2.2.2.1) hE1)
  rw [wordRegionV2_split_at spBase 156 68 stW (by decide),
      show BitVec.ofNat 32 (4 * 156) = 624#32 from rfl] at hMem
  let fSq : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 156 stW).asSep ⋆
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 (40 * kOut)) 10 (arr kOut)).asSep ⋆
    slotRest ⋆ extFrame
  rcases fe2625_sq_internal_step env st1 fSq (spBase + 624#32) (spF + 720#32)
      (spF + BitVec.ofNat 32 (40 * kIn)) (fun j => stW (156 + j)) tmpW (arr kIn) pcMid
      (hP1.trans (congrArg pc64 (congrArg Prod.fst hE1)))
      ((hR1 .sp).1.trans ((congrArg (fun t => t.2.1) hE1).trans (hSp.trans hSqSp.symm)))
      ((hR1 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE1).trans
        (by rw [show st.mach.data.regs.X2 = spF from hSp])))
      ((hR1 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE1).trans
        (by rw [show st.mach.data.regs.X2 = spF from hSp, hSlotAddr])))
      ((hR1 .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hE1)) hMidAl
      (hSqStV _) (hTmpV tmpW) (p2501_slot_valid hSpAl hSpFit hkIn) hInT
      (by rw [hD1]; exact sep_mp (by dsimp only [fSq, spF]; ac_rfl) hMem)
    with ⟨st2, stW68', tmp1, L, hB2, hL2, h2Pc, h2Sp, h2CalF, hM2, hLo, hHi, hBnd60, hSqMod⟩
  have h2Cal : rfCalleeRegs st2.mach.data.regs = rfCalleeRegs st.mach.data.regs :=
    (calleeRegs_eq_of_forall h2CalF).trans h1Cal
  -- 2. trRed -> fe2625_reduce
  rcases symV2_run env nRed
      (cs0 := ⟨pcMid, CryptoRegsV2.ofRegFile st2.mach.data.regs, mEmpV2⟩) _ _
      ⟨h2Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st2.mach.data.dmem⟩
      (hRunRed st2.mach.data.regs)
    with ⟨_, st3, hB3, hL3, ⟨hP3, hR3, hM3⟩, hE3⟩
  have hD3 : st3.mach.data.dmem = st2.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2) hE3) hM3)
  have h3Cal : rfCalleeRegs st3.mach.data.regs = rfCalleeRegs st.mach.data.regs :=
    (calleeRegs_rf_eq hR3 (congrArg (fun t => t.2.2.2.2.2.1) hE3)).trans h2Cal
  rw [wordRegionV2_split_at (spBase + 624#32) 60 8 stW68' (by decide),
      show (spBase + 624#32) + BitVec.ofNat 32 (4 * 60) = spBase + 864#32 by
        rw [BitVec.add_assoc]; rfl] at hM2
  let fRed : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 156 stW).asSep ⋆
    (CryptoRegionV2.word (spBase + 624#32) 60 stW68').asSep ⋆
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 (40 * kIn)) 10 (arr kIn)).asSep ⋆
    slotRest ⋆ extFrame
  rcases fe2625_reduce_tight env st3 fRed (spBase + 864#32) (spF + BitVec.ofNat 32 (40 * kOut))
      (spF + 720#32) pcEnd (fun j => stW68' (60 + j)) (arr kOut) tmp1 L
      (hP3.trans (congrArg pc64 (congrArg Prod.fst hE3)))
      ((hR3 .sp).1.trans ((congrArg (fun t => t.2.1) hE3).trans
        ((h2Sp.trans hSqSp).trans hRedSp.symm)))
      ((hR3 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE3).trans
        (by rw [show st2.mach.data.regs.X2 = spF from h2Sp.trans hSqSp, hSlotAddr])))
      ((hR3 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE3).trans
        (by rw [show st2.mach.data.regs.X2 = spF from h2Sp.trans hSqSp])))
      ((hR3 .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hE3)) hEndAl
      (hRedStV _) (p2501_slot_valid hSpAl hSpFit hkOut) (hTmpV tmp1) hLo hHi hBnd60
      (by rw [hD3]; exact sep_mp (by dsimp only [fSq, fRed, spF]; ac_rfl) hM2)
    with ⟨st4, stW8', outW, tmpW', hB4, hL4, h4Pc, h4Sp, h4CalF, hM4, hRedMod, hOutT⟩
  let stW68F : Nat → BitVec 32 := fun j => if j < 60 then stW68' j else stW8' (j - 60)
  let stW' : Nat → BitVec 32 := fun j => if j < 156 then stW j else stW68F (j - 156)
  have hM68 := wordRegionV2_merge (spBase + 624#32) 60 8 stW68' stW8' (by decide)
  rw [show (spBase + 624#32) + BitVec.ofNat 32 (4 * 60) = spBase + 864#32 by
        rw [BitVec.add_assoc]; rfl] at hM68
  have hM224 := wordRegionV2_merge spBase 156 68 stW stW68F (by decide)
  rw [show BitVec.ofNat 32 (4 * 156) = 624#32 from rfl] at hM224
  exact ⟨_, st4, stW', tmpW', outW, ((hB1.trans hB2).trans hB3).trans hB4,
    hL4.trans (hL3.trans (hL2.trans hL1)), h4Pc, h4Sp.trans hRedSp,
    (calleeRegs_eq_of_forall h4CalF).trans h3Cal, hOutT, hRedMod.trans hSqMod,
    by rw [hPull outW, ← hM224, ← hM68]; exact sep_mp (by dsimp only [fRed, spF]; ac_rfl) hM4⟩

/-- Generic `fe2625_mul` step on 3 pairwise-distinct slots of `feSlotsSep spF 18`. -/
private theorem p2501_mul (env : MmioEnv 32) (nMul : Nat)
    (pc0 pcEnd : BitVec 32) (hEndAl : pcEnd.toNat % 2 = 0)
    (spBase : BitVec 32) (kOut kA kB : Nat)
    (hkOut : kOut < 18) (hkA : kA < 18) (hkB : kB < 18)
    (h12 : kOut ≠ kA) (h13 : kOut ≠ kB) (h23 : kA ≠ kB)
    (st : MmioState 32) (extFrame : Mem 32 → Prop)
    (stW : Nat → BitVec 32) (arr : Nat → Nat → BitVec 32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 1712 ≤ 2 ^ 32)
    (hPc : st.mach.pc = pc64 pc0) (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hAT : Fe2625TightBound (fun i => arr kA i.val))
    (hBT : Fe2625TightBound (fun i => arr kB i.val))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW).asSep ⋆ feSlotsSep (spBase + 896#32) 18 arr ⋆ extFrame)
    (hRun : ∀ (rf : RegFile 32),
      (cryptoSymRunV2 nMul ⟨pc0, CryptoRegsV2.ofRegFile rf, mEmpV2⟩).map
        (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval,
          (cs.regs.get .a1).eval, (cs.regs.get .a2).eval, (cs.regs.get .ra).eval,
          getCalleeRegs cs.regs, cs.mem)) =
      some (PC_FE2625_MUL, rf.X2, rf.X2 + BitVec.ofNat 32 (40 * kOut),
        (if kA = 0 then 0#32 + rf.X2 else rf.X2 + BitVec.ofNat 32 (40 * kA)),
        rf.X2 + BitVec.ofNat 32 (40 * kB), pcEnd, rfCalleeRegs rf, mEmpV2)) :
    let spF := spBase + 896#32
    ∃ (n : Nat) (st' : MmioState 32) (stW' outW : Nat → BitVec 32),
      Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pcEnd ∧
      st'.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      Fe2625TightBound (fun i => outW i.val) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => arr kA i.val) * fe2625Val (fun i => arr kB i.val)) % p25519 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stW').asSep ⋆
        feSlotsSep spF 18 (fun j => if j = kOut then outW else arr j) ⋆ extFrame) := by
  intro spF
  have hSlotA : (if kA = 0 then 0#32 + spF else spF + BitVec.ofNat 32 (40 * kA)) =
      spF + BitVec.ofNat 32 (40 * kA) := by
    by_cases h0 : kA = 0
    · subst h0; simp only [↓reduceIte, Nat.mul_zero]
      rw [BitVec.zero_add]; exact (BitVec.add_zero _).symm
    · rw [ite_eq_right h0]
  rcases feSlotsSep_pull3 spF 18 kOut kA kB hkOut hkA hkB h12 h13 h23 arr with ⟨slotRest, hPull⟩
  have hArrEq : arr = (fun j => if j = kOut then arr kOut else arr j) := by
    funext j; by_cases h : j = kOut <;> simp only [h, ↓reduceIte]
  rw [hArrEq, hPull (arr kOut)] at hMem
  rcases symV2_run env nMul
      (cs0 := ⟨pc0, CryptoRegsV2.ofRegFile st.mach.data.regs, mEmpV2⟩) _ _
      ⟨hPc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st.mach.data.dmem⟩
      (hRun st.mach.data.regs)
    with ⟨_, st1, hB1, hL1, ⟨hP1, hR1, hM1⟩, hE1⟩
  have hD1 : st1.mach.data.dmem = st.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE1) hM1)
  have h1Cal : rfCalleeRegs st1.mach.data.regs = rfCalleeRegs st.mach.data.regs :=
    calleeRegs_rf_eq hR1 (congrArg (fun t => t.2.2.2.2.2.2.1) hE1)
  let fM : Mem 32 → Prop := slotRest ⋆ extFrame
  have hSt224 : (CryptoRegionV2.word spBase 224 stW).Valid :=
    ⟨hSpAl, Nat.le_trans (Nat.add_le_add_left (by decide : 4 * 224 ≤ 1712) _) hSpFit⟩
  rcases fe2625_mul_tight env st1 fM spBase (spF + BitVec.ofNat 32 (40 * kOut))
      (spF + BitVec.ofNat 32 (40 * kA)) (spF + BitVec.ofNat 32 (40 * kB))
      stW (arr kOut) (arr kA) (arr kB) pcEnd
      (hP1.trans (congrArg pc64 (congrArg Prod.fst hE1)))
      ((hR1 .sp).1.trans ((congrArg (fun t => t.2.1) hE1).trans hSp))
      ((hR1 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE1).trans
        (by rw [show st.mach.data.regs.X2 = spF from hSp])))
      ((hR1 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE1).trans
        (by rw [show st.mach.data.regs.X2 = spF from hSp, hSlotA])))
      ((hR1 .a2).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE1).trans
        (by rw [show st.mach.data.regs.X2 = spF from hSp])))
      ((hR1 .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE1)) hEndAl
      hSt224 (p2501_slot_valid hSpAl hSpFit hkOut) (p2501_slot_valid hSpAl hSpFit hkA)
      (p2501_slot_valid hSpAl hSpFit hkB) hAT hBT
      (by rw [hD1]; exact sep_mp (by dsimp only [fM, spF]; ac_rfl) hMem)
    with ⟨st2, stW', outW, hB2, hL2, h2Pc, h2Sp, h2CalF, hM2, hMod, hOutT⟩
  exact ⟨_, st2, stW', outW, hB1.trans hB2, hL2.trans hL1, h2Pc, h2Sp,
    (calleeRegs_eq_of_forall h2CalF).trans h1Cal, hOutT, hMod,
    by rw [hPull outW]; exact sep_mp (by dsimp only [fM, spF]; ac_rfl) hM2⟩

/-- Generic `fe2625_pow2k` step on 2 distinct slots of `feSlotsSep spF 18`. -/
private theorem p2501_pow2k (env : MmioEnv 32) (nP2k : Nat)
    (pc0 pcEnd : BitVec 32) (hEndAl : pcEnd.toNat % 2 = 0)
    (spBase : BitVec 32) (kOut kIn kPow : Nat)
    (hkOut : kOut < 18) (hkIn : kIn < 18) (hNe : kOut ≠ kIn)
    (hKGe : 2 ≤ kPow) (hKLt : kPow < 2 ^ 32)
    (st : MmioState 32) (extFrame : Mem 32 → Prop)
    (stW : Nat → BitVec 32) (arr : Nat → Nat → BitVec 32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 1712 ≤ 2 ^ 32)
    (hPc : st.mach.pc = pc64 pc0) (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hInT : Fe2625TightBound (fun i => arr kIn i.val))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW).asSep ⋆ feSlotsSep (spBase + 896#32) 18 arr ⋆ extFrame)
    (hRun : ∀ (rf : RegFile 32),
      (cryptoSymRunV2 nP2k ⟨pc0, CryptoRegsV2.ofRegFile rf, mEmpV2⟩).map
        (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval,
          (cs.regs.get .a1).eval, (cs.regs.get .a2).eval, (cs.regs.get .ra).eval,
          getCalleeRegs cs.regs, cs.mem)) =
      some (PC_FE2625_POW2K, rf.X2, rf.X2 + BitVec.ofNat 32 (40 * kOut),
        rf.X2 + BitVec.ofNat 32 (40 * kIn), BitVec.ofNat 32 kPow, pcEnd, rfCalleeRegs rf, mEmpV2)) :
    let spF := spBase + 896#32
    ∃ (n : Nat) (st' : MmioState 32) (stW' outW : Nat → BitVec 32),
      Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pcEnd ∧
      st'.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      Fe2625TightBound (fun i => outW i.val) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => arr kIn i.val)) ^ (2 ^ kPow) % p25519 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stW').asSep ⋆
        feSlotsSep spF 18 (fun j => if j = kOut then outW else arr j) ⋆ extFrame) := by
  intro spF
  have hP2kSp : (spBase + 480#32) + 416#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hP2kStV : ∀ w, (CryptoRegionV2.word (spBase + 480#32) 104 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hOutV := p2501_slot_valid (w := arr kOut) hSpAl hSpFit hkOut
  have hOutLt : (spF + BitVec.ofNat 32 (40 * kOut)).toNat + 40 < 2 ^ 32 := by
    have h40k : 896 + 40 * kOut + 40 < 1712 := by
      have h1 : 40 * kOut + 40 ≤ 40 * 18 := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 40 hkOut
      rw [Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 896) (by decide)
    have h896k : 896 + 40 * kOut < 1712 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 40)) (Nat.le_of_lt h40k)
    dsimp only [spF]; rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      bv32_add_ofNat_toNat_t1 hSpFit h896k, Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h40k spBase.toNat) hSpFit
  have hInV := p2501_slot_valid (w := arr kIn) hSpAl hSpFit hkIn
  rcases feSlotsSep_pull2 spF 18 kOut kIn hkOut hkIn hNe arr with ⟨slotRest, hPull⟩
  have hArrEq : arr = (fun j => if j = kOut then arr kOut else arr j) := by
    funext j; by_cases h : j = kOut <;> simp only [h, ↓reduceIte]
  rw [hArrEq, hPull (arr kOut)] at hMem
  rcases symV2_run env nP2k
      (cs0 := ⟨pc0, CryptoRegsV2.ofRegFile st.mach.data.regs, mEmpV2⟩) _ _
      ⟨hPc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st.mach.data.dmem⟩
      (hRun st.mach.data.regs)
    with ⟨_, st1, hB1, hL1, ⟨hP1, hR1, hM1⟩, hE1⟩
  have hD1 : st1.mach.data.dmem = st.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE1) hM1)
  have h1Cal : rfCalleeRegs st1.mach.data.regs = rfCalleeRegs st.mach.data.regs :=
    calleeRegs_rf_eq hR1 (congrArg (fun t => t.2.2.2.2.2.2.1) hE1)
  rw [wordRegionV2_split_at spBase 120 104 stW (by decide),
      show BitVec.ofNat 32 (4 * 120) = 480#32 from rfl] at hMem
  let fP : Mem 32 → Prop := (CryptoRegionV2.word spBase 120 stW).asSep ⋆ slotRest ⋆ extFrame
  rcases bao1xBoot0_fe2625_pow2k_correct env st1 fP (spBase + 480#32)
      (spF + BitVec.ofNat 32 (40 * kOut)) (spF + BitVec.ofNat 32 (40 * kIn)) pcEnd kPow
      (fun j => stW (120 + j)) (arr kOut) (arr kIn)
      (hP1.trans (congrArg pc64 (congrArg Prod.fst hE1)))
      ((hR1 .sp).1.trans ((congrArg (fun t => t.2.1) hE1).trans (hSp.trans hP2kSp.symm)))
      ((hR1 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE1).trans
        (by rw [show st.mach.data.regs.X2 = spF from hSp])))
      ((hR1 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE1).trans
        (by rw [show st.mach.data.regs.X2 = spF from hSp])))
      ((hR1 .a2).1.trans (congrArg (fun t => t.2.2.2.2.1) hE1))
      ((hR1 .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE1)) hEndAl hKGe hKLt
      (hP2kStV _) hOutV.1 hOutLt hInV hInT
      (by rw [hD1]; exact sep_mp (by dsimp only [fP, spF]; ac_rfl) hMem)
    with ⟨n2, st2, stW104', outW, hB2, hL2, h2Pc, h2Sp, h2CalF, hM2, hMod, hOutT⟩
  let stW' : Nat → BitVec 32 := fun j => if j < 120 then stW j else stW104' (j - 120)
  have hM224 := wordRegionV2_merge spBase 120 104 stW stW104' (by decide)
  rw [show BitVec.ofNat 32 (4 * 120) = 480#32 from rfl] at hM224
  exact ⟨_, st2, stW', outW, hB1.trans hB2, hL2.trans hL1, h2Pc, h2Sp.trans hP2kSp,
    (calleeRegs_eq_of_forall h2CalF).trans h1Cal, hOutT, hMod,
    by rw [hPull outW, ← hM224]; exact sep_mp (by dsimp only [fP, spF]; ac_rfl) hM2⟩

/-- Combined `pow2k(kTmp, kSrc, kPow)` + `mul(kOut, kTmp, kMul)` addition-chain pair. -/
private theorem p2501_pow2k_mul (env : MmioEnv 32)
    (pc0 pcMid pcEnd : BitVec 32) (hMidAl : pcMid.toNat % 2 = 0) (hEndAl : pcEnd.toNat % 2 = 0)
    (spBase : BitVec 32) (x a b c : Nat) (hAbc : a + b = c)
    (kTmp kSrc kOut kMul : Nat)
    (hkTmp : kTmp < 18) (hkSrc : kSrc < 18) (hkOut : kOut < 18) (hkMul : kMul < 18)
    (hNe1 : kTmp ≠ kSrc) (hNe2 : kOut ≠ kTmp) (hNe3 : kOut ≠ kMul) (hNe4 : kTmp ≠ kMul)
    (hBGe : 2 ≤ b) (hBLt : b < 2 ^ 32)
    (st : MmioState 32) (extFrame : Mem 32 → Prop)
    (stW : Nat → BitVec 32) (arr : Nat → Nat → BitVec 32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 1712 ≤ 2 ^ 32)
    (hPc : st.mach.pc = pc64 pc0) (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hSrcT : Fe2625TightBound (fun i => arr kSrc i.val))
    (hSrcM : fe2625Val (fun i => arr kSrc i.val) % p25519 = x ^ (2 ^ a - 1) % p25519)
    (hMulT : Fe2625TightBound (fun i => arr kMul i.val))
    (hMulM : fe2625Val (fun i => arr kMul i.val) % p25519 = x ^ (2 ^ b - 1) % p25519)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW).asSep ⋆ feSlotsSep (spBase + 896#32) 18 arr ⋆ extFrame)
    (hRun1 : ∀ (rf : RegFile 32),
      (cryptoSymRunV2 5 ⟨pc0, CryptoRegsV2.ofRegFile rf, mEmpV2⟩).map
        (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval,
          (cs.regs.get .a1).eval, (cs.regs.get .a2).eval, (cs.regs.get .ra).eval,
          getCalleeRegs cs.regs, cs.mem)) =
      some (PC_FE2625_POW2K, rf.X2, rf.X2 + BitVec.ofNat 32 (40 * kTmp),
        rf.X2 + BitVec.ofNat 32 (40 * kSrc), BitVec.ofNat 32 b, pcMid, rfCalleeRegs rf, mEmpV2))
    (hRun2 : ∀ (rf : RegFile 32),
      (cryptoSymRunV2 5 ⟨pcMid, CryptoRegsV2.ofRegFile rf, mEmpV2⟩).map
        (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval,
          (cs.regs.get .a1).eval, (cs.regs.get .a2).eval, (cs.regs.get .ra).eval,
          getCalleeRegs cs.regs, cs.mem)) =
      some (PC_FE2625_MUL, rf.X2, rf.X2 + BitVec.ofNat 32 (40 * kOut),
        (if kTmp = 0 then 0#32 + rf.X2 else rf.X2 + BitVec.ofNat 32 (40 * kTmp)),
        rf.X2 + BitVec.ofNat 32 (40 * kMul), pcEnd, rfCalleeRegs rf, mEmpV2)) :
    let spF := spBase + 896#32
    ∃ (n : Nat) (st' : MmioState 32) (stW' : Nat → BitVec 32) (arr' : Nat → Nat → BitVec 32),
      Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pcEnd ∧
      st'.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (∀ j, j ≠ kTmp → j ≠ kOut → arr' j = arr j) ∧
      Fe2625TightBound (fun i => arr' kOut i.val) ∧
      fe2625Val (fun i => arr' kOut i.val) % p25519 = x ^ (2 ^ c - 1) % p25519 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stW').asSep ⋆ feSlotsSep spF 18 arr' ⋆ extFrame) := by
  rcases p2501_pow2k env 5 pc0 pcMid hMidAl spBase kTmp kSrc b hkTmp hkSrc hNe1 hBGe hBLt
      st extFrame stW arr hSpAl hSpFit hPc hSp hSrcT hMem hRun1
    with ⟨_, s1, sw1, wTmp, b1, l1, p1, sp1, c1, tTmp, mTmp, hm1⟩
  let a1 : Nat → Nat → BitVec 32 := fun j => if j = kTmp then wTmp else arr j
  have hMTmp : fe2625Val (fun i => a1 kTmp i.val) % p25519 =
      x ^ ((2 ^ a - 1) * 2 ^ b) % p25519 := by
    dsimp only [a1]; rw [ite_eq_left rfl, mTmp, nat_pow2k_pow_mod (k := b) hSrcM]
  have ha1Mul : a1 kMul = arr kMul := by dsimp only [a1]; rw [ite_eq_right (Ne.symm hNe4)]
  rcases p2501_mul env 5 pcMid pcEnd hEndAl spBase kOut kTmp kMul hkOut hkTmp hkMul
      hNe2 hNe3 hNe4 s1 extFrame sw1 a1 hSpAl hSpFit p1 sp1
      (by dsimp only [a1]; rw [ite_eq_left rfl]; exact tTmp)
      (by rw [ha1Mul]; exact hMulT) hm1 hRun2
    with ⟨_, s2, sw2, wOut, b2, l2, p2, sp2, c2, tOut, mOut, hm2⟩
  let a2 : Nat → Nat → BitVec 32 := fun j => if j = kOut then wOut else a1 j
  refine ⟨_, s2, sw2, a2, b1.trans b2, l2.trans l1, p2, sp2, c2.trans c1,
    fun j h1 h2 => by dsimp only [a2, a1]; rw [ite_eq_right h2, ite_eq_right h1],
    by dsimp only [a2]; rw [ite_eq_left rfl]; exact tOut, ?_, hm2⟩
  dsimp only [a2]; rw [ite_eq_left rfl, mOut, ha1Mul, nat_mul_pow_mod hMTmp hMulM,
    nat_exp_step a b c hAbc]

/-- Phase 1 of `pow22501` (`0x600103ee → 0x6001048a`, steps 0..10): computes `x^2..x^31` into
frame slots `0..5, 17` (`slot[3] = x^11`, `slot[5] = x^(2^5 - 1)`). -/
private theorem pow22501_phase1 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32) (stackW inW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_POW22501)
    (hSp : st.mach.data.regs.get .sp = spBase + 1712#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpVal : (CryptoRegionV2.word spBase 428 stackW).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hInT : Fe2625TightBound (fun i => inW i.val))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 428 stackW).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) :
    let spF := spBase + 896#32
    let rf0 := st.mach.data.regs
    let x := fe2625Val (fun i => inW i.val)
    ∃ (n : Nat) (st11 : MmioState 32) (stW tmpW saveW : Nat → BitVec 32)
      (arr : Nat → Nat → BitVec 32),
      Boot0Steps env n st st11 ∧ st11.mmioLog = st.mmioLog ∧ st11.mach.pc = pc64 0x6001048a#32 ∧
      st11.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st11.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } ∧
      saveW 1 = rf0.X9 ∧ saveW 2 = rf0.X8 ∧ saveW 3 = ra ∧
      Fe2625TightBound (fun i => arr 3 i.val) ∧
      fe2625Val (fun i => arr 3 i.val) % p25519 = x ^ 11 % p25519 ∧
      Fe2625TightBound (fun i => arr 5 i.val) ∧
      fe2625Val (fun i => arr 5 i.val) % p25519 = x ^ (2 ^ 5 - 1) % p25519 ∧
      (st11.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stW).asSep ⋆ feSlotsSep spF 18 arr ⋆
        (CryptoRegionV2.word (spF + 720#32) 20 tmpW).asSep ⋆
        (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) := by
  intro spF rf0 x
  have hSpAl : spBase.toNat % 4 = 0 := hSpVal.1
  have hSpFit : spBase.toNat + 1712 ≤ 2 ^ 32 := hSpVal.2
  have hSpAdd : spF + 816#32 = spBase + 1712#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSpFVal : ∀ w, (CryptoRegionV2.word spF 204 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hTmpV : ∀ w, (CryptoRegionV2.word (spF + 720#32) 20 w).Valid := fun _ =>
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have hSqStV : ∀ w, (CryptoRegionV2.word (spBase + 624#32) 68 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hRedStV : ∀ w, (CryptoRegionV2.word (spBase + 864#32) 8 w).Valid := fun _ =>
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have hSqSp : (spBase + 624#32) + 272#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hRedSp : (spBase + 864#32) + 32#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSt224 : ∀ w, (CryptoRegionV2.word spBase 224 w).Valid := fun _ =>
    ⟨hSpAl, Nat.le_trans (Nat.add_le_add_left (by decide : 4 * 224 ≤ 1712) _) hSpFit⟩
  -- 0. tr_pow22501_0 -> sq_internal(spF+720, pIn), then tr_pow22501_1 -> reduce(spF+0, spF+720)
  rw [wordRegionV2_split_at spBase 224 204 stackW (by decide),
      show BitVec.ofNat 32 (4 * 224) = 896#32 from rfl] at hMem
  let fW0 : Nat → BitVec 32 := fun i => stackW (224 + i)
  let rest0 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 224 stackW).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame
  have hM0 : (CryptoMemV2.mk (.word spF 204 fW0) .empty .empty .empty .empty .empty).Matches
      rest0 st.mach.data.dmem :=
    cryptoMemV2_mk1_matches (hSpFVal fW0) (sep_mp (by dsimp only [rest0, spF, fW0]; ac_rfl) hMem)
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 816#32), (.a0, .val pOut), (.a1, .val pIn), (.ra, .val ra)]
  have hAg0 : r0.agrees ⟨.word spF 204 fW0, .empty, .empty, .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp.trans hSpAdd.symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hA1, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let sum0 (cs : CryptoSymStateV2) :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
     (cs.regs.get .ra).eval, getCalleeRegs cs.regs, getMem1Ok cs.mem,
     wordAtIdx 201 cs.mem.r0, wordAtIdx 202 cs.mem.r0, wordAtIdx 203 cs.mem.r0)
  rcases symV2_run env 9
      (cs0 := ⟨PC_FE2625_POW22501, r0,
        ⟨.word spF 204 fW0, .empty, .empty, .empty, .empty, .empty⟩⟩) sum0
      (PC_FE2625_SQ_INTERNAL, spF + 0#32, spF + 720#32, pIn, 0x6001040c#32,
       { rfCalleeRegs rf0 with s0 := 0#32 + pOut, s1 := 0#32 + pIn },
       ⟨some (spF, 204), true, true, true, true, true⟩, rf0.X9, rf0.X8, ra)
      ⟨hPc, hAg0, hM0⟩ rfl
    with ⟨cs1, st1, hB0, hL0, ⟨hP0, hR0, hM1⟩, hE0⟩
  rcases mem1_unpack (congrArg (fun t => t.2.2.2.2.2.2.1) hE0) with ⟨fW1, hfW1⟩
  have h1S1 : fW1 201 = rf0.X9 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.1) hE0; dsimp only [sum0] at h
    rw [hfW1] at h; exact h
  have h1S0 : fW1 202 = rf0.X8 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hE0; dsimp only [sum0] at h
    rw [hfW1] at h; exact h
  have h1RaS : fW1 203 = ra := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.2) hE0; dsimp only [sum0] at h
    rw [hfW1] at h; exact h
  have h1Cal :
      rfCalleeRegs st1.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } := by
    have h := calleeRegs_rf_eq hR0 (congrArg (fun t => t.2.2.2.2.2.1) hE0)
    dsimp only at h; rw [BitVec.zero_add, BitVec.zero_add] at h; exact h
  have hm1Sep := (cryptoMemV2_mk1_unmatch (mem_matches_cast hfW1 hM1)).2
  rw [wordRegionV2_split_at spF 180 24 fW1 (by decide),
      show BitVec.ofNat 32 (4 * 180) = 720#32 from rfl,
      wordRegionV2_split_at (spF + 720#32) 20 4 (fun j => fW1 (180 + j)) (by decide),
      show (spF + 720#32) + BitVec.ofNat 32 (4 * 20) = spF + 800#32 by rw [BitVec.add_assoc]; rfl,
      show (180 : Nat) = 10 * 18 from rfl, feSlotsSep_of_word spF 18 fW1 (by decide)] at hm1Sep
  let arr0 : Nat → Nat → BitVec 32 := fun k i => fW1 (10 * k + i)
  let tmp0 : Nat → BitVec 32 := fun j => fW1 (180 + j)
  let saveW : Nat → BitVec 32 := fun j => fW1 (180 + (20 + j))
  let extF : Mem 32 → Prop :=
    (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆
    (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame
  have hStSplit0 := wordRegionV2_split_at spBase 156 68 stackW (by decide)
  rw [show BitVec.ofNat 32 (4 * 156) = 624#32 from rfl] at hStSplit0
  dsimp only [rest0] at hm1Sep
  rw [hStSplit0, show (10 : Nat) * 18 = 180 from rfl] at hm1Sep
  let fSq0 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 156 stackW).asSep ⋆ feSlotsSep spF 18 arr0 ⋆
    (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆ frame
  rcases fe2625_sq_internal_step env st1 fSq0 (spBase + 624#32) (spF + 720#32) pIn
      (fun j => stackW (156 + j)) tmp0 inW 0x6001040c#32
      (hP0.trans (congrArg pc64 (congrArg Prod.fst hE0)))
      (((hR0 .sp).1.trans (congrArg (fun t => t.2.1) hE0)).trans
        ((BitVec.add_zero spF).trans hSqSp.symm))
      ((hR0 .a0).1.trans (congrArg (fun t => t.2.2.1) hE0))
      ((hR0 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE0))
      ((hR0 .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hE0)) (by decide)
      (hSqStV _) (hTmpV tmp0) hInVal hInT
      (sep_mp (by dsimp only [fSq0, arr0, tmp0, saveW, spF]; ac_rfl) hm1Sep)
    with ⟨st2, stW68_0, tmp1, L0, hB1, hL1, h2Pc, h2Sp, h2CalF, hM2, hLo0, hHi0, hBnd0, hSq0⟩
  have h2Cal : rfCalleeRegs st2.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_eq_of_forall h2CalF).trans h1Cal
  -- Step 1: reduce(spF+0, spF+720) -> arr1[0] = x^2
  rcases symV2_run env 4
      (cs0 := ⟨0x6001040c#32, CryptoRegsV2.ofRegFile st2.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_REDUCE, st2.mach.data.regs.X2, 0#32 + st2.mach.data.regs.X2,
       st2.mach.data.regs.X2 + 720#32, 0x60010418#32, rfCalleeRegs st2.mach.data.regs, mEmpV2)
      ⟨h2Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st2.mach.data.dmem⟩ rfl
    with ⟨_, st3, hB2, hL2, ⟨hP3, hR3, hM3⟩, hE3⟩
  have hD3 : st3.mach.data.dmem = st2.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2) hE3) hM3)
  have h3Cal : rfCalleeRegs st3.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_rf_eq hR3 (congrArg (fun t => t.2.2.2.2.2.1) hE3)).trans h2Cal
  rcases feSlotsSep_pull1 spF 18 0 (by decide) arr0 with ⟨r0Rest, hPull0⟩
  have hArr0Eq : arr0 = (fun j => if j = 0 then arr0 0 else arr0 j) := by
    funext j; by_cases h : j = 0 <;> simp only [h, ↓reduceIte]
  rw [wordRegionV2_split_at (spBase + 624#32) 60 8 stW68_0 (by decide),
      show (spBase + 624#32) + BitVec.ofNat 32 (4 * 60) = spBase + 864#32 by
        rw [BitVec.add_assoc]; rfl] at hM2
  let fRed0 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 156 stackW).asSep ⋆
    (CryptoRegionV2.word (spBase + 624#32) 60 stW68_0).asSep ⋆ r0Rest ⋆ extF
  rcases fe2625_reduce_tight env st3 fRed0 (spBase + 864#32) (spF + BitVec.ofNat 32 (40 * 0))
      (spF + 720#32) 0x60010418#32 (fun j => stW68_0 (60 + j)) (arr0 0) tmp1 L0
      (hP3.trans (congrArg pc64 (congrArg Prod.fst hE3)))
      ((hR3 .sp).1.trans ((congrArg (fun t => t.2.1) hE3).trans
        ((h2Sp.trans hSqSp).trans hRedSp.symm)))
      ((hR3 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE3).trans
        (by rw [show st2.mach.data.regs.X2 = spF from h2Sp.trans hSqSp, BitVec.zero_add]
            exact (BitVec.add_zero _).symm)))
      ((hR3 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE3).trans
        (by rw [show st2.mach.data.regs.X2 = spF from h2Sp.trans hSqSp])))
      ((hR3 .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hE3)) (by decide)
      (hRedStV _) (p2501_slot_valid hSpAl hSpFit (by decide)) (hTmpV tmp1) hLo0 hHi0 hBnd0
      (by rw [hD3]; dsimp only [fSq0] at hM2; rw [hArr0Eq, hPull0 (arr0 0)] at hM2
          exact sep_mp (by dsimp only [fRed0, extF, spF]; ac_rfl) hM2)
    with ⟨st4, stW8_0, w0, tmp2, hB3, hL3, h4Pc, h4Sp, h4CalF, hM4, hRed0, hW0T⟩
  let arr1 : Nat → Nat → BitVec 32 := fun j => if j = 0 then w0 else arr0 j
  let stW68_1 : Nat → BitVec 32 := fun j => if j < 60 then stW68_0 j else stW8_0 (j - 60)
  let stW1 : Nat → BitVec 32 := fun j => if j < 156 then stackW j else stW68_1 (j - 156)
  have hM4' : st4.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW1).asSep ⋆ feSlotsSep spF 18 arr1 ⋆
      (CryptoRegionV2.word (spF + 720#32) 20 tmp2).asSep ⋆ extF := by
    have hM68 := wordRegionV2_merge (spBase + 624#32) 60 8 stW68_0 stW8_0 (by decide)
    rw [show (spBase + 624#32) + BitVec.ofNat 32 (4 * 60) = spBase + 864#32 by
          rw [BitVec.add_assoc]; rfl] at hM68
    have hM224 := wordRegionV2_merge spBase 156 68 stackW stW68_1 (by decide)
    rw [show BitVec.ofNat 32 (4 * 156) = 624#32 from rfl] at hM224
    rw [hPull0 w0, ← hM224, ← hM68]; exact sep_mp (by dsimp only [fRed0, spF]; ac_rfl) hM4
  have h4Cal : rfCalleeRegs st4.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_eq_of_forall h4CalF).trans h3Cal
  have hW0Mod : fe2625Val (fun i => arr1 0 i.val) % p25519 = x ^ 2 % p25519 := by
    dsimp only [arr1]; simp only [↓reduceIte]; rw [hRed0, hSq0, Nat.pow_two]
  -- Steps 2..3: arr2[17] = (arr1[0])^2 = x^4
  rcases p2501_sq_red env 4 4
      0x60010418#32 0x60010424#32 0x60010430#32 (by decide) (by decide)
      spBase 17 0 (by decide) (by decide) (by decide) st4 extF stW1 tmp2 arr1
      hSpAl hSpFit h4Pc (h4Sp.trans hRedSp) hW0T hM4' (fun _ => rfl) (fun _ => rfl)
    with ⟨_, st5, stW2, tmp3, w17, hB23, hL23, h5Pc, h5Sp, h5Cal, hW17T, hW17M, hM5⟩
  let arr2 : Nat → Nat → BitVec 32 := fun j => if j = 17 then w17 else arr1 j
  have hW17Mod : fe2625Val (fun i => arr2 17 i.val) % p25519 = x ^ 4 % p25519 := by
    dsimp only [arr2]; simp only [↓reduceIte]; exact hW17M.trans (nat_sq_pow_mod hW0Mod)
  -- Steps 4..5: arr3[1] = (arr2[17])^2 = x^8
  rcases p2501_sq_red env 4 4
      0x60010430#32 0x6001043c#32 0x60010448#32 (by decide) (by decide)
      spBase 1 17 (by decide) (by decide) (by decide) st5 extF stW2 tmp3 arr2
      hSpAl hSpFit h5Pc h5Sp hW17T hM5 (fun _ => rfl) (fun _ => rfl)
    with ⟨_, st6, stW3, tmp4, w1, hB45, hL45, h6Pc, h6Sp, h6Cal, hW1T, hW1M, hM6⟩
  let arr3 : Nat → Nat → BitVec 32 := fun j => if j = 1 then w1 else arr2 j
  have hW1Mod : fe2625Val (fun i => arr3 1 i.val) % p25519 = x ^ 8 % p25519 := by
    dsimp only [arr3]; simp only [↓reduceIte]; exact hW1M.trans (nat_sq_pow_mod hW17Mod)
  -- Step 6: mul(spF+80, pIn, spF+40) -> arr4[2] = x * x^8 = x^9
  rcases symV2_run env 5
      (cs0 := ⟨0x60010448#32, CryptoRegsV2.ofRegFile st6.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_MUL, st6.mach.data.regs.X2, st6.mach.data.regs.X2 + 80#32,
       0#32 + st6.mach.data.regs.X9, st6.mach.data.regs.X2 + 40#32, 0x60010456#32,
       rfCalleeRegs st6.mach.data.regs, mEmpV2)
      ⟨h6Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st6.mach.data.dmem⟩ rfl
    with ⟨_, st7a, hB6a, hL6a, ⟨hP7a, hR7a, hM7a⟩, hE7a⟩
  have hD7a : st7a.mach.data.dmem = st6.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE7a) hM7a)
  have h6Cal' : rfCalleeRegs st6.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    h6Cal.trans (h5Cal.trans h4Cal)
  rcases feSlotsSep_pull2 spF 18 2 1 (by decide) (by decide) (by decide) arr3 with ⟨r6Rest, hPull6⟩
  have hArr3Eq : arr3 = (fun j => if j = 2 then arr3 2 else arr3 j) := by
    funext j; by_cases h : j = 2 <;> simp only [h, ↓reduceIte]
  let fM6 : Mem 32 → Prop :=
    r6Rest ⋆ (CryptoRegionV2.word (spF + 720#32) 20 tmp4).asSep ⋆
    (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆ frame
  rcases fe2625_mul_tight env st7a fM6 spBase (spF + BitVec.ofNat 32 (40 * 2)) pIn
      (spF + BitVec.ofNat 32 (40 * 1)) stW3 (arr3 2) inW (arr3 1) 0x60010456#32
      (hP7a.trans (congrArg pc64 (congrArg Prod.fst hE7a)))
      ((hR7a .sp).1.trans ((congrArg (fun t => t.2.1) hE7a).trans h6Sp))
      ((hR7a .a0).1.trans ((congrArg (fun t => t.2.2.1) hE7a).trans
        (by rw [show st6.mach.data.regs.X2 = spF from h6Sp])))
      ((hR7a .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE7a).trans
        (by rw [show st6.mach.data.regs.X9 = pIn from congrArg CalleeRegs.s1 h6Cal']
            exact BitVec.zero_add _)))
      ((hR7a .a2).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE7a).trans
        (by rw [show st6.mach.data.regs.X2 = spF from h6Sp])))
      ((hR7a .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE7a)) (by decide)
      (hSt224 _) (p2501_slot_valid hSpAl hSpFit (by decide)) hInVal
      (p2501_slot_valid hSpAl hSpFit (by decide)) hInT hW1T
      (by rw [hD7a]
          have hM6' : st6.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 224 stW3).asSep ⋆
              feSlotsSep spF 18 arr3 ⋆ (CryptoRegionV2.word (spF + 720#32) 20 tmp4).asSep ⋆ extF :=
            hM6
          rw [hArr3Eq, hPull6 (arr3 2)] at hM6'
          exact sep_mp (by dsimp only [extF, fM6, spF]; ac_rfl) hM6')
    with ⟨st7, stW4, w2, hB6b, hL6b, h7Pc, h7Sp, h7CalF, hM7, hW2M, hW2T⟩
  let arr4 : Nat → Nat → BitVec 32 := fun j => if j = 2 then w2 else arr3 j
  have hM7' : st7.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW4).asSep ⋆ feSlotsSep spF 18 arr4 ⋆
      ((CryptoRegionV2.word (spF + 720#32) 20 tmp4).asSep ⋆ extF) := by
    rw [hPull6 w2]; exact sep_mp (by dsimp only [extF, fM6, spF]; ac_rfl) hM7
  have h7Cal : rfCalleeRegs st7.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_eq_of_forall h7CalF).trans
      ((calleeRegs_rf_eq hR7a (congrArg (fun t => t.2.2.2.2.2.2.1) hE7a)).trans h6Cal')
  have hW2Mod : fe2625Val (fun i => arr4 2 i.val) % p25519 = x ^ 9 % p25519 := by
    dsimp only [arr4]; simp only [↓reduceIte]
    exact hW2M.trans (nat_mul_pow_mod (e1 := 1) (by rw [Nat.pow_one]) hW1Mod)
  -- Step 7: arr5[3] = arr4[0] * arr4[2] = x^2 * x^9 = x^11
  rcases p2501_mul env 5 0x60010456#32 0x60010464#32 (by decide)
      spBase 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st7 ((CryptoRegionV2.word (spF + 720#32) 20 tmp4).asSep ⋆ extF) stW4 arr4
      hSpAl hSpFit h7Pc h7Sp hW0T hW2T hM7' (fun _ => rfl)
    with ⟨_, st8, stW5, w3, hB7, hL7, h8Pc, h8Sp, h8Cal, hW3T, hW3M, hM8⟩
  let arr5 : Nat → Nat → BitVec 32 := fun j => if j = 3 then w3 else arr4 j
  have hW3Mod : fe2625Val (fun i => arr5 3 i.val) % p25519 = x ^ 11 % p25519 := by
    dsimp only [arr5]; simp only [↓reduceIte]
    exact hW3M.trans (nat_mul_pow_mod hW0Mod hW2Mod)
  -- Steps 8..9: arr6[4] = (arr5[3])^2 = x^22
  rcases p2501_sq_red env 4 4
      0x60010464#32 0x60010470#32 0x6001047c#32 (by decide) (by decide)
      spBase 4 3 (by decide) (by decide) (by decide) st8 extF stW5 tmp4 arr5
      hSpAl hSpFit h8Pc h8Sp hW3T (sep_mp (by dsimp only [spF]; ac_rfl) hM8)
      (fun _ => rfl) (fun _ => rfl)
    with ⟨_, st10, stW6, tmp5, w4, hB89, hL89, h10Pc, h10Sp, h10Cal, hW4T, hW4M, hM10⟩
  let arr6 : Nat → Nat → BitVec 32 := fun j => if j = 4 then w4 else arr5 j
  have hW4Mod : fe2625Val (fun i => arr6 4 i.val) % p25519 = x ^ 22 % p25519 := by
    dsimp only [arr6]; simp only [↓reduceIte]; exact hW4M.trans (nat_sq_pow_mod hW3Mod)
  -- Step 10: arr7[5] = arr6[2] * arr6[4] = x^9 * x^22 = x^31 = x^(2^5 - 1)
  rcases p2501_mul env 5 0x6001047c#32 0x6001048a#32 (by decide)
      spBase 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st10 ((CryptoRegionV2.word (spF + 720#32) 20 tmp5).asSep ⋆ extF) stW6 arr6
      hSpAl hSpFit h10Pc h10Sp hW2T hW4T (sep_mp (by dsimp only [spF]; ac_rfl) hM10) (fun _ => rfl)
    with ⟨_, st11, stW7, w5, hB10, hL10, h11Pc, h11Sp, h11Cal, hW5T, hW5M, hM11⟩
  let arr7 : Nat → Nat → BitVec 32 := fun j => if j = 5 then w5 else arr6 j
  have hW5Mod : fe2625Val (fun i => arr7 5 i.val) % p25519 = x ^ (2 ^ 5 - 1) % p25519 := by
    dsimp only [arr7]; simp only [↓reduceIte]
    exact hW5M.trans (nat_mul_pow_mod hW2Mod hW4Mod)
  exact ⟨_, st11, stW7, tmp5, saveW, arr7,
    ((((((((hB0.trans hB1).trans hB2).trans hB3).trans hB23).trans hB45).trans hB6a).trans
      hB6b).trans hB7).trans (hB89.trans hB10),
    hL10.trans (hL89.trans (hL7.trans (hL6b.trans (hL6a.trans (hL45.trans (hL23.trans (hL3.trans
      (hL2.trans (hL1.trans hL0))))))))),
    h11Pc, h11Sp, h11Cal.trans (h10Cal.trans (h8Cal.trans h7Cal)),
    h1S1, h1S0, h1RaS, hW3T, hW3Mod, hW5T, hW5Mod, sep_mp (by dsimp only [extF, spF]; ac_rfl) hM11⟩

/-- Phase 2 of `pow22501` (`0x6001048a → 0x60010536`, steps 11..22): executes the 6 `pow2k + mul`
addition-chain pairs (`5, 10, 20, 10, 50, 100`), producing `slot[13] = x^(2^50 - 1)` and
`slot[17] = x^(2^200 - 1)` while preserving `slot[3] = x^11`. -/
private theorem pow22501_phase2 (env : MmioEnv 32)
    (st : MmioState 32) (extFrame : Mem 32 → Prop) (spBase : BitVec 32) (x : Nat)
    (stW : Nat → BitVec 32) (arr : Nat → Nat → BitVec 32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 1712 ≤ 2 ^ 32)
    (hPc : st.mach.pc = pc64 0x6001048a#32) (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hS5T : Fe2625TightBound (fun i => arr 5 i.val))
    (hS5M : fe2625Val (fun i => arr 5 i.val) % p25519 = x ^ (2 ^ 5 - 1) % p25519)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW).asSep ⋆ feSlotsSep (spBase + 896#32) 18 arr ⋆ extFrame) :
    let spF := spBase + 896#32
    ∃ (n : Nat) (st' : MmioState 32) (stW' : Nat → BitVec 32) (arr' : Nat → Nat → BitVec 32),
      Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 0x60010536#32 ∧
      st'.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      arr' 3 = arr 3 ∧
      Fe2625TightBound (fun i => arr' 13 i.val) ∧
      fe2625Val (fun i => arr' 13 i.val) % p25519 = x ^ (2 ^ 50 - 1) % p25519 ∧
      Fe2625TightBound (fun i => arr' 17 i.val) ∧
      fe2625Val (fun i => arr' 17 i.val) % p25519 = x ^ (2 ^ 200 - 1) % p25519 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stW').asSep ⋆ feSlotsSep spF 18 arr' ⋆ extFrame) := by
  -- 11..12: slot[7] = x^(2^10 - 1)
  rcases p2501_pow2k_mul env 0x6001048a#32 0x60010498#32 0x600104a6#32 (by decide) (by decide)
      spBase x 5 5 10 rfl 6 5 7 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st extFrame stW arr hSpAl hSpFit hPc hSp hS5T hS5M hS5T hS5M hMem
      (fun _ => rfl) (fun _ => rfl)
    with ⟨_, s13, sw13, a13, b1, l1, p13, sp13, c13, hEq1, t7, hM7, hm13⟩
  -- 13..14: slot[9] = x^(2^20 - 1)
  rcases p2501_pow2k_mul env 0x600104a6#32 0x600104b4#32 0x600104c2#32 (by decide) (by decide)
      spBase x 10 10 20 rfl 8 7 9 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s13 extFrame sw13 a13 hSpAl hSpFit p13 sp13 t7 hM7 t7 hM7 hm13 (fun _ => rfl) (fun _ => rfl)
    with ⟨_, s15, sw15, a15, b2, l2, p15, sp15, c15, hEq2, t9, hM9, hm15⟩
  -- 15..16: slot[11] = x^(2^40 - 1)
  rcases p2501_pow2k_mul env 0x600104c2#32 0x600104d0#32 0x600104de#32 (by decide) (by decide)
      spBase x 20 20 40 rfl 10 9 11 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s15 extFrame sw15 a15 hSpAl hSpFit p15 sp15 t9 hM9 t9 hM9 hm15 (fun _ => rfl) (fun _ => rfl)
    with ⟨_, s17, sw17, a17, b3, l3, p17, sp17, c17, hEq3, t11, hM11, hm17⟩
  have ha17_7 : a17 7 = a13 7 :=
    (hEq3 7 (by decide) (by decide)).trans (hEq2 7 (by decide) (by decide))
  -- 17..18: slot[13] = x^(2^50 - 1)
  rcases p2501_pow2k_mul env 0x600104de#32 0x600104ec#32 0x600104fa#32 (by decide) (by decide)
      spBase x 40 10 50 rfl 12 11 13 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s17 extFrame sw17 a17 hSpAl hSpFit p17 sp17 t11 hM11
      (by rw [ha17_7]; exact t7) (by rw [ha17_7]; exact hM7) hm17 (fun _ => rfl) (fun _ => rfl)
    with ⟨_, s19, sw19, a19, b4, l4, p19, sp19, c19, hEq4, t13, hM13, hm19⟩
  -- 19..20: slot[15] = x^(2^100 - 1)
  rcases p2501_pow2k_mul env 0x600104fa#32 0x6001050a#32 0x60010518#32 (by decide) (by decide)
      spBase x 50 50 100 rfl 14 13 15 13 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s19 extFrame sw19 a19 hSpAl hSpFit p19 sp19 t13 hM13 t13 hM13 hm19
      (fun _ => rfl) (fun _ => rfl)
    with ⟨_, s21, sw21, a21, b5, l5, p21, sp21, c21, hEq5, t15, hM15, hm21⟩
  -- 21..22: slot[17] = x^(2^200 - 1)
  rcases p2501_pow2k_mul env 0x60010518#32 0x60010528#32 0x60010536#32 (by decide) (by decide)
      spBase x 100 100 200 rfl 16 15 17 15 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s21 extFrame sw21 a21 hSpAl hSpFit p21 sp21 t15 hM15 t15 hM15 hm21
      (fun _ => rfl) (fun _ => rfl)
    with ⟨_, s23, sw23, a23, b6, l6, p23, sp23, c23, hEq6, t17, hM17, hm23⟩
  have h3Eq : a23 3 = arr 3 :=
    (hEq6 3 (by decide) (by decide)).trans ((hEq5 3 (by decide) (by decide)).trans
      ((hEq4 3 (by decide) (by decide)).trans ((hEq3 3 (by decide) (by decide)).trans
        ((hEq2 3 (by decide) (by decide)).trans (hEq1 3 (by decide) (by decide))))))
  have h13Eq : a23 13 = a19 13 :=
    (hEq6 13 (by decide) (by decide)).trans (hEq5 13 (by decide) (by decide))
  exact ⟨_, s23, sw23, a23,
    ((((b1.trans b2).trans b3).trans b4).trans b5).trans b6,
    l6.trans (l5.trans (l4.trans (l3.trans (l2.trans l1)))),
    p23, sp23, c23.trans (c21.trans (c19.trans (c17.trans (c15.trans c13)))),
    h3Eq, by rw [h13Eq]; exact t13, by rw [h13Eq]; exact hM13, t17, hM17, hm23⟩

/-- **Machine-Code Proof of `FieldElement2625::pow22501` (`0x6001_03ee`) Directly on
`bao1x-boot0.img`:**
Executes the full 25-call addition chain (`square_internal`, `fe2625_reduce`, `fe2625_mul`,
`fe2625_pow2k`, `memcpy(40)`) with ZERO MMIO events, restores `sp` and ALL callee-saved registers
`s0..s11`, returns to `ra`, and writes `(out0, out1)` to `[pOut, pOut + 80)` satisfying
`fe2625Val out0 % p25519 = x ^ (2 ^ 250 - 1) % p25519`,
`fe2625Val out1 % p25519 = x ^ 11 % p25519`, and `Fe2625TightBound` on both outputs. -/
public theorem bao1xBoot0_fe2625_pow22501_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW out0Init out1Init inW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_POW22501)
    (hSp : st.mach.data.regs.get .sp = spBase + 1712#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 428 stackW).Valid)
    (hOutAl : pOut.toNat % 4 = 0) (hOutNoWrap : pOut.toNat + 80 < 2 ^ 32)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hInT : Fe2625TightBound (fun i => inW i.val))
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 428 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 out0Init).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 out1Init).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    let x := fe2625Val (fun i => inW i.val)
    ∃ (n : Nat) (st' : MmioState 32) (stackW' out0 out1 : Nat → BitVec 32),
      Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1712#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 428 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 out0).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 out1).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
      fe2625Val (fun i => out0 i.val) % p25519 = x ^ (2 ^ 250 - 1) % p25519 ∧
      fe2625Val (fun i => out1 i.val) % p25519 = x ^ 11 % p25519 ∧
      Fe2625TightBound (fun i => out0 i.val) ∧ Fe2625TightBound (fun i => out1 i.val) := by
  intro x
  let rf0 := st.mach.data.regs
  let spF := spBase + 896#32
  have hSpAl : spBase.toNat % 4 = 0 := hSpVal.1
  have hSpFit : spBase.toNat + 1712 ≤ 2 ^ 32 := hSpVal.2
  let outFrame : Mem 32 → Prop :=
    (CryptoRegionV2.word pOut 10 out0Init).asSep ⋆
    (CryptoRegionV2.word (pOut + 40#32) 10 out1Init).asSep ⋆ frame
  -- Phase 1 (steps 0..10) + Phase 2 (steps 11..22)
  rcases pow22501_phase1 env st outFrame spBase pOut pIn ra stackW inW
      hPc hSp hA0 hA1 hRa hSpVal hInVal hInT (sep_mp (by dsimp only [outFrame]; ac_rfl) hMem)
    with ⟨n1, st11, stW11, tmp11, saveW, arr11, hB1, hL1, h11Pc, h11Sp, h11Cal,
      hSv1, hSv2, hSv3, hS3T, hS3M, hS5T, hS5M, hM11⟩
  let ext2 : Mem 32 → Prop :=
    (CryptoRegionV2.word (spF + 720#32) 20 tmp11).asSep ⋆
    (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆
    (CryptoRegionV2.word pIn 10 inW).asSep ⋆ outFrame
  rcases pow22501_phase2 env st11 ext2 spBase x stW11 arr11 hSpAl hSpFit h11Pc h11Sp hS5T hS5M
      (sep_mp (by dsimp only [ext2, spF]; ac_rfl) hM11)
    with ⟨n2, st23, stW23, arr23, hB2, hL2, h23Pc, h23Sp, h23Cal, hArr3Eq,
      hS13T, hS13M, hS17T, hS17M, hM23⟩
  have h23Cal' :
      rfCalleeRegs st23.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    h23Cal.trans h11Cal
  -- Step 23: pow2k(spF+720, spF+680, 50) -> tmpLo = x^((2^200 - 1) * 2^50)
  rcases symV2_run env 5
      (cs0 := ⟨0x60010536#32, CryptoRegsV2.ofRegFile st23.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_POW2K, st23.mach.data.regs.X2, st23.mach.data.regs.X2 + 720#32,
       st23.mach.data.regs.X2 + 680#32, 50#32, 0x60010546#32,
       rfCalleeRegs st23.mach.data.regs, mEmpV2)
      ⟨h23Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st23.mach.data.dmem⟩ rfl
    with ⟨_, st24a, hB23a, hL23a, ⟨hP24a, hR24a, hM24a⟩, hE24a⟩
  have hD24a : st24a.mach.data.dmem = st23.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE24a) hM24a)
  have h24aCal : rfCalleeRegs st24a.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_rf_eq hR24a (congrArg (fun t => t.2.2.2.2.2.2.1) hE24a)).trans h23Cal'
  have hP2kSp : (spBase + 480#32) + 416#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hP2kStV : (CryptoRegionV2.word (spBase + 480#32) 104 (fun j => stW23 (120 + j))).Valid :=
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have h720V : ∀ w, (CryptoRegionV2.word (spF + 720#32) 10 w).Valid := fun _ =>
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have h720Lt : (spF + 720#32).toNat + 40 < 2 ^ 32 := by
    dsimp only [spF]; rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      bv32_add_ofNat_toNat_t1 hSpFit (by decide : 896 + 720 < 1712), Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 896 + 720 + 40 < 1712) _) hSpFit
  have hS17V := p2501_slot_valid (w := arr23 17) hSpAl hSpFit (by decide : 17 < 18)
  rcases feSlotsSep_pull1 spF 18 17 (by decide) arr23 with ⟨r17Rest, hPull17⟩
  have hArr23Eq : arr23 = (fun j => if j = 17 then arr23 17 else arr23 j) := by
    funext j; by_cases h : j = 17 <;> simp only [h, ↓reduceIte]
  dsimp only [ext2] at hM23
  rw [wordRegionV2_split_at spBase 120 104 stW23 (by decide),
      show BitVec.ofNat 32 (4 * 120) = 480#32 from rfl,
      wordRegionV2_split_at (spF + 720#32) 10 10 tmp11 (by decide),
      show (spF + 720#32) + BitVec.ofNat 32 (4 * 10) = spF + 760#32 by rw [BitVec.add_assoc]; rfl,
      hArr23Eq, hPull17 (arr23 17)] at hM23
  let tmpHi : Nat → BitVec 32 := fun j => tmp11 (10 + j)
  let f23 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 120 stW23).asSep ⋆ r17Rest ⋆
    (CryptoRegionV2.word (spF + 760#32) 10 tmpHi).asSep ⋆
    (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆
    (CryptoRegionV2.word pIn 10 inW).asSep ⋆ outFrame
  rcases bao1xBoot0_fe2625_pow2k_correct env st24a f23 (spBase + 480#32) (spF + 720#32)
      (spF + BitVec.ofNat 32 (40 * 17)) 0x60010546#32 50 (fun j => stW23 (120 + j)) tmp11
      (arr23 17)
      (hP24a.trans (congrArg pc64 (congrArg Prod.fst hE24a)))
      ((hR24a .sp).1.trans ((congrArg (fun t => t.2.1) hE24a).trans (h23Sp.trans hP2kSp.symm)))
      ((hR24a .a0).1.trans ((congrArg (fun t => t.2.2.1) hE24a).trans
        (by rw [show st23.mach.data.regs.X2 = spF from h23Sp])))
      ((hR24a .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE24a).trans
        (by rw [show st23.mach.data.regs.X2 = spF from h23Sp])))
      ((hR24a .a2).1.trans (congrArg (fun t => t.2.2.2.2.1) hE24a))
      ((hR24a .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE24a))
      (by decide) (by decide) (by decide) hP2kStV
      (h720V tmp11).1 h720Lt hS17V hS17T
      (by rw [hD24a]; exact sep_mp (by dsimp only [f23, tmpHi, spF]; ac_rfl) hM23)
    with ⟨_, st24, stW104', w18, hB23b, hL23b, h24Pc, h24Sp, h24CalF, hM24, hW18M, hW18T⟩
  let stW24 : Nat → BitVec 32 := fun j => if j < 120 then stW23 j else stW104' (j - 120)
  have hM24' : st24.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW24).asSep ⋆ feSlotsSep spF 18 arr23 ⋆
      (CryptoRegionV2.word (spF + 720#32) 10 w18).asSep ⋆
      (CryptoRegionV2.word (spF + 760#32) 10 tmpHi).asSep ⋆
      (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ outFrame := by
    have hM224 := wordRegionV2_merge spBase 120 104 stW23 stW104' (by decide)
    rw [show BitVec.ofNat 32 (4 * 120) = 480#32 from rfl] at hM224
    rw [hArr23Eq, hPull17 (arr23 17), ← hM224]
    exact sep_mp (by dsimp only [f23, spF]; ac_rfl) hM24
  have h24Cal : rfCalleeRegs st24.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_eq_of_forall h24CalF).trans h24aCal
  have hW18Mod :
      fe2625Val (fun i => w18 i.val) % p25519 = x ^ ((2 ^ 200 - 1) * 2 ^ 50) % p25519 := by
    rw [hW18M, nat_pow2k_pow_mod (k := 50) hS17M]
  -- Step 24: mul(pOut, spF+720, spF+520) -> out0 = x^(2^250 - 1)
  rcases symV2_run env 5
      (cs0 := ⟨0x60010546#32, CryptoRegsV2.ofRegFile st24.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_MUL, st24.mach.data.regs.X2, 0#32 + st24.mach.data.regs.X8,
       st24.mach.data.regs.X2 + 720#32, st24.mach.data.regs.X2 + 520#32, 0x60010554#32,
       rfCalleeRegs st24.mach.data.regs, mEmpV2)
      ⟨h24Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st24.mach.data.dmem⟩ rfl
    with ⟨_, st25a, hB24a, hL24a, ⟨hP25a, hR25a, hM25a⟩, hE25a⟩
  have hD25a : st25a.mach.data.dmem = st24.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE25a) hM25a)
  have h25aCal : rfCalleeRegs st25a.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_rf_eq hR25a (congrArg (fun t => t.2.2.2.2.2.2.1) hE25a)).trans h24Cal
  rcases feSlotsSep_pull1 spF 18 13 (by decide) arr23 with ⟨r13Rest, hPull13⟩
  have hArr13Eq : arr23 = (fun j => if j = 13 then arr23 13 else arr23 j) := by
    funext j; by_cases h : j = 13 <;> simp only [h, ↓reduceIte]
  rw [hArr13Eq, hPull13 (arr23 13)] at hM24'
  let f24 : Mem 32 → Prop :=
    r13Rest ⋆ (CryptoRegionV2.word (spF + 760#32) 10 tmpHi).asSep ⋆
    (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆
    (CryptoRegionV2.word pIn 10 inW).asSep ⋆
    (CryptoRegionV2.word (pOut + 40#32) 10 out1Init).asSep ⋆ frame
  have hS13V := p2501_slot_valid (w := arr23 13) hSpAl hSpFit (by decide : 13 < 18)
  have hSt224V : (CryptoRegionV2.word spBase 224 stW24).Valid :=
    ⟨hSpAl, Nat.le_trans (Nat.add_le_add_left (by decide : 4 * 224 ≤ 1712) _) hSpFit⟩
  have hOut0V : (CryptoRegionV2.word pOut 10 out0Init).Valid :=
    ⟨hOutAl, Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (by decide : 4 * 10 ≤ 80) _) hOutNoWrap)⟩
  rcases fe2625_mul_tight env st25a f24 spBase pOut (spF + 720#32)
      (spF + BitVec.ofNat 32 (40 * 13)) stW24 out0Init w18 (arr23 13) 0x60010554#32
      (hP25a.trans (congrArg pc64 (congrArg Prod.fst hE25a)))
      ((hR25a .sp).1.trans ((congrArg (fun t => t.2.1) hE25a).trans (h24Sp.trans hP2kSp)))
      ((hR25a .a0).1.trans ((congrArg (fun t => t.2.2.1) hE25a).trans
        (by rw [show st24.mach.data.regs.X8 = pOut from congrArg CalleeRegs.s0 h24Cal]
            exact BitVec.zero_add _)))
      ((hR25a .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE25a).trans
        (by rw [show st24.mach.data.regs.X2 = spF from h24Sp.trans hP2kSp])))
      ((hR25a .a2).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE25a).trans
        (by rw [show st24.mach.data.regs.X2 = spF from h24Sp.trans hP2kSp])))
      ((hR25a .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE25a)) (by decide)
      hSt224V hOut0V (h720V w18) hS13V hW18T hS13T
      (by rw [hD25a]; exact sep_mp (by dsimp only [outFrame, f24, spF]; ac_rfl) hM24')
    with ⟨st25, stW25, out0, hB24b, hL24b, h25Pc, h25Sp, h25CalF, hM25, hOut0M, hOut0T⟩
  have hOut0Mod : fe2625Val (fun i => out0 i.val) % p25519 = x ^ (2 ^ 250 - 1) % p25519 := by
    rw [hOut0M, nat_mul_pow_mod hW18Mod hS13M, nat_exp_step 200 50 250 rfl]
  have h25Cal : rfCalleeRegs st25.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_eq_of_forall h25CalF).trans h25aCal
  -- Step 25: memcpy(pOut+40, spF+120, 40) -> out1 = arr23[3] = x^11
  rcases symV2_run env 5
      (cs0 := ⟨0x60010554#32, CryptoRegsV2.ofRegFile st25.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_MEMCPY, st25.mach.data.regs.X2, st25.mach.data.regs.X8 + 40#32,
       st25.mach.data.regs.X2 + 120#32, 40#32, 0x60010566#32,
       rfCalleeRegs st25.mach.data.regs, mEmpV2)
      ⟨h25Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st25.mach.data.dmem⟩ rfl
    with ⟨_, st26a, hB25a, hL25a, ⟨hP26a, hR26a, hM26a⟩, hE26a⟩
  have hD26a : st26a.mach.data.dmem = st25.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE26a) hM26a)
  have h26aCal : rfCalleeRegs st26a.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_rf_eq hR26a (congrArg (fun t => t.2.2.2.2.2.2.1) hE26a)).trans h25Cal
  have hM25Full : st25.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stW25).asSep ⋆ feSlotsSep spF 18 arr23 ⋆
      (CryptoRegionV2.word (spF + 720#32) 10 w18).asSep ⋆
      (CryptoRegionV2.word (spF + 760#32) 10 tmpHi).asSep ⋆
      (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆
      (CryptoRegionV2.word pOut 10 out0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 out1Init).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame := by
    rw [hArr13Eq, hPull13 (arr23 13)]; exact sep_mp (by dsimp only [f24, spF]; ac_rfl) hM25
  rcases feSlotsSep_pull1 spF 18 3 (by decide) arr23 with ⟨r3Rest, hPull3⟩
  have hArr3Eq2 : arr23 = (fun j => if j = 3 then arr23 3 else arr23 j) := by
    funext j; by_cases h : j = 3 <;> simp only [h, ↓reduceIte]
  rw [wordRegionV2_split_at spBase 220 4 stW25 (by decide),
      show BitVec.ofNat 32 (4 * 220) = 880#32 from rfl, hArr3Eq2, hPull3 (arr23 3)] at hM25Full
  have hMcSp : (spBase + 880#32) + 16#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have h880V : (CryptoRegionV2.word (spBase + 880#32) 4 stW25).Valid :=
    word_valid_off hSpAl hSpFit rfl (by decide) (by decide)
  have h880Lt : (spBase + 880#32).toNat + 16 < 2 ^ 32 := by
    rw [bv32_add_ofNat_toNat_t1 hSpFit (by decide : 880 < 1712), Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 880 + 16 < 1712) _) hSpFit
  have hOut1V : (CryptoRegionV2.word (pOut + 40#32) 10 out1Init).Valid :=
    word_valid_off hOutAl (Nat.le_of_lt hOutNoWrap) rfl (by decide) (by decide)
  have hOut1Lt : (pOut + 40#32).toNat + 40 < 2 ^ 32 := by
    rw [bv32_add_ofNat_toNat_t1 (Nat.le_of_lt hOutNoWrap) (by decide : 40 < 80), Nat.add_assoc]
    exact hOutNoWrap
  have h120V : (CryptoRegionV2.word (spF + 120#32) 10 (arr23 3)).Valid :=
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  have h120Lt : (spF + 120#32).toNat + 40 < 2 ^ 32 := by
    dsimp only [spF]; rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      bv32_add_ofNat_toNat_t1 hSpFit (by decide : 896 + 120 < 1712), Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 896 + 120 + 40 < 1712) _) hSpFit
  let f25 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 220 stW25).asSep ⋆ r3Rest ⋆
    (CryptoRegionV2.word (spF + 720#32) 10 w18).asSep ⋆
    (CryptoRegionV2.word (spF + 760#32) 10 tmpHi).asSep ⋆
    (CryptoRegionV2.word (spF + 800#32) 4 saveW).asSep ⋆
    (CryptoRegionV2.word pOut 10 out0).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame
  rcases bao1xBoot0_memcpy_aligned_correct env st26a f25 (spBase + 880#32) (pOut + 40#32)
      (spF + 120#32) 0x60010566#32 10 (fun j => stW25 (220 + j)) out1Init (arr23 3)
      (hP26a.trans (congrArg pc64 (congrArg Prod.fst hE26a)))
      ((hR26a .sp).1.trans ((congrArg (fun t => t.2.1) hE26a).trans (h25Sp.trans hMcSp.symm)))
      ((hR26a .a0).1.trans ((congrArg (fun t => t.2.2.1) hE26a).trans
        (by rw [show st25.mach.data.regs.X8 = pOut from congrArg CalleeRegs.s0 h25Cal])))
      ((hR26a .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE26a).trans
        (by rw [show st25.mach.data.regs.X2 = spF from h25Sp])))
      ((hR26a .a2).1.trans (congrArg (fun t => t.2.2.2.2.1) hE26a))
      ((hR26a .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE26a)) (by decide) (by decide)
      h880V.1 h880Lt hOut1V.1 hOut1Lt h120V.1 h120Lt
      (by rw [show BitVec.ofNat 32 (40 * 3) = 120#32 from rfl] at hM25Full; rw [hD26a]
          exact sep_mp (by dsimp only [f25, spF]; ac_rfl) hM25Full)
    with ⟨_, st26, stW4', hB25b, hL25b, h26Pc, _, h26Sp, h26CalF, hM26⟩
  have h26Cal : rfCalleeRegs st26.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pOut, s1 := pIn } :=
    (calleeRegs_eq_of_forall h26CalF).trans h26aCal
  -- Step 26: epilogue tr_pow22501_26 + ret
  have hSaveV : (CryptoRegionV2.word (spF + 800#32) 4 saveW).Valid :=
    word_valid_off2 hSpAl hSpFit rfl rfl (by decide) (by decide)
  let m26 : CryptoMemV2 := ⟨.word (spF + 800#32) 4 saveW, .empty, .empty, .empty, .empty, .empty⟩
  let fEpil : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 220 stW25).asSep ⋆
    (CryptoRegionV2.word (spBase + 880#32) 4 stW4').asSep ⋆
    feSlotsSep spF 18 arr23 ⋆
    (CryptoRegionV2.word (spF + 720#32) 10 w18).asSep ⋆
    (CryptoRegionV2.word (spF + 760#32) 10 tmpHi).asSep ⋆
    (CryptoRegionV2.word pOut 10 out0).asSep ⋆
    (CryptoRegionV2.word (pOut + 40#32) 10 (arr23 3)).asSep ⋆
    (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame
  have hM26' : m26.Matches fEpil st26.mach.data.dmem := by
    apply cryptoMemV2_mk1_matches hSaveV
    dsimp only [fEpil]
    rw [hArr3Eq2, hPull3 (arr23 3), show BitVec.ofNat 32 (40 * 3) = 120#32 from rfl]
    exact sep_mp (by dsimp only [f25, spF]; ac_rfl) hM26
  let r26 := mkCryptoRegsV2 st26.mach.data.regs
    [(.sp, .ptr 0 (spF + 800#32) ((-800 : Int64).toBitVec.setWidth 32))]
  have hAg26 : r26.agrees m26 st26.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl
    refine ⟨Reg.noConfusion, ?_, rfl⟩
    have hBack : (spF + 800#32) + (-800 : Int64).toBitVec.setWidth 32 = spF := by
      rw [BitVec.add_assoc spF 800#32,
          show (800#32 : BitVec 32) + (-800 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
    exact (h26Sp.trans hMcSp).trans hBack.symm
  rcases symV2_run env 4 (cs0 := ⟨0x60010566#32, r26, m26⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .ra).eval,
        getCalleeRegs cs.regs, cs.mem))
      (0x60010576#32, (spF + 800#32) + 16#32, saveW 3,
       { rfCalleeRegs st26.mach.data.regs with s0 := saveW 2, s1 := saveW 1 }, m26)
      ⟨h26Pc, hAg26, hM26'⟩ rfl
    with ⟨_, st27, hB26, hL26, ⟨hP27, hR27, hM27⟩, hE27⟩
  have h27Cal : rfCalleeRegs st27.mach.data.regs = rfCalleeRegs rf0 := by
    have h := calleeRegs_rf_eq hR27 (congrArg (fun t => t.2.2.2.1) hE27); dsimp only at h
    rw [h26Cal, hSv2, hSv1] at h; exact h
  have h27Sp : st27.mach.data.regs.get .sp = spBase + 1712#32 := by
    rw [(hR27 .sp).1.trans (congrArg (fun t => t.2.1) hE27)]; dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rcases boot0Step_ret env
      (hP27.trans (congrArg pc64 (congrArg Prod.fst hE27)))
      ((hR27 .ra).1.trans ((congrArg (fun t => t.2.2.1) hE27).trans hSv3))
      hRaAl boot0_pow22501_ret_10576
    with ⟨st28, hRet, hL28, h28Pc, h28R, h28D⟩
  -- Reassemble 428-word stack [spBase..spBase+1712)
  rcases feSlotsSep_to_word spF 18 arr23 (by decide) with ⟨w180, hw180⟩
  let st224F : Nat → BitVec 32 := fun j => if j < 220 then stW25 j else stW4' (j - 220)
  let tmp20F : Nat → BitVec 32 := fun j => if j < 10 then w18 j else tmpHi (j - 10)
  let fr200 : Nat → BitVec 32 := fun j => if j < 180 then w180 j else tmp20F (j - 180)
  let fr204 : Nat → BitVec 32 := fun j => if j < 200 then fr200 j else saveW (j - 200)
  let stackW' : Nat → BitVec 32 := fun j => if j < 224 then st224F j else fr204 (j - 224)
  have hFinalMem : st28.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 428 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 10 out0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 (arr23 3)).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame := by
    have hm27 := (cryptoMemV2_mk1_unmatch
      (mem_matches_cast (congrArg (fun t => t.2.2.2.2) hE27) hM27)).2
    rw [h28D]
    have hM224 := wordRegionV2_merge spBase 220 4 stW25 stW4' (by decide)
    have hMTmp := wordRegionV2_merge (spF + 720#32) 10 10 w18 tmpHi (by decide)
    have hM200 := wordRegionV2_merge spF 180 20 w180 tmp20F (by decide)
    have hM204 := wordRegionV2_merge spF 200 4 fr200 saveW (by decide)
    have hM428 := wordRegionV2_merge spBase 224 204 st224F fr204 (by decide)
    rw [show BitVec.ofNat 32 (4 * 220) = 880#32 from rfl] at hM224
    rw [show (spF + 720#32) + BitVec.ofNat 32 (4 * 10) = spF + 760#32 by
          rw [BitVec.add_assoc]; rfl] at hMTmp
    rw [show BitVec.ofNat 32 (4 * 180) = 720#32 from rfl] at hM200
    rw [show BitVec.ofNat 32 (4 * 200) = 800#32 from rfl] at hM204
    rw [show BitVec.ofNat 32 (4 * 224) = 896#32 from rfl] at hM428
    rw [← hM428, ← hM224, ← hM204, ← hM200, ← hMTmp, ← hw180]
    exact sep_mp (by dsimp only [fEpil, spF]; ac_rfl) hm27
  exact ⟨_, st28, stackW', out0, arr23 3,
    (((((((hB1.trans hB2).trans hB23a).trans hB23b).trans hB24a).trans hB24b).trans hB25a).trans
      hB25b).trans (hB26.trans (boot0Steps_one hRet)),
    hL28.trans (hL26.trans (hL25b.trans (hL25a.trans (hL24b.trans (hL24a.trans (hL23b.trans
      (hL23a.trans (hL2.trans hL1)))))))),
    h28Pc, by rw [h28R]; exact h27Sp,
    fun r hr => by rw [h28R]; exact calleeRegs_to_forall h27Cal r hr,
    hFinalMem, hOut0Mod, by rw [hArr3Eq]; exact hS3M, hOut0T, by rw [hArr3Eq]; exact hS3T⟩

/-! ## 4. Strict `<= std3` Axiom Guards for All 8 Headline Theorems -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memset_aligned_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memset_aligned_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_aligned_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_aligned_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_to_bytes_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_to_bytes_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_ct_eq_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_ct_eq_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_completedPoint_as_projective_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_completedPoint_as_projective_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_completedPoint_as_extended_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_completedPoint_as_extended_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_pow2k_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_pow2k_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_pow22501_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_pow22501_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
