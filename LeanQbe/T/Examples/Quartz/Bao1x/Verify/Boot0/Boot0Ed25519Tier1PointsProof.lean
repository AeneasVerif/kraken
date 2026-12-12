/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1BytesProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519MulProof

/-!
# Phase-2B Tier-1 Machine-Code Verification of Ed25519 Primitives in `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1PointsProof`)

End-to-end, zero-assumption, strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`),
zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom RV32IMC machine-code
proofs directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. `bao1xBoot0_memset_aligned_correct` (`0x6001_3dfc`, re-exported from `Tier1MemProof`)
2. `bao1xBoot0_memcpy_aligned_correct` (`0x6001_3df4`, re-exported from `Tier1MemProof`)
3. `bao1xBoot0_fe2625_to_bytes_correct` (`0x6000_f124`, re-exported from `Tier1BytesProof`)
4. `bao1xBoot0_fe2625_ct_eq_correct` (`0x6000_f0ac`, 1,389 `Boot0Steps` → fixed-step-count /
   branchless field equality)
5. `bao1xBoot0_completedPoint_as_projective_correct` (`0x6001_0db8`, concrete via `fe2625_mul`)
6. `bao1xBoot0_completedPoint_as_extended_correct` (`0x6001_0f6a`, concrete via `fe2625_mul`)
7. `bao1xBoot0_fe2625_pow2k_correct` (`0x6001_0578`, `k ≥ 2`, concrete via `square_internal`)
8. `bao1xBoot0_fe2625_pow22501_correct` (`0x6001_03ee`, `(x^(2^250 - 1), x^11) mod p25519`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Shared Separation Helpers & Concrete `FeMulContract` -/

local instance : Std.Associative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_assoc⟩

local instance : Std.Commutative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_comm⟩

public theorem sep_ac {m : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : m =⋆ P) : m =⋆ Q :=
  h ▸ hm

public theorem wordRegionV2_valid_split {base : BitVec 32} {n1 n2 : Nat} {w : Nat → BitVec 32}
    (hN2 : 0 < n2) (hV : (CryptoRegionV2.word base (n1 + n2) w).Valid) :
    (CryptoRegionV2.word base n1 w).Valid ∧
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).Valid := by
  rcases hV with ⟨hAl, hFit⟩
  have h4n1 : (BitVec.ofNat 32 (4 * n1)).toNat = 4 * n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAdd : (base + BitVec.ofNat 32 (4 * n1)).toNat = base.toNat + 4 * n1 := by
    rw [BitVec.toNat_add, h4n1, Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨hAl, by omega⟩, by rw [hAdd]; omega, by rw [hAdd]; omega⟩

public theorem wordRegionV2_merge (base : BitVec 32) (n1 n2 : Nat)
    (w1 w2 : Nat → BitVec 32) (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
    (CryptoRegionV2.word base n1 w1).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
    (CryptoRegionV2.word base (n1 + n2) w).asSep := by
  intro w
  rw [wordRegionV2_split_at base n1 n2 w hSz]
  congr 1
  · exact wordRegionV2_congr base n1 w1 w (fun i hi => by dsimp only [w]; rw [ite_eq_left hi])
  · exact wordRegionV2_congr (base + BitVec.ofNat 32 (4 * n1)) n2 w2 (fun i => w (n1 + i))
      (fun i _ => by dsimp only [w]; rw [ite_eq_right (by omega : ¬(n1 + i < n1)),
        Nat.add_sub_cancel_left])

public theorem calleeRegs_eq_of_forall {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r) :
    rfCalleeRegs rf1 = rfCalleeRegs rf2 := by
  unfold rfCalleeRegs
  change CalleeRegs.mk (rf1.get .s0) (rf1.get .s1) (rf1.get .s2) (rf1.get .s3) (rf1.get .s4)
    (rf1.get .s5) (rf1.get .s6) (rf1.get .s7) (rf1.get .s8) (rf1.get .s9) (rf1.get .s10)
    (rf1.get .s11) = _
  rw [h .s0 (by simp [rvCalleeSaved]), h .s1 (by simp [rvCalleeSaved]),
      h .s2 (by simp [rvCalleeSaved]), h .s3 (by simp [rvCalleeSaved]),
      h .s4 (by simp [rvCalleeSaved]), h .s5 (by simp [rvCalleeSaved]),
      h .s6 (by simp [rvCalleeSaved]), h .s7 (by simp [rvCalleeSaved]),
      h .s8 (by simp [rvCalleeSaved]), h .s9 (by simp [rvCalleeSaved]),
      h .s10 (by simp [rvCalleeSaved]), h .s11 (by simp [rvCalleeSaved])]
  rfl

@[expose] public def mEmpV2 : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩

public theorem mEmpV2_matches (dmem : Mem 32) :
    mEmpV2.Matches (fun d => d = dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep mEmpV2
  simp only [Std.ExtHashMap.emp_sep]

public theorem mEmpV2_dmem_eq {dmem dmem' : Mem 32}
    (h : mEmpV2.Matches (fun d => d = dmem) dmem') : dmem' = dmem := by
  rcases h with ⟨_, _, _, _, _, _, hsep⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep mEmpV2 at hsep
  simp only [Std.ExtHashMap.emp_sep] at hsep; exact hsep

public structure Mem1Ok where
  m0 : Option (BitVec 32 × Nat)
  ok1 : Bool
  ok2 : Bool
  ok3 : Bool
  ok4 : Bool
  ok5 : Bool

@[expose] public noncomputable def getMem1Ok (m : CryptoMemV2) : Mem1Ok :=
  { m0 := wordRegMeta m.r0, ok1 := isEmptyReg m.r1, ok2 := isEmptyReg m.r2,
    ok3 := isEmptyReg m.r3, ok4 := isEmptyReg m.r4, ok5 := isEmptyReg m.r5 }

public theorem mem1_unpack {m : CryptoMemV2} {b : BitVec 32} {n : Nat}
    (h : getMem1Ok m = ⟨some (b, n), true, true, true, true, true⟩) :
    ∃ w, m = ⟨.word b n w, .empty, .empty, .empty, .empty, .empty⟩ := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩
  dsimp only [getMem1Ok] at h
  obtain ⟨w, rfl⟩ := exists_word_of_meta (congrArg Mem1Ok.m0 h)
  have h1 := eq_empty_of_isEmptyReg (congrArg Mem1Ok.ok1 h)
  have h2 := eq_empty_of_isEmptyReg (congrArg Mem1Ok.ok2 h)
  have h3 := eq_empty_of_isEmptyReg (congrArg Mem1Ok.ok3 h)
  have h4 := eq_empty_of_isEmptyReg (congrArg Mem1Ok.ok4 h)
  have h5 := eq_empty_of_isEmptyReg (congrArg Mem1Ok.ok5 h)
  exact ⟨w, by rw [h1, h2, h3, h4, h5]⟩

private theorem fe2625TightBound_lt27 {w : Nat → BitVec 32}
    (hT : Fe2625TightBound (fun i => w i.val)) : ∀ i < 10, (w i).toNat < 2 ^ 27 := by
  intro i hi
  have h := hT ⟨i, hi⟩
  dsimp only at h
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he] at h; omega
  · rw [ite_eq_right he] at h; omega

private theorem bv64_and_m26_lt (x : BitVec 64) : (x &&& 0x03ffffff#64).toNat < 2 ^ 26 := by
  rw [BitVec.toNat_and, show (0x03ffffff#64 : BitVec 64).toNat = 2 ^ 26 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem bv64_and_m25_lt (x : BitVec 64) : (x &&& 0x01ffffff#64).toNat < 2 ^ 25 := by
  rw [BitVec.toNat_and, show (0x01ffffff#64 : BitVec 64).toNat = 2 ^ 25 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem u64Lo_toNat_lt {x : BitVec 64} {B : Nat} (hB : B ≤ 2 ^ 32) (hx : x.toNat < B) :
    (u64Lo x).toNat < B := by
  unfold u64Lo
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt (by omega)]
  exact hx

private theorem bv64_ushr_toNat (x : BitVec 64) (s : Nat) :
    (x.ushiftRight s).toNat = x.toNat / 2 ^ s := by
  change (x >>> s).toNat = x.toNat / 2 ^ s
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_m5_tight (x y z : BitVec 64) :
    ((x &&& 0x01ffffff#64) + ((y &&& 0x03ffffff#64) + z.ushiftRight 25).ushiftRight 26).toNat <
      3 * 2 ^ 24 := by
  have hx : (x &&& 0x01ffffff#64).toNat < 2 ^ 25 := bv64_and_m25_lt x
  have hy : (y &&& 0x03ffffff#64).toNat < 2 ^ 26 := bv64_and_m26_lt y
  have hz : (z.ushiftRight 25).toNat < 2 ^ 39 := by rw [bv64_ushr_toNat]; have := z.isLt; omega
  have h42 : ((y &&& 0x03ffffff#64) + z.ushiftRight 25).toNat < 2 ^ 40 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hsh : (((y &&& 0x03ffffff#64) + z.ushiftRight 25).ushiftRight 26).toNat < 2 ^ 14 := by
    rw [bv64_ushr_toNat]; omega
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_m1_tight (x y z : BitVec 64) :
    ((x &&& 0x01ffffff#64) +
      ((y &&& 0x03ffffff#64) + z.ushiftRight 25 * 19#64).ushiftRight 26).toNat < 3 * 2 ^ 24 := by
  have hx : (x &&& 0x01ffffff#64).toNat < 2 ^ 25 := bv64_and_m25_lt x
  have hy : (y &&& 0x03ffffff#64).toNat < 2 ^ 26 := bv64_and_m26_lt y
  have hz : (z.ushiftRight 25).toNat < 2 ^ 39 := by rw [bv64_ushr_toNat]; have := z.isLt; omega
  have hm : (z.ushiftRight 25 * 19#64).toNat < 19 * 2 ^ 39 := by
    rw [BitVec.toNat_mul, show (19#64 : BitVec 64).toNat = 19 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have h02 : ((y &&& 0x03ffffff#64) + z.ushiftRight 25 * 19#64).toNat < 2 ^ 44 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hsh : (((y &&& 0x03ffffff#64) + z.ushiftRight 25 * 19#64).ushiftRight 26).toNat <
      2 ^ 18 := by
    rw [bv64_ushr_toNat]; omega
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem u64Lo_toNat_lt26 {x : BitVec 64} (hx : x.toNat < 2 ^ 26) :
    (u64Lo x).toNat < 2 ^ 26 :=
  u64Lo_toNat_lt (by omega) hx

private theorem u64Lo_toNat_lt3m24 {x : BitVec 64} (hx : x.toNat < 3 * 2 ^ 24) :
    (u64Lo x).toNat < 3 * 2 ^ 24 :=
  u64Lo_toNat_lt (by omega) hx

private theorem u64Lo_toNat_lt3m24_of_lt25 {x : BitVec 64} (hx : x.toNat < 2 ^ 25) :
    (u64Lo x).toNat < 3 * 2 ^ 24 :=
  u64Lo_toNat_lt (by omega) (by omega)

/-- Every output limb of `dalekReduceSpec63 L` satisfies `Fe2625TightBound`
(`even < 2 ^ 26`, `odd < 3 * 2 ^ 24`) unconditionally for all `L : Fin 10 → BitVec 64`. -/
public theorem dalekReduceSpec63_tight (L : Fin 10 → BitVec 64) :
    Fe2625TightBound (dalekReduceSpec63 L) := by
  let m26 : BitVec 64 := 0x03ffffff#64
  let m25 : BitVec 64 := 0x01ffffff#64
  let l0_1 := L (f10 0) &&& m26; let l1_1 := L (f10 1) + (L (f10 0)).ushiftRight 26
  let l4_1 := L (f10 4) &&& m26; let l5_1 := L (f10 5) + (L (f10 4)).ushiftRight 26
  let l2_1 := L (f10 2) + l1_1.ushiftRight 25; let l6_1 := L (f10 6) + l5_1.ushiftRight 25
  let l3_1 := L (f10 3) + l2_1.ushiftRight 26; let l7_1 := L (f10 7) + l6_1.ushiftRight 26
  let l4_2 := l4_1 + l3_1.ushiftRight 25; let l8_1 := L (f10 8) + l7_1.ushiftRight 25
  let l9_1 := L (f10 9) + l8_1.ushiftRight 26; let l0_2 := l0_1 + l9_1.ushiftRight 25 * 19#64
  have hIfE : ∀ n, n % 2 = 0 → (if n % 2 = 0 then 2 ^ 26 else 3 * 2 ^ 24) = 2 ^ 26 :=
    fun _ h => ite_eq_left h
  have hIfO : ∀ n, n % 2 ≠ 0 → (if n % 2 = 0 then 2 ^ 26 else 3 * 2 ^ 24) = 3 * 2 ^ 24 :=
    fun _ h => ite_eq_right h
  intro ⟨k, hk⟩; dsimp only [Fe2625TightBound]
  by_cases h : k = 0; · subst h; rw [hIfE 0 rfl]; exact u64Lo_toNat_lt26 (bv64_and_m26_lt l0_2)
  by_cases h : k = 1
  · subst h; rw [hIfO 1 (by decide)]; exact u64Lo_toNat_lt3m24 (bv64_m1_tight l1_1 (L (f10 0)) l9_1)
  by_cases h : k = 2; · subst h; rw [hIfE 2 rfl]; exact u64Lo_toNat_lt26 (bv64_and_m26_lt l2_1)
  by_cases h : k = 3
  · subst h; rw [hIfO 3 (by decide)]; exact u64Lo_toNat_lt3m24_of_lt25 (bv64_and_m25_lt l3_1)
  by_cases h : k = 4; · subst h; rw [hIfE 4 rfl]; exact u64Lo_toNat_lt26 (bv64_and_m26_lt l4_2)
  by_cases h : k = 5
  · subst h; rw [hIfO 5 (by decide)]; exact u64Lo_toNat_lt3m24 (bv64_m5_tight l5_1 (L (f10 4)) l3_1)
  by_cases h : k = 6; · subst h; rw [hIfE 6 rfl]; exact u64Lo_toNat_lt26 (bv64_and_m26_lt l6_1)
  by_cases h : k = 7
  · subst h; rw [hIfO 7 (by decide)]; exact u64Lo_toNat_lt3m24_of_lt25 (bv64_and_m25_lt l7_1)
  by_cases h : k = 8; · subst h; rw [hIfE 8 rfl]; exact u64Lo_toNat_lt26 (bv64_and_m26_lt l8_1)
  have h : k = 9 := by omega
  subst h; rw [hIfO 9 (by decide)]; exact u64Lo_toNat_lt3m24_of_lt25 (bv64_and_m25_lt l9_1)

/-- Concrete `FeMulContract` instantiated directly from `Boot0Ed25519MulProof`
(`bao1xBoot0_fe2625_mul_mod_p25519`, `1,255` `Boot0Steps`, `224`-word stack, zero assumptions). -/
public def fe2625MulContract_concrete (env : MmioEnv 32) : FeMulContract env where
  stackWords := 224
  sound := fun st frame spBase pOut pA pB stackW outInit aW bW ra hPc hSp hA0 hA1 hA2 hRa hRaAl
      hV0 hV1 hV2 hV3 hAT hBT hMem => by
    have hAB := fe2625TightBound_lt27 hAT
    have hBB := fe2625TightBound_lt27 hBT
    obtain ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hSpec, hMod, _⟩ :=
      bao1xBoot0_fe2625_mul_mod_p25519 env st frame spBase pOut pA pB stackW outInit aW bW ra
        hPc hSp hA0 hA1 hA2 hRa hRaAl hV0 hV1 hV2 hV3 hAB hBB hMem
    have hOutFn : (fun i : Fin 10 => outW i.val) =
        dalekMulSpec (fun i => aW i.val) (fun i => bW i.val) := funext hSpec
    have hTight : Fe2625TightBound (fun i => outW i.val) := by
      rw [hOutFn]; exact dalekReduceSpec63_tight _
    exact ⟨1255, st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hMod, hTight⟩

public theorem fe2625_mul_gen (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    {Ba Bb : Nat} (hOk : Fe2625MulBoundsOk Ba Bb)
    (hPc : st.mach.pc = pc64 PC_FE2625_MUL)
    (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 224 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pA 10 aW).Valid) (hV3 : (CryptoRegionV2.word pB 10 bW).Valid)
    (hAB : ∀ i < 10, (aW i).toNat < Ba) (hBB : ∀ i < 10, (bW i).toNat < Bb)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 896#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => aW i.val) * fe2625Val (fun i => bW i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) := by
  obtain ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hSpec, hMod, _⟩ :=
    bao1xBoot0_fe2625_mul_mod_p25519_gen env st frame spBase pOut pA pB stackW outInit aW bW ra
      hOk hPc hSp hA0 hA1 hA2 hRa hRaAl hV0 hV1 hV2 hV3 hAB hBB hMem
  have hOutFn : (fun i : Fin 10 => outW i.val) =
      dalekMulSpec (fun i => aW i.val) (fun i => bW i.val) := funext hSpec
  exact ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hMod,
    by rw [hOutFn]; exact dalekReduceSpec63_tight _⟩

public theorem fe2625_mul_bnd27 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_MUL)
    (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 224 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pA 10 aW).Valid) (hV3 : (CryptoRegionV2.word pB 10 bW).Valid)
    (hAB : ∀ i < 10, (aW i).toNat < 2 ^ 27) (hBB : ∀ i < 10, (bW i).toNat < 2 ^ 27)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 896#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => aW i.val) * fe2625Val (fun i => bW i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) :=
  fe2625_mul_gen env st frame spBase pOut pA pB stackW outInit aW bW ra
    ⟨by decide, by decide, by decide⟩ hPc hSp hA0 hA1 hA2 hRa hRaAl hV0 hV1 hV2 hV3 hAB hBB hMem

public theorem fe2625_mul_tight (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_MUL)
    (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 224 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pA 10 aW).Valid) (hV3 : (CryptoRegionV2.word pB 10 bW).Valid)
    (hAT : Fe2625TightBound (fun i => aW i.val)) (hBT : Fe2625TightBound (fun i => bW i.val))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 896#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => aW i.val) * fe2625Val (fun i => bW i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) :=
  fe2625_mul_bnd27 env st frame spBase pOut pA pB stackW outInit aW bW ra
    hPc hSp hA0 hA1 hA2 hRa hRaAl hV0 hV1 hV2 hV3
    (fe2625TightBound_lt27 hAT) (fe2625TightBound_lt27 hBT) hMem


/-! ## 2. `FieldElement2625::ct_eq` (`0x6000_f0ac`, 1,389 `Boot0Steps`, Branchless Equality) -/

private noncomputable def tr_fe_ct_eq_p1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f0ac#32, 2, .ADDI .sp .sp (.int64 (-96))), (0x6000f0ae#32, 2, .SW .ra ⟨.sp, (.int64 92)⟩),
  (0x6000f0b0#32, 2, .SW .s0 ⟨.sp, (.int64 88)⟩), (0x6000f0b2#32, 2, .SW .s1 ⟨.sp, (.int64 84)⟩),
  (0x6000f0b4#32, 2, .SW .s2 ⟨.sp, (.int64 80)⟩), (0x6000f0b6#32, 2, .SW .s3 ⟨.sp, (.int64 76)⟩),
  (0x6000f0b8#32, 2, .ADD .s2 .x0 .a1), (0x6000f0ba#32, 2, .ADD .a1 .x0 .a0),
  (0x6000f0bc#32, 2, .ADDI .a0 .sp (.int64 12)), (0x6000f0be#32, 4, .ADDI .s3 .sp (.int64 12)),
  (0x6000f0c2#32, 4, .AUIPC .ra (.int64 0x0)), (0x6000f0c6#32, 4, .JALR .ra .ra (.int64 98))
]
private noncomputable def tr_fe_ct_eq_p2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f0ca#32, 2, .ADDI .a0 .sp (.int64 44)), (0x6000f0cc#32, 2, .ADDI .s0 .sp (.int64 44)),
  (0x6000f0ce#32, 2, .ADD .a1 .x0 .s2), (0x6000f0d0#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x6000f0d4#32, 4, .JALR .ra .ra (.int64 84))
]
private noncomputable def tr_fe_ct_eq_init : List (BitVec 32 × Nat × Operation) := [
  (0x6000f0d8#32, 2, .ADDI .s1 .x0 (.int64 1)), (0x6000f0da#32, 4, .ADDI .s2 .sp (.int64 76))
]
private noncomputable def tr_fe_ct_eq_lpre_ld : List (BitVec 32 × Nat × Operation) := [
  (0x6000f0de#32, 4, .LBU .a0 ⟨.s3, (.int64 0)⟩), (0x6000f0e2#32, 4, .LBU .a1 ⟨.s0, (.int64 0)⟩)
]
private noncomputable def tr_fe_ct_eq_lpre_alu : List (BitVec 32 × Nat × Operation) := [
  (0x6000f0e6#32, 2, .XOR .a0 .a0 .a1), (0x6000f0e8#32, 4, .SUB .a1 .x0 .a0),
  (0x6000f0ec#32, 2, .OR .a0 .a0 .a1), (0x6000f0ee#32, 2, .SLLI .a0 .a0 24),
  (0x6000f0f0#32, 2, .SRAI .a0 .a0 24), (0x6000f0f2#32, 4, .SLTI .a0 .a0 (.int64 0)),
  (0x6000f0f6#32, 4, .XORI .a0 .a0 (.int64 1)), (0x6000f0fa#32, 4, .AUIPC .ra (.int64 0xfffff)),
  (0x6000f0fe#32, 4, .JALR .ra .ra (.int64 (-466)))
]
private noncomputable def tr_fe_ct_eq_lpst : List (BitVec 32 × Nat × Operation) := [
  (0x6000f102#32, 2, .AND .s1 .s1 .a0), (0x6000f104#32, 2, .ADDI .s0 .s0 (.int64 1)),
  (0x6000f106#32, 2, .ADDI .s3 .s3 (.int64 1))
]
private noncomputable def tr_fe_ct_eq_epil : List (BitVec 32 × Nat × Operation) := [
  (0x6000f10c#32, 4, .ANDI .a0 .s1 (.int64 255)), (0x6000f110#32, 2, .LW .ra ⟨.sp, (.int64 92)⟩),
  (0x6000f112#32, 2, .LW .s0 ⟨.sp, (.int64 88)⟩), (0x6000f114#32, 2, .LW .s1 ⟨.sp, (.int64 84)⟩),
  (0x6000f116#32, 2, .LW .s2 ⟨.sp, (.int64 80)⟩), (0x6000f118#32, 2, .LW .s3 ⟨.sp, (.int64 76)⟩),
  (0x6000f11a#32, 2, .ADDI .sp .sp (.int64 96)), (0x6000f11c#32, 4, .AUIPC .t1 (.int64 0xfffff)),
  (0x6000f120#32, 4, .JALR .x0 .t1 (.int64 (-500)))
]
private theorem chk_ct_eq_p1 : boot0CheckTrace tr_fe_ct_eq_p1 := by decide
private theorem chk_ct_eq_p2 : boot0CheckTrace tr_fe_ct_eq_p2 := by decide
private theorem chk_ct_eq_init : boot0CheckTrace tr_fe_ct_eq_init := by decide
private theorem chk_ct_eq_lpre_ld : boot0CheckTrace tr_fe_ct_eq_lpre_ld := by decide
private theorem chk_ct_eq_lpre_alu : boot0CheckTrace tr_fe_ct_eq_lpre_alu := by decide
private theorem chk_ct_eq_lpst : boot0CheckTrace tr_fe_ct_eq_lpst := by decide
private theorem chk_ct_eq_epil : boot0CheckTrace tr_fe_ct_eq_epil := by decide
private theorem boot0_ct_eq_bne_f108 :
    boot0FetchDecode 0x6000f108#32 = some (4, ⟨.BNE .s0 .s2 (.int64 (-42))⟩) := by decide

private theorem ct_byte_eq_trick (a b : UInt8) :
    let x := a.toBitVec.zeroExtend 32 ^^^ b.toBitVec.zeroExtend 32
    let y := ((x ||| (0#32 - x)) <<< 24).sshiftRight 24
    ((if y.slt 0#32 then 1#32 else 0#32) ^^^ 1#32) &&& 0xff#32 =
      if a = b then 1#32 else 0#32 := by
  intro x y
  by_cases hab : a = b
  · subst hab
    have hx : x = 0#32 := BitVec.xor_self
    have hy0 : y = 0#32 := by
      dsimp only [y]; rw [hx]
      rw [show (0#32 : BitVec 32) - 0#32 = 0#32 from rfl,
          show (0#32 : BitVec 32) ||| 0#32 = 0#32 from rfl,
          show (0#32 : BitVec 32) <<< 24 = 0#32 from rfl,
          show (0#32 : BitVec 32).sshiftRight 24 = 0#32 from rfl]
    rw [hy0, show (0#32 : BitVec 32).slt 0#32 = false from rfl]
    simp only [↓reduceIte]; rfl
  · simp only [hab, ↓reduceIte]
    have hxNe : x ≠ 0#32 := by
      intro h0
      have hEq : a.toBitVec.zeroExtend 32 = b.toBitVec.zeroExtend 32 := by
        have h := congrArg (· ^^^ b.toBitVec.zeroExtend 32) h0
        dsimp only [x] at h
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h; exact h
      apply hab; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat hEq
      change (a.toBitVec.setWidth 32).toNat = (b.toBitVec.setWidth 32).toNat at h1
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans a.toBitVec.isLt (by decide)),
          Nat.mod_eq_of_lt (Nat.lt_trans b.toBitVec.isLt (by decide))] at h1
      exact h1
    have hxLt : x.toNat < 256 := by
      dsimp only [x]; rw [BitVec.toNat_xor]
      have ha : (a.toBitVec.zeroExtend 32).toNat < 2 ^ 8 := by
        change (a.toBitVec.setWidth 32).toNat < 2 ^ 8
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.toBitVec.isLt (by decide))]
        exact a.toBitVec.isLt
      have hb : (b.toBitVec.zeroExtend 32).toNat < 2 ^ 8 := by
        change (b.toBitVec.setWidth 32).toNat < 2 ^ 8
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.toBitVec.isLt (by decide))]
        exact b.toBitVec.isLt
      exact Nat.xor_lt_two_pow ha hb
    have hxPos : 0 < x.toNat := by
      have : x.toNat ≠ 0 := fun h0 => hxNe (BitVec.eq_of_toNat_eq h0)
      omega
    have hNeg : (0#32 - x).toNat = 2 ^ 32 - x.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_zero]; omega
    have hBit7 : (x ||| (0#32 - x)).getLsbD 7 = true := by
      rw [BitVec.getLsbD_or]
      by_cases h128 : 128 ≤ x.toNat
      · have h1 : x.getLsbD 7 = true := by
          rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
        rw [h1]; rfl
      · have h2 : (0#32 - x).getLsbD 7 = true := by
          rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, hNeg]; omega
        rw [h2]; simp
    have hSlt : y.slt 0#32 = true := by
      dsimp only [y]; rw [BitVec.slt_zero_eq_msb]
      have hMsb : ∀ v : BitVec 32, ((v <<< 24).sshiftRight 24).msb = v.getLsbD 7 := fun v => by
        rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_sshiftRight]
        have h1 : (32 - 1 : Nat) < 32 := by decide
        have h2 : ¬(24 + (32 - 1) < 32) := by decide
        simp only [h1, decide_true, Bool.true_and, h2, ↓reduceIte, BitVec.msb_eq_getLsbD_last,
                   BitVec.getLsbD_shiftLeft]
        have h4 : (32 - 1 : Nat) - 24 = 7 := rfl
        simp [h4]
      rw [hMsb, hBit7]
    rw [hSlt]; decide

private theorem leBytesToNat_inj_len : ∀ (n : Nat) (a b : Nat → UInt8),
    leBytesToNat ((List.range n).map a) = leBytesToNat ((List.range n).map b) →
    ∀ i < n, a i = b i
  | 0, _, _, _, _, hi => absurd hi (by omega)
  | n + 1, a, b, hEq, i, hi => by
    have hR : ∀ f : Nat → UInt8,
        leBytesToNat ((List.range (n + 1)).map f) =
          (f 0).toNat + 256 * leBytesToNat ((List.range n).map (fun k => f (k + 1))) := by
      intro f
      have h1 : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := List.range_succ_eq_map
      rw [h1, List.map_cons, List.map_map]; rfl
    rw [hR a, hR b] at hEq
    have ha0 := (a 0).toNat_lt; have hb0 := (b 0).toNat_lt
    have h0N : (a 0).toNat = (b 0).toNat := by omega
    have h0 : a 0 = b 0 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0N)
    have hRest : leBytesToNat ((List.range n).map (fun k => a (k + 1))) =
        leBytesToNat ((List.range n).map (fun k => b (k + 1))) := by omega
    cases i with
    | zero => exact h0
    | succ k =>
      exact leBytesToNat_inj_len n (fun j => a (j + 1)) (fun j => b (j + 1)) hRest k (by omega)

private theorem fe_ct_eq_loop_step (env : MmioEnv 32)
    (loopFrame : Mem 32 → Prop) (spBase : BitVec 32) (rf0 : RegFile 32)
    (bA bB bb : Nat → UInt8) (i : Nat) (s : MmioState 32)
    (hSpWrap : spBase.toNat + 256 ≤ 2 ^ 32) (hi : i < 32)
    (hPcs : s.mach.pc = pc64 0x6000f0de#32)
    (hSps : s.mach.data.regs.get .sp = spBase + 160#32)
    (hCals : rfCalleeRegs s.mach.data.regs =
      { rfCalleeRegs rf0 with
          s0 := (spBase + 160#32 + 44#32) + BitVec.ofNat 32 i,
          s1 := if (∀ j < i, bA j = bB j) then 1#32 else 0#32,
          s2 := spBase + 160#32 + 76#32,
          s3 := (spBase + 160#32 + 12#32) + BitVec.ofNat 32 i })
    (hMems : s.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spBase + 144#32) 16 bb).asSep ⋆
      (CryptoRegionV2.byte (spBase + 160#32 + 12#32) 32 bA).asSep ⋆
      (CryptoRegionV2.byte (spBase + 160#32 + 44#32) 32 bB).asSep ⋆ loopFrame) :
    let spF := spBase + 160#32
    ∃ (s' : MmioState 32) (bb' : Nat → UInt8),
      Boot0Steps env 20 s s' ∧ s'.mmioLog = s.mmioLog ∧
      s'.mach.pc = pc64 (if i + 1 < 32 then 0x6000f0de#32 else 0x6000f10c#32) ∧
      s'.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs s'.mach.data.regs =
        { rfCalleeRegs rf0 with
            s0 := (spF + 44#32) + BitVec.ofNat 32 (i + 1),
            s1 := if (∀ j < i + 1, bA j = bB j) then 1#32 else 0#32,
            s2 := spF + 76#32,
            s3 := (spF + 12#32) + BitVec.ofNat 32 (i + 1) } ∧
      (s'.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spBase + 144#32) 16 bb').asSep ⋆
        (CryptoRegionV2.byte (spF + 12#32) 32 bA).asSep ⋆
        (CryptoRegionV2.byte (spF + 44#32) 32 bB).asSep ⋆ loopFrame) := by
  intro spF
  have hSpFNat : spF.toNat = spBase.toNat + 160 :=
    bv32_add_toNat_noWrap _ _ (by rw [show (160#32 : BitVec 32).toNat = 160 from rfl]; omega)
  have h144 : (144#32 : BitVec 32).toNat = 144 := rfl
  have h12 : (12#32 : BitVec 32).toNat = 12 := rfl
  have h44 : (44#32 : BitVec 32).toNat = 44 := rfl
  have hBbStVal : (CryptoRegionV2.byte (spBase + 144#32) 16 bb).Valid := by
    change (spBase + 144#32).toNat + 16 ≤ 2 ^ 32
    rw [bv32_add_toNat_noWrap _ _ (by rw [h144]; omega), h144]; omega
  have hBufAVal : (CryptoRegionV2.byte (spF + 12#32) 32 bA).Valid := by
    change (spF + 12#32).toNat + 32 ≤ 2 ^ 32
    rw [bv32_add_toNat_noWrap _ _ (by rw [hSpFNat, h12]; omega), hSpFNat, h12]; omega
  have hBufBVal : (CryptoRegionV2.byte (spF + 44#32) 32 bB).Valid := by
    change (spF + 44#32).toNat + 32 ≤ 2 ^ 32
    rw [bv32_add_toNat_noWrap _ _ (by rw [hSpFNat, h44]; omega), hSpFNat, h44]; omega
  have hBbAdd : (spBase + 144#32) + 16#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  let off := BitVec.ofNat 32 i
  have hOffNat : off.toNat = i := bv32_ofNat_toNat_lt i (by omega)
  let ms : CryptoMemV2 :=
    ⟨.byte (spBase + 144#32) 16 bb, .byte (spF + 12#32) 32 bA, .byte (spF + 44#32) 32 bB,
     .empty, .empty, .empty⟩
  let rs := mkCryptoRegsV2 s.mach.data.regs
    [(.s3, .ptr 1 (spF + 12#32) off), (.s0, .ptr 2 (spF + 44#32) off)]
  have hAgs : rs.agrees ms s.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨Reg.noConfusion, congrArg CalleeRegs.s3 hCals, rfl⟩
    · exact ⟨Reg.noConfusion, congrArg CalleeRegs.s0 hCals, rfl⟩
  let vA := (bA off.toNat).toBitVec.zeroExtend 32
  let vB := (bB off.toNat).toBitVec.zeroExtend 32
  let rs1 := (rs.set .a0 (.val vA)).set .a1 (.val vB)
  have hRunLd : cryptoSymTraceV2 tr_fe_ct_eq_lpre_ld ⟨0x6000f0de#32, rs, ms⟩ =
      some ⟨0x6000f0e6#32, rs1, ms⟩ :=
    symV2_cons rfl
      (symV2_lbu0_byte 4 .a0 .s3 0x6000f0de#32 (spF + 12#32) 1 32 bA off rs ms rfl rfl (by omega))
      (symV2_cons rfl
        (symV2_lbu0_byte 4 .a1 .s0 _ (spF + 44#32) 2 32 bB off (rs.set .a0 (.val vA)) ms rfl rfl
          (by omega)) rfl)
  obtain ⟨sa, hBa, hLa, hPca, hRega, hMema⟩ := cryptoSymTraceV2_sound env tr_fe_ct_eq_lpre_ld
    chk_ct_eq_lpre_ld ⟨hPcs, hAgs, cryptoMemV2_mk3_matches hBbStVal hBufAVal hBufBVal hMems⟩ hRunLd
  change sa.mach.pc = pc64 0x6000f0e6#32 at hPca
  have hA0a : sa.mach.data.regs.get .a0 = (bA i).toBitVec.zeroExtend 32 := by
    have h : sa.mach.data.regs.get .a0 = vA := (hRega .a0).1
    rw [h]; dsimp only [vA]; rw [hOffNat]
  have hA1a : sa.mach.data.regs.get .a1 = (bB i).toBitVec.zeroExtend 32 := by
    have h : sa.mach.data.regs.get .a1 = vB := (hRega .a1).1
    rw [h]; dsimp only [vB]; rw [hOffNat]
  have hCala : rfCalleeRegs sa.mach.data.regs = rfCalleeRegs s.mach.data.regs :=
    calleeRegs_rf_eq hRega (by
      have h1 : getCalleeRegs rs1 =
          { rfCalleeRegs s.mach.data.regs with
              s0 := (spF + 44#32) + off, s3 := (spF + 12#32) + off } := rfl
      rw [h1]
      have hs0 := congrArg CalleeRegs.s0 hCals; have hs3 := congrArg CalleeRegs.s3 hCals
      unfold rfCalleeRegs at hs0 hs3 ⊢; dsimp only at hs0 hs3 ⊢
      rw [← hs0, ← hs3])
  let x := (bA i).toBitVec.zeroExtend 32 ^^^ (bB i).toBitVec.zeroExtend 32
  let y := ((x ||| (0#32 - x)) <<< 24).sshiftRight 24
  let eqRaw := (if y.slt 0#32 then 1#32 else 0#32) ^^^ 1#32
  obtain ⟨_, sb, hBb, hLb, ⟨hPcb, hRegb, hMemb⟩, hEb⟩ := symV2_ckpt env tr_fe_ct_eq_lpre_alu
    chk_ct_eq_lpre_alu (cs0 := ⟨0x6000f0e6#32, CryptoRegsV2.ofRegFile sa.mach.data.regs, ms⟩)
    (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .ra).eval,
      getCalleeRegs cs.regs, cs.mem))
    (PC_SUBTLE_BLACK_BOX, sa.mach.data.regs.X2,
     (if (((sa.mach.data.regs.X10 ^^^ sa.mach.data.regs.X11 |||
       (0#32 - (sa.mach.data.regs.X10 ^^^ sa.mach.data.regs.X11))) <<< 24).sshiftRight 24).slt 0#32
      then 1#32 else 0#32) ^^^ 1#32,
     0x6000f102#32, rfCalleeRegs sa.mach.data.regs, ms)
    ⟨hPca, CryptoRegsV2.ofRegFile_agrees ms _, hMema⟩ rfl
  have hA0b : sb.mach.data.regs.get .a0 = eqRaw := by
    rw [(hRegb .a0).1.trans (congrArg (fun t => t.2.2.1) hEb),
        show sa.mach.data.regs.X10 = (bA i).toBitVec.zeroExtend 32 from hA0a,
        show sa.mach.data.regs.X11 = (bB i).toBitVec.zeroExtend 32 from hA1a]
  have hSpb : sb.mach.data.regs.get .sp = (spBase + 144#32) + 16#32 :=
    ((hRegb .sp).1.trans ((congrArg (fun t => t.2.1) hEb).trans
      ((hRega .sp).1.trans hSps))).trans hBbAdd.symm
  have hMbSep := (cryptoMemV2_mk3_unmatch
    (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2) hEb) hMemb)).2.2.2
  rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at hMbSep
  obtain ⟨sc, bb', hBc, hLc, hPcc, hSpc, hA0c, hCalcF, hMc⟩ :=
    subtle_black_box_framed env sb _ (spBase + 144#32) bb eqRaw 0x6000f102#32
      (hPcb.trans (congrArg pc64 (congrArg Prod.fst hEb))) hSpb hA0b
      ((hRegb .ra).1.trans (congrArg (fun t => t.2.2.2.1) hEb)) (by decide) hBbStVal hMbSep
  have hA0c' : sc.mach.data.regs.get .a0 = if bA i = bB i then 1#32 else 0#32 :=
    hA0c.trans (ct_byte_eq_trick (bA i) (bB i))
  have hCalc : rfCalleeRegs sc.mach.data.regs = rfCalleeRegs s.mach.data.regs :=
    ((calleeRegs_eq_of_forall hCalcF).trans
      (calleeRegs_rf_eq hRegb (congrArg (fun t => t.2.2.2.2.1) hEb))).trans hCala
  obtain ⟨_, sd, hBd, hLd, ⟨hPcd, hRegd, hMemd⟩, hEd⟩ := symV2_ckpt env tr_fe_ct_eq_lpst
    chk_ct_eq_lpst (cs0 := ⟨0x6000f102#32, CryptoRegsV2.ofRegFile sc.mach.data.regs, mEmpV2⟩)
    (fun cs => (cs.pc, (cs.regs.get .sp).eval, getCalleeRegs cs.regs, cs.mem))
    (0x6000f108#32, sc.mach.data.regs.X2,
     { rfCalleeRegs sc.mach.data.regs with
         s0 := sc.mach.data.regs.X8 + 1#32, s1 := sc.mach.data.regs.X9 &&& sc.mach.data.regs.X10,
         s3 := sc.mach.data.regs.X19 + 1#32 }, mEmpV2)
    ⟨hPcc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches sc.mach.data.dmem⟩ rfl
  have hDd : sd.mach.data.dmem = sc.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2) hEd) hMemd)
  have hStep1 : off + 1#32 = BitVec.ofNat 32 (i + 1) := by
    dsimp only [off]; rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
  have hCald : rfCalleeRegs sd.mach.data.regs =
      { rfCalleeRegs rf0 with
          s0 := (spF + 44#32) + BitVec.ofNat 32 (i + 1),
          s1 := if (∀ j < i + 1, bA j = bB j) then 1#32 else 0#32,
          s2 := spF + 76#32, s3 := (spF + 12#32) + BitVec.ofNat 32 (i + 1) } := by
    have hd := calleeRegs_rf_eq hRegd (congrArg (fun t => t.2.2.1) hEd)
    dsimp only at hd
    have hs0c : sc.mach.data.regs.X8 = (spF + 44#32) + off :=
      congrArg CalleeRegs.s0 (hCalc.trans hCals)
    have hs1c : sc.mach.data.regs.X9 = if (∀ j < i, bA j = bB j) then 1#32 else 0#32 :=
      congrArg CalleeRegs.s1 (hCalc.trans hCals)
    have hs3c : sc.mach.data.regs.X19 = (spF + 12#32) + off :=
      congrArg CalleeRegs.s3 (hCalc.trans hCals)
    rw [hCalc, hCals, hs0c, hs1c, hs3c,
        show sc.mach.data.regs.X10 = if bA i = bB i then 1#32 else 0#32 from hA0c',
        BitVec.add_assoc (spF + 44#32), BitVec.add_assoc (spF + 12#32), hStep1] at hd
    have hAnd : ((if (∀ j < i, bA j = bB j) then 1#32 else 0#32) &&&
        (if bA i = bB i then 1#32 else 0#32)) =
        if (∀ j < i + 1, bA j = bB j) then 1#32 else 0#32 := by
      by_cases h1 : ∀ j < i, bA j = bB j <;> by_cases h2 : bA i = bB i
      · have hall : ∀ j < i + 1, bA j = bB j := fun j hj =>
          if hlt : j < i then h1 j hlt else by rw [show j = i by omega]; exact h2
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hall]; decide
      · have hnot : ¬(∀ j < i + 1, bA j = bB j) := fun hall => h2 (hall i (by omega))
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot]; decide
      · have hnot : ¬(∀ j < i + 1, bA j = bB j) := fun hall => h1 (fun j hj => hall j (by omega))
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hnot]; decide
      · have hnot : ¬(∀ j < i + 1, bA j = bB j) := fun hall => h2 (hall i (by omega))
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnot]; decide
    rw [hAnd] at hd; exact hd
  have hPcd' : sd.mach.pc = pc64 0x6000f108#32 :=
    hPcd.trans (congrArg pc64 (congrArg Prod.fst hEd))
  obtain ⟨se, hSe, hLe, hPce, hRe, hDe⟩ :=
    boot0Step_bne env hPcd' boot0_ct_eq_bne_f108 (by decide)
  have hBr : (sd.mach.data.regs.get .s0 != sd.mach.data.regs.get .s2) = decide (i + 1 < 32) := by
    have hs0d : sd.mach.data.regs.get .s0 = (spF + 44#32) + BitVec.ofNat 32 (i + 1) :=
      congrArg CalleeRegs.s0 hCald
    have hs2d : sd.mach.data.regs.get .s2 = (spF + 44#32) + BitVec.ofNat 32 32 := by
      have h2 : sd.mach.data.regs.get .s2 = spF + 76#32 := congrArg CalleeRegs.s2 hCald
      rw [h2, BitVec.add_assoc spF 44#32 32#32]; rfl
    rw [hs0d, hs2d]
    by_cases hlt : i + 1 < 32
    · simp only [hlt, decide_true, bne_iff_ne]; intro heq
      have h1 : BitVec.ofNat 32 (i + 1) = BitVec.ofNat 32 32 := by
        have := congrArg (fun v => v - (spF + 44#32)) heq
        rw [BitVec.add_comm (spF + 44#32), BitVec.add_sub_cancel,
            BitVec.add_comm (spF + 44#32), BitVec.add_sub_cancel] at this; exact this
      have h2 := congrArg BitVec.toNat h1
      rw [bv32_ofNat_toNat_lt _ (by omega), bv32_ofNat_toNat_lt _ (by decide)] at h2; omega
    · rw [show i + 1 = 32 by omega]; simp
  rw [hBr] at hPce
  have hPce' : se.mach.pc = pc64 (if i + 1 < 32 then 0x6000f0de#32 else 0x6000f10c#32) := by
    by_cases hlt : i + 1 < 32 <;> simp [hlt] at hPce ⊢ <;> exact hPce
  refine ⟨se, bb', (((hBa.trans hBb).trans hBc).trans hBd).trans (boot0Steps_one hSe),
    hLe.trans (hLd.trans (hLc.trans (hLb.trans hLa))), hPce',
    by rw [hRe]; exact (hRegd .sp).1.trans ((congrArg (fun t => t.2.1) hEd).trans
      (hSpc.trans hBbAdd)),
    by rw [hRe]; exact hCald, by rw [hDe, hDd]; exact sep_ac (by ac_rfl) hMc⟩

/-- **Machine-Code Proof of `FieldElement2625::ct_eq` (`0x6000_f0ac`) Directly on
`bao1x-boot0.img`:**
Executes `1,389` `Boot0Steps` (two `fe2625_to_bytes` calls, 32-byte fixed-step-count / branchless
XOR/OR/black-box comparison loop, tail-call `subtle::black_box` — functional and fixed-step-count
correctness, not relational CT non-interference), emits ZERO MMIO events, restores `sp` and ALL
callee-saved registers `s0..s11`, returns to `ra`, and sets
`a0 = if fe2625Val aW % p25519 = fe2625Val bW % p25519 then 1#32 else 0#32`. -/
public theorem bao1xBoot0_fe2625_ct_eq_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA pB ra : BitVec 32) (stackW aW bW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_CT_EQ)
    (hSp : st.mach.data.regs.get .sp = spBase + 256#32)
    (hA0 : st.mach.data.regs.get .a0 = pA) (hA1 : st.mach.data.regs.get .a1 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 64 stackW).Valid)
    (hAVal : (CryptoRegionV2.word pA 10 aW).Valid)
    (hBVal : (CryptoRegionV2.word pB 10 bW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 64 stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame)) :
    ∃ (st' : MmioState 32) (stackB' : Nat → UInt8),
      Boot0Steps env 1389 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 256#32 ∧
      st'.mach.data.regs.get .a0 =
        (if fe2625Val (fun i => aW i.val) % p25519 = fe2625Val (fun i => bW i.val) % p25519
         then 1#32 else 0#32) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.byte spBase 256 stackB').asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) := by
  let rf0 := st.mach.data.regs
  let spF := spBase + 160#32
  have hSpAl : spBase.toNat % 4 = 0 := hSpVal.1
  have hSpWrap : spBase.toNat + 256 ≤ 2 ^ 32 := hSpVal.2
  have hSpFNat : spF.toNat = spBase.toNat + 160 :=
    bv32_add_toNat_noWrap _ _ (by rw [show (160#32 : BitVec 32).toNat = 160 from rfl]; omega)
  have hSpAdd : spF + 96#32 = spBase + 256#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSpFVal : ∀ w, (CryptoRegionV2.word spF 24 w).Valid := fun _ =>
    ⟨by rw [hSpFNat]; omega, by rw [hSpFNat]; omega⟩
  have hCalStVal : ∀ w, (CryptoRegionV2.word spBase 40 w).Valid := fun _ => ⟨hSpAl, by omega⟩
  rw [wordRegionV2_split_at spBase 40 24 stackW (by decide),
      show BitVec.ofNat 32 (4 * 40) = 160#32 from rfl] at hMem
  let fW0 : Nat → BitVec 32 := fun i => stackW (40 + i)
  let frame0 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
    (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame
  have hM0 : (CryptoMemV2.mk (.word spF 24 fW0) .empty .empty .empty .empty .empty).Matches
      frame0 st.mach.data.dmem :=
    cryptoMemV2_mk1_matches (hSpFVal fW0) (sep_ac (by dsimp only [frame0, spF, fW0]; ac_rfl) hMem)
  -- 1. tr_fe_ct_eq_p1 (12 insns) -> call to_bytes(spF+12, pA)
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 96#32), (.a0, .val pA), (.a1, .val pB), (.ra, .val ra)]
  have hAg0 : r0.agrees ⟨.word spF 24 fW0, .empty, .empty, .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp.trans hSpAdd.symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hA1, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let sumP1 (cs : CryptoSymStateV2) :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
     (cs.regs.get .ra).eval, getCalleeRegs cs.regs, getMem1Ok cs.mem,
     wordAtIdx 19 cs.mem.r0, wordAtIdx 20 cs.mem.r0, wordAtIdx 21 cs.mem.r0,
     wordAtIdx 22 cs.mem.r0, wordAtIdx 23 cs.mem.r0)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hP1, hR1, hM1⟩, hE1⟩ :=
    symV2_ckpt env tr_fe_ct_eq_p1 chk_ct_eq_p1
      (cs0 := ⟨PC_FE2625_CT_EQ, r0, ⟨.word spF 24 fW0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      sumP1
      (PC_FE2625_TO_BYTES, spF + 0#32, spF + 12#32, 0#32 + pA, 0x6000f0ca#32,
       { rfCalleeRegs rf0 with s2 := 0#32 + pB, s3 := spF + 12#32 },
       ⟨some (spF, 24), true, true, true, true, true⟩,
       rf0.X19, rf0.X18, rf0.X9, rf0.X8, ra)
      ⟨hPc, hAg0, hM0⟩ rfl
  obtain ⟨fW1, hfW1⟩ := mem1_unpack (congrArg (fun t => t.2.2.2.2.2.2.1) hE1)
  have h1S3 : fW1 19 = rf0.X19 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.1) hE1; dsimp only [sumP1] at h
    rw [hfW1] at h; exact h
  have h1S2 : fW1 20 = rf0.X18 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hE1; dsimp only [sumP1] at h
    rw [hfW1] at h; exact h
  have h1S1 : fW1 21 = rf0.X9 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.1) hE1; dsimp only [sumP1] at h
    rw [hfW1] at h; exact h
  have h1S0 : fW1 22 = rf0.X8 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.1) hE1; dsimp only [sumP1] at h
    rw [hfW1] at h; exact h
  have h1RaS : fW1 23 = ra := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.2) hE1; dsimp only [sumP1] at h
    rw [hfW1] at h; exact h
  have h1Cal : rfCalleeRegs st1.mach.data.regs =
      { rfCalleeRegs rf0 with s2 := pB, s3 := spF + 12#32 } := by
    have h := calleeRegs_rf_eq hR1 (congrArg (fun t => t.2.2.2.2.2.1) hE1)
    dsimp only at h; rw [BitVec.zero_add] at h; exact h
  have hm1Sep := (cryptoMemV2_mk1_unmatch (mem_matches_cast hfW1 hM1)).2
  rw [wordRegionV2_split_at spF 3 21 fW1 (by decide),
      wordRegionV2_split_at (spF + 12#32) 8 13 (fun i => fW1 (3 + i)) (by decide),
      show (spF + 12#32) + BitVec.ofNat 32 (4 * 8) = spF + 44#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_split_at (spF + 44#32) 8 5 (fun i => fW1 (3 + (8 + i))) (by decide),
      show (spF + 44#32) + BitVec.ofNat 32 (4 * 8) = spF + 76#32 by
        rw [BitVec.add_assoc]; rfl] at hm1Sep
  obtain ⟨bA0, hbA0⟩ := wordRegionV2_exists_byte (spF + 12#32) 8 (fun i => fW1 (3 + i))
  obtain ⟨bB0, hbB0⟩ := wordRegionV2_exists_byte (spF + 44#32) 8 (fun i => fW1 (3 + (8 + i)))
  rw [hbA0, hbB0, show 4 * 8 = 32 from rfl,
      show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl] at hm1Sep
  let saveW : Nat → BitVec 32 := fun i => fW1 (3 + (8 + (8 + i)))
  have h12 : (12#32 : BitVec 32).toNat = 12 := rfl
  have h44 : (44#32 : BitVec 32).toNat = 44 := rfl
  have h76 : (76#32 : BitVec 32).toNat = 76 := rfl
  have hBufAVal : ∀ b, (CryptoRegionV2.byte (spF + 12#32) 32 b).Valid := fun _ => by
    change (spF + 12#32).toNat + 32 ≤ 2 ^ 32
    rw [bv32_add_toNat_noWrap _ _ (by rw [hSpFNat, h12]; omega), hSpFNat, h12]; omega
  have hBufBVal : ∀ b, (CryptoRegionV2.byte (spF + 44#32) 32 b).Valid := fun _ => by
    change (spF + 44#32).toNat + 32 ≤ 2 ^ 32
    rw [bv32_add_toNat_noWrap _ _ (by rw [hSpFNat, h44]; omega), hSpFNat, h44]; omega
  have hSaveVal : (CryptoRegionV2.word (spF + 76#32) 5 saveW).Valid := by
    have hN : (spF + 76#32).toNat = spBase.toNat + 236 := by
      rw [bv32_add_toNat_noWrap _ _ (by rw [hSpFNat, h76]; omega), hSpFNat, h76]
    exact ⟨by rw [hN]; omega, by rw [hN]; omega⟩
  -- 2. Call 1: to_bytes(spF + 12, pA) -> bA
  let fRest1 : Mem 32 → Prop :=
    (CryptoRegionV2.word spF 3 fW1).asSep ⋆ (CryptoRegionV2.byte (spF + 44#32) 32 bB0).asSep ⋆
    (CryptoRegionV2.word (spF + 76#32) 5 saveW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame
  obtain ⟨st2, stackW2, bA, hB2, hL2, h2Pc, h2Sp, h2CalForall, hM2, hbAEq, _⟩ :=
    bao1xBoot0_fe2625_to_bytes_correct env st1 fRest1 spBase (spF + 12#32) pA 0x6000f0ca#32
      stackW aW bA0
      (hP1.trans (congrArg pc64 (congrArg Prod.fst hE1)))
      (((hR1 .sp).1.trans (congrArg (fun t => t.2.1) hE1)).trans (BitVec.add_zero spF))
      ((hR1 .a0).1.trans (congrArg (fun t => t.2.2.1) hE1))
      (((hR1 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE1)).trans (BitVec.zero_add pA))
      ((hR1 .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hE1)) (by decide)
      (hCalStVal stackW) (hBufAVal bA0) hAVal
      (sep_ac (by dsimp only [frame0, fRest1, saveW]; ac_rfl) hm1Sep)
  have h2Cal : rfCalleeRegs st2.mach.data.regs =
      { rfCalleeRegs rf0 with s2 := pB, s3 := spF + 12#32 } :=
    (calleeRegs_eq_of_forall h2CalForall).trans h1Cal
  -- 3. tr_fe_ct_eq_p2 (5 insns) -> call to_bytes(spF+44, pB)
  obtain ⟨_, st3, hB3, hL3, ⟨hP3, hR3, hM3⟩, hE3⟩ :=
    symV2_ckpt env tr_fe_ct_eq_p2 chk_ct_eq_p2
      (cs0 := ⟨0x6000f0ca#32, CryptoRegsV2.ofRegFile st2.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_TO_BYTES, st2.mach.data.regs.X2, st2.mach.data.regs.X2 + 44#32,
       0#32 + st2.mach.data.regs.X18, 0x6000f0d8#32,
       { rfCalleeRegs st2.mach.data.regs with s0 := st2.mach.data.regs.X2 + 44#32 }, mEmpV2)
      ⟨h2Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st2.mach.data.dmem⟩ rfl
  have hD3 : st3.mach.data.dmem = st2.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2) hE3) hM3)
  have h3Cal : rfCalleeRegs st3.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := spF + 44#32, s2 := pB, s3 := spF + 12#32 } := by
    have h := calleeRegs_rf_eq hR3 (congrArg (fun t => t.2.2.2.2.2.1) hE3)
    dsimp only at h; rw [show st2.mach.data.regs.X2 = spF from h2Sp, h2Cal] at h; exact h
  -- 4. Call 2: to_bytes(spF + 44, pB) -> bB
  let fRest2 : Mem 32 → Prop :=
    (CryptoRegionV2.word spF 3 fW1).asSep ⋆ (CryptoRegionV2.byte (spF + 12#32) 32 bA).asSep ⋆
    (CryptoRegionV2.word (spF + 76#32) 5 saveW).asSep ⋆ (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame
  obtain ⟨st4, stackW4, bB, hB4, hL4, h4Pc, h4Sp, h4CalForall, hM4, hbBEq, _⟩ :=
    bao1xBoot0_fe2625_to_bytes_correct env st3 fRest2 spBase (spF + 44#32) pB 0x6000f0d8#32
      stackW2 bW bB0
      (hP3.trans (congrArg pc64 (congrArg Prod.fst hE3)))
      ((hR3 .sp).1.trans ((congrArg (fun t => t.2.1) hE3).trans h2Sp))
      ((hR3 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE3).trans
        (by rw [show st2.mach.data.regs.X2 = spF from h2Sp])))
      ((hR3 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE3).trans
        (by rw [show st2.mach.data.regs.X18 = pB from congrArg CalleeRegs.s2 h2Cal,
                BitVec.zero_add])))
      ((hR3 .ra).1.trans (congrArg (fun t => t.2.2.2.2.1) hE3)) (by decide)
      (hCalStVal stackW2) (hBufBVal bB0) hBVal
      (by rw [hD3]; exact sep_ac (by dsimp only [fRest1, fRest2]; ac_rfl) hM2)
  have h4Cal : rfCalleeRegs st4.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := spF + 44#32, s2 := pB, s3 := spF + 12#32 } :=
    (calleeRegs_eq_of_forall h4CalForall).trans h3Cal
  -- 5. tr_fe_ct_eq_init (2 insns) + 32-byte fixed-step-count / branchless loop (640 steps)
  obtain ⟨_, st5, hB5, hL5, ⟨hP5, hR5, hM5⟩, hE5⟩ :=
    symV2_ckpt env tr_fe_ct_eq_init chk_ct_eq_init
      (cs0 := ⟨0x6000f0d8#32, CryptoRegsV2.ofRegFile st4.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, getCalleeRegs cs.regs, cs.mem))
      (0x6000f0de#32, st4.mach.data.regs.X2,
       { rfCalleeRegs st4.mach.data.regs with s1 := 1#32, s2 := st4.mach.data.regs.X2 + 76#32 },
       mEmpV2)
      ⟨h4Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st4.mach.data.dmem⟩ rfl
  have hD5 : st5.mach.data.dmem = st4.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2) hE5) hM5)
  have h5Cal : rfCalleeRegs st5.mach.data.regs =
      { rfCalleeRegs rf0 with
          s0 := spF + 44#32, s1 := 1#32, s2 := spF + 76#32, s3 := spF + 12#32 } := by
    have h := calleeRegs_rf_eq hR5 (congrArg (fun t => t.2.2.1) hE5)
    dsimp only at h; rw [show st4.mach.data.regs.X2 = spF from h4Sp, h4Cal] at h; exact h
  rw [wordRegionV2_split_at spBase 36 4 stackW4 (by decide),
      show BitVec.ofNat 32 (4 * 36) = 144#32 from rfl] at hM4
  obtain ⟨bb0, hbb0⟩ := wordRegionV2_exists_byte (spBase + 144#32) 4 (fun i => stackW4 (36 + i))
  rw [hbb0, show 4 * 4 = 16 from rfl] at hM4
  let loopFrame : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 36 stackW4).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆
    (CryptoRegionV2.word spF 3 fW1).asSep ⋆ (CryptoRegionV2.word (spF + 76#32) 5 saveW).asSep ⋆
    (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame
  let Inv : Nat → MmioState 32 → Prop := fun i s =>
    i ≤ 32 ∧ s.mach.pc = pc64 (if i < 32 then 0x6000f0de#32 else 0x6000f10c#32) ∧
    s.mach.data.regs.get .sp = spF ∧
    rfCalleeRegs s.mach.data.regs =
      { rfCalleeRegs rf0 with
          s0 := (spF + 44#32) + BitVec.ofNat 32 i,
          s1 := if (∀ j < i, bA j = bB j) then 1#32 else 0#32,
          s2 := spF + 76#32, s3 := (spF + 12#32) + BitVec.ofNat 32 i } ∧
    ∃ bb : Nat → UInt8,
      (s.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spBase + 144#32) 16 bb).asSep ⋆
        (CryptoRegionV2.byte (spF + 12#32) 32 bA).asSep ⋆
        (CryptoRegionV2.byte (spF + 44#32) 32 bB).asSep ⋆ loopFrame)
  have hLoopExact : ∀ m i s, i + m ≤ 32 → Inv i s →
      ∃ s', Boot0Steps env (20 * m) s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + m) s' := by
    intro m; induction m with
    | zero => intro i s _ hi; exact ⟨s, MmioByteSteps.refl _, rfl, hi⟩
    | succ m ih =>
      intro i s hle ⟨_, hPcs, hSps, hCals, bb, hMems⟩
      have hiLt : i < 32 := by omega
      simp only [hiLt, ↓reduceIte] at hPcs
      obtain ⟨s1, bb', hBs1, hLs1, hP1', hSp1', hCal1', hM1'⟩ :=
        fe_ct_eq_loop_step env loopFrame spBase rf0 bA bB bb i s hSpWrap hiLt hPcs hSps hCals hMems
      obtain ⟨s2, hBs2, hLs2, hI2'⟩ := ih (i + 1) s1 (by omega)
        ⟨by omega, hP1', hSp1', hCal1', bb', hM1'⟩
      rw [show i + 1 + m = i + (m + 1) by omega] at hI2'
      exact ⟨s2, by rw [show 20 * (m + 1) = 20 + 20 * m by omega]; exact hBs1.trans hBs2,
             hLs2.trans hLs1, hI2'⟩
  have hInv0 : Inv 0 st5 := by
    refine ⟨by decide, hP5.trans (congrArg pc64 (congrArg Prod.fst hE5)),
      (hR5 .sp).1.trans ((congrArg (fun t => t.2.1) hE5).trans h4Sp), ?_, bb0,
      by rw [hD5]; exact sep_ac (by dsimp only [fRest2, loopFrame]; ac_rfl) hM4⟩
    have h0 : ∀ j < 0, bA j = bB j := fun _ hj => absurd hj (Nat.not_lt_zero _)
    rw [h5Cal, ite_eq_left h0, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero,
        BitVec.add_zero]
  obtain ⟨st6, hB6, hL6, _, h6Pc, h6Sp, h6Cal, bb6, hM6⟩ := hLoopExact 32 0 st5 (by decide) hInv0
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at h6Pc h6Cal
  -- 6. tr_fe_ct_eq_epil (9 insns) + tail-call subtle::black_box (5 insns)
  let m6 : CryptoMemV2 := ⟨.word (spF + 76#32) 5 saveW, .empty, .empty, .empty, .empty, .empty⟩
  let fEpil : Mem 32 → Prop :=
    (CryptoRegionV2.byte (spBase + 144#32) 16 bb6).asSep ⋆
    (CryptoRegionV2.byte (spF + 12#32) 32 bA).asSep ⋆
    (CryptoRegionV2.byte (spF + 44#32) 32 bB).asSep ⋆
    (CryptoRegionV2.word spBase 36 stackW4).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆
    (CryptoRegionV2.word spF 3 fW1).asSep ⋆ (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame
  have hM6Save : m6.Matches fEpil st6.mach.data.dmem :=
    cryptoMemV2_mk1_matches hSaveVal (sep_ac (by dsimp only [loopFrame, fEpil]; ac_rfl) hM6)
  let r6 := mkCryptoRegsV2 st6.mach.data.regs
    [(.sp, .ptr 0 (spF + 76#32) ((-76 : Int64).toBitVec.setWidth 32))]
  have hAg6 : r6.agrees m6 st6.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl
    refine ⟨Reg.noConfusion, ?_, rfl⟩
    have hBack : (spF + 76#32) + (-76 : Int64).toBitVec.setWidth 32 = spF := by
      rw [BitVec.add_assoc spF 76#32,
          show (76#32 : BitVec 32) + (-76 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
    exact h6Sp.trans hBack.symm
  let eqAll : BitVec 32 := st6.mach.data.regs.X9
  have hEqAll : eqAll = if fe2625Val (fun i => aW i.val) % p25519 =
      fe2625Val (fun i => bW i.val) % p25519 then 1#32 else 0#32 := by
    have h6S1 := congrArg CalleeRegs.s1 h6Cal
    dsimp only [eqAll, rfCalleeRegs] at h6S1 ⊢
    rw [h6S1]
    have hIff : (∀ j < 32, bA j = bB j) ↔
        fe2625Val (fun i => aW i.val) % p25519 = fe2625Val (fun i => bW i.val) % p25519 := by
      rw [← hbAEq, ← hbBEq]
      constructor
      · intro h
        exact congrArg leBytesToNat (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))
      · exact leBytesToNat_inj_len 32 bA bB
    by_cases h : ∀ j < 32, bA j = bB j
    · rw [ite_eq_left h, ite_eq_left (hIff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun heq => h (hIff.mpr heq))]
  obtain ⟨_, st7, hB7, hL7, ⟨hP7, hR7, hM7⟩, hE7⟩ :=
    symV2_ckpt env tr_fe_ct_eq_epil chk_ct_eq_epil (cs0 := ⟨0x6000f10c#32, r6, m6⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .ra).eval,
        getCalleeRegs cs.regs, cs.mem))
      (PC_SUBTLE_BLACK_BOX, (spF + 76#32) + 20#32, st6.mach.data.regs.X9 &&& 255#32, saveW 4,
       { rfCalleeRegs st6.mach.data.regs with
           s0 := saveW 3, s1 := saveW 2, s2 := saveW 1, s3 := saveW 0 }, m6)
      ⟨h6Pc, hAg6, hM6Save⟩ rfl
  have h7Sp : st7.mach.data.regs.get .sp = (spBase + 240#32) + 16#32 := by
    rw [(hR7 .sp).1.trans (congrArg (fun t => t.2.1) hE7)]; dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have h7A0 : st7.mach.data.regs.get .a0 = eqAll := by
    rw [(hR7 .a0).1.trans (congrArg (fun t => t.2.2.1) hE7)]
    change eqAll &&& 255#32 = eqAll
    rw [hEqAll]
    by_cases h : fe2625Val (fun i => aW i.val) % p25519 = fe2625Val (fun i => bW i.val) % p25519
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; rfl
  have h7Cal : rfCalleeRegs st7.mach.data.regs = rfCalleeRegs rf0 := by
    have h := calleeRegs_rf_eq hR7 (congrArg (fun t => t.2.2.2.2.1) hE7); dsimp only at h
    rw [h6Cal, show saveW 3 = rf0.X8 from h1S0, show saveW 2 = rf0.X9 from h1S1,
        show saveW 1 = rf0.X18 from h1S2, show saveW 0 = rf0.X19 from h1S3] at h; exact h
  have hm7Sep := (cryptoMemV2_mk1_unmatch
    (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2) hE7) hM7)).2
  rw [wordRegionV2_split_at (spF + 76#32) 1 4 saveW (by decide),
      show (spF + 76#32) + BitVec.ofNat 32 (4 * 1) = spBase + 240#32 by
        dsimp only [spF]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl] at hm7Sep
  obtain ⟨bbEnd0, hbbEnd0⟩ := wordRegionV2_exists_byte (spBase + 240#32) 4 (fun i => saveW (1 + i))
  rw [hbbEnd0, show 4 * 4 = 16 from rfl] at hm7Sep
  have h240 : (240#32 : BitVec 32).toNat = 240 := rfl
  have hBbEndVal : (CryptoRegionV2.byte (spBase + 240#32) 16 bbEnd0).Valid := by
    change (spBase + 240#32).toNat + 16 ≤ 2 ^ 32
    rw [bv32_add_toNat_noWrap _ _ (by rw [h240]; omega), h240]; omega
  let fBbEnd : Mem 32 → Prop := (CryptoRegionV2.word (spF + 76#32) 1 saveW).asSep ⋆ fEpil
  obtain ⟨st8, bbEnd, hB8, hL8, h8Pc, h8Sp, h8A0, h8CalF, hM8⟩ :=
    subtle_black_box_framed env st7 fBbEnd (spBase + 240#32) bbEnd0 eqAll ra
      (hP7.trans (congrArg pc64 (congrArg Prod.fst hE7))) h7Sp h7A0
      ((hR7 .ra).1.trans ((congrArg (fun t => t.2.2.2.1) hE7).trans h1RaS)) hRaAl hBbEndVal
      (sep_ac (by dsimp only [fBbEnd]; ac_rfl) hm7Sep)
  obtain ⟨b36, hb36⟩ := wordRegionV2_exists_byte spBase 36 stackW4
  obtain ⟨bP3, hbP3⟩ := wordRegionV2_exists_byte spF 3 fW1
  obtain ⟨bSv1, hbSv1⟩ := wordRegionV2_exists_byte (spF + 76#32) 1 saveW
  let stackB' : Nat → UInt8 := fun i =>
    if i < 144 then b36 i else if i < 160 then bb6 (i - 144) else if i < 172 then bP3 (i - 160)
    else if i < 204 then bA (i - 172) else if i < 236 then bB (i - 204)
    else if i < 240 then bSv1 (i - 236) else bbEnd (i - 240)
  have hReStack : (CryptoRegionV2.byte spBase 256 stackB').asSep =
      (CryptoRegionV2.byte spBase 144 b36).asSep ⋆
      (CryptoRegionV2.byte (spBase + 144#32) 16 bb6).asSep ⋆
      (CryptoRegionV2.byte spF 12 bP3).asSep ⋆
      (CryptoRegionV2.byte (spF + 12#32) 32 bA).asSep ⋆
      (CryptoRegionV2.byte (spF + 44#32) 32 bB).asSep ⋆
      (CryptoRegionV2.byte (spF + 76#32) 4 bSv1).asSep ⋆
      (CryptoRegionV2.byte (spBase + 240#32) 16 bbEnd).asSep := by
    rw [byteRegionV2_split_at spBase 144 112 stackB' (by decide),
        byteRegionV2_split_at (spBase + 144#32) 16 96 _ (by decide),
        show (spBase + 144#32) + BitVec.ofNat 32 16 = spF by
          dsimp only [spF]; rw [BitVec.add_assoc]; rfl,
        byteRegionV2_split_at spF 12 84 _ (by decide),
        byteRegionV2_split_at (spF + 12#32) 32 52 _ (by decide),
        show (spF + 12#32) + BitVec.ofNat 32 32 = spF + 44#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_split_at (spF + 44#32) 32 20 _ (by decide),
        show (spF + 44#32) + BitVec.ofNat 32 32 = spF + 76#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_split_at (spF + 76#32) 4 16 _ (by decide),
        show (spF + 76#32) + BitVec.ofNat 32 4 = spBase + 240#32 by
          dsimp only [spF]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    simp only [← Std.ExtHashMap.sep_assoc]
    have c0 := byteRegionV2_congr spBase 144 stackB' b36
      (fun i hi => by dsimp only [stackB']; simp [hi])
    have c1 := byteRegionV2_congr (spBase + 144#32) 16 (fun i => stackB' (144 + i)) bb6
      (fun i hi => by
        dsimp only [stackB']; simp [show ¬(144 + i < 144) by omega, show 144 + i < 160 by omega])
    have c2 := byteRegionV2_congr spF 12 (fun i => stackB' (144 + (16 + i))) bP3 (fun i hi => by
      dsimp only [stackB']; rw [show 144 + (16 + i) = 160 + i by omega]
      simp [show ¬(160 + i < 144) by omega, show ¬(160 + i < 160) by omega,
            show 160 + i < 172 by omega])
    have c3 := byteRegionV2_congr (spF + 12#32) 32 (fun i => stackB' (144 + (16 + (12 + i)))) bA
      (fun i hi => by
        dsimp only [stackB']; rw [show 144 + (16 + (12 + i)) = 172 + i by omega]
        simp [show ¬(172 + i < 144) by omega, show ¬(172 + i < 160) by omega,
              show ¬(172 + i < 172) by omega, show 172 + i < 204 by omega])
    have c4 := byteRegionV2_congr (spF + 44#32) 32
      (fun i => stackB' (144 + (16 + (12 + (32 + i))))) bB (fun i hi => by
        dsimp only [stackB']; rw [show 144 + (16 + (12 + (32 + i))) = 204 + i by omega]
        simp [show ¬(204 + i < 144) by omega, show ¬(204 + i < 160) by omega,
              show ¬(204 + i < 172) by omega, show ¬(204 + i < 204) by omega,
              show 204 + i < 236 by omega])
    have c5 := byteRegionV2_congr (spF + 76#32) 4
      (fun i => stackB' (144 + (16 + (12 + (32 + (32 + i)))))) bSv1 (fun i hi => by
        dsimp only [stackB']; rw [show 144 + (16 + (12 + (32 + (32 + i)))) = 236 + i by omega]
        simp [show ¬(236 + i < 144) by omega, show ¬(236 + i < 160) by omega,
              show ¬(236 + i < 172) by omega, show ¬(236 + i < 204) by omega,
              show ¬(236 + i < 236) by omega, show 236 + i < 240 by omega])
    have c6 := byteRegionV2_congr (spBase + 240#32) 16
      (fun i => stackB' (144 + (16 + (12 + (32 + (32 + (4 + i))))))) bbEnd (fun i hi => by
        dsimp only [stackB']
        rw [show 144 + (16 + (12 + (32 + (32 + (4 + i))))) = 240 + i by omega]
        simp [show ¬(240 + i < 144) by omega, show ¬(240 + i < 160) by omega,
              show ¬(240 + i < 172) by omega, show ¬(240 + i < 204) by omega,
              show ¬(240 + i < 236) by omega, show ¬(240 + i < 240) by omega])
    rw [c0, c1, c2, c3, c4, c5, c6]
  have hFinalMem : st8.mach.data.dmem =⋆
      (CryptoRegionV2.byte spBase 256 stackB').asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame := by
    rw [hReStack]; dsimp only [fBbEnd, fEpil] at hM8
    rw [hb36, hbP3, hbSv1, show 4 * 36 = 144 from rfl, show 4 * 3 = 12 from rfl,
        show 4 * 1 = 4 from rfl] at hM8
    exact sep_ac (by ac_rfl) hM8
  have hEqAnd : eqAll &&& 255#32 = eqAll := by
    rw [hEqAll]
    by_cases h : fe2625Val (fun i => aW i.val) % p25519 = fe2625Val (fun i => bW i.val) % p25519
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; rfl
  have hA0Final : st8.mach.data.regs.get .a0 =
      if fe2625Val (fun i => aW i.val) % p25519 = fe2625Val (fun i => bW i.val) % p25519
      then 1#32 else 0#32 := h8A0.trans (hEqAnd.trans hEqAll)
  refine ⟨st8, stackB',
    ((((((hB1.trans hB2).trans hB3).trans hB4).trans hB5).trans hB6).trans hB7).trans hB8,
    hL8.trans (hL7.trans (hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1)))))),
    h8Pc, by rw [h8Sp, BitVec.add_assoc]; rfl, hA0Final,
    fun r hr => (h8CalF r hr).trans (calleeRegs_to_forall h7Cal r hr), hFinalMem⟩


/-! ## 3. `CompletedPoint::{as_projective, as_extended}` (`0x6001_0db8`, `0x6001_0f6a`) -/

private noncomputable def tr_as_proj_1 : List (BitVec 32 × Nat × Operation) := [
  (0x60010db8#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60010dba#32, 2, .SW .ra ⟨.sp, (.int64 12)⟩),
  (0x60010dbc#32, 2, .SW .s0 ⟨.sp, (.int64 8)⟩), (0x60010dbe#32, 2, .SW .s1 ⟨.sp, (.int64 4)⟩),
  (0x60010dc0#32, 2, .SW .s2 ⟨.sp, (.int64 0)⟩), (0x60010dc2#32, 2, .ADD .s0 .x0 .a1),
  (0x60010dc4#32, 2, .ADD .s1 .x0 .a0), (0x60010dc6#32, 4, .ADDI .s2 .a1 (.int64 120)),
  (0x60010dca#32, 2, .ADD .a2 .x0 .s2), (0x60010dcc#32, 4, .AUIPC .ra (.int64 0xfffff)),
  (0x60010dd0#32, 4, .JALR .ra .ra (.int64 (-1948)))
]
private noncomputable def tr_as_proj_2 : List (BitVec 32 × Nat × Operation) := [
  (0x60010dd4#32, 4, .ADDI .a1 .s0 (.int64 40)), (0x60010dd8#32, 4, .ADDI .s0 .s0 (.int64 80)),
  (0x60010ddc#32, 4, .ADDI .a0 .s1 (.int64 40)), (0x60010de0#32, 2, .ADD .a2 .x0 .s0),
  (0x60010de2#32, 4, .AUIPC .ra (.int64 0xfffff)),
  (0x60010de6#32, 4, .JALR .ra .ra (.int64 (-1970)))
]
private noncomputable def tr_as_proj_3 : List (BitVec 32 × Nat × Operation) := [
  (0x60010dea#32, 4, .ADDI .a0 .s1 (.int64 80)), (0x60010dee#32, 2, .ADD .a1 .x0 .s0),
  (0x60010df0#32, 2, .ADD .a2 .x0 .s2), (0x60010df2#32, 2, .LW .ra ⟨.sp, (.int64 12)⟩),
  (0x60010df4#32, 2, .LW .s0 ⟨.sp, (.int64 8)⟩), (0x60010df6#32, 2, .LW .s1 ⟨.sp, (.int64 4)⟩),
  (0x60010df8#32, 2, .LW .s2 ⟨.sp, (.int64 0)⟩), (0x60010dfa#32, 2, .ADDI .sp .sp (.int64 16)),
  (0x60010dfc#32, 4, .AUIPC .t1 (.int64 0xfffff)),
  (0x60010e00#32, 4, .JALR .x0 .t1 (.int64 (-1996)))
]
private noncomputable def tr_as_ext_1 : List (BitVec 32 × Nat × Operation) := [
  (0x60010f6a#32, 2, .ADDI .sp .sp (.int64 (-32))), (0x60010f6c#32, 2, .SW .ra ⟨.sp, (.int64 28)⟩),
  (0x60010f6e#32, 2, .SW .s0 ⟨.sp, (.int64 24)⟩), (0x60010f70#32, 2, .SW .s1 ⟨.sp, (.int64 20)⟩),
  (0x60010f72#32, 2, .SW .s2 ⟨.sp, (.int64 16)⟩), (0x60010f74#32, 2, .SW .s3 ⟨.sp, (.int64 12)⟩),
  (0x60010f76#32, 2, .SW .s4 ⟨.sp, (.int64 8)⟩), (0x60010f78#32, 2, .ADD .s0 .x0 .a1),
  (0x60010f7a#32, 2, .ADD .s1 .x0 .a0), (0x60010f7c#32, 4, .ADDI .s2 .a1 (.int64 120)),
  (0x60010f80#32, 2, .ADD .a2 .x0 .s2), (0x60010f82#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60010f86#32, 4, .JALR .ra .ra (.int64 1710))
]
private noncomputable def tr_as_ext_2 : List (BitVec 32 × Nat × Operation) := [
  (0x60010f8a#32, 4, .ADDI .s3 .s0 (.int64 40)), (0x60010f8e#32, 4, .ADDI .s4 .s0 (.int64 80)),
  (0x60010f92#32, 4, .ADDI .a0 .s1 (.int64 40)), (0x60010f96#32, 2, .ADD .a1 .x0 .s3),
  (0x60010f98#32, 2, .ADD .a2 .x0 .s4), (0x60010f9a#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60010f9e#32, 4, .JALR .ra .ra (.int64 1686))
]
private noncomputable def tr_as_ext_3 : List (BitVec 32 × Nat × Operation) := [
  (0x60010fa2#32, 4, .ADDI .a0 .s1 (.int64 80)), (0x60010fa6#32, 2, .ADD .a1 .x0 .s4),
  (0x60010fa8#32, 2, .ADD .a2 .x0 .s2), (0x60010faa#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60010fae#32, 4, .JALR .ra .ra (.int64 1670))
]
private noncomputable def tr_as_ext_4 : List (BitVec 32 × Nat × Operation) := [
  (0x60010fb2#32, 4, .ADDI .a0 .s1 (.int64 120)), (0x60010fb6#32, 2, .ADD .a1 .x0 .s0),
  (0x60010fb8#32, 2, .ADD .a2 .x0 .s3), (0x60010fba#32, 2, .LW .ra ⟨.sp, (.int64 28)⟩),
  (0x60010fbc#32, 2, .LW .s0 ⟨.sp, (.int64 24)⟩), (0x60010fbe#32, 2, .LW .s1 ⟨.sp, (.int64 20)⟩),
  (0x60010fc0#32, 2, .LW .s2 ⟨.sp, (.int64 16)⟩), (0x60010fc2#32, 2, .LW .s3 ⟨.sp, (.int64 12)⟩),
  (0x60010fc4#32, 2, .LW .s4 ⟨.sp, (.int64 8)⟩), (0x60010fc6#32, 2, .ADDI .sp .sp (.int64 32)),
  (0x60010fc8#32, 4, .AUIPC .t1 (.int64 0xffffe)), (0x60010fcc#32, 4, .JALR .x0 .t1 (.int64 1640))
]
private theorem chk_as_proj_1 : boot0CheckTrace tr_as_proj_1 := by decide
private theorem chk_as_proj_2 : boot0CheckTrace tr_as_proj_2 := by decide
private theorem chk_as_proj_3 : boot0CheckTrace tr_as_proj_3 := by decide
private theorem chk_as_ext_1 : boot0CheckTrace tr_as_ext_1 := by decide
private theorem chk_as_ext_2 : boot0CheckTrace tr_as_ext_2 := by decide
private theorem chk_as_ext_3 : boot0CheckTrace tr_as_ext_3 := by decide
private theorem chk_as_ext_4 : boot0CheckTrace tr_as_ext_4 := by decide

/-- **Machine-Code Proof of `CompletedPoint::as_projective` (`0x6001_0db8`) Directly on
`bao1x-boot0.img` (Generalized `Fe2625MulBoundsOk` Input Bounds):**
Covers `proj_double` (`< 2^27`), `ed_add_niels` (`Z < 3 * 2^26`), and `ed_sub_niels`
(`T < 3 * 2^26`) directly without re-reduction! -/
public theorem bao1xBoot0_completedPoint_as_projective_gen (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outX0 outY0 outZ0 inX inY inZ inT : Nat → BitVec 32)
    {Bx By Bz Bt : Nat}
    (hOkXT : Fe2625MulBoundsOk Bx Bt) (hOkYZ : Fe2625MulBoundsOk By Bz)
    (hOkZT : Fe2625MulBoundsOk Bz Bt)
    (hPc : st.mach.pc = pc64 PC_COMPLETED_AS_PROJ)
    (hSp : st.mach.data.regs.get .sp = spBase + 912#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 228 stackW).Valid)
    (hOXV : (CryptoRegionV2.word pOut 10 outX0).Valid)
    (hOYV : (CryptoRegionV2.word (pOut + 40#32) 10 outY0).Valid)
    (hOZV : (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).Valid)
    (hIXV : (CryptoRegionV2.word pIn 10 inX).Valid)
    (hIYV : (CryptoRegionV2.word (pIn + 40#32) 10 inY).Valid)
    (hIZV : (CryptoRegionV2.word (pIn + 80#32) 10 inZ).Valid)
    (hITV : (CryptoRegionV2.word (pIn + 120#32) 10 inT).Valid)
    (hXT : ∀ i < 10, (inX i).toNat < Bx) (hYT : ∀ i < 10, (inY i).toNat < By)
    (hZT : ∀ i < 10, (inZ i).toNat < Bz) (hTT : ∀ i < 10, (inT i).toNat < Bt)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 228 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame)) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outX outY outZ : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 912#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 228 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outX).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
        (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
        (CryptoRegionV2.word pIn 10 inX).asSep ⋆
        (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
        (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
        (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) ∧
      fe2625Val (fun i => outX i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outY i.val) % p25519 =
        (fe2625Val (fun i => inY i.val) * fe2625Val (fun i => inZ i.val)) % p25519 ∧
      fe2625Val (fun i => outZ i.val) % p25519 =
        (fe2625Val (fun i => inZ i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outX i.val) ∧ Fe2625TightBound (fun i => outY i.val) ∧
      Fe2625TightBound (fun i => outZ i.val) := by
  let rf0 := st.mach.data.regs
  let spF := spBase + 896#32
  have hSpAdd : spF + 16#32 = spBase + 912#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSplitV := wordRegionV2_valid_split (n1 := 224) (n2 := 4) (by decide) hSpVal
  have hSt224V : ∀ w, (CryptoRegionV2.word spBase 224 w).Valid := fun _ => hSplitV.1
  have hFr4V : ∀ w, (CryptoRegionV2.word spF 4 w).Valid := fun _ => hSplitV.2
  rw [wordRegionV2_split_at spBase 224 4 stackW (by decide),
      show BitVec.ofNat 32 (4 * 224) = 896#32 from rfl] at hMem
  let fW0 : Nat → BitVec 32 := fun i => stackW (224 + i)
  let rest0 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
    (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
    (CryptoRegionV2.word pIn 10 inX).asSep ⋆ (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
    (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
    (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame
  have hM0 : (CryptoMemV2.mk (.word spF 4 fW0) .empty .empty .empty .empty .empty).Matches
      rest0 st.mach.data.dmem :=
    cryptoMemV2_mk1_matches (hFr4V fW0) (sep_ac (by dsimp only [rest0, spF, fW0]; ac_rfl) hMem)
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 16#32), (.a0, .val pOut), (.a1, .val pIn), (.ra, .val ra)]
  have hAg0 : r0.agrees ⟨.word spF 4 fW0, .empty, .empty, .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp.trans hSpAdd.symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hA1, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  -- 1. tr_as_proj_1 -> mul(pOut, pIn, pIn+120)
  let sum1 (cs : CryptoSymStateV2) :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
     (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, getMem1Ok cs.mem,
     wordAtIdx 0 cs.mem.r0, wordAtIdx 1 cs.mem.r0, wordAtIdx 2 cs.mem.r0, wordAtIdx 3 cs.mem.r0)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hP1, hR1, hM1⟩, hE1⟩ :=
    symV2_ckpt env tr_as_proj_1 chk_as_proj_1
      (cs0 := ⟨PC_COMPLETED_AS_PROJ, r0, ⟨.word spF 4 fW0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      sum1
      (PC_FE2625_MUL, spF + 0#32, pOut, pIn, 0#32 + (pIn + 120#32), 0x60010dd4#32,
       { rfCalleeRegs rf0 with s0 := 0#32 + pIn, s1 := 0#32 + pOut, s2 := pIn + 120#32 },
       ⟨some (spF, 4), true, true, true, true, true⟩, rf0.X18, rf0.X9, rf0.X8, ra)
      ⟨hPc, hAg0, hM0⟩ rfl
  obtain ⟨fW1, hfW1⟩ := mem1_unpack (congrArg (fun t => t.2.2.2.2.2.2.2.1) hE1)
  have h1S2 : fW1 0 = rf0.X18 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hE1; dsimp only [sum1] at h
    rw [hfW1] at h; exact h
  have h1S1 : fW1 1 = rf0.X9 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.1) hE1; dsimp only [sum1] at h
    rw [hfW1] at h; exact h
  have h1S0 : fW1 2 = rf0.X8 := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.1) hE1; dsimp only [sum1] at h
    rw [hfW1] at h; exact h
  have h1RaS : fW1 3 = ra := by
    have h := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.2) hE1; dsimp only [sum1] at h
    rw [hfW1] at h; exact h
  have h1Cal : rfCalleeRegs st1.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pIn, s1 := pOut, s2 := pIn + 120#32 } := by
    have h := calleeRegs_rf_eq hR1 (congrArg (fun t => t.2.2.2.2.2.2.1) hE1)
    dsimp only at h; rw [BitVec.zero_add, BitVec.zero_add] at h; exact h
  have hm1Sep := (cryptoMemV2_mk1_unmatch (mem_matches_cast hfW1 hM1)).2
  let fP1 : Mem 32 → Prop :=
    (CryptoRegionV2.word spF 4 fW1).asSep ⋆
    (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
    (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
    (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆ frame
  obtain ⟨st2, stW2, outX, hB2, hL2, h2Pc, h2Sp, h2CalF, hM2, hXMod, hXT'⟩ :=
    fe2625_mul_gen env st1 fP1 spBase pOut pIn (pIn + 120#32) stackW outX0 inX inT 0x60010dd4#32
      hOkXT
      (hP1.trans (congrArg pc64 (congrArg Prod.fst hE1)))
      (((hR1 .sp).1.trans (congrArg (fun t => t.2.1) hE1)).trans (BitVec.add_zero spF))
      ((hR1 .a0).1.trans (congrArg (fun t => t.2.2.1) hE1))
      ((hR1 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE1))
      (((hR1 .a2).1.trans (congrArg (fun t => t.2.2.2.2.1) hE1)).trans (BitVec.zero_add _))
      ((hR1 .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE1)) (by decide)
      (hSt224V stackW) hOXV hIXV hITV hXT hTT
      (sep_ac (by dsimp only [rest0, fP1]; ac_rfl) hm1Sep)
  have h2Cal : rfCalleeRegs st2.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pIn, s1 := pOut, s2 := pIn + 120#32 } :=
    (calleeRegs_eq_of_forall h2CalF).trans h1Cal
  -- 2. tr_as_proj_2 -> mul(pOut+40, pIn+40, pIn+80)
  obtain ⟨_, st3, hB3, hL3, ⟨hP3, hR3, hM3⟩, hE3⟩ :=
    symV2_ckpt env tr_as_proj_2 chk_as_proj_2
      (cs0 := ⟨0x60010dd4#32, CryptoRegsV2.ofRegFile st2.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_MUL, st2.mach.data.regs.X2, st2.mach.data.regs.X9 + 40#32,
       st2.mach.data.regs.X8 + 40#32, 0#32 + (st2.mach.data.regs.X8 + 80#32), 0x60010dea#32,
       { rfCalleeRegs st2.mach.data.regs with s0 := st2.mach.data.regs.X8 + 80#32 }, mEmpV2)
      ⟨h2Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st2.mach.data.dmem⟩ rfl
  have hD3 : st3.mach.data.dmem = st2.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE3) hM3)
  have h2S0 : st2.mach.data.regs.X8 = pIn := congrArg CalleeRegs.s0 h2Cal
  have h2S1 : st2.mach.data.regs.X9 = pOut := congrArg CalleeRegs.s1 h2Cal
  have h3Cal : rfCalleeRegs st3.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pIn + 80#32, s1 := pOut, s2 := pIn + 120#32 } := by
    have h := calleeRegs_rf_eq hR3 (congrArg (fun t => t.2.2.2.2.2.2.1) hE3)
    dsimp only at h; rw [h2S0, h2Cal] at h; exact h
  let fP2 : Mem 32 → Prop :=
    (CryptoRegionV2.word spF 4 fW1).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
    (CryptoRegionV2.word pIn 10 inX).asSep ⋆
    (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame
  obtain ⟨st4, stW4, outY, hB4, hL4, h4Pc, h4Sp, h4CalF, hM4, hYMod, hYT'⟩ :=
    fe2625_mul_gen env st3 fP2 spBase (pOut + 40#32) (pIn + 40#32) (pIn + 80#32) stW2 outY0
      inY inZ 0x60010dea#32 hOkYZ
      (hP3.trans (congrArg pc64 (congrArg Prod.fst hE3)))
      ((hR3 .sp).1.trans ((congrArg (fun t => t.2.1) hE3).trans h2Sp))
      ((hR3 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE3).trans (by dsimp only; rw [h2S1])))
      ((hR3 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE3).trans (by dsimp only; rw [h2S0])))
      ((hR3 .a2).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE3).trans
        (by dsimp only; rw [h2S0, BitVec.zero_add])))
      ((hR3 .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE3)) (by decide)
      (hSt224V stW2) hOYV hIYV hIZV hYT hZT
      (by rw [hD3]; exact sep_ac (by dsimp only [fP1, fP2]; ac_rfl) hM2)
  have h4Cal : rfCalleeRegs st4.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pIn + 80#32, s1 := pOut, s2 := pIn + 120#32 } :=
    (calleeRegs_eq_of_forall h4CalF).trans h3Cal
  -- 3. tr_as_proj_3 -> tail-call mul(pOut+80, pIn+80, pIn+120) with restored sp = spBase + 912
  let m4 : CryptoMemV2 := ⟨.word spF 4 fW1, .empty, .empty, .empty, .empty, .empty⟩
  let r4 := mkCryptoRegsV2 st4.mach.data.regs [(.sp, .ptr 0 spF 0#32)]
  have hAg4 : r4.agrees m4 st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl
    exact ⟨Reg.noConfusion, h4Sp.trans (BitVec.add_zero spF).symm, rfl⟩
  let fP3 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 224 stW4).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX).asSep ⋆ (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
    (CryptoRegionV2.word pIn 10 inX).asSep ⋆ (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
    (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
    (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame
  have hM4' : m4.Matches fP3 st4.mach.data.dmem :=
    cryptoMemV2_mk1_matches (hFr4V fW1) (sep_ac (by dsimp only [fP2, fP3]; ac_rfl) hM4)
  obtain ⟨_, st5, hB5, hL5, ⟨hP5, hR5, hM5⟩, hE5⟩ :=
    symV2_ckpt env tr_as_proj_3 chk_as_proj_3 (cs0 := ⟨0x60010dea#32, r4, m4⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_MUL, spF + 16#32, st4.mach.data.regs.X9 + 80#32, 0#32 + st4.mach.data.regs.X8,
       0#32 + st4.mach.data.regs.X18, fW1 3,
       { rfCalleeRegs st4.mach.data.regs with s0 := fW1 2, s1 := fW1 1, s2 := fW1 0 }, m4)
      ⟨h4Pc, hAg4, hM4'⟩ rfl
  have h5Cal : rfCalleeRegs st5.mach.data.regs = rfCalleeRegs rf0 := by
    have h := calleeRegs_rf_eq hR5 (congrArg (fun t => t.2.2.2.2.2.2.1) hE5); dsimp only at h
    rw [h4Cal, h1S0, h1S1, h1S2] at h; exact h
  have hm5Sep := (cryptoMemV2_mk1_unmatch
    (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE5) hM5)).2
  let stAll5 : Nat → BitVec 32 := fun i => if i < 224 then stW4 i else fW1 (i - 224)
  have hMerge5 : (CryptoRegionV2.word spBase 224 stW4).asSep ⋆
      (CryptoRegionV2.word spF 4 fW1).asSep = (CryptoRegionV2.word spBase 228 stAll5).asSep :=
    wordRegionV2_merge spBase 224 4 stW4 fW1 (by decide)
  have hSplitTailV :=
    wordRegionV2_valid_split (n1 := 4) (n2 := 224) (w := stAll5) (by decide) hSpVal
  have hTailSp : (spBase + 16#32) + 896#32 = spBase + 912#32 := by rw [BitVec.add_assoc]; rfl
  let fPTail : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 4 stAll5).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX).asSep ⋆ (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
    (CryptoRegionV2.word pIn 10 inX).asSep ⋆
    (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆ frame
  have hm5Tail : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 16#32) 224 (fun i => stAll5 (4 + i))).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ fPTail := by
    have hm : st5.mach.data.dmem =⋆
        ((CryptoRegionV2.word spBase 224 stW4).asSep ⋆ (CryptoRegionV2.word spF 4 fW1).asSep) ⋆
        ((CryptoRegionV2.word pOut 10 outX).asSep ⋆
         (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
         (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
         (CryptoRegionV2.word pIn 10 inX).asSep ⋆ (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
         (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
         (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) :=
      sep_ac (by dsimp only [fP3]; ac_rfl) hm5Sep
    rw [hMerge5, wordRegionV2_split_at spBase 4 224 stAll5 (by decide),
        show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl] at hm
    exact sep_ac (by dsimp only [fPTail]; ac_rfl) hm
  obtain ⟨st6, stW6, outZ, hB6, hL6, h6Pc, h6Sp, h6CalF, hM6, hZMod, hZT'⟩ :=
    fe2625_mul_gen env st5 fPTail (spBase + 16#32) (pOut + 80#32) (pIn + 80#32) (pIn + 120#32)
      (fun i => stAll5 (4 + i)) outZ0 inZ inT ra hOkZT
      (hP5.trans (congrArg pc64 (congrArg Prod.fst hE5)))
      (((hR5 .sp).1.trans (congrArg (fun t => t.2.1) hE5)).trans (hSpAdd.trans hTailSp.symm))
      ((hR5 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE5).trans
        (by rw [show st4.mach.data.regs.X9 = pOut from congrArg CalleeRegs.s1 h4Cal])))
      ((hR5 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE5).trans
        (by rw [show st4.mach.data.regs.X8 = pIn + 80#32 from congrArg CalleeRegs.s0 h4Cal]
            exact BitVec.zero_add _)))
      ((hR5 .a2).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE5).trans
        (by rw [show st4.mach.data.regs.X18 = pIn + 120#32 from congrArg CalleeRegs.s2 h4Cal]
            exact BitVec.zero_add _)))
      ((hR5 .ra).1.trans ((congrArg (fun t => t.2.2.2.2.2.1) hE5).trans h1RaS)) hRaAl
      hSplitTailV.2 hOZV hIZV hITV hZT hTT hm5Tail
  let stackW' : Nat → BitVec 32 := fun i => if i < 4 then stAll5 i else stW6 (i - 4)
  have hFinalMem : st6.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 228 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 10 outX).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame := by
    rw [← wordRegionV2_merge spBase 4 224 stAll5 stW6 (by decide)]
    exact sep_ac (by dsimp only [fPTail]; ac_rfl) hM6
  exact ⟨_, st6, stackW', outX, outY, outZ,
    ((((hB1.trans hB2).trans hB3).trans hB4).trans hB5).trans hB6,
    hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1)))),
    h6Pc, h6Sp.trans hTailSp,
    fun r hr => (h6CalF r hr).trans (calleeRegs_to_forall h5Cal r hr),
    hFinalMem, hXMod, hYMod, hZMod, hXT', hYT', hZT'⟩

/-- `< 2 ^ 27` uniform-bound corollary of `bao1xBoot0_completedPoint_as_projective_gen`. -/
public theorem bao1xBoot0_completedPoint_as_projective_bnd27 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outX0 outY0 outZ0 inX inY inZ inT : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_COMPLETED_AS_PROJ)
    (hSp : st.mach.data.regs.get .sp = spBase + 912#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 228 stackW).Valid)
    (hOXV : (CryptoRegionV2.word pOut 10 outX0).Valid)
    (hOYV : (CryptoRegionV2.word (pOut + 40#32) 10 outY0).Valid)
    (hOZV : (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).Valid)
    (hIXV : (CryptoRegionV2.word pIn 10 inX).Valid)
    (hIYV : (CryptoRegionV2.word (pIn + 40#32) 10 inY).Valid)
    (hIZV : (CryptoRegionV2.word (pIn + 80#32) 10 inZ).Valid)
    (hITV : (CryptoRegionV2.word (pIn + 120#32) 10 inT).Valid)
    (hXT : ∀ i < 10, (inX i).toNat < 2 ^ 27) (hYT : ∀ i < 10, (inY i).toNat < 2 ^ 27)
    (hZT : ∀ i < 10, (inZ i).toNat < 2 ^ 27) (hTT : ∀ i < 10, (inT i).toNat < 2 ^ 27)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 228 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame)) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outX outY outZ : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 912#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 228 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outX).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
        (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
        (CryptoRegionV2.word pIn 10 inX).asSep ⋆
        (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
        (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
        (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) ∧
      fe2625Val (fun i => outX i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outY i.val) % p25519 =
        (fe2625Val (fun i => inY i.val) * fe2625Val (fun i => inZ i.val)) % p25519 ∧
      fe2625Val (fun i => outZ i.val) % p25519 =
        (fe2625Val (fun i => inZ i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outX i.val) ∧ Fe2625TightBound (fun i => outY i.val) ∧
      Fe2625TightBound (fun i => outZ i.val) :=
  bao1xBoot0_completedPoint_as_projective_gen env st frame spBase pOut pIn ra stackW outX0
    outY0 outZ0 inX inY inZ inT ⟨by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    hPc hSp hA0 hA1 hRa hRaAl hSpVal hOXV hOYV hOZV hIXV hIYV hIZV hITV hXT hYT hZT hTT hMem

/-- Backward-compatible `Fe2625TightBound` corollary of
`bao1xBoot0_completedPoint_as_projective_bnd27`. -/
public theorem bao1xBoot0_completedPoint_as_projective_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outX0 outY0 outZ0 inX inY inZ inT : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_COMPLETED_AS_PROJ)
    (hSp : st.mach.data.regs.get .sp = spBase + 912#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 228 stackW).Valid)
    (hOXV : (CryptoRegionV2.word pOut 10 outX0).Valid)
    (hOYV : (CryptoRegionV2.word (pOut + 40#32) 10 outY0).Valid)
    (hOZV : (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).Valid)
    (hIXV : (CryptoRegionV2.word pIn 10 inX).Valid)
    (hIYV : (CryptoRegionV2.word (pIn + 40#32) 10 inY).Valid)
    (hIZV : (CryptoRegionV2.word (pIn + 80#32) 10 inZ).Valid)
    (hITV : (CryptoRegionV2.word (pIn + 120#32) 10 inT).Valid)
    (hXT : Fe2625TightBound (fun i => inX i.val)) (hYT : Fe2625TightBound (fun i => inY i.val))
    (hZT : Fe2625TightBound (fun i => inZ i.val)) (hTT : Fe2625TightBound (fun i => inT i.val))
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 228 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame)) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outX outY outZ : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 912#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 228 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outX).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
        (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
        (CryptoRegionV2.word pIn 10 inX).asSep ⋆
        (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
        (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
        (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) ∧
      fe2625Val (fun i => outX i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outY i.val) % p25519 =
        (fe2625Val (fun i => inY i.val) * fe2625Val (fun i => inZ i.val)) % p25519 ∧
      fe2625Val (fun i => outZ i.val) % p25519 =
        (fe2625Val (fun i => inZ i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outX i.val) ∧ Fe2625TightBound (fun i => outY i.val) ∧
      Fe2625TightBound (fun i => outZ i.val) :=
  bao1xBoot0_completedPoint_as_projective_bnd27 env st frame spBase pOut pIn ra stackW outX0
    outY0 outZ0 inX inY inZ inT hPc hSp hA0 hA1 hRa hRaAl hSpVal hOXV hOYV hOZV hIXV hIYV hIZV
    hITV (fe2625TightBound_lt27 hXT) (fe2625TightBound_lt27 hYT) (fe2625TightBound_lt27 hZT)
    (fe2625TightBound_lt27 hTT) hMem

private theorem completedPoint_as_ext_p12 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outX0 outY0 outZ0 outT0 inX inY inZ inT : Nat → BitVec 32)
    {Bx By Bz Bt : Nat}
    (hOkXT : Fe2625MulBoundsOk Bx Bt) (hOkYZ : Fe2625MulBoundsOk By Bz)
    (hPc : st.mach.pc = pc64 PC_COMPLETED_AS_EXT)
    (hSp : st.mach.data.regs.get .sp = spBase + 928#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpVal : (CryptoRegionV2.word spBase 232 stackW).Valid)
    (hOXV : (CryptoRegionV2.word pOut 10 outX0).Valid)
    (hOYV : (CryptoRegionV2.word (pOut + 40#32) 10 outY0).Valid)
    (hIXV : (CryptoRegionV2.word pIn 10 inX).Valid)
    (hIYV : (CryptoRegionV2.word (pIn + 40#32) 10 inY).Valid)
    (hIZV : (CryptoRegionV2.word (pIn + 80#32) 10 inZ).Valid)
    (hITV : (CryptoRegionV2.word (pIn + 120#32) 10 inT).Valid)
    (hXT : ∀ i < 10, (inX i).toNat < Bx) (hYT : ∀ i < 10, (inY i).toNat < By)
    (hZT : ∀ i < 10, (inZ i).toNat < Bz) (hTT : ∀ i < 10, (inT i).toNat < Bt)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 232 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
      (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame)) :
    let spF := spBase + 896#32
    let rf0 := st.mach.data.regs
    ∃ (k : Nat) (st4 : MmioState 32) (stW4 fW1 outX outY : Nat → BitVec 32),
      Boot0Steps env k st st4 ∧ st4.mmioLog = st.mmioLog ∧ st4.mach.pc = pc64 0x60010fa2#32 ∧
      st4.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st4.mach.data.regs =
        { rfCalleeRegs rf0 with
            s0 := pIn, s1 := pOut, s2 := pIn + 120#32, s3 := pIn + 40#32, s4 := pIn + 80#32 } ∧
      fW1 2 = rf0.X20 ∧ fW1 3 = rf0.X19 ∧ fW1 4 = rf0.X18 ∧ fW1 5 = rf0.X9 ∧
      fW1 6 = rf0.X8 ∧ fW1 7 = ra ∧
      (st4.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stW4).asSep ⋆
        (CryptoRegionV2.word spF 8 fW1).asSep ⋆
        (CryptoRegionV2.word pOut 10 outX).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
        (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
        (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
        (CryptoRegionV2.word pIn 10 inX).asSep ⋆
        (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
        (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
        (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) ∧
      fe2625Val (fun i => outX i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outY i.val) % p25519 =
        (fe2625Val (fun i => inY i.val) * fe2625Val (fun i => inZ i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outX i.val) ∧ Fe2625TightBound (fun i => outY i.val) := by
  intro spF rf0
  have hSpAdd : spF + 32#32 = spBase + 928#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSplitV := wordRegionV2_valid_split (n1 := 224) (n2 := 8) (by decide) hSpVal
  have hSt224V : ∀ w, (CryptoRegionV2.word spBase 224 w).Valid := fun _ => hSplitV.1
  have hFr8V : ∀ w, (CryptoRegionV2.word spF 8 w).Valid := fun _ => hSplitV.2
  rw [wordRegionV2_split_at spBase 224 8 stackW (by decide),
      show BitVec.ofNat 32 (4 * 224) = 896#32 from rfl] at hMem
  let fW0 : Nat → BitVec 32 := fun i => stackW (224 + i)
  let rest0 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
    (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
    (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
    (CryptoRegionV2.word pIn 10 inX).asSep ⋆ (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
    (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
    (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame
  have hM0 : (CryptoMemV2.mk (.word spF 8 fW0) .empty .empty .empty .empty .empty).Matches
      rest0 st.mach.data.dmem :=
    cryptoMemV2_mk1_matches (hFr8V fW0) (sep_ac (by dsimp only [rest0, spF, fW0]; ac_rfl) hMem)
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 32#32), (.a0, .val pOut), (.a1, .val pIn), (.ra, .val ra)]
  have hAg0 : r0.agrees ⟨.word spF 8 fW0, .empty, .empty, .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp.trans hSpAdd.symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hA1, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  -- 1. tr_as_ext_1 -> mul(pOut, pIn, pIn+120)
  let sum1 (cs : CryptoSymStateV2) :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
     (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, getMem1Ok cs.mem,
     (wordAtIdx 2 cs.mem.r0, wordAtIdx 3 cs.mem.r0, wordAtIdx 4 cs.mem.r0,
      wordAtIdx 5 cs.mem.r0, wordAtIdx 6 cs.mem.r0, wordAtIdx 7 cs.mem.r0))
  obtain ⟨cs1, st1, hB1, hL1, ⟨hP1, hR1, hM1⟩, hE1⟩ :=
    symV2_ckpt env tr_as_ext_1 chk_as_ext_1
      (cs0 := ⟨PC_COMPLETED_AS_EXT, r0, ⟨.word spF 8 fW0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      sum1
      (PC_FE2625_MUL, spF + 0#32, pOut, pIn, 0#32 + (pIn + 120#32), 0x60010f8a#32,
       { rfCalleeRegs rf0 with s0 := 0#32 + pIn, s1 := 0#32 + pOut, s2 := pIn + 120#32 },
       ⟨some (spF, 8), true, true, true, true, true⟩,
       (rf0.X20, rf0.X19, rf0.X18, rf0.X9, rf0.X8, ra))
      ⟨hPc, hAg0, hM0⟩ rfl
  obtain ⟨fW1, hfW1⟩ := mem1_unpack (congrArg (fun t => t.2.2.2.2.2.2.2.1) hE1)
  have h1Sw := congrArg (fun t => t.2.2.2.2.2.2.2.2) hE1
  dsimp only [sum1] at h1Sw; rw [hfW1] at h1Sw; dsimp only [wordAtIdx] at h1Sw
  have h1S4 : fW1 2 = rf0.X20 := congrArg Prod.fst h1Sw
  have h1S3 : fW1 3 = rf0.X19 := congrArg (fun t => t.2.1) h1Sw
  have h1S2 : fW1 4 = rf0.X18 := congrArg (fun t => t.2.2.1) h1Sw
  have h1S1 : fW1 5 = rf0.X9 := congrArg (fun t => t.2.2.2.1) h1Sw
  have h1S0 : fW1 6 = rf0.X8 := congrArg (fun t => t.2.2.2.2.1) h1Sw
  have h1RaS : fW1 7 = ra := congrArg (fun t => t.2.2.2.2.2) h1Sw
  have h1Cal : rfCalleeRegs st1.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pIn, s1 := pOut, s2 := pIn + 120#32 } := by
    have h := calleeRegs_rf_eq hR1 (congrArg (fun t => t.2.2.2.2.2.2.1) hE1)
    dsimp only at h; rw [BitVec.zero_add, BitVec.zero_add] at h; exact h
  have hm1Sep := (cryptoMemV2_mk1_unmatch (mem_matches_cast hfW1 hM1)).2
  let fE1 : Mem 32 → Prop :=
    (CryptoRegionV2.word spF 8 fW1).asSep ⋆
    (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
    (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
    (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
    (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆ frame
  obtain ⟨st2, stW2, outX, hB2, hL2, h2Pc, h2Sp, h2CalF, hM2, hXMod, hXT'⟩ :=
    fe2625_mul_gen env st1 fE1 spBase pOut pIn (pIn + 120#32) stackW outX0 inX inT 0x60010f8a#32
      hOkXT
      (hP1.trans (congrArg pc64 (congrArg Prod.fst hE1)))
      (((hR1 .sp).1.trans (congrArg (fun t => t.2.1) hE1)).trans (BitVec.add_zero spF))
      ((hR1 .a0).1.trans (congrArg (fun t => t.2.2.1) hE1))
      ((hR1 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE1))
      (((hR1 .a2).1.trans (congrArg (fun t => t.2.2.2.2.1) hE1)).trans (BitVec.zero_add _))
      ((hR1 .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE1)) (by decide)
      (hSt224V stackW) hOXV hIXV hITV hXT hTT
      (sep_ac (by dsimp only [rest0, fE1]; ac_rfl) hm1Sep)
  have h2Cal : rfCalleeRegs st2.mach.data.regs =
      { rfCalleeRegs rf0 with s0 := pIn, s1 := pOut, s2 := pIn + 120#32 } :=
    (calleeRegs_eq_of_forall h2CalF).trans h1Cal
  -- 2. tr_as_ext_2 -> mul(pOut+40, pIn+40, pIn+80)
  obtain ⟨_, st3, hB3, hL3, ⟨hP3, hR3, hM3⟩, hE3⟩ :=
    symV2_ckpt env tr_as_ext_2 chk_as_ext_2
      (cs0 := ⟨0x60010f8a#32, CryptoRegsV2.ofRegFile st2.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_MUL, st2.mach.data.regs.X2, st2.mach.data.regs.X9 + 40#32,
       0#32 + (st2.mach.data.regs.X8 + 40#32), 0#32 + (st2.mach.data.regs.X8 + 80#32),
       0x60010fa2#32,
       { rfCalleeRegs st2.mach.data.regs with
           s3 := st2.mach.data.regs.X8 + 40#32, s4 := st2.mach.data.regs.X8 + 80#32 }, mEmpV2)
      ⟨h2Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st2.mach.data.dmem⟩ rfl
  have hD3 : st3.mach.data.dmem = st2.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE3) hM3)
  have h2S0 : st2.mach.data.regs.X8 = pIn := congrArg CalleeRegs.s0 h2Cal
  have h2S1 : st2.mach.data.regs.X9 = pOut := congrArg CalleeRegs.s1 h2Cal
  have h3Cal : rfCalleeRegs st3.mach.data.regs =
      { rfCalleeRegs rf0 with
          s0 := pIn, s1 := pOut, s2 := pIn + 120#32, s3 := pIn + 40#32, s4 := pIn + 80#32 } := by
    have h := calleeRegs_rf_eq hR3 (congrArg (fun t => t.2.2.2.2.2.2.1) hE3)
    dsimp only at h; rw [h2S0, h2Cal] at h; exact h
  let fE2 : Mem 32 → Prop :=
    (CryptoRegionV2.word spF 8 fW1).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
    (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
    (CryptoRegionV2.word pIn 10 inX).asSep ⋆
    (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame
  obtain ⟨st4, stW4, outY, hB4, hL4, h4Pc, h4Sp, h4CalF, hM4, hYMod, hYT'⟩ :=
    fe2625_mul_gen env st3 fE2 spBase (pOut + 40#32) (pIn + 40#32) (pIn + 80#32) stW2 outY0
      inY inZ 0x60010fa2#32 hOkYZ
      (hP3.trans (congrArg pc64 (congrArg Prod.fst hE3)))
      ((hR3 .sp).1.trans ((congrArg (fun t => t.2.1) hE3).trans h2Sp))
      ((hR3 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE3).trans (by dsimp only; rw [h2S1])))
      ((hR3 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE3).trans
        (by dsimp only; rw [h2S0, BitVec.zero_add])))
      ((hR3 .a2).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE3).trans
        (by dsimp only; rw [h2S0, BitVec.zero_add])))
      ((hR3 .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE3)) (by decide)
      (hSt224V stW2) hOYV hIYV hIZV hYT hZT
      (by rw [hD3]; exact sep_ac (by dsimp only [fE1, fE2]; ac_rfl) hM2)
  have h4Cal : rfCalleeRegs st4.mach.data.regs =
      { rfCalleeRegs rf0 with
          s0 := pIn, s1 := pOut, s2 := pIn + 120#32, s3 := pIn + 40#32, s4 := pIn + 80#32 } :=
    (calleeRegs_eq_of_forall h4CalF).trans h3Cal
  exact ⟨_, st4, stW4, fW1, outX, outY, ((hB1.trans hB2).trans hB3).trans hB4,
    hL4.trans (hL3.trans (hL2.trans hL1)), h4Pc, h4Sp, h4Cal,
    h1S4, h1S3, h1S2, h1S1, h1S0, h1RaS, sep_ac (by dsimp only [fE2]; ac_rfl) hM4,
    hXMod, hYMod, hXT', hYT'⟩

/-- **Machine-Code Proof of `CompletedPoint::as_extended` (`0x6001_0f6a`) Directly on
`bao1x-boot0.img` (Generalized `Fe2625MulBoundsOk` Input Bounds):**
Covers `proj_double` (`< 2^27`), `ed_add_niels` (`Z < 3 * 2^26`), and `ed_sub_niels`
(`T < 3 * 2^26`) directly without re-reduction! -/
public theorem bao1xBoot0_completedPoint_as_extended_gen (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outX0 outY0 outZ0 outT0 inX inY inZ inT : Nat → BitVec 32)
    {Bx By Bz Bt : Nat}
    (hOkXT : Fe2625MulBoundsOk Bx Bt) (hOkYZ : Fe2625MulBoundsOk By Bz)
    (hOkZT : Fe2625MulBoundsOk Bz Bt) (hOkXY : Fe2625MulBoundsOk Bx By)
    (hPc : st.mach.pc = pc64 PC_COMPLETED_AS_EXT)
    (hSp : st.mach.data.regs.get .sp = spBase + 928#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 232 stackW).Valid)
    (hOXV : (CryptoRegionV2.word pOut 10 outX0).Valid)
    (hOYV : (CryptoRegionV2.word (pOut + 40#32) 10 outY0).Valid)
    (hOZV : (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).Valid)
    (hOTV : (CryptoRegionV2.word (pOut + 120#32) 10 outT0).Valid)
    (hIXV : (CryptoRegionV2.word pIn 10 inX).Valid)
    (hIYV : (CryptoRegionV2.word (pIn + 40#32) 10 inY).Valid)
    (hIZV : (CryptoRegionV2.word (pIn + 80#32) 10 inZ).Valid)
    (hITV : (CryptoRegionV2.word (pIn + 120#32) 10 inT).Valid)
    (hXT : ∀ i < 10, (inX i).toNat < Bx) (hYT : ∀ i < 10, (inY i).toNat < By)
    (hZT : ∀ i < 10, (inZ i).toNat < Bz) (hTT : ∀ i < 10, (inT i).toNat < Bt)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 232 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
      (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame)) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outX outY outZ outT : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 928#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 232 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outX).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
        (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
        (CryptoRegionV2.word (pOut + 120#32) 10 outT).asSep ⋆
        (CryptoRegionV2.word pIn 10 inX).asSep ⋆
        (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
        (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
        (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) ∧
      fe2625Val (fun i => outX i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outY i.val) % p25519 =
        (fe2625Val (fun i => inY i.val) * fe2625Val (fun i => inZ i.val)) % p25519 ∧
      fe2625Val (fun i => outZ i.val) % p25519 =
        (fe2625Val (fun i => inZ i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outT i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inY i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outX i.val) ∧ Fe2625TightBound (fun i => outY i.val) ∧
      Fe2625TightBound (fun i => outZ i.val) ∧ Fe2625TightBound (fun i => outT i.val) := by
  let rf0 := st.mach.data.regs
  let spF := spBase + 896#32
  have hSpAdd : spF + 32#32 = spBase + 928#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSplitV := wordRegionV2_valid_split (n1 := 224) (n2 := 8) (by decide) hSpVal
  have hSt224V : ∀ w, (CryptoRegionV2.word spBase 224 w).Valid := fun _ => hSplitV.1
  have hFr8V : ∀ w, (CryptoRegionV2.word spF 8 w).Valid := fun _ => hSplitV.2
  obtain ⟨k14, st4, stW4, fW1, outX, outY, hB14, hL14, h4Pc, h4Sp, h4Cal,
      h1S4, h1S3, h1S2, h1S1, h1S0, h1RaS, hM4, hXMod, hYMod, hXT', hYT'⟩ :=
    completedPoint_as_ext_p12 env st frame spBase pOut pIn ra stackW outX0 outY0 outZ0 outT0
      inX inY inZ inT hOkXT hOkYZ hPc hSp hA0 hA1 hRa hSpVal hOXV hOYV hIXV hIYV hIZV hITV
      hXT hYT hZT hTT hMem
  -- 3. tr_as_ext_3 -> mul(pOut+80, pIn+80, pIn+120)
  obtain ⟨_, st5, hB5, hL5, ⟨hP5, hR5, hM5⟩, hE5⟩ :=
    symV2_ckpt env tr_as_ext_3 chk_as_ext_3
      (cs0 := ⟨0x60010fa2#32, CryptoRegsV2.ofRegFile st4.mach.data.regs, mEmpV2⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_MUL, st4.mach.data.regs.X2, st4.mach.data.regs.X9 + 80#32,
       0#32 + st4.mach.data.regs.X20, 0#32 + st4.mach.data.regs.X18, 0x60010fb2#32,
       rfCalleeRegs st4.mach.data.regs, mEmpV2)
      ⟨h4Pc, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches st4.mach.data.dmem⟩ rfl
  have hD5 : st5.mach.data.dmem = st4.mach.data.dmem :=
    mEmpV2_dmem_eq (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE5) hM5)
  have h5Cal : rfCalleeRegs st5.mach.data.regs =
      { rfCalleeRegs rf0 with
          s0 := pIn, s1 := pOut, s2 := pIn + 120#32, s3 := pIn + 40#32, s4 := pIn + 80#32 } :=
    (calleeRegs_rf_eq hR5 (congrArg (fun t => t.2.2.2.2.2.2.1) hE5)).trans h4Cal
  let fE3 : Mem 32 → Prop :=
    (CryptoRegionV2.word spF 8 fW1).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX).asSep ⋆
    (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
    (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
    (CryptoRegionV2.word pIn 10 inX).asSep ⋆
    (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆ frame
  obtain ⟨st6, stW6, outZ, hB6, hL6, h6Pc, h6Sp, h6CalF, hM6, hZMod, hZT'⟩ :=
    fe2625_mul_gen env st5 fE3 spBase (pOut + 80#32) (pIn + 80#32) (pIn + 120#32) stW4 outZ0
      inZ inT 0x60010fb2#32 hOkZT
      (hP5.trans (congrArg pc64 (congrArg Prod.fst hE5)))
      ((hR5 .sp).1.trans ((congrArg (fun t => t.2.1) hE5).trans h4Sp))
      ((hR5 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE5).trans
        (by dsimp only; rw [show st4.mach.data.regs.X9 = pOut from congrArg CalleeRegs.s1 h4Cal])))
      ((hR5 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE5).trans
        (by dsimp only
            rw [show st4.mach.data.regs.X20 = pIn + 80#32 from congrArg CalleeRegs.s4 h4Cal,
                BitVec.zero_add])))
      ((hR5 .a2).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE5).trans
        (by dsimp only
            rw [show st4.mach.data.regs.X18 = pIn + 120#32 from congrArg CalleeRegs.s2 h4Cal,
                BitVec.zero_add])))
      ((hR5 .ra).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE5)) (by decide)
      (hSt224V stW4) hOZV hIZV hITV hZT hTT
      (by rw [hD5]; exact sep_ac (by dsimp only [fE3]; ac_rfl) hM4)
  have h6Cal : rfCalleeRegs st6.mach.data.regs =
      { rfCalleeRegs rf0 with
          s0 := pIn, s1 := pOut, s2 := pIn + 120#32, s3 := pIn + 40#32, s4 := pIn + 80#32 } :=
    (calleeRegs_eq_of_forall h6CalF).trans h5Cal
  -- 4. tr_as_ext_4 -> tail-call mul(pOut+120, pIn, pIn+40) with restored sp = spBase + 928
  let m6 : CryptoMemV2 := ⟨.word spF 8 fW1, .empty, .empty, .empty, .empty, .empty⟩
  let r6 := mkCryptoRegsV2 st6.mach.data.regs [(.sp, .ptr 0 spF 0#32)]
  have hAg6 : r6.agrees m6 st6.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl
    exact ⟨Reg.noConfusion, h6Sp.trans (BitVec.add_zero spF).symm, rfl⟩
  let fE4 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 224 stW6).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX).asSep ⋆ (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
    (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
    (CryptoRegionV2.word pIn 10 inX).asSep ⋆ (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
    (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
    (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame
  have hM6' : m6.Matches fE4 st6.mach.data.dmem :=
    cryptoMemV2_mk1_matches (hFr8V fW1) (sep_ac (by dsimp only [fE3, fE4]; ac_rfl) hM6)
  obtain ⟨_, st7, hB7, hL7, ⟨hP7, hR7, hM7⟩, hE7⟩ :=
    symV2_ckpt env tr_as_ext_4 chk_as_ext_4 (cs0 := ⟨0x60010fb2#32, r6, m6⟩)
      (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, getCalleeRegs cs.regs, cs.mem))
      (PC_FE2625_MUL, spF + 32#32, st6.mach.data.regs.X9 + 120#32, 0#32 + st6.mach.data.regs.X8,
       0#32 + st6.mach.data.regs.X19, fW1 7,
       { rfCalleeRegs st6.mach.data.regs with
           s0 := fW1 6, s1 := fW1 5, s2 := fW1 4, s3 := fW1 3, s4 := fW1 2 }, m6)
      ⟨h6Pc, hAg6, hM6'⟩ rfl
  have h7Cal : rfCalleeRegs st7.mach.data.regs = rfCalleeRegs rf0 := by
    have h := calleeRegs_rf_eq hR7 (congrArg (fun t => t.2.2.2.2.2.2.1) hE7); dsimp only at h
    rw [h6Cal, h1S0, h1S1, h1S2, h1S3, h1S4] at h; exact h
  have hm7Sep := (cryptoMemV2_mk1_unmatch
    (mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2) hE7) hM7)).2
  let stAll7 : Nat → BitVec 32 := fun i => if i < 224 then stW6 i else fW1 (i - 224)
  have hMerge7 : (CryptoRegionV2.word spBase 224 stW6).asSep ⋆
      (CryptoRegionV2.word spF 8 fW1).asSep = (CryptoRegionV2.word spBase 232 stAll7).asSep :=
    wordRegionV2_merge spBase 224 8 stW6 fW1 (by decide)
  have hSplitTailV :=
    wordRegionV2_valid_split (n1 := 8) (n2 := 224) (w := stAll7) (by decide) hSpVal
  have hTailSp : (spBase + 32#32) + 896#32 = spBase + 928#32 := by rw [BitVec.add_assoc]; rfl
  let fETail : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 8 stAll7).asSep ⋆
    (CryptoRegionV2.word pOut 10 outX).asSep ⋆ (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
    (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
    (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
    (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame
  have hm7Tail : st7.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 32#32) 224 (fun i => stAll7 (8 + i))).asSep ⋆
      (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆ fETail := by
    have hm : st7.mach.data.dmem =⋆
        ((CryptoRegionV2.word spBase 224 stW6).asSep ⋆ (CryptoRegionV2.word spF 8 fW1).asSep) ⋆
        ((CryptoRegionV2.word pOut 10 outX).asSep ⋆
         (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
         (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
         (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
         (CryptoRegionV2.word pIn 10 inX).asSep ⋆ (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
         (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
         (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) :=
      sep_ac (by dsimp only [fE4]; ac_rfl) hm7Sep
    rw [hMerge7, wordRegionV2_split_at spBase 8 224 stAll7 (by decide),
        show BitVec.ofNat 32 (4 * 8) = 32#32 from rfl] at hm
    exact sep_ac (by dsimp only [fETail]; ac_rfl) hm
  obtain ⟨st8, stW8, outT, hB8, hL8, h8Pc, h8Sp, h8CalF, hM8, hTMod, hTT'⟩ :=
    fe2625_mul_gen env st7 fETail (spBase + 32#32) (pOut + 120#32) pIn (pIn + 40#32)
      (fun i => stAll7 (8 + i)) outT0 inX inY ra hOkXY
      (hP7.trans (congrArg pc64 (congrArg Prod.fst hE7)))
      (((hR7 .sp).1.trans (congrArg (fun t => t.2.1) hE7)).trans (hSpAdd.trans hTailSp.symm))
      ((hR7 .a0).1.trans ((congrArg (fun t => t.2.2.1) hE7).trans
        (by rw [show st6.mach.data.regs.X9 = pOut from congrArg CalleeRegs.s1 h6Cal])))
      ((hR7 .a1).1.trans ((congrArg (fun t => t.2.2.2.1) hE7).trans
        (by rw [show st6.mach.data.regs.X8 = pIn from congrArg CalleeRegs.s0 h6Cal]
            exact BitVec.zero_add _)))
      ((hR7 .a2).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE7).trans
        (by rw [show st6.mach.data.regs.X19 = pIn + 40#32 from congrArg CalleeRegs.s3 h6Cal]
            exact BitVec.zero_add _)))
      ((hR7 .ra).1.trans ((congrArg (fun t => t.2.2.2.2.2.1) hE7).trans h1RaS)) hRaAl
      hSplitTailV.2 hOTV hIXV hIYV hXT hYT hm7Tail
  let stackW' : Nat → BitVec 32 := fun i => if i < 8 then stAll7 i else stW8 (i - 8)
  have hFinalMem : st8.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 232 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 10 outX).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
      (CryptoRegionV2.word (pOut + 120#32) 10 outT).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame := by
    rw [← wordRegionV2_merge spBase 8 224 stAll7 stW8 (by decide)]
    exact sep_ac (by dsimp only [fETail]; ac_rfl) hM8
  exact ⟨_, st8, stackW', outX, outY, outZ, outT,
    (((hB14.trans hB5).trans hB6).trans hB7).trans hB8,
    hL8.trans (hL7.trans (hL6.trans (hL5.trans hL14))),
    h8Pc, h8Sp.trans hTailSp,
    fun r hr => (h8CalF r hr).trans (calleeRegs_to_forall h7Cal r hr),
    hFinalMem, hXMod, hYMod, hZMod, hTMod, hXT', hYT', hZT', hTT'⟩

/-- `< 2 ^ 27` uniform-bound corollary of `bao1xBoot0_completedPoint_as_extended_gen`. -/
public theorem bao1xBoot0_completedPoint_as_extended_bnd27 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outX0 outY0 outZ0 outT0 inX inY inZ inT : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_COMPLETED_AS_EXT)
    (hSp : st.mach.data.regs.get .sp = spBase + 928#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 232 stackW).Valid)
    (hOXV : (CryptoRegionV2.word pOut 10 outX0).Valid)
    (hOYV : (CryptoRegionV2.word (pOut + 40#32) 10 outY0).Valid)
    (hOZV : (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).Valid)
    (hOTV : (CryptoRegionV2.word (pOut + 120#32) 10 outT0).Valid)
    (hIXV : (CryptoRegionV2.word pIn 10 inX).Valid)
    (hIYV : (CryptoRegionV2.word (pIn + 40#32) 10 inY).Valid)
    (hIZV : (CryptoRegionV2.word (pIn + 80#32) 10 inZ).Valid)
    (hITV : (CryptoRegionV2.word (pIn + 120#32) 10 inT).Valid)
    (hXT : ∀ i < 10, (inX i).toNat < 2 ^ 27) (hYT : ∀ i < 10, (inY i).toNat < 2 ^ 27)
    (hZT : ∀ i < 10, (inZ i).toNat < 2 ^ 27) (hTT : ∀ i < 10, (inT i).toNat < 2 ^ 27)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 232 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
      (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame)) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outX outY outZ outT : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 928#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 232 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outX).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
        (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
        (CryptoRegionV2.word (pOut + 120#32) 10 outT).asSep ⋆
        (CryptoRegionV2.word pIn 10 inX).asSep ⋆
        (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
        (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
        (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) ∧
      fe2625Val (fun i => outX i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outY i.val) % p25519 =
        (fe2625Val (fun i => inY i.val) * fe2625Val (fun i => inZ i.val)) % p25519 ∧
      fe2625Val (fun i => outZ i.val) % p25519 =
        (fe2625Val (fun i => inZ i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outT i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inY i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outX i.val) ∧ Fe2625TightBound (fun i => outY i.val) ∧
      Fe2625TightBound (fun i => outZ i.val) ∧ Fe2625TightBound (fun i => outT i.val) :=
  bao1xBoot0_completedPoint_as_extended_gen env st frame spBase pOut pIn ra stackW outX0 outY0
    outZ0 outT0 inX inY inZ inT ⟨by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide⟩ hPc hSp hA0 hA1 hRa hRaAl hSpVal hOXV hOYV hOZV hOTV
    hIXV hIYV hIZV hITV hXT hYT hZT hTT hMem

/-- Backward-compatible `Fe2625TightBound` corollary of
`bao1xBoot0_completedPoint_as_extended_bnd27`. -/
public theorem bao1xBoot0_completedPoint_as_extended_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outX0 outY0 outZ0 outT0 inX inY inZ inT : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_COMPLETED_AS_EXT)
    (hSp : st.mach.data.regs.get .sp = spBase + 928#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 232 stackW).Valid)
    (hOXV : (CryptoRegionV2.word pOut 10 outX0).Valid)
    (hOYV : (CryptoRegionV2.word (pOut + 40#32) 10 outY0).Valid)
    (hOZV : (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).Valid)
    (hOTV : (CryptoRegionV2.word (pOut + 120#32) 10 outT0).Valid)
    (hIXV : (CryptoRegionV2.word pIn 10 inX).Valid)
    (hIYV : (CryptoRegionV2.word (pIn + 40#32) 10 inY).Valid)
    (hIZV : (CryptoRegionV2.word (pIn + 80#32) 10 inZ).Valid)
    (hITV : (CryptoRegionV2.word (pIn + 120#32) 10 inT).Valid)
    (hXT : Fe2625TightBound (fun i => inX i.val)) (hYT : Fe2625TightBound (fun i => inY i.val))
    (hZT : Fe2625TightBound (fun i => inZ i.val)) (hTT : Fe2625TightBound (fun i => inT i.val))
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 232 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outX0).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 outY0).asSep ⋆
      (CryptoRegionV2.word (pOut + 80#32) 10 outZ0).asSep ⋆
      (CryptoRegionV2.word (pOut + 120#32) 10 outT0).asSep ⋆
      (CryptoRegionV2.word pIn 10 inX).asSep ⋆
      (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
      (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
      (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame)) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outX outY outZ outT : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 928#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 232 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outX).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 outY).asSep ⋆
        (CryptoRegionV2.word (pOut + 80#32) 10 outZ).asSep ⋆
        (CryptoRegionV2.word (pOut + 120#32) 10 outT).asSep ⋆
        (CryptoRegionV2.word pIn 10 inX).asSep ⋆
        (CryptoRegionV2.word (pIn + 40#32) 10 inY).asSep ⋆
        (CryptoRegionV2.word (pIn + 80#32) 10 inZ).asSep ⋆
        (CryptoRegionV2.word (pIn + 120#32) 10 inT).asSep ⋆ frame) ∧
      fe2625Val (fun i => outX i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outY i.val) % p25519 =
        (fe2625Val (fun i => inY i.val) * fe2625Val (fun i => inZ i.val)) % p25519 ∧
      fe2625Val (fun i => outZ i.val) % p25519 =
        (fe2625Val (fun i => inZ i.val) * fe2625Val (fun i => inT i.val)) % p25519 ∧
      fe2625Val (fun i => outT i.val) % p25519 =
        (fe2625Val (fun i => inX i.val) * fe2625Val (fun i => inY i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outX i.val) ∧ Fe2625TightBound (fun i => outY i.val) ∧
      Fe2625TightBound (fun i => outZ i.val) ∧ Fe2625TightBound (fun i => outT i.val) :=
  bao1xBoot0_completedPoint_as_extended_bnd27 env st frame spBase pOut pIn ra stackW outX0 outY0
    outZ0 outT0 inX inY inZ inT hPc hSp hA0 hA1 hRa hRaAl hSpVal hOXV hOYV hOZV hOTV hIXV hIYV
    hIZV hITV (fe2625TightBound_lt27 hXT) (fe2625TightBound_lt27 hYT) (fe2625TightBound_lt27 hZT)
    (fe2625TightBound_lt27 hTT) hMem

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
