/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.Arm64.IselLemmas1
import LeanQbe.T.IselStepAttr

/-!
# AArch64 Core Emitter Purity Lemmas (`Arm64.IselCorePure`)

Purity (`isPureInstr` / `isPureUnscaledAddr`) and non-pair-memory (`isPairMemDir = false`)
proofs for the `A2-CORE` emitters:
1. Unscaled offset loads/stores (`armUnscaledAddr?`, `armLoadDirI`, `armStoreDirI`,
   `armLoadSextDirI`).
2. Large-immediate `CCMP`/`CCMN` (`armCcmpImmIns?`).
3. Staged 3-chunk 64-bit constant materialization (`armMovImm3Chunk?`, `armMovImm3I`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

theorem armMovImm3Chunk?_isPure {d : XReg} {c : BitVec 64} {is : List Instr}
    (h : armMovImm3Chunk? d c = some is) :
    is.length ≤ 3 ∧ ∀ i ∈ is, isPureInstr i = true := by
  dsimp only [armMovImm3Chunk?] at h
  split at h
  · cases h
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · split at h
    · cases h
      refine ⟨by simp, fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    · cases h

theorem armMovImm3I_isPure (d : XReg) (c : BitVec 64) :
    (armMovImm3I d c).length ≤ 3 ∧ ∀ i ∈ armMovImm3I d c, isPureInstr i = true := by
  dsimp only [armMovImm3I]
  repeat' (first
    | (refine ⟨by simp, fun i hi => ?_⟩
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl | rfl <;> rfl)
    | split)

theorem armMovImm3I_noPair (d : XReg) (c : BitVec 64) :
    ∀ i ∈ armMovImm3I d c, isPairMemDir (.instr i) = false := by
  dsimp only [armMovImm3I]
  repeat' (first
    | (intro i hi
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl | rfl <;> rfl)
    | split)

/-! ## Staged 3-Chunk 64-Bit Constant Materialization Semantics (`armMovImm3_wp`) -/

private theorem bv64_chunk_getLsbD (v : BitVec 64) {s i : Nat} (hs : s ≤ i) (hlt : i - s < 16)
    (hi : i < 64) :
    (BitVec.ofNat 64 ((v.toNat >>> s) &&& 0xFFFF)).getLsbD (i - s) = v.getLsbD i := by
  simp only [BitVec.getLsbD_ofNat, show i - s < 64 by omega, decide_true, Bool.true_and,
    Nat.testBit_and, Nat.testBit_shiftRight, show s + (i - s) = i by omega,
    show Nat.testBit 0xFFFF (i - s) = true from by
      have : i - s < 16 := hlt; revert this; generalize i - s = j; intro hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    Bool.and_true]
  exact (BitVec.getLsbD_eq_getElem hi).symm ▸ (BitVec.getElem_eq_testBit_toNat v i hi).symm

private theorem bv64_chunk_zero_getLsbD {v : BitVec 64} {s i : Nat}
    (hz : (v.toNat >>> s) &&& 0xFFFF = 0) (hs : s ≤ i) (hlt : i - s < 16) (hi : i < 64) :
    v.getLsbD i = false := by
  rw [← bv64_chunk_getLsbD v hs hlt hi, hz]
  simp

private theorem bv64_mask16_sh_getLsbD {s i : Nat} (hi : i < 64) :
    (0xFFFF#64 <<< s).getLsbD i = decide (s ≤ i ∧ i - s < 16) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hsi : s ≤ i
  · simp only [decide_eq_false (by omega : ¬ i < s), Bool.not_false, Bool.true_and, hsi, true_and]
    by_cases h16 : i - s < 16
    · simp only [h16, decide_true]
      revert h16; generalize i - s = j; intro hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [h16, decide_false, BitVec.getLsbD_ofNat, show i - s < 64 by omega, decide_true,
        Bool.true_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xFFFF < 2 ^ 16)
        (Nat.pow_le_pow_right (by omega) (by omega)))
  · simp [hsi, show i < s by omega]

private theorem movk_not_step (x : BitVec 64) {k s : Nat} (hk : k < 65536) :
    ((~~~x &&& ~~~(0xFFFF#64 <<< s)) ||| (BitVec.ofNat 64 (k ^^^ 0xFFFF) <<< s)) =
      ~~~((x &&& ~~~(0xFFFF#64 <<< s)) ||| (BitVec.ofNat 64 k <<< s)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, bv64_mask16_sh_getLsbD hi]
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hsi : s ≤ i
  · simp only [decide_eq_false (by omega : ¬ i < s), Bool.not_false, Bool.true_and, hsi, true_and]
    by_cases h16 : i - s < 16
    · have hxor : (BitVec.ofNat 64 (k ^^^ 0xFFFF)).getLsbD (i - s) =
          !(BitVec.ofNat 64 k).getLsbD (i - s) := by
        simp only [BitVec.getLsbD_ofNat, show i - s < 64 by omega, decide_true, Bool.true_and,
          Nat.testBit_xor]
        have hf : Nat.testBit 0xFFFF (i - s) = true := by
          revert h16; generalize i - s = j; intro hj
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
            j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf]; simp
      rw [hxor]
      simp only [h16, decide_true, Bool.not_true, Bool.and_false, Bool.false_or]
    · have hk' : k ^^^ 0xFFFF < 65536 := by
        rw [← Nat.mod_eq_of_lt hk]
        exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k (by decide)) (by decide)
      have hge16 : 16 ≤ i - s := by omega
      have hkf : (BitVec.ofNat 64 k).getLsbD (i - s) = false := by
        simp only [BitVec.getLsbD_ofNat, show i - s < 64 by omega, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge16))
      have hk'f : (BitVec.ofNat 64 (k ^^^ 0xFFFF)).getLsbD (i - s) = false := by
        simp only [BitVec.getLsbD_ofNat, show i - s < 64 by omega, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk'
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge16))
      rw [hkf, hk'f]
      simp only [h16, decide_false, Bool.not_false, Bool.and_true, Bool.or_false]
  · simp [hsi, show i < s by omega]

private theorem movk_triple_bits {v : BitVec 64} {s1 s2 s3 : Nat}
    (hz : ∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → s ≠ s3 → (v.toNat >>> s) &&& 0xFFFF = 0) :
    let k1 := (v.toNat >>> s1) &&& 0xFFFF
    let k2 := (v.toNat >>> s2) &&& 0xFFFF
    let k3 := (v.toNat >>> s3) &&& 0xFFFF
    let r1 := BitVec.ofNat 64 k1 <<< s1
    let r2 := (r1 &&& ~~~(0xFFFF#64 <<< s2)) ||| (BitVec.ofNat 64 k2 <<< s2)
    ((r2 &&& ~~~(0xFFFF#64 <<< s3)) ||| (BitVec.ofNat 64 k3 <<< s3)) = v := by
  dsimp only
  have hlt1 : (v.toNat >>> s1) &&& 0xFFFF < 65536 := by
    have := Nat.and_le_right (n := v.toNat >>> s1) (m := 0xFFFF); omega
  have hlt2 : (v.toNat >>> s2) &&& 0xFFFF < 65536 := by
    have := Nat.and_le_right (n := v.toNat >>> s2) (m := 0xFFFF); omega
  have hlt3 : (v.toNat >>> s3) &&& 0xFFFF < 65536 := by
    have := Nat.and_le_right (n := v.toNat >>> s3) (m := 0xFFFF); omega
  have hk_out : ∀ {k s i : Nat}, k < 65536 → i < 64 → ¬(s ≤ i ∧ i - s < 16) →
      (BitVec.ofNat 64 k <<< s).getLsbD i = false := by
    intro k s i hk hi hout
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hsi : s ≤ i
    · have hge : 16 ≤ i - s := by omega
      simp only [decide_eq_false (by omega : ¬ i < s), Bool.not_false, Bool.true_and,
        BitVec.getLsbD_ofNat, show i - s < 64 by omega, decide_true, Bool.true_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    · simp [show i < s by omega]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, bv64_mask16_sh_getLsbD hi]
  by_cases h3 : s3 ≤ i ∧ i - s3 < 16
  · simp only [h3.1, h3.2, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
      BitVec.getLsbD_shiftLeft, hi, decide_eq_false (by omega : ¬ i < s3), Bool.not_false,
      Bool.true_and]
    exact bv64_chunk_getLsbD v h3.1 h3.2 hi
  · rw [hk_out hlt3 hi h3]
    simp only [h3, decide_false, Bool.not_false, Bool.and_true, Bool.or_false]
    by_cases h2 : s2 ≤ i ∧ i - s2 < 16
    · simp only [h2.1, h2.2, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
        BitVec.getLsbD_shiftLeft, hi, decide_eq_false (by omega : ¬ i < s2), Bool.not_false,
        Bool.true_and]
      exact bv64_chunk_getLsbD v h2.1 h2.2 hi
    · rw [hk_out hlt2 hi h2]
      simp only [h2, decide_false, Bool.not_false, Bool.and_true, Bool.or_false]
      by_cases h1 : s1 ≤ i ∧ i - s1 < 16
      · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          decide_eq_false (by omega : ¬ i < s1), Bool.not_false]
        exact bv64_chunk_getLsbD v h1.1 h1.2 hi
      · rw [hk_out hlt1 hi h1]
        symm
        let lane := (i / 16) * 16
        have hlane_mem : lane ∈ [0, 16, 32, 48] := by
          have : i / 16 = 0 ∨ i / 16 = 1 ∨ i / 16 = 2 ∨ i / 16 = 3 := by omega
          rcases this with h | h | h | h <;> simp [lane, h]
        have hlane_le : lane ≤ i := by omega
        have hlane_lt : i - lane < 16 := by omega
        have hne1 : lane ≠ s1 := fun e => h1 (e ▸ ⟨hlane_le, hlane_lt⟩)
        have hne2 : lane ≠ s2 := fun e => h2 (e ▸ ⟨hlane_le, hlane_lt⟩)
        have hne3 : lane ≠ s3 := fun e => h3 (e ▸ ⟨hlane_le, hlane_lt⟩)
        exact bv64_chunk_zero_getLsbD (hz lane hlane_mem hne1 hne2 hne3) hlane_le hlane_lt hi

theorem armMovz3_eq {v : BitVec 64} {k1 k2 k3 : Nat} {sh1 sh2 sh3 : MovShift .W64}
    (h : armNonZeroChunks v = [(k1, sh1), (k2, sh2), (k3, sh3)]) :
    k1 < 65536 ∧ k2 < 65536 ∧ k3 < 65536 ∧
      let r1 := BitVec.ofNat 64 k1 <<< sh1.toNat
      let r2 := (r1 &&& ~~~(0xFFFF#64 <<< sh2.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2.toNat)
      ((r2 &&& ~~~(0xFFFF#64 <<< sh3.toNat)) ||| (BitVec.ofNat 64 k3 <<< sh3.toNat)) = v := by
  dsimp only [armNonZeroChunks] at h
  let p0 := v.toNat &&& 0xFFFF
  let p1 := (v.toNat >>> 16) &&& 0xFFFF
  let p2 := (v.toNat >>> 32) &&& 0xFFFF
  let p3 := (v.toNat >>> 48) &&& 0xFFFF
  have hp0 : p0 = (v.toNat >>> 0) &&& 0xFFFF := by simp [p0]
  have hlt : ∀ s, (v.toNat >>> s) &&& 0xFFFF < 65536 := fun s => by
    have := Nat.and_le_right (n := v.toNat >>> s) (m := 0xFFFF); omega
  have go : ∀ (sh1' sh2' sh3' : MovShift .W64) (s1 s2 s3 : Nat),
      sh1 = sh1' → sh2 = sh2' → sh3 = sh3' →
      sh1'.toNat = s1 → sh2'.toNat = s2 → sh3'.toNat = s3 →
      k1 = (v.toNat >>> s1) &&& 0xFFFF →
      k2 = (v.toNat >>> s2) &&& 0xFFFF →
      k3 = (v.toNat >>> s3) &&& 0xFFFF →
      (∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → s ≠ s3 → (v.toNat >>> s) &&& 0xFFFF = 0) →
      k1 < 65536 ∧ k2 < 65536 ∧ k3 < 65536 ∧
        let r1 := BitVec.ofNat 64 k1 <<< sh1.toNat
        let r2 := (r1 &&& ~~~(0xFFFF#64 <<< sh2.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2.toNat)
        ((r2 &&& ~~~(0xFFFF#64 <<< sh3.toNat)) ||| (BitVec.ofNat 64 k3 <<< sh3.toNat)) = v := by
    rintro sh1' sh2' sh3' s1 s2 s3 rfl rfl rfl rfl rfl rfl rfl rfl rfl hz
    exact ⟨hlt _, hlt _, hlt _, movk_triple_bits hz⟩
  have hz_close : ∀ (s1 s2 s3 : Nat),
      (s1 ≠ 0 → s2 ≠ 0 → s3 ≠ 0 → p0 = 0) →
      (s1 ≠ 16 → s2 ≠ 16 → s3 ≠ 16 → p1 = 0) →
      (s1 ≠ 32 → s2 ≠ 32 → s3 ≠ 32 → p2 = 0) →
      (s1 ≠ 48 → s2 ≠ 48 → s3 ≠ 48 → p3 = 0) →
      ∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → s ≠ s3 → (v.toNat >>> s) &&& 0xFFFF = 0 := by
    intro s1 s2 s3 z0 z1 z2 z3 s hm hn1 hn2 hn3
    rcases (by simpa using hm : s = 0 ∨ s = 16 ∨ s = 32 ∨ s = 48) with rfl | rfl | rfl | rfl
    · exact hp0 ▸ z0 hn1.symm hn2.symm hn3.symm
    · exact z1 hn1.symm hn2.symm hn3.symm
    · exact z2 hn1.symm hn2.symm hn3.symm
    · exact z3 hn1.symm hn2.symm hn3.symm
  by_cases h0 : p0 = 0 <;> by_cases h1 : p1 = 0 <;>
    by_cases h2 : p2 = 0 <;> by_cases h3 : p3 = 0 <;>
    simp only [p0, p1, p2, p3] at h0 h1 h2 h3 <;>
    simp [List.filter_nil, h0, h1, h2, h3] at h
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL16 .LSL32 .LSL48 16 32 48 rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (hz_close 16 32 48 (fun _ _ _ => h0) (fun e _ _ => absurd rfl e)
        (fun _ e _ => absurd rfl e) (fun _ _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL32 .LSL48 0 32 48 rfl rfl rfl rfl rfl rfl
      hp0 rfl rfl (hz_close 0 32 48 (fun e _ _ => absurd rfl e) (fun _ _ _ => h1)
        (fun _ e _ => absurd rfl e) (fun _ _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL16 .LSL48 0 16 48 rfl rfl rfl rfl rfl rfl
      hp0 rfl rfl (hz_close 0 16 48 (fun e _ _ => absurd rfl e) (fun _ e _ => absurd rfl e)
        (fun _ _ _ => h2) (fun _ _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL16 .LSL32 0 16 32 rfl rfl rfl rfl rfl rfl
      hp0 rfl rfl (hz_close 0 16 32 (fun e _ _ => absurd rfl e) (fun _ e _ => absurd rfl e)
        (fun _ _ e => absurd rfl e) (fun _ _ _ => h3))

theorem armMovImm3Chunk_wp [Host] (d : XReg) (c : BitVec 64) {is : List Instr}
    (h : armMovImm3Chunk? d c = some is) (s : MachineData) :
    _root_.Program.wp (emitClean is) (fun s' => s' = wr s d c) (fun _ _ => False) s := by
  dsimp only [armMovImm3Chunk?] at h
  split at h
  · rename_i k1 sh1 k2 sh2 k3 sh3 h3
    cases h
    obtain ⟨hk1, hk2, hk3, heq⟩ := armMovz3_eq h3
    simp only [emitClean_cons, emitClean_nil, armMovzI, armMovkI]
    isel_steps
    · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same, heq]
    · exact hk3
    · exact hk2
    · exact hk1
  · split at h
    · rename_i k1 sh1 k2 sh2 k3 sh3 h3
      cases h
      obtain ⟨hk1, hk2, hk3, heq⟩ := armMovz3_eq h3
      have hk2' : k2 ^^^ 0xFFFF < 65536 := by
        rw [← Nat.mod_eq_of_lt hk2]
        exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k2 (by decide)) (by decide)
      have hk3' : k3 ^^^ 0xFFFF < 65536 := by
        rw [← Nat.mod_eq_of_lt hk3]
        exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k3 (by decide)) (by decide)
      simp only [emitClean_cons, emitClean_nil, armMovnI, armMovkI]
      isel_steps
      · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same]
        rw [movk_not_step _ hk2, movk_not_step _ hk3, heq, BitVec.not_not]
      · exact hk3'
      · exact hk2'
      · exact hk1
    · cases h

theorem armMovImm3_wp [Host] (d : XReg) (c : BitVec 64) (s : MachineData) :
    _root_.Program.wp (emitClean (armMovImm3I d c))
      (fun s' => s' = wr s d c) (fun _ _ => False) s := by
  dsimp only [armMovImm3I]
  split
  · rename_i hc0; have hcz := beq_iff_eq.mp hc0; subst hcz
    simp only [emitClean_cons, emitClean_nil, armMovzI]
    isel_steps
    · simp [BitVec.shiftLeft_zero]
    · decide
  · split
    · rename_i hcm1; have hcm := beq_iff_eq.mp hcm1; subst hcm
      simp only [emitClean_cons, emitClean_nil, armMovnI]
      isel_steps
      · simp [BitVec.shiftLeft_zero]
      · decide
    · split
      · rename_i k sh h1; obtain ⟨hk, heq⟩ := armMovz1_eq h1
        simp only [emitClean_cons, emitClean_nil, armMovzI]
        isel_steps
        · simp [heq]
        · exact hk
      · split
        · rename_i k sh h1; obtain ⟨hk, heq⟩ := armMovz1_eq h1
          simp only [emitClean_cons, emitClean_nil, armMovnI]
          isel_steps
          · rw [heq, BitVec.not_not]
          · exact hk
        · split
          · simp only [emitClean_cons, emitClean_nil]
            isel_steps; rfl
          · split
            · rename_i k1 sh1 k2 sh2 h2; obtain ⟨hk1, hk2, heq⟩ := armMovz2_eq h2
              simp only [emitClean_cons, emitClean_nil, armMovzI, armMovkI]
              isel_steps
              · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same, heq]
              · exact hk2
              · exact hk1
            · rename_i k1 sh1 k2 sh2 k3 sh3 h3; obtain ⟨hk1, hk2, hk3, heq⟩ := armMovz3_eq h3
              simp only [emitClean_cons, emitClean_nil, armMovzI, armMovkI]
              isel_steps
              · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same, heq]
              · exact hk3
              · exact hk2
              · exact hk1
            · split
              · rename_i k1 sh1 k2 sh2 h2; obtain ⟨hk1, hk2, heq⟩ := armMovz2_eq h2
                have hk2' : k2 ^^^ 0xFFFF < 65536 := by
                  rw [← Nat.mod_eq_of_lt hk2]
                  exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k2 (by decide)) (by decide)
                simp only [emitClean_cons, emitClean_nil, armMovnI, armMovkI]
                isel_steps
                · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same]
                  rw [movk_not_step _ hk2, heq, BitVec.not_not]
                · exact hk2'
                · exact hk1
              · rename_i k1 sh1 k2 sh2 k3 sh3 h3; obtain ⟨hk1, hk2, hk3, heq⟩ := armMovz3_eq h3
                have hk2' : k2 ^^^ 0xFFFF < 65536 := by
                  rw [← Nat.mod_eq_of_lt hk2]
                  exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k2 (by decide)) (by decide)
                have hk3' : k3 ^^^ 0xFFFF < 65536 := by
                  rw [← Nat.mod_eq_of_lt hk3]
                  exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k3 (by decide)) (by decide)
                simp only [emitClean_cons, emitClean_nil, armMovnI, armMovkI]
                isel_steps
                · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same]
                  rw [movk_not_step _ hk2, movk_not_step _ hk3, heq, BitVec.not_not]
                · exact hk3'
                · exact hk2'
                · exact hk1
              · simp only [emitClean_cons, emitClean_nil, armIselLdrPoolBvI]
                exact armLdrPoolBv_wp d c s

/-! ## Scratch-Aware Load/Store & `testOp` `NoLab` Theorems -/

theorem armLoadScr_noLab {scr : List (Reg × BitVec 64)} {t : Ty} {rd : Reg} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armLoadScr scr t rd a = some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadZextIdxScr_noLab {scr : List (Reg × BitVec 64)} {t : Ty} {rd base idx : Reg}
    {sc : AddrScale} {disp : Int64} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} (hc : armLoadZextIdxScr scr t rd base idx sc disp =
      some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armStoreScr_noLab {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {a : AddrArg Reg} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} (hc : armStoreScr scr t pa a = some (c, clob, scrOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armStoreZextIdxScr_noLab {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {base idx : Reg} {sc : AddrScale} {disp : Int64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armStoreZextIdxScr scr t pa base idx sc disp = some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadAddrScr_noLab {scr sa} {t : Ty} {rd : Reg} {a : AddrArg Reg} {c clob scrOut saOut}
    (hc : armLoadAddrScr scr sa t rd a = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadZextIdxAddrScr_noLab {scr sa} {t : Ty} {rd base idx : Reg} {sc : AddrScale}
    {disp : Int64} {c clob scrOut saOut}
    (hc : armLoadZextIdxAddrScr scr sa t rd base idx sc disp = some (c, clob, scrOut, saOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armStoreAddrScr_noLab {scr sa} {t : Ty} {pa : PArg Reg Empty ArmCond t} {a : AddrArg Reg}
    {c clob scrOut saOut} (hc : armStoreAddrScr scr sa t pa a = some (c, clob, scrOut, saOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armStoreZextIdxAddrScr_noLab {scr sa} {t : Ty} {pa : PArg Reg Empty ArmCond t}
    {base idx : Reg} {sc : AddrScale} {disp : Int64} {c clob scrOut saOut}
    (hc : armStoreZextIdxAddrScr scr sa t pa base idx sc disp = some (c, clob, scrOut, saOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadSextAddrScr_noLab {scr sa} {m n : Nat} {rd : Reg} {a : AddrArg Reg}
    {c clob scrOut saOut}
    (hc : armLoadSextAddrScr scr sa m n rd a = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadSextZextIdxAddrScr_noLab {scr sa} {m n : Nat} {rd base idx : Reg} {sc : AddrScale}
    {disp : Int64} {c clob scrOut saOut}
    (hc : armLoadSextZextIdxAddrScr scr sa m n rd base idx sc disp = some (c, clob, scrOut, saOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armTestOp_noLab {w : Nat} {neg : Bool}
    {pa pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask}
    (hc : armGpr.testOp w neg pa pb pd = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

/-! ## Atomic Pure-Instruction, Address, Load/Store & Core `PureIns`/`PureB`/`NonPair` Lemmas -/

theorem armImm12?_pure {n : Nat} {c : BitVec n} {ei : ExtOrImmReg}
    (h : armImm12? c = some ei) : isPureExtOrImm ei = true := by
  dsimp only [armImm12?] at h
  by_cases h1 : Nat.blt c.toNat 4096 = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (Nat.blt c.toNat 16777216 && (c.toNat % 4096 == 0)) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem armAddSubImmI?_pure {n : Nat} {isSub : Bool} {w : RegWidth} {d rx : XReg}
    {c : BitVec n} {ins : Instr} (h : armAddSubImmI? isSub w d rx c = some ins) :
    isPureInstr ins = true := by
  dsimp only [armAddSubImmI?] at h
  cases h1 : armImm12? c with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h
    have := armImm12?_pure h1; cases isSub <;> exact this
  | none =>
    simp only [h1] at h
    cases h2 : armImm12? (-c) with
    | none => simp [h2] at h
    | some ei =>
      simp only [h2, Option.some.injEq] at h; subst h
      have := armImm12?_pure h2; cases isSub <;> exact this

theorem armAddSubImmFlagsI?_pure {n : Nat} {isSub : Bool} {w : RegWidth} {d rx : XReg}
    {c : BitVec n} {ins : Instr} (h : armAddSubImmFlagsI? isSub w d rx c = some ins) :
    isPureInstr ins = true := by
  dsimp only [armAddSubImmFlagsI?] at h
  cases h1 : armImm12? c with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h
    have := armImm12?_pure h1; cases isSub <;> exact this
  | none =>
    simp only [h1] at h
    cases h2 : armImm12? (-c) with
    | none => simp [h2] at h
    | some ei =>
      simp only [h2, Option.some.injEq] at h; subst h
      have := armImm12?_pure h2; cases isSub <;> exact this

theorem armCmpImmIns?_pure {m : Nat} {w : RegWidth} {rx : XReg} {imm : BitVec m}
    {is : List Instr} (h : armCmpImmIns? w rx imm = some is) : PureIns 1 is := by
  dsimp only [armCmpImmIns?] at h
  cases h1 : armImm12? imm with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h; exact PureIns.single (armImm12?_pure h1)
  | none =>
    simp only [h1] at h
    by_cases h0 : (imm == 0#m) = true
    · simp only [h0, ↓reduceIte] at h; cases h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : armImm12? (-imm) with
      | none => simp [h2] at h
      | some ei =>
        simp only [h2, Option.some.injEq] at h; subst h
        exact PureIns.single (armImm12?_pure h2)

theorem armMovImmI_pure (d : XReg) (c : BitVec 64) : PureIns 2 (armMovImmI d c) := by
  dsimp only [armMovImmI]
  repeat' (first
    | exact (PureIns.single rfl).mono (by omega)
    | exact PureIns.two rfl rfl
    | split)

theorem armMovImmScr_pure (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) :
    PureIns 2 (armMovImmScr scr tmp c64).1 := by
  dsimp only [armMovImmScr]
  split
  · exact PureIns.nil
  · exact armMovImmI_pure tmp c64

theorem armArgInScr_pure {scr : List (Reg × BitVec 64)} {tmp : XReg} {n : Nat}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    {scr' : List (Reg × BitVec 64)} (h : armArgInScr scr tmp pa = some (is, x, scr')) :
    PureIns 2 is := by
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; exact PureIns.nil
  | imm c => cases h; exact armMovImmScr_pure scr tmp (c.setWidth 64)

theorem armArgInScr_pure_fst {scr : List (Reg × BitVec 64)} {tmp : XReg} {n : Nat}
    {pa : PArg Reg Empty ArmCond (.bits n)} {p : List Instr × XReg × List (Reg × BitVec 64)}
    (h : armArgInScr scr tmp pa = some p) : PureIns 2 p.1 := by
  rcases p with ⟨_, _, _⟩; exact armArgInScr_pure h

theorem armArgInIns_pure {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    (h : armArgInIns tmp pa = some (is, x)) : PureIns 2 is := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armArgInScr_pure h1

theorem armArgInIns_pure_fst {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {p : List Instr × XReg}
    (h : armArgInIns tmp pa = some p) : PureIns 2 p.1 := by
  rcases p with ⟨_, _⟩; exact armArgInIns_pure h

theorem armBoolArgInIns_pure {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {is : List Instr} {x : XReg} (h : armBoolArgInIns tmp pa = some (is, x)) : PureIns 2 is := by
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; exact PureIns.nil
  | imm b => cases h; exact armMovImmI_pure tmp (BitVec.ofNat 64 b.toNat)
  | flag _ => cases h; exact (PureIns.single rfl).mono (by omega)

theorem armBoolArgInIns_pure_fst {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {p : List Instr × XReg} (h : armBoolArgInIns tmp pa = some p) : PureIns 2 p.1 := by
  rcases p with ⟨_, _⟩; exact armBoolArgInIns_pure h

theorem armCset64I_pure (d : XReg) (c : ArmCond) :
    isPureInstr (armCset64I d c) = true := rfl

theorem armExt32I_pure (signed : Bool) (w : Nat) (d s : XReg) :
    isPureInstr (armExt32I signed w d s) = true := by
  dsimp only [armExt32I]
  repeat (first | rfl | (split <;> try (cases signed <;> rfl)))

theorem armBinDirI_pure (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) :
    isPureInstr (armBinDirI k w d ra rb) = true := by
  cases k <;> rfl

theorem armLogicImmDirI_pure {k : ArmBinK} {w : RegWidth} {d ra : XReg} {imm : Int64}
    {ins : Instr} (h : armLogicImmDirI k w d ra imm = some ins) : isPureInstr ins = true := by
  cases k with
  | and | or | xor => cases h; rfl
  | add | sub | mul => cases h

theorem armCcmpImm5?_pure {m : Nat} {w : RegWidth} {rx : XReg} {cb : BitVec m}
    {nzcv : Nat} {cond : ArmCond} {ins : Instr}
    (h : armCcmpImm5? w rx cb nzcv cond = some ins) : isPureInstr ins = true := by
  dsimp only [armCcmpImm5?] at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

theorem armCcmpImmIns?_isPure {n : Nat} {w : RegWidth} {rx : XReg} {imm : BitVec n}
    {nzcv : Nat} {ccExec : ArmCond} {is : List Instr}
    (h : armCcmpImmIns? w rx imm nzcv ccExec = some is) :
    is.length ≤ 3 ∧ ∀ i ∈ is, isPureInstr i = true := by
  dsimp only [armCcmpImmIns?] at h
  cases h5 : armCcmpImm5? w rx imm nzcv ccExec with
  | some ins =>
    simp only [h5, Option.some.injEq] at h; subst h
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.mem_singleton] at hi; subst hi
    exact armCcmpImm5?_pure h5
  | none =>
    simp only [h5] at h
    split at h
    · cases h
    · cases h
      have hm := armMovImmI_pure .X17 (imm.setWidth 64)
      refine ⟨by simp [List.length_append]; have := hm.1; omega, fun i hi => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hm.2 i hi
      · rfl

theorem armUnscaledAddr?_pure {scale : Nat} {addr : AddrExpr} {u : UnscaledAddrExpr}
    (h : armUnscaledAddr? scale addr = some u) : isPureUnscaledAddr u = true := by
  rcases addr with ⟨base, off⟩
  cases off with
  | reg _ => simp [armUnscaledAddr?] at h
  | imm im =>
    rcases im with ⟨imm, idx⟩
    cases imm with
    | int64 v =>
      cases idx with
      | none =>
        dsimp only [armUnscaledAddr?] at h
        split at h
        · cases h; rfl
        · cases h
      | some _ => simp [armUnscaledAddr?] at h
    | _ => simp [armUnscaledAddr?] at h

theorem armLoadDirI_isPure {t : Ty} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadDirI t d addr = some ins) :
    isPureInstr ins = true := by
  dsimp only [armLoadDirI] at h
  split at h
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 2 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 4 addr <;> rw [hu] at h <;> cases h
    · simp [isPureInstr, isPureOp, isPureAddrOrLit, ha]
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 8 addr <;> rw [hu] at h <;> cases h
    · simp [isPureInstr, isPureOp, isPureAddrOrLit, ha]
    · exact armUnscaledAddr?_pure hu
  · cases h

theorem armStoreDirI_isPure {t : Ty} {s : XRegOrXzr} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armStoreDirI t s addr = some ins) :
    isPureInstr ins = true := by
  dsimp only [armStoreDirI] at h
  split at h
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 2 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 4 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 8 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases h

theorem armLoadSextDirI_isPure {m : Nat} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadSextDirI m d addr = some ins) :
    isPureInstr ins = true := by
  dsimp only [armLoadSextDirI] at h
  split at h
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 2 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 4 addr <;> rw [hu] at h <;> cases h
    · simp [isPureInstr, isPureOp, isPureAddrOrLit, ha]
    · exact armUnscaledAddr?_pure hu
  · cases h

theorem armLoadDirI_pure {t : Ty} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadDirI t d addr = some ins) :
    isPureInstr ins = true :=
  armLoadDirI_isPure ha h

theorem armStoreDirI_pure {t : Ty} {s : XRegOrXzr} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armStoreDirI t s addr = some ins) :
    isPureInstr ins = true :=
  armStoreDirI_isPure ha h

theorem armLoadSextDirI_pure {m : Nat} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadSextDirI m d addr = some ins) :
    isPureInstr ins = true :=
  armLoadSextDirI_isPure ha h

private theorem armSetupIdxDispAddrScr_pure (scr : List (Reg × BitVec 64))
    (sa : Option (ScrAddr Reg)) (zextIdx : Bool) (scale : Nat) (rb ri : XReg)
    (sc : AddrScale) (disp : Int64) :
    let r := armSetupIdxDispAddrScr scr sa zextIdx scale rb ri sc disp
    PureIns 1 r.1 ∧ isPureAddrExpr r.2.1 = true := by
  dsimp only [armSetupIdxDispAddrScr]
  split
  · exact ⟨PureIns.nil, rfl⟩
  · split
    · exact ⟨PureIns.nil, rfl⟩
    · split
      · split
        · exact ⟨PureIns.nil, rfl⟩
        · refine ⟨PureIns.single ?_, rfl⟩
          cases zextIdx <;> rfl
      · split
        · split
          · exact ⟨PureIns.nil, rfl⟩
          · exact ⟨PureIns.single (armAddSubImmI?_pure ‹_›), rfl⟩
        · exact ⟨PureIns.nil, rfl⟩

theorem armSetupAddrScr2_pure (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (scale : Nat) (a : AddrArg Reg) :
    let r := armSetupAddrScr2 scr sa scale a
    PureIns 3 r.1 ∧ isPureAddrExpr r.2.1 = true := by
  cases a with
  | imm addr => exact ⟨(armMovImmScr_pure scr .X16 addr).mono (by omega), rfl⟩
  | baseDisp r disp =>
    cases r with
    | reg rb =>
      dsimp only [armSetupAddrScr2]
      split
      · exact ⟨PureIns.nil, rfl⟩
      · split
        · exact ⟨PureIns.nil, rfl⟩
        · exact ⟨(armMovImmScr_pure scr .X16 disp.toBitVec).mono (by omega), rfl⟩
    | SP =>
      dsimp only [armSetupAddrScr2]
      refine ⟨?_, rfl⟩
      split
      · exact (PureIns.single rfl).mono (by omega)
      · split
        · exact (PureIns.single rfl).mono (by omega)
        · exact ((armMovImmI_pure .X16 disp.toBitVec).append (PureIns.single rfl)).mono (by omega)
  | baseIdxDisp r1 r2 sc disp =>
    cases r1 with
    | SP => exact ⟨PureIns.nil, rfl⟩
    | reg rb =>
      cases r2 with
      | SP => exact ⟨PureIns.nil, rfl⟩
      | reg ri =>
        have h := armSetupIdxDispAddrScr_pure scr sa false scale rb ri sc disp
        exact ⟨h.1.mono (by omega), h.2⟩

theorem armSetupAddrZextScr2_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {scale : Nat} {base idx : Reg} {sc : AddrScale} {disp : Int64}
    {setup : List Instr} {addr : AddrExpr} {scr' : List (Reg × BitVec 64)}
    {sa' : Option (ScrAddr Reg)}
    (h : armSetupAddrZextScr2 scr sa scale base idx sc disp = some (setup, addr, scr', sa')) :
    PureIns 1 setup ∧ isPureAddrExpr addr = true := by
  cases base with
  | SP => cases idx <;> cases h
  | reg rb =>
    cases idx with
    | SP => cases h
    | reg ri =>
      dsimp only [armSetupAddrZextScr2] at h
      by_cases hv : armAddrIdxValid scale sc disp = true
      · simp only [hv, ↓reduceIte, Option.some.injEq] at h
        have hr := armSetupIdxDispAddrScr_pure scr sa true scale rb ri sc disp
        have h1 : (armSetupIdxDispAddrScr scr sa true scale rb ri sc disp).1 = setup :=
          congrArg Prod.fst h
        have h2 : (armSetupIdxDispAddrScr scr sa true scale rb ri sc disp).2.1 = addr :=
          congrArg (fun x => x.2.1) h
        rw [← h1, ← h2]; exact hr
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem armWidth_pure (f : RegWidth → Instr)
    (hf : ∀ w, isPureInstr (f w) = true) (n : Nat) :
    isPureInstr (f (armWidthOf n)) = true := hf (armWidthOf n)

private theorem armBinDirFlagsI_pure (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) :
    isPureInstr (armBinDirFlagsI k w d ra rb) = true := by
  cases k <;> cases w <;> rfl

private theorem armLogicImmFlagsDirI_pure {k w d ra imm ins}
    (h : armLogicImmFlagsDirI k w d ra imm = some ins) : isPureInstr ins = true := by
  cases k <;> dsimp only [armLogicImmFlagsDirI] at h
  all_goals cases h
  cases w <;> rfl

macro_rules
  | `(tactic| pure_instr) => `(tactic| (
      first
      | rfl
      | assumption
      | exact armCset64I_pure _ _
      | exact armExt32I_pure _ _ _ _
      | exact armBinDirI_pure _ _ _ _ _
      | exact armBinDirFlagsI_pure _ _ _ _ _
      | (apply armLogicImmFlagsDirI_pure; assumption)
      | (apply armAddSubImmI?_pure; assumption)
      | (apply armAddSubImmFlagsI?_pure; assumption)
      | (apply armLogicImmDirI_pure; assumption)
      | (apply armLoadDirI_pure <;> assumption)
      | (apply armStoreDirI_pure <;> assumption)
      | (apply armLoadSextDirI_pure <;> assumption)
      | (apply armCcmpImm5?_pure; assumption)
      | (generalize armWidthOf _ = rw; cases rw <;> rfl)))

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (
      first
      | exact armMovImmI_pure _ _
      | exact armMovImmScr_pure _ _ _
      | (apply armArgInIns_pure; assumption)
      | (apply armArgInIns_pure_fst; assumption)
      | (apply armArgInScr_pure; assumption)
      | (apply armArgInScr_pure_fst; assumption)
      | (apply armBoolArgInIns_pure; assumption)
      | (apply armBoolArgInIns_pure_fst; assumption)
      | (apply armCmpImmIns?_pure; assumption)))

private theorem armStoreValInScr_pure {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {is : List Instr} {rx : XRegOrXzr}
    {scr' : List (Reg × BitVec 64)} (h : armStoreValInScr scr t pa = some (is, rx, scr')) :
    PureIns 2 is := by
  cases t <;> try exact absurd h (by simp)
  all_goals cases pa <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Bool›
  all_goals dsimp only [armStoreValInScr] at h <;> pure_ins h

theorem armClearFlags_pureB : PureB armClearFlags :=
  (PureIns.single rfl).emitClean

theorem armMov_pureB (rd rs : Reg) : PureB (armMov rd rs) := by
  refine PureIns.emitClean (n := 1) ?_
  cases rd <;> cases rs <;> dsimp only [armMovIns] <;> pure_ins

theorem armMovi_pureB (rd : Reg) (c : BitVec 64) : PureB (armMovi rd c) := by
  refine PureIns.emitClean (n := 3) ?_; cases rd <;> dsimp only [armMoviIns] <;> pure_ins

theorem armSetcc_pureB (rd : Reg) (c : ArmCond) : PureB (armSetcc rd c) := by
  refine PureIns.emitClean (n := 2) ?_; cases rd <;> dsimp only [armSetccIns] <;> pure_ins

private theorem armLoadSextTailIns_pure {k m : Nat} {rd : Reg} {setup : List Instr}
    {addr : AddrExpr} {ci : List Instr} {cl : FlagMask} (ha : isPureAddrExpr addr = true)
    (hs : PureIns k setup)
    (h : armLoadSextTailIns m rd setup addr = some (ci, cl)) : PureIns (k + 2) ci := by
  cases rd <;> dsimp only [armLoadSextTailIns] at h <;> pure_ins h

private theorem armLoadTailIns_pure {k : Nat} {t : Ty} {rd : Reg} {setup : List Instr}
    {addr : AddrExpr} {ci : List Instr} {cl : FlagMask} (ha : isPureAddrExpr addr = true)
    (hs : PureIns k setup) (h : armLoadTailIns t rd setup addr = some (ci, cl)) :
    PureIns (k + 2) ci := by
  cases rd <;> dsimp only [armLoadTailIns] at h <;> pure_ins h

private theorem armLoadSextAddrScrIns_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {m n : Nat} {rd : Reg} {a : AddrArg Reg}
    {ci : List Instr} {cl : FlagMask}
    {s' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
    (h : armLoadSextAddrScrIns scr sa m n rd a = some (ci, cl, s', sa')) : PureIns 5 ci := by
  dsimp only [armLoadSextAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrScr2_pure scr sa scale a
  exact armLoadSextTailIns_pure hsa.2 hsa.1 htail

theorem armLoadSextAddrScr_pureB {scr sa m n rd a c cl s' sa'}
    (h : armLoadSextAddrScr scr sa m n rd a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadSextAddrScrIns_pure

theorem armLoadSext_pureB {m n rd a c cl}
    (h : armLoadSext m n rd a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadSextAddrScrIns_pure h1

private theorem armLoadSextZextIdxAddrScrIns_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {m n : Nat} {rd base idx : Reg} {sc : AddrScale} {disp : Int64}
    {ci : List Instr} {cl : FlagMask} {s' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
    (h : armLoadSextZextIdxAddrScrIns scr sa m n rd base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 3 ci := by
  dsimp only [armLoadSextZextIdxAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrZextScr2_pure hset
  exact armLoadSextTailIns_pure hsa.2 hsa.1 htail

theorem armLoadSextZextIdxAddrScr_pureB {scr sa m n rd base idx sc disp c cl s' sa'}
    (h : armLoadSextZextIdxAddrScr scr sa m n rd base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadSextZextIdxAddrScrIns_pure

theorem armLoadSextZextIdx_pureB {m n rd base idx sc disp c cl}
    (h : armLoadSextZextIdx m n rd base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadSextZextIdxAddrScrIns_pure h1

private theorem armLoadAddrScrIns_pure {scr sa t rd a ci cl s' sa'}
    (h : armLoadAddrScrIns scr sa t rd a = some (ci, cl, s', sa')) : PureIns 5 ci := by
  dsimp only [armLoadAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrScr2_pure scr sa scale a
  exact armLoadTailIns_pure hsa.2 hsa.1 htail

theorem armLoadAddrScr_pureB {scr sa t rd a c cl s' sa'}
    (h : armLoadAddrScr scr sa t rd a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadAddrScrIns_pure

theorem armLoadScr_pureB {scr t rd a c cl s'}
    (h : armLoadScr scr t rd a = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadAddrScrIns_pure h1

theorem armLoad_pureB {t rd a c cl} (h : armLoad t rd a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadAddrScrIns_pure h1

private theorem armLoadZextIdxAddrScrIns_pure {scr sa t rd base idx sc disp ci cl s' sa'}
    (h : armLoadZextIdxAddrScrIns scr sa t rd base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 3 ci := by
  dsimp only [armLoadZextIdxAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrZextScr2_pure hset
  exact armLoadTailIns_pure hsa.2 hsa.1 htail

theorem armLoadZextIdxAddrScr_pureB {scr sa t rd base idx sc disp c cl s' sa'}
    (h : armLoadZextIdxAddrScr scr sa t rd base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadZextIdxAddrScrIns_pure

theorem armLoadZextIdxScr_pureB {scr t rd base idx sc disp c cl s'}
    (h : armLoadZextIdxScr scr t rd base idx sc disp = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadZextIdxAddrScrIns_pure h1

theorem armLoadZextIdx_pureB {t rd base idx sc disp c cl}
    (h : armLoadZextIdx t rd base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadZextIdxAddrScrIns_pure h1

private theorem armStoreAddrScrIns_pure {scr sa t pa a ci cl s' sa'}
    (h : armStoreAddrScrIns scr sa t pa a = some (ci, cl, s', sa')) : PureIns 6 ci := by
  dsimp only [armStoreAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, scr1⟩, hval, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, hd, hsome⟩
  have hv := armStoreValInScr_pure hval
  have ⟨ha1, ha2⟩ := armSetupAddrScr2_pure scr1 sa scale a
  pure_ins hsome

theorem armStoreAddrScr_pureB {scr sa t pa a c cl s' sa'}
    (h : armStoreAddrScr scr sa t pa a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armStoreAddrScrIns_pure

theorem armStoreScr_pureB {scr t pa a c cl s'}
    (h : armStoreScr scr t pa a = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreAddrScrIns_pure h1

theorem armStore_pureB {t pa a c cl} (h : armStore t pa a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreAddrScrIns_pure h1

private theorem armStoreZextIdxAddrScrIns_pure {scr sa t pa base idx sc disp ci cl s' sa'}
    (h : armStoreZextIdxAddrScrIns scr sa t pa base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 4 ci := by
  dsimp only [armStoreZextIdxAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _⟩, hval, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, hd, hsome⟩
  have ⟨ha1, ha2⟩ := armSetupAddrZextScr2_pure hset
  have hv := armStoreValInScr_pure hval
  pure_ins hsome

theorem armStoreZextIdxAddrScr_pureB {scr sa t pa base idx sc disp c cl s' sa'}
    (h : armStoreZextIdxAddrScr scr sa t pa base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armStoreZextIdxAddrScrIns_pure

theorem armStoreZextIdxScr_pureB {scr t pa base idx sc disp c cl s'}
    (h : armStoreZextIdxScr scr t pa base idx sc disp = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreZextIdxAddrScrIns_pure h1

theorem armStoreZextIdx_pureB {t pa base idx sc disp c cl}
    (h : armStoreZextIdx t pa base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreZextIdxAddrScrIns_pure h1

theorem armMovImmI_noPair (d : XReg) (c : BitVec 64) :
    ∀ i ∈ armMovImmI d c, isPairMemDir (.instr i) = false := by
  dsimp only [armMovImmI]
  repeat (first
    | (split; · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
    | (intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl))

theorem armArgInIns_noPair {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    (h : armArgInIns tmp pa = some (is, x)) : ∀ i ∈ is, isPairMemDir (.instr i) = false := by
  dsimp only [armArgInIns, armArgInScr] at h
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; intro _ hi; simp at hi
  | imm c =>
    dsimp only [armMovImmScr] at h
    cases h
    exact armMovImmI_noPair tmp (c.setWidth 64)

theorem armJmp_nonpair (l : Sym) : NonPair (armJmp l) :=
  NonPair.of_emitClean (by simp [armJmpIns])
    (fun i hi => by simp [armJmpIns] at hi; subst hi; rfl) rfl

theorem armJcc_nonpair (c : ArmCond) (l : Sym) : NonPair (armJcc c l) :=
  NonPair.of_emitClean (by simp [armJccIns])
    (fun i hi => by simp [armJccIns] at hi; subst hi; rfl) rfl

private theorem armMulRegImmScrIns_pure (scr : List (Reg × BitVec 64)) {n : Nat}
    (w : RegWidth) (d r : XReg) (imm : BitVec n) :
    PureIns 3 (armMulRegImmScrIns scr w d r imm).1 := by
  dsimp only [armMulRegImmScrIns]; pure_ins

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| exact armMulRegImmScrIns_pure _ _ _ _ _)

theorem armBinOpScrIns_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : armBinOpScrIns scr k n pa pb d = some (ci, cl, scr')) : PureIns 5 ci := by
  dsimp only [armBinOpScrIns] at h
  split at h; · cases h
  cases k <;> cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

private theorem armBoolAndOrIns_pure {isOr pa pb d ci cl}
    (h : armBoolAndOrIns isOr pa pb d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolAndOrIns] at h
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals cases isOr <;> pure_ins h

private theorem armBoolXorIns_pure {pa pb d ci cl}
    (h : armBoolXorIns pa pb d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolXorIns] at h
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals try cases ‹Bool›
  all_goals pure_ins h

theorem armBoolOpIns_pure {sig} {code : OpCode sig [Ty.bool]} {pas d ci cl}
    (h : armBoolOpIns code pas d = some (ci, cl)) : PureIns 5 ci := by
  dsimp only [armBoolOpIns] at h
  cases code <;> simp only at h
  all_goals first
    | exact absurd h (by simp)
    | exact armBoolAndOrIns_pure h
    | exact armBoolXorIns_pure h
    | (rcases pas with ⟨pa, ⟨⟩⟩; cases pa <;> (try cases ‹Reg›) <;> dsimp only at h <;> pure_ins h)

theorem armCopyBitsIns_pure {n pa d ci cl}
    (h : armCopyBitsIns n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armCopyBitsIns] at h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armZextOpIns_pure {m n pa d ci cl}
    (h : armZextOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armZextOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armSextOpIns_pure {m n pa d ci cl}
    (h : armSextOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armSextOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armTruncOpIns_pure {m n pa d ci cl}
    (h : armTruncOpIns m n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armTruncOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armOfBoolOpIns_pure {n pa d ci cl}
    (h : armOfBoolOpIns n pa d = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armOfBoolOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

private theorem armBinOpFlagsScrCore_pure {scr k n pa pb d ci cl scr'}
    (h : armBinOpFlagsScrCore scr k n pa pb d = some (ci, cl, scr')) : PureIns 5 ci := by
  dsimp only [armBinOpFlagsScrCore] at h
  cases k <;> cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armBinOpFlagsScrIns_pure {scr k n pa pb d vh ci cl scr'}
    (h : armBinOpFlagsScrIns scr k n pa pb d vh = some (ci, cl, scr')) : PureIns 5 ci := by
  dsimp only [armBinOpFlagsScrIns] at h
  cases k <;> dsimp only at h <;> split at h
  all_goals first | exact armBinOpScrIns_pure h | exact armBinOpFlagsScrCore_pure h

theorem armBinOpFlagsIns_pure {k n pa pb d vh ci cl}
    (h : armBinOpFlagsIns k n pa pb d vh = some (ci, cl)) : PureIns 5 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armBinOpFlagsScrIns_pure h1

theorem armBinOpIns_pure {k n pa pb d ci cl}
    (h : armBinOpIns k n pa pb d = some (ci, cl)) : PureIns 5 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armBinOpScrIns_pure h1

theorem armShiftOpIns_pure {k n pa pb d ci cl}
    (h : armShiftOpIns k n pa pb d = some (ci, cl)) : PureIns 7 ci := by
  dsimp only [armShiftOpIns] at h; split at h; · cases h
  cases k <;> dsimp only at h <;> split at h
  all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armRotOpIns_pure {isLeft n pa pb d ci cl}
    (h : armRotOpIns isLeft n pa pb d = some (ci, cl)) : PureIns 9 ci := by
  dsimp only [armRotOpIns] at h; split at h; · cases h
  cases isLeft <;> split at h
  all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armZeroCmpIns?_pure {o n rx dst ci cl}
    (h : armZeroCmpIns? o n rx dst = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armZeroCmpIns?] at h
  cases o <;> cases dst <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals pure_ins h

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (
      first
      | (apply armZeroCmpIns?_pure; assumption)
      | (apply armCopyBitsIns_pure; assumption)))

end LeanQbe.T.Arm64
