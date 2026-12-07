/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas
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
    dsimp only [armCcmpImm5?] at h5
    split at h5
    · cases h5; rfl
    · split at h5
      · cases h5; rfl
      · cases h5
  | none =>
    simp only [h5] at h
    split at h
    · cases h
    · cases h
      have hm : (armMovImmI .X17 (imm.setWidth 64)).length ≤ 2 ∧
          ∀ i ∈ armMovImmI .X17 (imm.setWidth 64), isPureInstr i = true := by
        dsimp only [armMovImmI]
        repeat' (first
          | (refine ⟨by simp, fun i hi => ?_⟩
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
             rcases hi with rfl | rfl <;> rfl)
          | split)
      refine ⟨by simp [List.length_append]; omega, fun i hi => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hm.2 i hi
      · rfl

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

end LeanQbe.T.Arm64
