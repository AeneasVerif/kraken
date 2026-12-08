/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64NatDivLoops

/-!
# Soundness of `NatDivKernel` Macro-Op Dispatch (`LeanQbe.T.FastInterp.Pack64NatDivLemmas`)

Proves `bnDiv_bitLoop`, `bnDiv_wordLoop`, `bnDiv_run_to_ret`, and `stepPackNatDiv_sound`
(`<= std3`, zero `Entry` import, 32/64-bit agnostic) over `Pack64NatDivLoops`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 4. Bit-Restoring Loop (`[33..82]`), Word Loop (`[27..65]`), & `stepPackNatDiv_sound` -/

private theorem bindP {P : Prog} {s : VM.State} {Q R : VM.State → Prop}
    (h1 : SafeExecPos P s Q) (h2 : ∀ s', Q s' → SafeExec P s' R) : SafeExec P s R :=
  safeExec_bind (safeExec_of_pos h1) h2


private theorem usePres6 {hi1 hi2 : ByteArray}
    (h : ∀ u, u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 → u ≠ 14 → reg hi1 u = reg hi2 u)
    (u : Slot) (hu : u ≠ 9 ∧ u ≠ 10 ∧ u ≠ 11 ∧ u ≠ 12 ∧ u ≠ 13 ∧ u ≠ 14) :
    reg hi1 u = reg hi2 u :=
  h u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2

private theorem usePres8 {hi1 hi2 : ByteArray}
    (h : ∀ u, u ≠ 6 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 → u ≠ 14 →
      reg hi1 u = reg hi2 u)
    (u : Slot)
    (hu : u ≠ 6 ∧ u ≠ 8 ∧ u ≠ 9 ∧ u ≠ 10 ∧ u ≠ 11 ∧ u ≠ 12 ∧ u ≠ 13 ∧ u ≠ 14) :
    reg hi1 u = reg hi2 u :=
  h u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2.1 hu.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2

private theorem usetUInt64LE_congr_nd {m1 m2 : ByteArray} {a1 a2 : USize} {v1 v2 : UInt64}
    {h1 : a1.toNat + 8 ≤ m1.size} {h2 : a2.toNat + 8 ≤ m2.size}
    (hm : m1 = m2) (ha : a1 = a2) (hv : v1 = v2) :
    m1.usetUInt64LE a1 v1 h1 = m2.usetUInt64LE a2 v2 h2 := by
  subst hm; subst ha; subst hv; rfl

private theorem getElem_eq_of_eq_nd {a b : ByteArray} (hab : a = b) {i : Nat}
    (ha : i < a.size) (hb : i < b.size) : a[i]'ha = b[i]'hb := by
  subst hab; rfl

private theorem u64_bit_extract {aw : UInt64} {k : Nat} (hk : k < 64) :
    ((aw >>> (UInt64.ofNat k % 64)) &&& 1).toNat = (aw.toNat / 2 ^ k) % 2 := by
  have hkm : (UInt64.ofNat k % 64).toNat = k := by
    rw [UInt64.toNat_mod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt hk]
  have hshr : (aw >>> (UInt64.ofNat k % 64)).toNat = aw.toNat / 2 ^ k := by
    rw [UInt64.toNat_shiftRight, hkm, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  rw [UInt64.toNat_and, hshr, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_or_pow2_of_div {qw : UInt64} {k : Nat} (hk : k < 64)
    (hdiv : qw.toNat % 2 ^ (k + 1) = 0) :
    (qw ||| ((1 : UInt64) <<< (UInt64.ofNat k % 64))).toNat = qw.toNat + 2 ^ k := by
  have hkm : (UInt64.ofNat k % 64).toNat = k := by
    rw [UInt64.toNat_mod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt hk]
  have hpowLt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hsh : ((1 : UInt64) <<< (UInt64.ofNat k % 64)).toNat = 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, hkm, Nat.mod_eq_of_lt hk, show (1 : UInt64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpowLt]
  rw [UInt64.toNat_or, hsh]
  have hqwEq : qw.toNat = (qw.toNat / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
    have hdm := Nat.div_add_mod qw.toNat (2 ^ (k + 1))
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i = k
  · subst i
    have hq0 : qw.toNat.testBit k = false := by
      rw [hqwEq, Nat.testBit_mul_two_pow]; simp; intro h; omega
    have hs1 : (qw.toNat + 2 ^ k).testBit k = true := by
      have hsp : qw.toNat + 2 ^ k = (2 * (qw.toNat / 2 ^ (k + 1)) + 1) * 2 ^ k := by
        conv => lhs; rw [hqwEq]
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ k) 2,
          ← Nat.mul_assoc, Nat.mul_comm _ 2]
      rw [Nat.testBit_eq_decide_div_mod_eq, hsp, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
      simp
    rw [hq0, hs1]; simp
  · simp only [show decide (k = i) = false from decide_eq_false (Ne.symm hi), Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hlt : i < k
    · have hq0 : qw.toNat / 2 ^ i % 2 = 0 := by
        have hsp : k + 1 = i + (k + 1 - i) := by omega
        have hpow : 2 ^ (k + 1) = 2 ^ i * 2 ^ (k + 1 - i) := by rw [← Nat.pow_add, ← hsp]
        rw [hqwEq, hpow, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ i), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
        have h2 : k + 1 - i = (k - i) + 1 := by omega
        rw [h2, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
      have hsp : k = i + (k - i) := by omega
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, ← hsp]
      have hdivSum : (qw.toNat + 2 ^ k) / 2 ^ i = qw.toNat / 2 ^ i + 2 ^ (k - i) := by
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
      have h2k : 2 ^ (k - i) % 2 = 0 := by
        have h1 : k - i = (k - i - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]; omega
      rw [hdivSum, Nat.add_mod, hq0, h2k]
    · have hgt : k + 1 ≤ i := by omega
      have hsp : i = (k + 1) + (i - (k + 1)) := by omega
      have hpow : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by rw [← Nat.pow_add, ← hsp]
      have hpowLt2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have hdivSum : (qw.toNat + 2 ^ k) / 2 ^ i = qw.toNat / 2 ^ i := by
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hqwEq,
          Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hpowLt2, Nat.zero_add,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
      rw [hdivSum]

private theorem limbsNat_div_bit {A aw w k : Nat} {a : UInt64} {na : UInt64} {mem : ByteArray}
    (hw : w < na.toNat) (hk : k < 64)
    (hA : A = limbsNat mem a.toNat na.toNat)
    (haw : aw = limbAt mem (a.toNat + w * 8)) :
    A / 2 ^ (w * 64 + k) = 2 * (A / 2 ^ (w * 64 + (k + 1))) + (aw / 2 ^ k) % 2 := by
  have hdm := Nat.div_add_mod (A / 2 ^ (w * 64 + k)) 2
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ,
    show (w * 64 + k).succ = w * 64 + (k + 1) by omega] at hdm
  suffices hmod : (A / 2 ^ (w * 64 + k)) % 2 = (aw / 2 ^ k) % 2 by omega
  have hsplit : na.toNat = w + (1 + (na.toNat - w - 1)) := by omega
  have hAw : A / 2 ^ (w * 64) =
      aw + limbsNat mem (a.toNat + (w + 1) * 8) (na.toNat - w - 1) * 2 ^ 64 := by
    conv => lhs; rw [hA, hsplit]
    rw [limbsNat_add, limbsNat_add (off := a.toNat + w * 8) (m := 1)]
    have hloLt := limbsNat_lt mem a.toNat w
    rw [show 64 * w = w * 64 by omega] at hloLt ⊢
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hloLt, Nat.zero_add]
    simp only [limbsNat, Nat.zero_mul, Nat.add_zero, Nat.mul_one, Nat.one_mul]
    rw [show a.toNat + w * 8 + 8 = a.toNat + (w + 1) * 8 by omega, ← haw]
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hAw]
  have h64 : 64 = k + (64 - k) := by omega
  have hpow : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add, ← h64]
  rw [hpow, Nat.mul_comm (2 ^ k) (2 ^ (64 - k)), ← Nat.mul_assoc,
    Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
  have hev : 2 ∣ 2 ^ (64 - k) := by
    have h2 : 64 - k = (64 - k - 1) + 1 := by omega
    rw [h2, Nat.pow_succ]; exact ⟨2 ^ (64 - k - 1), by omega⟩
  obtain ⟨m, hm⟩ := hev
  rw [hm, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Inner bit-restoring loop `[33..82]`: processes `k` bits (`k` down to `0`) of word `w`,
landing at `62` with updated `r` and quotient word `qw = reg s'.hi 8`. -/
private theorem bnDiv_bitLoop {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {a na b nb q r : UInt64} {mem0 : ByteArray} (hsz : mem0.size < USize.size)
    (hr : PackNatDivRanges mem0.size a na b nb q r)
    (hbPos : 0 < limbsNat mem0 b.toNat nb.toNat)
    (w : Nat) (hw : w < na.toNat) (qHi : Nat) :
    let A := limbsNat mem0 a.toNat na.toNat
    let B := limbsNat mem0 b.toNat nb.toNat
    ∀ (k : Nat) (s : VM.State),
      0 < k → k ≤ 64 →
      s.pc = (entry + UInt32.ofNat 33).toUSize →
      (hmoa : MemOutAgree mem0 s.mem q na r nb) →
      reg s.hi 0 = a →
      (reg s.hi 1).toNat = w →
      reg s.hi 2 = b →
      reg s.hi 3 = nb →
      reg s.hi 4 = q →
      reg s.hi 5 = r →
      (reg s.hi 11).toNat = k →
      (reg s.hi 15).toNat = limbAt mem0 (a.toNat + w * 8) →
      (reg s.hi 8).toNat % 2 ^ k = 0 →
      limbsNat s.mem r.toNat nb.toNat < B →
      ((qHi * 2 ^ 64 + (reg s.hi 8).toNat) / 2 ^ k) * B +
          limbsNat s.mem r.toNat nb.toNat = A / 2 ^ (w * 64 + k) →
      SafeExec P s (fun s' =>
        s'.pc = (entry + UInt32.ofNat 62).toUSize ∧
        s'.hi.size = s.hi.size ∧
        (∀ u, u ≠ 6 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 → u ≠ 14 →
          reg s'.hi u = reg s.hi u) ∧
        ∃ (hmoa' : MemOutAgree mem0 s'.mem q na r nb),
          (∀ j (hj : j < mem0.size),
            (j < r.toNat ∨ r.toNat + nb.toNat * 8 ≤ j) →
            s'.mem[j]'(hmoa'.1 ▸ hj) = s.mem[j]'(hmoa.1 ▸ hj)) ∧
          limbsNat s'.mem r.toNat nb.toNat < B ∧
          (qHi * 2 ^ 64 + (reg s'.hi 8).toNat) * B + limbsNat s'.mem r.toNat nb.toNat =
            A / 2 ^ (w * 64) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount)
  | 0, _, hpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | k + 1, s, _, hkLe, hpc, hmoa, hA0, hW, hB0, hNb, hQ0, hR0, h11, h15, hqwDiv, hRLt, hInv => by
    let A := limbsNat mem0 a.toNat na.toNat
    let B := limbsNat mem0 b.toNat nb.toNat
    have hB_eq : limbsNat s.mem b.toNat nb.toNat = B := by
      apply limbsNat_congr hmoa.1 (by rw [hmoa.1]; exact hr.bFit) (hmoa.1 ▸ hsz)
      intro j hj1 hj2
      exact hmoa.2 j (by have := hr.bFit; omega)
        (by rcases hr.disjQB with h1 | h2 <;> omega)
        (by rcases hr.disjRB with h1 | h2 <;> omega)
    have hnbNe0 : (nb == 0) = false := beq_false_of_ne (fun h => by
      have := hr.nbGe; rw [h] at this; exact absurd this (by decide))
    have hkSub : (reg s.hi 11 - 1).toNat = k := by
      have h1 : (1 : UInt64) ≤ reg s.hi 11 :=
        UInt64.le_iff_toNat_le.mpr (by rw [h11]; change 1 ≤ k + 1; omega)
      rw [UInt64.toNat_sub_of_le _ _ h1, h11]; rfl
    have hkU : reg s.hi 11 - 1 = UInt64.ofNat k := UInt64.toNat.inj (by
      rw [hkSub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)])
    -- Step [33..37]: subI, lshr, andI, jeqI(not taken), movI 10 0
    refine bindP (exec_subI ctx (by decide) hpc rfl) fun s1 hs1 => ?_
    refine bindP (exec_lshr ctx (by decide) hs1.1 rfl) fun s2 hs2 => ?_
    refine bindP (exec_andI ctx (by decide) hs2.1 rfl) fun s3 hs3 => ?_
    refine bindP (exec_jeqI ctx (by decide) (by decide) hs3.1 rfl) fun s4 hs4 => ?_
    have hr3_3 : reg s3.hi 3 = nb := by
      rw [hs3.2.2.1 3, ite_f (by decide), hs2.2.2.1 3, ite_f (by decide),
        hs1.2.2.1 3, ite_f (by decide), hNb]
    have hpc4 : s4.pc = (entry + UInt32.ofNat 37).toUSize := by rw [hs4, hr3_3, hnbNe0]; rfl
    refine bindP (exec_movI ctx (by decide) hpc4 rfl) fun s5 hs5 => ?_
    have hm5 : s5.mem = s.mem :=
      hs5.2.2.2.1.trans ((by rw [hs4] : s4.mem = s3.mem).trans
        (hs3.2.2.2.1.trans (hs2.2.2.2.1.trans hs1.2.2.2.1)))
    have hhi4 : s4.hi = s3.hi := by rw [hs4]
    have hbitVal : (reg s5.hi 9).toNat = (limbAt mem0 (a.toNat + w * 8) / 2 ^ k) % 2 := by
      have hr11_1 : reg s1.hi 11 = UInt64.ofNat k := by rw [hs1.2.2.1 11, ite_t rfl, hkU]
      have hr15_1 : reg s1.hi 15 = reg s.hi 15 := by rw [hs1.2.2.1 15, ite_f (by decide)]
      have hr9_5 : reg s5.hi 9 = ((reg s.hi 15 >>> (UInt64.ofNat k % 64)) &&& 1) := by
        rw [hs5.2.2.1 9, ite_f (by decide), hhi4, hs3.2.2.1 9, ite_t rfl,
          hs2.2.2.1 9, ite_t rfl, hr11_1, hr15_1]
      rw [hr9_5, u64_bit_extract (by omega), h15]
    have hbitLe1 : (reg s5.hi 9).toNat ≤ 1 := by
      rw [hbitVal]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hpres5 : ∀ u, u ≠ 9 → u ≠ 10 → u ≠ 11 → reg s5.hi u = reg s.hi u := by
      intro u h9 h10 h11u
      rw [hs5.2.2.1 u, ite_f h10, hhi4, hs3.2.2.1 u, ite_f h9,
        hs2.2.2.1 u, ite_f h9, hs1.2.2.1 u, ite_f h11u]
    have hr11_5 : (reg s5.hi 11).toNat = k := by
      rw [hs5.2.2.1 11, ite_f (by decide), hhi4, hs3.2.2.1 11, ite_f (by decide),
        hs2.2.2.1 11, ite_f (by decide), hs1.2.2.1 11, ite_t rfl, hkSub]
    have hr10_5 : (reg s5.hi 10).toNat = 0 := by rw [hs5.2.2.1 10, ite_t rfl]; rfl
    have hhiSz5 : s5.hi.size = s.hi.size :=
      hs5.2.1.trans (hhi4 ▸ hs3.2.1.trans (hs2.2.1.trans hs1.2.1))
    have hstk5 : s5.stk = s.stk :=
      hs5.2.2.2.2.1.trans ((by rw [hs4] : s4.stk = s3.stk).trans
        (hs3.2.2.2.2.1.trans (hs2.2.2.2.2.1.trans hs1.2.2.2.2.1)))
    have hrc5 : s5.retCount = s.retCount :=
      hs5.2.2.2.2.2.trans ((by rw [hs4] : s4.retCount = s3.retCount).trans
        (hs3.2.2.2.2.2.trans (hs2.2.2.2.2.2.trans hs1.2.2.2.2.2)))
    -- Run shift-left loop [38..45] -> PC 46
    refine safeExec_bind (bnDiv_shl1Loop ctx hsz hr.rFit nb.toNat s5 hs5.1 (hm5 ▸ hmoa.1)
      (by rw [hpres5 5 (by decide) (by decide) (by decide), hR0])
      (by rw [hpres5 3 (by decide) (by decide) (by decide), hNb])
      hbitLe1 (by rw [hr10_5]; omega) (by have := hr.nbGe; omega)) fun s6 hs6 => ?_
    have hsz6 := hs6.2.2.2.2.1
    have hmoa6 : MemOutAgree mem0 s6.mem q na r nb :=
      ⟨hsz6, fun j hj hdq hdr =>
        (hs6.2.2.2.2.2.2.1 j hj (by rw [hr10_5]; simpa using hdr)).trans
          ((getElem_eq_of_eq_nd hm5 (hm5 ▸ hmoa.1 ▸ hj) (hmoa.1 ▸ hj)).trans
            (hmoa.2 j hj hdq hdr))⟩
    have hB_eq6 : limbsNat s6.mem b.toNat nb.toNat = B := by
      apply limbsNat_congr hsz6 (by rw [hsz6]; exact hr.bFit) (hsz6 ▸ hsz)
      intro j hj1 hj2
      exact hmoa6.2 j (by have := hr.bFit; omega)
        (by rcases hr.disjQB with h1 | h2 <;> omega)
        (by rcases hr.disjRB with h1 | h2 <;> omega)
    let cbit := (reg s6.hi 9).toNat
    have hcbitLe : cbit ≤ 1 := hs6.2.2.2.1
    have hshlEq : limbsNat s6.mem r.toNat nb.toNat + cbit * 2 ^ (64 * nb.toNat) =
        2 * limbsNat s.mem r.toNat nb.toNat + (limbAt mem0 (a.toNat + w * 8) / 2 ^ k) % 2 := by
      have h := hs6.2.2.2.2.2.1
      rw [hr10_5, hm5, hbitVal] at h
      simpa using h
    have hT_lt_2B : limbsNat s6.mem r.toNat nb.toNat + cbit * 2 ^ (64 * nb.toNat) < 2 * B := by
      rw [hshlEq]
      have hblt : (limbAt mem0 (a.toNat + w * 8) / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hA_step : A / 2 ^ (w * 64 + k) =
        2 * (A / 2 ^ (w * 64 + (k + 1))) + (limbAt mem0 (a.toNat + w * 8) / 2 ^ k) % 2 :=
      limbsNat_div_bit hw (by omega) rfl rfl
    have hQ_div2 : (qHi * 2 ^ 64 + (reg s.hi 8).toNat) / 2 ^ k =
        2 * ((qHi * 2 ^ 64 + (reg s.hi 8).toNat) / 2 ^ (k + 1)) := by
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have h64div : 2 ^ (k + 1) ∣ 2 ^ 64 :=
        ⟨2 ^ (64 - (k + 1)), by rw [← Nat.pow_add, show (k + 1) + (64 - (k + 1)) = 64 by omega]⟩
      obtain ⟨d, hd⟩ := h64div
      have hmod0 : (qHi * 2 ^ 64 + (reg s.hi 8).toNat) % 2 ^ (k + 1) = 0 := by
        rw [hd, ← Nat.mul_assoc, Nat.mul_comm qHi, Nat.mul_assoc, Nat.mul_add_mod, hqwDiv]
      have hdm := Nat.div_add_mod (qHi * 2 ^ 64 + (reg s.hi 8).toNat) (2 ^ (k + 1))
      rw [hmod0, Nat.add_zero] at hdm
      conv => lhs; rw [← hdm, hpow, Nat.mul_assoc]
      rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)), ← hpow]
    have hT_eq : 2 * ((qHi * 2 ^ 64 + (reg s.hi 8).toNat) / 2 ^ (k + 1)) * B +
        (limbsNat s6.mem r.toNat nb.toNat + cbit * 2 ^ (64 * nb.toNat)) = A / 2 ^ (w * 64 + k) := by
      dsimp only [A, B] at hA_step ⊢
      rw [hshlEq, hA_step, ← hInv, Nat.mul_add, ← Nat.mul_assoc]; omega
    have hpres6 : ∀ u, u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 → u ≠ 14 →
        reg s6.hi u = reg s.hi u := by
      intro u h9 h10 h11u h12 h13 h14
      rw [hs6.2.2.1 u h9 h10 h12 h13 h14, hpres5 u h9 h10 h11u]
    have hr11_6 : (reg s6.hi 11).toNat = k := by
      rw [hs6.2.2.1 11 (by decide) (by decide) (by decide) (by decide) (by decide), hr11_5]
    have hr8_6 : reg s6.hi 8 = reg s.hi 8 := usePres6 hpres6 8 (by decide)
    -- Step [46]: jneI 9 0 57, then either directly 57 (if cbit = 1) or mov 9 3 + cmpLoop -> 57/66
    refine bindP (exec_jneI ctx (by decide) (by decide) hs6.1 rfl) fun s7 hs7 => ?_
    have hhi7 : s7.hi = s6.hi := by rw [hs7]
    have hm7 : s7.mem = s6.mem := by rw [hs7]
    have hstk7 : s7.stk = s.stk :=
      (by rw [hs7] : s7.stk = s6.stk).trans (hs6.2.2.2.2.2.2.2.1.trans hstk5)
    have hrc7 : s7.retCount = s.retCount :=
      (by rw [hs7] : s7.retCount = s6.retCount).trans (hs6.2.2.2.2.2.2.2.2.trans hrc5)
    have hafterCmp : SafeExec P s7 (fun sC =>
        sC.pc = (if limbsNat s6.mem r.toNat nb.toNat + cbit * 2 ^ (64 * nb.toNat) < B
                 then (entry + UInt32.ofNat 66).toUSize
                 else (entry + UInt32.ofNat 57).toUSize) ∧
        sC.hi.size = s.hi.size ∧
        (∀ u, u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 → u ≠ 14 → reg sC.hi u = reg s.hi u) ∧
        (reg sC.hi 11).toNat = k ∧
        sC.mem = s6.mem ∧ sC.stk = s.stk ∧ sC.retCount = s.retCount) := by
      by_cases hc0 : cbit = 0
      · have hr9_0 : reg s6.hi 9 = 0 := UInt64.toNat.inj hc0
        have hpc7 : s7.pc = (entry + UInt32.ofNat 47).toUSize := by rw [hs7, hr9_0]; rfl
        refine bindP (exec_mov ctx (by decide) hpc7 rfl) fun s8 hs8 => ?_
        refine safeExec_bind (bnDiv_cmpLoop ctx hsz hr.bFit hr.rFit nb.toNat s8
          (Nat.le_refl _) hs8.1
          (hs8.2.2.2.1 ▸ hm7 ▸ hsz6)
          (by rw [hs8.2.2.1 2, ite_f (by decide), hhi7, usePres6 hpres6 2 (by decide), hB0])
          (by rw [hs8.2.2.1 5, ite_f (by decide), hhi7, usePres6 hpres6 5 (by decide), hR0])
          (by rw [hs8.2.2.1 9, ite_t rfl, hhi7, usePres6 hpres6 3 (by decide), hNb]))
          fun s9 hs9 => safeExec_refl ?_
        have hm9 : s9.mem = s6.mem := hs9.2.2.2.1.trans (hs8.2.2.2.1.trans hm7)
        refine ⟨?_, hs9.2.1.trans (hs8.2.1.trans (hhi7 ▸ hs6.2.1.trans hhiSz5)),
          fun u h9 h10 h11u h12 h13 h14 => (hs9.2.2.1 u h9 h10 h12).trans
            (by rw [hs8.2.2.1 u, ite_f h9, hhi7]; exact hpres6 u h9 h10 h11u h12 h13 h14),
          by rw [hs9.2.2.1 11 (by decide) (by decide) (by decide), hs8.2.2.1 11,
            ite_f (by decide), hhi7, hr11_6],
          hm9, hs9.2.2.2.2.1.trans (hs8.2.2.2.2.1.trans hstk7),
          hs9.2.2.2.2.2.trans (hs8.2.2.2.2.2.trans hrc7)⟩
        rw [hs9.1, hs8.2.2.2.1, hm7, hB_eq6, hc0, Nat.zero_mul, Nat.add_zero]
      · have hc1 : cbit = 1 := by omega
        have hr9_ne : (reg s6.hi 9 != 0) = true :=
          bne_iff_ne.mpr (fun h => hc0 (by dsimp only [cbit]; rw [h]; rfl))
        have hpc7 : s7.pc = (entry + UInt32.ofNat 57).toUSize := by rw [hs7, hr9_ne]; rfl
        have hnotLt : ¬(limbsNat s6.mem r.toNat nb.toNat + cbit * 2 ^ (64 * nb.toNat) < B) := by
          have hBLt := limbsNat_lt mem0 b.toNat nb.toNat
          rw [hc1, Nat.one_mul]; omega
        exact safeExec_refl ⟨by rw [hpc7, ite_f hnotLt], hhi7 ▸ hs6.2.1.trans hhiSz5,
          fun u h9 h10 h11u h12 h13 h14 => hhi7 ▸ hpres6 u h9 h10 h11u h12 h13 h14,
          hhi7 ▸ hr11_6, hm7, hstk7, hrc7⟩
    refine safeExec_bind hafterCmp fun sC hsC => ?_
    obtain ⟨hpcC, hhiSzC, hpresC, hr11C, hmC, hstkC, hrcC⟩ := hsC
    -- Finish this bit (`< B` at 66 vs `≥ B` at 57) -> loop to 33 (k > 0) or exit to 62 (k = 0)
    have hstepDone : SafeExec P sC (fun sD =>
        sD.pc = (if k = 0 then (entry + UInt32.ofNat 62).toUSize
                 else (entry + UInt32.ofNat 33).toUSize) ∧
        sD.hi.size = s.hi.size ∧
        (∀ u, u ≠ 6 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 → u ≠ 14 →
          reg sD.hi u = reg s.hi u) ∧
        (reg sD.hi 11).toNat = k ∧
        (reg sD.hi 8).toNat % 2 ^ k = 0 ∧
        ∃ (hmoaD : MemOutAgree mem0 sD.mem q na r nb),
          (∀ j (hj : j < mem0.size),
            (j < r.toNat ∨ r.toNat + nb.toNat * 8 ≤ j) →
            sD.mem[j]'(hmoaD.1 ▸ hj) = s.mem[j]'(hmoa.1 ▸ hj)) ∧
          limbsNat sD.mem r.toNat nb.toNat < B ∧
          ((qHi * 2 ^ 64 + (reg sD.hi 8).toNat) / 2 ^ k) * B +
              limbsNat sD.mem r.toNat nb.toNat = A / 2 ^ (w * 64 + k) ∧
          sD.stk = s.stk ∧ sD.retCount = s.retCount) := by
      by_cases hltB : limbsNat s6.mem r.toNat nb.toNat + cbit * 2 ^ (64 * nb.toNat) < B
      · -- Branch B: `< B` at PC 66
        have hpc66 : sC.pc = (entry + UInt32.ofNat 66).toUSize := by rw [hpcC, ite_t hltB]
        have hc0 : cbit = 0 := by
          have hBLt := limbsNat_lt mem0 b.toNat nb.toNat
          by_cases h0 : cbit = 0
          · exact h0
          · exfalso; have : cbit = 1 := by omega
            rw [this, Nat.one_mul] at hltB; omega
        have hRLt' : limbsNat sC.mem r.toNat nb.toNat < B := by
          rw [hmC]; rw [hc0, Nat.zero_mul, Nat.add_zero] at hltB; exact hltB
        have hInv' : ((qHi * 2 ^ 64 + (reg sC.hi 8).toNat) / 2 ^ k) * B +
            limbsNat sC.mem r.toNat nb.toNat = A / 2 ^ (w * 64 + k) := by
          rw [hmC, usePres6 hpresC 8 (by decide),
            hQ_div2]
          rw [hc0, Nat.zero_mul, Nat.add_zero] at hT_eq
          exact hT_eq
        have hqwDiv' : (reg sC.hi 8).toNat % 2 ^ k = 0 := by
          rw [usePres6 hpresC 8 (by decide)]
          have hdm := Nat.div_add_mod (reg s.hi 8).toNat (2 ^ (k + 1))
          rw [hqwDiv, Nat.add_zero, Nat.pow_succ, Nat.mul_assoc] at hdm
          rw [← hdm, Nat.mul_mod_right]
        refine bindP (exec_jneI ctx (by decide) (by decide) hpc66 rfl) fun sD1 hsD1 => ?_
        by_cases hk0 : k = 0
        · have hr11_0 : reg sC.hi 11 = 0 := UInt64.toNat.inj (hr11C.trans hk0)
          have hpc67 : sD1.pc = (entry + UInt32.ofNat 67).toUSize := by rw [hsD1, hr11_0]; rfl
          refine bindP (exec_jmp ctx (by decide) hpc67 rfl) fun sD2 hsD2 => safeExec_refl ?_
          have hhiD : sD2.hi = sC.hi := (by rw [hsD2] : sD2.hi = sD1.hi).trans (by rw [hsD1])
          have hmD : sD2.mem = sC.mem := (by rw [hsD2] : sD2.mem = sD1.mem).trans (by rw [hsD1])
          have hstkD : sD2.stk = s.stk :=
            (by rw [hsD2] : sD2.stk = sD1.stk).trans ((by rw [hsD1] : sD1.stk = sC.stk).trans hstkC)
          have hrcD : sD2.retCount = s.retCount :=
            (by rw [hsD2] : sD2.retCount = sD1.retCount).trans
              ((by rw [hsD1] : sD1.retCount = sC.retCount).trans hrcC)
          refine ⟨by rw [hsD2, ite_t hk0], hhiD ▸ hhiSzC,
            fun u _ h8 h9 h10 h11u h12 h13 h14 => hhiD ▸ hpresC u h9 h10 h11u h12 h13 h14,
            hhiD ▸ hr11C, hhiD ▸ hqwDiv', hmD ▸ hmC ▸ hmoa6,
            fun j hj hdr =>
              (getElem_eq_of_eq_nd (hmD.trans hmC) ((hmD ▸ hmC ▸ hmoa6).1 ▸ hj) (hsz6 ▸ hj)).trans
                ((hs6.2.2.2.2.2.2.1 j hj (by rw [hr10_5]; simpa using hdr)).trans
                  (getElem_eq_of_eq_nd hm5 (hm5 ▸ hmoa.1 ▸ hj) (hmoa.1 ▸ hj))),
            hmD ▸ hRLt', hhiD ▸ hmD ▸ hInv', hstkD, hrcD⟩
        · have hr11_ne : (reg sC.hi 11 != 0) = true :=
            bne_iff_ne.mpr (fun h => hk0 (by rw [← hr11C, h]; rfl))
          refine safeExec_refl ?_
          have hhiD : sD1.hi = sC.hi := by rw [hsD1]
          have hmD : sD1.mem = sC.mem := by rw [hsD1]
          refine ⟨by rw [hsD1, hr11_ne, ite_f hk0]; rfl, hhiD ▸ hhiSzC,
            fun u _ h8 h9 h10 h11u h12 h13 h14 => hhiD ▸ hpresC u h9 h10 h11u h12 h13 h14,
            hhiD ▸ hr11C, hhiD ▸ hqwDiv', hmD ▸ hmC ▸ hmoa6,
            fun j hj hdr =>
              (getElem_eq_of_eq_nd (hmD.trans hmC) ((hmD ▸ hmC ▸ hmoa6).1 ▸ hj) (hsz6 ▸ hj)).trans
                ((hs6.2.2.2.2.2.2.1 j hj (by rw [hr10_5]; simpa using hdr)).trans
                  (getElem_eq_of_eq_nd hm5 (hm5 ▸ hmoa.1 ▸ hj) (hmoa.1 ▸ hj))),
            hmD ▸ hRLt', hhiD ▸ hmD ▸ hInv', (by rw [hsD1] : sD1.stk = sC.stk).trans hstkC,
            (by rw [hsD1] : sD1.retCount = sC.retCount).trans hrcC⟩
      · -- Branch A: `≥ B` at PC 57 -> subbLoop [70..77] -> set bit k in qw [78..80] -> [81..82]
        have hgeB : B ≤ limbsNat s6.mem r.toNat nb.toNat + cbit * 2 ^ (64 * nb.toNat) := by omega
        have hpc57 : sC.pc = (entry + UInt32.ofNat 57).toUSize := by rw [hpcC, ite_f hltB]
        refine bindP (exec_jneI ctx (by decide) (by decide) hpc57 rfl) fun sA1 hsA1 => ?_
        have hpc68 : sA1.pc = (entry + UInt32.ofNat 68).toUSize := by
          rw [hsA1, usePres6 hpresC 3 (by decide), hNb]
          have hne : (nb != 0) = true := bne_iff_ne.mpr (fun h => by
            have := hr.nbGe; rw [h] at this; exact absurd this (by decide))
          rw [hne]; rfl
        refine bindP (exec_movI ctx (by decide) hpc68 rfl) fun sA2 hsA2 => ?_
        refine bindP (exec_movI ctx (by decide) hsA2.1 rfl) fun sA3 hsA3 => ?_
        have hhiA1 : sA1.hi = sC.hi := by rw [hsA1]
        have hmA3 : sA3.mem = s6.mem :=
          hsA3.2.2.2.1.trans (hsA2.2.2.2.1.trans ((by rw [hsA1] : sA1.mem = sC.mem).trans hmC))
        have hpresA3 : ∀ u, u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 → u ≠ 14 →
            reg sA3.hi u = reg s.hi u := by
          intro u h9 h10 h11u h12 h13 h14
          rw [hsA3.2.2.1 u, ite_f h13, hsA2.2.2.1 u, ite_f h9, hhiA1]
          exact hpresC u h9 h10 h11u h12 h13 h14
        have hr9A3 : (reg sA3.hi 9).toNat = 0 := by
          rw [hsA3.2.2.1 9, ite_f (by decide), hsA2.2.2.1 9, ite_t rfl]; rfl
        have hr13A3 : (reg sA3.hi 13).toNat = 0 := by rw [hsA3.2.2.1 13, ite_t rfl]; rfl
        refine safeExec_bind (bnDiv_subbLoop ctx hsz hr.bFit hr.rFit hr.disjRB nb.toNat sA3 hsA3.1
          (hmA3 ▸ hsz6)
          (by rw [usePres6 hpresA3 2 (by decide), hB0])
          (by rw [usePres6 hpresA3 3 (by decide), hNb])
          (by rw [usePres6 hpresA3 5 (by decide), hR0])
          (by omega) (by rw [hr9A3]; omega) (by have := hr.nbGe; omega)) fun sA4 hsA4 => ?_
        have hszA4 := hsA4.2.2.2.2.1
        have hmoaA4 : MemOutAgree mem0 sA4.mem q na r nb :=
          ⟨hszA4, fun j hj hdq hdr =>
            (hsA4.2.2.2.2.2.2.1 j hj (by rw [hr9A3]; simpa using hdr)).trans
              ((getElem_eq_of_eq_nd hmA3 (hmA3 ▸ hsz6 ▸ hj) (hsz6 ▸ hj)).trans
                (hmoa6.2 j hj hdq hdr))⟩
        have hsubEq : limbsNat sA4.mem r.toNat nb.toNat + B =
            limbsNat s6.mem r.toNat nb.toNat + cbit * 2 ^ (64 * nb.toNat) := by
          have h := hsA4.2.2.2.2.2.1
          rw [hr9A3, hr13A3, hmA3] at h
          simp only [Nat.zero_mul, Nat.add_zero] at h
          rw [hB_eq6] at h
          have hrNewLt := limbsNat_lt sA4.mem r.toNat nb.toNat
          have hr6Lt := limbsNat_lt s6.mem r.toNat nb.toNat
          have hBLt := limbsNat_lt mem0 b.toNat nb.toNat
          have hboutEq : (reg sA4.hi 13).toNat = cbit := by
            have hbLe := hsA4.2.2.2.1
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbLe with hb0 | hb1
            · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcbitLe with hc0' | hc1'
              · omega
              · rw [hb0, Nat.zero_mul, Nat.add_zero] at h
                rw [hc1', Nat.one_mul] at hgeB hT_lt_2B; omega
            · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcbitLe with hc0' | hc1'
              · rw [hb1, Nat.one_mul] at h
                rw [hc0', Nat.zero_mul, Nat.add_zero] at hgeB hT_lt_2B; omega
              · omega
          rw [hboutEq] at h; exact h
        have hRLtA4 : limbsNat sA4.mem r.toNat nb.toNat < B := by omega
        -- Execute [78..80]: movI 6 1; shlM 9 6 11; or 8 8 9
        refine bindP (exec_movI ctx (by decide) hsA4.1 rfl) fun sA5 hsA5 => ?_
        refine bindP (exec_shlM ctx (by decide) hsA5.1 rfl) fun sA6 hsA6 => ?_
        refine bindP (exec_or ctx (by decide) hsA6.1 rfl) fun sA7 hsA7 => ?_
        have hr11A4 : (reg sA4.hi 11).toNat = k := by
          rw [hsA4.2.2.1 11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hsA3.2.2.1 11, ite_f (by decide), hsA2.2.2.1 11, ite_f (by decide), hhiA1, hr11C]
        have hr11A5 : reg sA5.hi 11 = UInt64.ofNat k := UInt64.toNat.inj (by
          rw [hsA5.2.2.1 11, ite_f (by decide), hr11A4, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)])
        have hr8A6 : reg sA6.hi 8 = reg s.hi 8 := by
          rw [hsA6.2.2.1 8, ite_f (by decide), hsA5.2.2.1 8, ite_f (by decide),
            hsA4.2.2.1 8 (by decide) (by decide) (by decide) (by decide) (by decide),
            usePres6 hpresA3 8 (by decide)]
        have hr8A7 : (reg sA7.hi 8).toNat = (reg s.hi 8).toNat + 2 ^ k := by
          rw [hsA7.2.2.1 8, ite_t rfl, hr8A6, hsA6.2.2.1 9, ite_t rfl,
            hsA5.2.2.1 6, ite_t rfl, hr11A5]
          exact u64_or_pow2_of_div (by omega) hqwDiv
        have hr11A7 : (reg sA7.hi 11).toNat = k := by
          rw [hsA7.2.2.1 11, ite_f (by decide), hsA6.2.2.1 11, ite_f (by decide),
            hsA5.2.2.1 11, ite_f (by decide), hr11A4]
        have hmA7 : sA7.mem = sA4.mem := hsA7.2.2.2.1.trans (hsA6.2.2.2.1.trans hsA5.2.2.2.1)
        have hhiSzA7 : sA7.hi.size = s.hi.size :=
          hsA7.2.1.trans (hsA6.2.1.trans (hsA5.2.1.trans (hsA4.2.1.trans
            (hsA3.2.1.trans (hsA2.2.1.trans (hhiA1 ▸ hhiSzC))))))
        have hpresA7 : ∀ u, u ≠ 6 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 → u ≠ 14 →
            reg sA7.hi u = reg s.hi u := by
          intro u h6 h8 h9 h10 h11u h12 h13 h14
          rw [hsA7.2.2.1 u, ite_f h8, hsA6.2.2.1 u, ite_f h9, hsA5.2.2.1 u, ite_f h6,
            hsA4.2.2.1 u h9 h10 h12 h13 h14, hpresA3 u h9 h10 h11u h12 h13 h14]
        have hstkA7 : sA7.stk = s.stk :=
          hsA7.2.2.2.2.1.trans (hsA6.2.2.2.2.1.trans (hsA5.2.2.2.2.1.trans
            (hsA4.2.2.2.2.2.2.2.1.trans (hsA3.2.2.2.2.1.trans (hsA2.2.2.2.2.1.trans
              ((by rw [hsA1] : sA1.stk = sC.stk).trans hstkC))))))
        have hrcA7 : sA7.retCount = s.retCount :=
          hsA7.2.2.2.2.2.trans (hsA6.2.2.2.2.2.trans (hsA5.2.2.2.2.2.trans
            (hsA4.2.2.2.2.2.2.2.2.trans (hsA3.2.2.2.2.2.trans (hsA2.2.2.2.2.2.trans
              ((by rw [hsA1] : sA1.retCount = sC.retCount).trans hrcC))))))
        have hqwDivA7 : (reg sA7.hi 8).toNat % 2 ^ k = 0 := by
          rw [hr8A7, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
          have hdm := Nat.div_add_mod (reg s.hi 8).toNat (2 ^ (k + 1))
          rw [hqwDiv, Nat.add_zero, Nat.pow_succ, Nat.mul_assoc] at hdm
          rw [← hdm, Nat.mul_mod_right]
        have hInvA7 : ((qHi * 2 ^ 64 + (reg sA7.hi 8).toNat) / 2 ^ k) * B +
            limbsNat sA7.mem r.toNat nb.toNat = A / 2 ^ (w * 64 + k) := by
          rw [hr8A7, hmA7, ← Nat.add_assoc, Nat.add_div_right _ (Nat.pow_pos (by decide)),
            hQ_div2, Nat.add_mul, Nat.one_mul]
          omega
        have hdisjA7 : ∀ j (hj : j < mem0.size), (j < r.toNat ∨ r.toNat + nb.toNat * 8 ≤ j) →
            sA7.mem[j]'(hmA7 ▸ hszA4 ▸ hj) = s.mem[j]'(hmoa.1 ▸ hj) := by
          intro j hj hdr
          exact (getElem_eq_of_eq_nd hmA7 (hmA7 ▸ hszA4 ▸ hj) (hszA4 ▸ hj)).trans
            ((hsA4.2.2.2.2.2.2.1 j hj (by rw [hr9A3]; simpa using hdr)).trans
              ((getElem_eq_of_eq_nd hmA3 (hmA3 ▸ hsz6 ▸ hj) (hsz6 ▸ hj)).trans
                ((hs6.2.2.2.2.2.2.1 j hj (by rw [hr10_5]; simpa using hdr)).trans
                  (getElem_eq_of_eq_nd hm5 (hm5 ▸ hmoa.1 ▸ hj) (hmoa.1 ▸ hj)))))
        -- Step [81]: jneI 11 0 33, then if k = 0 step [82]: jmp 62
        refine bindP (exec_jneI ctx (by decide) (by decide) hsA7.1 rfl) fun sD1 hsD1 => ?_
        by_cases hk0 : k = 0
        · have hr11_0 : reg sA7.hi 11 = 0 := UInt64.toNat.inj (hr11A7.trans hk0)
          have hpc82 : sD1.pc = (entry + UInt32.ofNat 82).toUSize := by rw [hsD1, hr11_0]; rfl
          refine bindP (exec_jmp ctx (by decide) hpc82 rfl) fun sD2 hsD2 => safeExec_refl ?_
          have hhiD : sD2.hi = sA7.hi := (by rw [hsD2] : sD2.hi = sD1.hi).trans (by rw [hsD1])
          have hmD : sD2.mem = sA7.mem := (by rw [hsD2] : sD2.mem = sD1.mem).trans (by rw [hsD1])
          refine ⟨by rw [hsD2, ite_t hk0], hhiD ▸ hhiSzA7,
            fun u h6 h8 h9 h10 h11u h12 h13 h14 => hhiD ▸ hpresA7 u h6 h8 h9 h10 h11u h12 h13 h14,
            hhiD ▸ hr11A7, hhiD ▸ hqwDivA7, hmD ▸ hmA7 ▸ hmoaA4,
            fun j hj hdr =>
              (getElem_eq_of_eq_nd hmD ((hmD ▸ hmA7 ▸ hmoaA4).1 ▸ hj) (hmA7 ▸ hszA4 ▸ hj)).trans
                (hdisjA7 j hj hdr),
            hmD ▸ hmA7 ▸ hRLtA4, hhiD ▸ hmD ▸ hInvA7,
            (by rw [hsD2] : sD2.stk = sD1.stk).trans
              ((by rw [hsD1] : sD1.stk = sA7.stk).trans hstkA7),
            (by rw [hsD2] : sD2.retCount = sD1.retCount).trans
              ((by rw [hsD1] : sD1.retCount = sA7.retCount).trans hrcA7)⟩
        · have hr11_ne : (reg sA7.hi 11 != 0) = true :=
            bne_iff_ne.mpr (fun h => hk0 (by rw [← hr11A7, h]; rfl))
          refine safeExec_refl ?_
          have hhiD : sD1.hi = sA7.hi := by rw [hsD1]
          have hmD : sD1.mem = sA7.mem := by rw [hsD1]
          refine ⟨by rw [hsD1, hr11_ne, ite_f hk0]; rfl, hhiD ▸ hhiSzA7,
            fun u h6 h8 h9 h10 h11u h12 h13 h14 => hhiD ▸ hpresA7 u h6 h8 h9 h10 h11u h12 h13 h14,
            hhiD ▸ hr11A7, hhiD ▸ hqwDivA7, hmD ▸ hmA7 ▸ hmoaA4,
            fun j hj hdr =>
              (getElem_eq_of_eq_nd hmD ((hmD ▸ hmA7 ▸ hmoaA4).1 ▸ hj) (hmA7 ▸ hszA4 ▸ hj)).trans
                (hdisjA7 j hj hdr),
            hmD ▸ hmA7 ▸ hRLtA4, hhiD ▸ hmD ▸ hInvA7,
            (by rw [hsD1] : sD1.stk = sA7.stk).trans hstkA7,
            (by rw [hsD1] : sD1.retCount = sA7.retCount).trans hrcA7⟩
    refine safeExec_bind hstepDone fun sD hsD => ?_
    obtain ⟨hpcD, hhiSzD, hpresD, hr11D, hqwDivD, hmoaD, hdisjD, hRLtD, hInvD, hstkD, hrcD⟩ := hsD
    cases k with
    | zero =>
      refine safeExec_refl
        ⟨by rw [hpcD]; rfl, hhiSzD, hpresD, hmoaD, hdisjD, hRLtD, ?_, hstkD, hrcD⟩
      simpa using hInvD
    | succ k' =>
      have hpc33 : sD.pc = (entry + UInt32.ofNat 33).toUSize := by rw [hpcD]; rfl
      refine safeExec_bind (bnDiv_bitLoop ctx hsz hr hbPos w hw qHi (k' + 1) sD
        (by omega) (by omega)
        hpc33 hmoaD
        (by rw [usePres8 hpresD 0 (by decide), hA0])
        (by rw [usePres8 hpresD 1 (by decide), hW])
        (by rw [usePres8 hpresD 2 (by decide), hB0])
        (by rw [usePres8 hpresD 3 (by decide), hNb])
        (by rw [usePres8 hpresD 4 (by decide), hQ0])
        (by rw [usePres8 hpresD 5 (by decide), hR0])
        hr11D
        (by rw [usePres8 hpresD 15 (by decide), h15])
        hqwDivD hRLtD hInvD) fun sE hsE => safeExec_refl ?_
      refine ⟨hsE.1, hsE.2.1.trans hhiSzD,
        fun u h6 h8 h9 h10 h11u h12 h13 h14 => (hsE.2.2.1 u h6 h8 h9 h10 h11u h12 h13 h14).trans
          (hpresD u h6 h8 h9 h10 h11u h12 h13 h14),
        hsE.2.2.2.1,
        fun j hj hdr => (hsE.2.2.2.2.1 j hj hdr).trans (hdisjD j hj hdr),
        hsE.2.2.2.2.2.1, hsE.2.2.2.2.2.2.1,
        hsE.2.2.2.2.2.2.2.1.trans hstkD, hsE.2.2.2.2.2.2.2.2.trans hrcD⟩

/-- Outer word loop `[27..65]`: computes quotient words `w - 1` down to `0`, landing at PC `65`
(`.ret 0`) with `limbsNat q na = A / B` and `limbsNat r nb = A % B`. -/
private theorem bnDiv_wordLoop {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {a na b nb q r : UInt64} {mem0 : ByteArray} (hsz : mem0.size < USize.size)
    (hr : PackNatDivRanges mem0.size a na b nb q r)
    (hbPos : 0 < limbsNat mem0 b.toNat nb.toNat) :
    let A := limbsNat mem0 a.toNat na.toNat
    let B := limbsNat mem0 b.toNat nb.toNat
    ∀ (w : Nat) (s : VM.State),
      0 < w → w ≤ na.toNat →
      s.pc = (entry + UInt32.ofNat 27).toUSize →
      MemOutAgree mem0 s.mem q na r nb →
      reg s.hi 0 = a →
      (reg s.hi 1).toNat = w →
      reg s.hi 2 = b →
      reg s.hi 3 = nb →
      reg s.hi 4 = q →
      reg s.hi 5 = r →
      limbsNat s.mem r.toNat nb.toNat < B →
      limbsNat s.mem (q.toNat + w * 8) (na.toNat - w) * B +
          limbsNat s.mem r.toNat nb.toNat = A / 2 ^ (w * 64) →
      SafeExec P s (fun s' =>
        s'.pc = (entry + UInt32.ofNat 65).toUSize ∧
        MemOutAgree mem0 s'.mem q na r nb ∧
        limbsNat s'.mem r.toNat nb.toNat < B ∧
        limbsNat s'.mem q.toNat na.toNat * B + limbsNat s'.mem r.toNat nb.toNat = A ∧
        s'.stk = s.stk ∧ s'.retCount = s.retCount)
  | 0, _, hpos, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | w + 1, s, _, hwLe, hpc, hmoa, hA0, hW, hB0, hNb, hQ0, hR0, hRLt, hInv => by
    let A := limbsNat mem0 a.toNat na.toNat
    let B := limbsNat mem0 b.toNat nb.toNat
    have hwSub : (reg s.hi 1 - 1).toNat = w := by
      have h1 : (1 : UInt64) ≤ reg s.hi 1 :=
        UInt64.le_iff_toNat_le.mpr (by rw [hW]; change 1 ≤ w + 1; omega)
      rw [UInt64.toNat_sub_of_le _ _ h1, hW]; rfl
    let wU := reg s.hi 1 - 1
    have haddrA := u64_addr_toUSize hsz (base := a) (idx := wU)
      (by rw [hwSub]; have := hr.aFit; omega)
    have haddrQ := u64_addr_toUSize hsz (base := q) (idx := wU)
      (by rw [hwSub]; have := hr.qFit; omega)
    -- Step [27..32]: subI 1, shlI 16, addM 8, ld8 15, movI 11 64, movI 8 0
    refine bindP (exec_subI ctx (by decide) hpc rfl) fun s1 hs1 => ?_
    refine bindP (exec_shlI ctx (by decide) hs1.1 rfl) fun s2 hs2 => ?_
    refine bindP (exec_addM ctx (by decide) hs2.1 rfl) fun s3 hs3 => ?_
    refine bindP (exec_ld8 ctx (by decide) hs3.1 rfl) fun s4 hs4 => ?_
    refine bindP (exec_movI ctx (by decide) hs4.1 rfl) fun s5 hs5 => ?_
    refine bindP (exec_movI ctx (by decide) hs5.1 rfl) fun s6 hs6 => ?_
    have hm6 : s6.mem = s.mem :=
      hs6.2.2.2.1.trans (hs5.2.2.2.1.trans (hs4.2.2.2.1.trans
        (hs3.2.2.2.1.trans (hs2.2.2.2.1.trans hs1.2.2.2.1))))
    have hstk6 : s6.stk = s.stk :=
      hs6.2.2.2.2.1.trans (hs5.2.2.2.2.1.trans (hs4.2.2.2.2.1.trans
        (hs3.2.2.2.2.1.trans (hs2.2.2.2.2.1.trans hs1.2.2.2.2.1))))
    have hrc6 : s6.retCount = s.retCount :=
      hs6.2.2.2.2.2.trans (hs5.2.2.2.2.2.trans (hs4.2.2.2.2.2.trans
        (hs3.2.2.2.2.2.trans (hs2.2.2.2.2.2.trans hs1.2.2.2.2.2))))
    have hpres6 : ∀ u, u ≠ 1 → u ≠ 8 → u ≠ 11 → u ≠ 15 → u ≠ 16 → reg s6.hi u = reg s.hi u := by
      intro u h1 h8 h11 h15 h16
      rw [hs6.2.2.1 u, ite_f h8, hs5.2.2.1 u, ite_f h11, hs4.2.2.1 u, ite_f h15,
        hs3.2.2.1 u, ite_f h8, hs2.2.2.1 u, ite_f h16, hs1.2.2.1 u, ite_f h1]
    have hr1_6 : (reg s6.hi 1).toNat = w := by
      rw [hs6.2.2.1 1, ite_f (by decide), hs5.2.2.1 1, ite_f (by decide),
        hs4.2.2.1 1, ite_f (by decide), hs3.2.2.1 1, ite_f (by decide),
        hs2.2.2.1 1, ite_f (by decide), hs1.2.2.1 1, ite_t rfl, hwSub]
    have hr16_6 : reg s6.hi 16 = wU <<< 3 := by
      rw [hs6.2.2.1 16, ite_f (by decide), hs5.2.2.1 16, ite_f (by decide),
        hs4.2.2.1 16, ite_f (by decide), hs3.2.2.1 16, ite_f (by decide),
        hs2.2.2.1 16, ite_t rfl, hs1.2.2.1 1, ite_t rfl]; rfl
    have hr11_6 : (reg s6.hi 11).toNat = 64 := by
      rw [hs6.2.2.1 11, ite_f (by decide), hs5.2.2.1 11, ite_t rfl]; rfl
    have hr8_6 : (reg s6.hi 8).toNat = 0 := by rw [hs6.2.2.1 8, ite_t rfl]; rfl
    have hlimbA : limbAt s.mem (a.toNat + w * 8) = limbAt mem0 (a.toNat + w * 8) := by
      apply limbAt_congr hmoa.1 (by rw [hmoa.1]; have := hr.aFit; omega) (hmoa.1 ▸ hsz)
      intro j hj1 hj2
      exact hmoa.2 j (by have := hr.aFit; omega)
        (by rcases hr.disjQA with h1 | h2 <;> omega)
        (by rcases hr.disjRA with h1 | h2 <;> omega)
    have hr15_6 : (reg s6.hi 15).toNat = limbAt mem0 (a.toNat + w * 8) := by
      rw [hs6.2.2.1 15, ite_f (by decide), hs5.2.2.1 15, ite_f (by decide),
        hs4.2.2.1 15, ite_t rfl, hs3.2.2.1 8, ite_t rfl,
        hs2.2.2.1 0, ite_f (by decide), hs1.2.2.1 0, ite_f (by decide), hA0,
        hs2.2.2.1 16, ite_t rfl, hs1.2.2.1 1, ite_t rfl,
        show (3 : UInt8).toUInt64 = 3 from rfl,
        hs3.2.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1, haddrA.2.2, hwSub, hlimbA,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (limbAt_lt ..)]
    let qHi := limbsNat s.mem (q.toNat + (w + 1) * 8) (na.toNat - (w + 1))
    -- Run inner bit loop [33..82] -> PC 62
    refine safeExec_bind (bnDiv_bitLoop ctx hsz hr hbPos w (by omega) qHi 64 s6 (by decide)
      (Nat.le_refl 64) hs6.1 (hm6 ▸ hmoa)
      (by rw [hpres6 0 (by decide) (by decide) (by decide) (by decide) (by decide), hA0])
      hr1_6
      (by rw [hpres6 2 (by decide) (by decide) (by decide) (by decide) (by decide), hB0])
      (by rw [hpres6 3 (by decide) (by decide) (by decide) (by decide) (by decide), hNb])
      (by rw [hpres6 4 (by decide) (by decide) (by decide) (by decide) (by decide), hQ0])
      (by rw [hpres6 5 (by decide) (by decide) (by decide) (by decide) (by decide), hR0])
      hr11_6 hr15_6 (by rw [hr8_6]) (hm6 ▸ hRLt)
      (by
        rw [hr8_6, Nat.add_zero, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), hm6,
          show w * 64 + 64 = (w + 1) * 64 by omega]
        exact hInv)) fun s7 hs7 => ?_
    obtain ⟨hpc7, _, hpres7, hmoa7, hdisjR7, hRLt7, hInv7, hstk7, hrc7⟩ := hs7
    -- Step [62..64]: addM 9 4 16; st8 8 9; jneI 1 0 27
    refine bindP (exec_addM ctx (by decide) hpc7 rfl) fun s8 hs8 => ?_
    refine bindP (step_st8 ctx (by decide) hs8.1 rfl) fun s9 hs9 => ?_
    obtain ⟨hfit9, hpc9, hhi9, hmem9, hstk9, hrc9⟩ := hs9
    refine bindP (exec_jneI ctx (by decide) (by decide) hpc9 rfl) fun s10 hs10 => ?_
    have hr9_8 : reg s8.hi 9 = q + (wU <<< 3) := by
      rw [hs8.2.2.1 9, ite_t rfl,
        usePres8 hpres7 4 (by decide),
        hpres6 4 (by decide) (by decide) (by decide) (by decide) (by decide), hQ0,
        usePres8 hpres7 16 (by decide),
        hr16_6]
    have hr8_8 : reg s8.hi 8 = reg s7.hi 8 := by rw [hs8.2.2.1 8, ite_f (by decide)]
    have hfitQ : (q + (wU <<< 3)).toUSize.toNat + 8 ≤ s7.mem.size := by
      rw [hmoa7.1, haddrQ.2.2, hwSub]; have := hr.qFit; omega
    have hm10 : s10.mem = s7.mem.usetUInt64LE (q + (wU <<< 3)).toUSize (reg s7.hi 8) hfitQ := by
      have hm10' : s10.mem = s9.mem := by rw [hs10]
      rw [hm10', hmem9]
      exact usetUInt64LE_congr_nd hs8.2.2.2.1 (congrArg UInt64.toUSize hr9_8) hr8_8
    have hmoa10 : MemOutAgree mem0 s10.mem q na r nb := by
      rw [hm10]
      exact memOutAgree_uset hmoa7 _ (Or.inl (by rw [haddrQ.2.2, hwSub]; omega))
    have hR_eq10 : limbsNat s10.mem r.toNat nb.toNat = limbsNat s7.mem r.toNat nb.toNat := by
      rw [hm10]
      exact limbsNat_uset_disjoint _ (by rw [hmoa7.1]; exact hr.rFit) (hmoa7.1 ▸ hsz)
        (by rw [haddrQ.2.2, hwSub]; rcases hr.disjQR with h1 | h2 <;> omega)
    have hqHi_eq10 : limbsNat s10.mem (q.toNat + (w + 1) * 8) (na.toNat - (w + 1)) = qHi := by
      have hqHi_7 : limbsNat s7.mem (q.toNat + (w + 1) * 8) (na.toNat - (w + 1)) = qHi := by
        apply limbsNat_congr (hmoa7.1.trans hmoa.1.symm)
          (by rw [hmoa7.1]; have := hr.qFit; omega) (hmoa7.1 ▸ hsz)
        intro j hj1 hj2
        have h1 := hdisjR7 j (by have := hr.qFit; omega)
          (by rcases hr.disjQR with h1 | h2 <;> omega)
        exact h1.trans (getElem_eq_of_eq_nd hm6 ((hm6 ▸ hmoa).1 ▸ by have := hr.qFit; omega)
          (hmoa.1 ▸ by have := hr.qFit; omega))
      rw [← hqHi_7, hm10]
      exact limbsNat_uset_disjoint _ (by rw [hmoa7.1]; have := hr.qFit; omega) (hmoa7.1 ▸ hsz)
        (Or.inr (by rw [haddrQ.2.2, hwSub]; omega))
    have hqNew : limbsNat s10.mem (q.toNat + w * 8) (na.toNat - w) =
        qHi * 2 ^ 64 + (reg s7.hi 8).toNat := by
      have hsp : na.toNat - w = (na.toNat - (w + 1)) + 1 := by omega
      rw [show na.toNat - w = 1 + (na.toNat - (w + 1)) by omega,
        limbsNat_add (m := 1), show q.toNat + w * 8 + 1 * 8 = q.toNat + (w + 1) * 8 by omega,
        hqHi_eq10]
      simp only [limbsNat, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
      rw [hm10, ← hwSub, ← haddrQ.2.2, limbAt_uset_self _ (hmoa7.1 ▸ hsz)]
      omega
    have hInv10 : limbsNat s10.mem (q.toNat + w * 8) (na.toNat - w) * B +
        limbsNat s10.mem r.toNat nb.toNat = A / 2 ^ (w * 64) := by
      rw [hqNew, hR_eq10]; exact hInv7
    have hRLt10 : limbsNat s10.mem r.toNat nb.toNat < B := hR_eq10.symm ▸ hRLt7
    have hr1_9 : (reg s9.hi 1).toNat = w := by
      rw [hhi9, hs8.2.2.1 1, ite_f (by decide),
        usePres8 hpres7 1 (by decide),
        hr1_6]
    have hhi10 : s10.hi = s8.hi := (by rw [hs10] : s10.hi = s9.hi).trans hhi9
    have hstk10 : s10.stk = s.stk :=
      (by rw [hs10] : s10.stk = s9.stk).trans
        (hstk9.trans (hs8.2.2.2.2.1.trans (hstk7.trans hstk6)))
    have hrc10 : s10.retCount = s.retCount :=
      (by rw [hs10] : s10.retCount = s9.retCount).trans
        (hrc9.trans (hs8.2.2.2.2.2.trans (hrc7.trans hrc6)))
    cases w with
    | zero =>
      have hr1_0 : reg s9.hi 1 = 0 := UInt64.toNat.inj hr1_9
      have hpc65 : s10.pc = (entry + UInt32.ofNat 65).toUSize := by rw [hs10, hr1_0]; rfl
      refine safeExec_refl ⟨hpc65, hmoa10, hRLt10, ?_, hstk10, hrc10⟩
      simpa using hInv10
    | succ w' =>
      have hr1_ne : (reg s9.hi 1 != 0) = true :=
        bne_iff_ne.mpr (fun h => by rw [h] at hr1_9; cases hr1_9)
      have hpc27 : s10.pc = (entry + UInt32.ofNat 27).toUSize := by rw [hs10, hr1_ne]; rfl
      have hpres10 : ∀ u, u = 0 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 → reg s10.hi u = reg s.hi u := by
        intro u hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          (rw [hhi10, hs8.2.2.1, ite_f (by decide),
            usePres8 hpres7 _ (by decide),
            hpres6 _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      refine safeExec_bind (bnDiv_wordLoop ctx hsz hr hbPos (w' + 1) s10 (by omega) (by omega)
        hpc27 hmoa10
        (by rw [hpres10 0 (by simp), hA0]) (by rw [hhi10, ← hhi9, hr1_9])
        (by rw [hpres10 2 (by simp), hB0]) (by rw [hpres10 3 (by simp), hNb])
        (by rw [hpres10 4 (by simp), hQ0]) (by rw [hpres10 5 (by simp), hR0])
        hRLt10 hInv10) fun sF hsF => safeExec_refl ?_
      exact ⟨hsF.1, hsF.2.1, hsF.2.2.1, hsF.2.2.2.1, hsF.2.2.2.2.1.trans hstk10,
        hsF.2.2.2.2.2.trans hrc10⟩

/-- End-to-end concrete execution of `bnDivModCanonCode` from entry `[0]` to `.ret 0` at `[65]`,
starting with `s.hi` matching `(a, na, b, nb, q, r)` via either `BytePrefix` or `FrameLiveAgree`! -/
private theorem bnDiv_run_to_ret {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {memFast : ByteArray} (hsz : s.mem.size < USize.size)
    {a na b nb q r : UInt64}
    (hpc : s.pc = entry.toUSize)
    (hfast : natDivModMemFast s.mem hsz a na b nb q r = some memFast)
    (hargs : ∀ (i : Slot), i.toNat < 6 → (hok : Frame.SlotOk s.hi i) →
      ∀ (hhi : s.hi.size < USize.size), Frame.get s.hi i hok hhi =
        match i.toNat with
        | 0 => a | 1 => na | 2 => b | 3 => nb | 4 => q | _ => r) :
    SafeExecPos P s (fun sRet =>
      sRet.pc = (entry + UInt32.ofNat 65).toUSize ∧
      sRet.mem = memFast ∧ sRet.stk = s.stk ∧ sRet.retCount = s.retCount) := by
  obtain ⟨hr, hbPos, hszF, hqF, hrF, houtF⟩ := packNatDivModMemFast_spec hsz hfast
  have hpc0 : s.pc = (entry + UInt32.ofNat 0).toUSize := by simp [hpc]
  -- Extract slot `1` = `na` at `[0]` (`jeqI 1 0 84`) and slot `3` = `nb` at `[1]` (`jeqI 3 0 83`)
  have hstep0 : SafeExecPos P s (fun s1 =>
      s1 = ⟨(entry + UInt32.ofNat 1).toUSize, s.hi, s.mem, s.stk, s.retCount⟩ ∧
      reg s.hi 1 = na) :=
    safeExecPos_step fun hs => by
      have hc : P.code[s.pc.toNat]'hs.hpc = .jeqI 1 0 (entry + UInt32.ofNat 84) :=
        (canon_code_eq ctx (by decide) hpc0 hs).trans rfl
      have hok : VM.InstrSafe P s (.jeqI 1 0 (entry + UInt32.ofNat 84)) := hc ▸ hs.hins
      have h1 : Frame.get s.hi 1 hok hs.hhi = na := hargs 1 (by decide) hok hs.hhi
      have h1Ne : (na == 0) = false := beq_false_of_ne (fun h => by
        have := hr.naGe; rw [h] at this; exact absurd this (by decide))
      refine ⟨⟨(entry + UInt32.ofNat 1).toUSize, s.hi, s.mem, s.stk, s.retCount⟩, ?_, rfl,
        by rw [reg_eq_get hok hs.hhi, h1]⟩
      rw [stepSafe_eq_of_code hs hc hok]
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      rw [h1, h1Ne, hpc0, canon_pc_add1 ctx (by decide)]; rfl
  refine safeExecPos_bind hstep0 fun s1 ⟨hs1Eq, hreg1⟩ => ?_
  have hstep1 : SafeExecPos P s1 (fun s2 =>
      s2 = ⟨(entry + UInt32.ofNat 2).toUSize, s.hi, s.mem, s.stk, s.retCount⟩ ∧
      reg s.hi 3 = nb) :=
    safeExecPos_step fun hs => by
      have hc : P.code[s1.pc.toNat]'hs.hpc = .jeqI 3 0 (entry + UInt32.ofNat 83) :=
        (canon_code_eq ctx (by decide)
          (by rw [hs1Eq] : s1.pc = (entry + UInt32.ofNat 1).toUSize) hs).trans rfl
      have hok : VM.InstrSafe P s1 (.jeqI 3 0 (entry + UInt32.ofNat 83)) := hc ▸ hs.hins
      have hhi1 : s1.hi = s.hi := by rw [hs1Eq]
      have h3 : Frame.get s1.hi 3 hok hs.hhi = nb := by
        have := hargs 3 (by decide) (hhi1 ▸ hok) (hhi1 ▸ hs.hhi)
        simpa [hhi1] using this
      have h3Ne : (nb == 0) = false := beq_false_of_ne (fun h => by
        have := hr.nbGe; rw [h] at this; exact absurd this (by decide))
      refine ⟨⟨(entry + UInt32.ofNat 2).toUSize, s.hi, s.mem, s.stk, s.retCount⟩, ?_, rfl,
        by rw [← hhi1, reg_eq_get hok hs.hhi, h3]⟩
      rw [stepSafe_eq_of_code hs hc hok]
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      rw [h3, h3Ne, show s1.pc = (entry + UInt32.ofNat 1).toUSize by rw [hs1Eq],
        canon_pc_add1 ctx (by decide), show s1.hi = s.hi by rw [hs1Eq],
        show s1.mem = s.mem by rw [hs1Eq], show s1.stk = s.stk by rw [hs1Eq],
        show s1.retCount = s.retCount by rw [hs1Eq]]; rfl
  refine safeExec_bind (safeExec_of_pos hstep1) fun s2 ⟨hs2Eq, hreg3⟩ => ?_
  -- Step [2] (`jneI 1 1 11`), [11] (`jeqI 1 0 18` not taken), [12] (`movI 8 0`)
  refine bindP (exec_jneI ctx (by decide) (by decide)
    (by rw [hs2Eq] : s2.pc = (entry + UInt32.ofNat 2).toUSize) rfl) fun s3 hs3 => ?_
  have hnaNe1 : (na != 1) = true := bne_iff_ne.mpr (fun h => by
    have := hr.naGe; rw [h] at this; exact absurd this (by decide))
  have hpc11 : s3.pc = (entry + UInt32.ofNat 11).toUSize := by rw [hs3, hs2Eq, hreg1, hnaNe1]; rfl
  refine bindP (exec_jeqI ctx (by decide) (by decide) hpc11 rfl) fun s4 hs4 => ?_
  have hnaNe0 : (na == 0) = false := beq_false_of_ne (fun h => by
    have := hr.naGe; rw [h] at this; exact absurd this (by decide))
  have hpc12 : s4.pc = (entry + UInt32.ofNat 12).toUSize := by
    rw [hs4, hs3, hs2Eq, hreg1, hnaNe0]; rfl
  -- At `[12]` (`movI 8 0`), `SlotOk s.hi 8` gives `72 ≤ s.hi.size`, locking in ALL 6 args `0..5`!
  have hstep12 : SafeExecPos P s4 (fun s5 =>
      s5.pc = (entry + UInt32.ofNat 13).toUSize ∧
      s5.hi.size = s.hi.size ∧
      reg s5.hi 0 = a ∧ reg s5.hi 1 = na ∧ reg s5.hi 2 = b ∧
      reg s5.hi 3 = nb ∧ reg s5.hi 4 = q ∧ reg s5.hi 5 = r ∧ reg s5.hi 8 = 0 ∧
      s5.mem = s.mem ∧ s5.stk = s.stk ∧ s5.retCount = s.retCount) :=
    safeExecPos_step fun hs => by
      have hc : P.code[s4.pc.toNat]'hs.hpc = .movI 8 0 :=
        (canon_code_eq ctx (by decide) hpc12 hs).trans rfl
      have hok : VM.InstrSafe P s4 (.movI 8 0) := hc ▸ hs.hins
      have hhi4 : s4.hi = s.hi := by rw [hs4, hs3, hs2Eq]
      have hhi8 : (8 : Slot).toNat * 8 + 7 < s.hi.size := by rw [← hhi4]; exact hok
      have h8n : (8 : Slot).toNat = 8 := rfl
      have hslotOk : ∀ (i : Slot), i.toNat < 6 → Frame.SlotOk s.hi i := fun i hi => by
        unfold Frame.SlotOk; omega
      have hhiSz : s.hi.size < USize.size := hhi4 ▸ hs.hhi
      let hi5 := Frame.set s4.hi 8 0 hok hs.hhi
      have hsz5 : hi5.size = s.hi.size := (Frame.set_size ..).trans (by rw [hhi4])
      have hreg5 : ∀ (i : Slot) (hi : i.toNat < 6), reg hi5 i =
          match i.toNat with
          | 0 => a | 1 => na | 2 => b | 3 => nb | 4 => q | _ => r := fun i hi => by
        have hne : (8 : Slot) ≠ i := fun h => by rw [← h] at hi; omega
        rw [reg_set_other hne hok hs.hhi, hhi4, reg_eq_get (hslotOk i hi) hhiSz]
        exact hargs i hi (hslotOk i hi) hhiSz
      refine ⟨⟨(entry + UInt32.ofNat 13).toUSize, hi5, s.mem, s.stk, s.retCount⟩, ?_, ?_⟩
      · rw [stepSafe_eq_of_code hs hc hok]
        dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
        rw [hpc12, canon_pc_add1 ctx (by decide),
          show s4.mem = s.mem by rw [hs4, hs3, hs2Eq],
          show s4.stk = s.stk by rw [hs4, hs3, hs2Eq],
          show s4.retCount = s.retCount by rw [hs4, hs3, hs2Eq]]
      · exact ⟨rfl, hsz5, hreg5 0 (by decide), hreg5 1 (by decide), hreg5 2 (by decide),
          hreg5 3 (by decide), hreg5 4 (by decide), hreg5 5 (by decide),
          reg_set_same hok hs.hhi, rfl, rfl, rfl⟩
  refine safeExec_bind (safeExec_of_pos hstep12) fun s5 hs5 => ?_
  obtain ⟨hpc13, _, ha5, hna5, hb5, hnb5, hq5, hr5, h8_5, hm5, hstk5, hrc5⟩ := hs5
  -- Zero loop `q` `[13..17]` -> PC 18
  refine safeExec_bind (bnDiv_zeroLoop ctx (offBase := 13) (sBase := 4) (sLim := 1) (by decide)
    rfl rfl rfl rfl rfl (by decide) (by decide) hsz hr.qFit na.toNat s5 hpc13 (hm5 ▸ rfl)
    hq5 hna5 (by rw [h8_5]; simp) (by have := hr.naGe; omega)) fun s6 hs6 => ?_
  have hnbNe0 : (nb == 0) = false := beq_false_of_ne (fun h => by
    have := hr.nbGe; rw [h] at this; exact absurd this (by decide))
  -- Step [18] (`jeqI 3 0 25` not taken), [19] (`movI 8 0`)
  refine bindP (exec_jeqI ctx (by decide) (by decide) hs6.1 rfl) fun s7 hs7 => ?_
  have hpc19 : s7.pc = (entry + UInt32.ofNat 19).toUSize := by
    rw [hs7, hs6.2.2.1 3 (by decide) (by decide) (by decide), hnb5, hnbNe0]; rfl
  refine bindP (exec_movI ctx (by decide) hpc19 rfl) fun s8 hs8 => ?_
  -- Zero loop `r` `[20..24]` -> PC 25
  have hhi7 : s7.hi = s6.hi := by rw [hs7]
  have hm8 : s8.mem = s6.mem := hs8.2.2.2.1.trans (by rw [hs7])
  refine safeExec_bind (bnDiv_zeroLoop ctx (offBase := 20) (sBase := 5) (sLim := 3) (by decide)
    rfl rfl rfl rfl rfl (by decide) (by decide) hsz hr.rFit nb.toNat s8 hs8.1
    (hm8 ▸ hs6.2.2.2.1)
    (by rw [hs8.2.2.1 5, ite_f (by decide), hhi7,
      hs6.2.2.1 5 (by decide) (by decide) (by decide), hr5])
    (by rw [hs8.2.2.1 3, ite_f (by decide), hhi7,
      hs6.2.2.1 3 (by decide) (by decide) (by decide), hnb5])
    (by rw [hs8.2.2.1 8, ite_t rfl]; simp) (by have := hr.nbGe; omega)) fun s9 hs9 => ?_
  -- Step [25] (`jneI 1 0 27` taken since `na ≥ 4`) -> PC 27
  refine bindP (exec_jneI ctx (by decide) (by decide) hs9.1 rfl) fun s10 hs10 => ?_
  have hpres9 : ∀ u, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 → reg s9.hi u = reg s5.hi u := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hs9.2.2.1 _ (by decide) (by decide) (by decide), hs8.2.2.1, ite_f (by decide),
        hhi7, hs6.2.2.1 _ (by decide) (by decide) (by decide)])
  have hnaNe0' : (na != 0) = true := bne_iff_ne.mpr (fun h => by
    have := hr.naGe; rw [h] at this; exact absurd this (by decide))
  have hpc27 : s10.pc = (entry + UInt32.ofNat 27).toUSize := by
    rw [hs10, hpres9 1 (by simp), hna5, hnaNe0']; rfl
  have hm10 : s10.mem = s9.mem := by rw [hs10]
  have hhi10 : s10.hi = s9.hi := by rw [hs10]
  have hmoa10 : MemOutAgree s.mem s10.mem q na r nb :=
    ⟨hm10 ▸ hs9.2.2.2.1, fun j hj hdq hdr =>
      (getElem_eq_of_eq_nd hm10 (hm10 ▸ hs9.2.2.2.1 ▸ hj) (hs9.2.2.2.1 ▸ hj)).trans
        ((hs9.2.2.2.2.2.1 j hj (by rw [hs8.2.2.1 8, ite_t rfl]; simpa using hdr)).trans
          ((getElem_eq_of_eq_nd hm8 (hm8 ▸ hs6.2.2.2.1 ▸ hj) (hs6.2.2.2.1 ▸ hj)).trans
            ((hs6.2.2.2.2.2.1 j hj (by rw [h8_5]; simpa using hdq)).trans
              (getElem_eq_of_eq_nd hm5 (hm5 ▸ hj) hj))))⟩
  have hR0_10 : limbsNat s10.mem r.toNat nb.toNat = 0 := by
    rw [hm10]; have h := hs9.2.2.2.2.1; rw [hs8.2.2.1 8, ite_t rfl] at h; simpa using h
  have hAdiv0 : limbsNat s.mem a.toNat na.toNat / 2 ^ (na.toNat * 64) = 0 :=
    Nat.div_eq_of_lt (by rw [Nat.mul_comm]; exact limbsNat_lt s.mem a.toNat na.toNat)
  have hstk10 : s10.stk = s.stk :=
    (by rw [hs10] : s10.stk = s9.stk).trans (hs9.2.2.2.2.2.2.1.trans (hs8.2.2.2.2.1.trans
      ((by rw [hs7] : s7.stk = s6.stk).trans (hs6.2.2.2.2.2.2.1.trans hstk5))))
  have hrc10 : s10.retCount = s.retCount :=
    (by rw [hs10] : s10.retCount = s9.retCount).trans (hs9.2.2.2.2.2.2.2.trans (hs8.2.2.2.2.2.trans
      ((by rw [hs7] : s7.retCount = s6.retCount).trans (hs6.2.2.2.2.2.2.2.trans hrc5))))
  -- Run outer word loop [27..65]
  refine safeExec_bind (bnDiv_wordLoop ctx hsz hr hbPos na.toNat s10 (by have := hr.naGe; omega)
    (Nat.le_refl _) hpc27 hmoa10
    (by rw [hhi10, hpres9 0 (by simp), ha5]) (by rw [hhi10, hpres9 1 (by simp), hna5])
    (by rw [hhi10, hpres9 2 (by simp), hb5]) (by rw [hhi10, hpres9 3 (by simp), hnb5])
    (by rw [hhi10, hpres9 4 (by simp), hq5]) (by rw [hhi10, hpres9 5 (by simp), hr5])
    (by rw [hR0_10]; exact hbPos)
    (by simp [limbsNat, hR0_10, hAdiv0])) fun sRet hsRet => safeExec_refl ?_
  obtain ⟨hpc65, hmoaF, hRLtF, hDivEqF, hstkF, hrcF⟩ := hsRet
  have hqEq : limbsNat sRet.mem q.toNat na.toNat =
      limbsNat s.mem a.toNat na.toNat / limbsNat s.mem b.toNat nb.toNat := by
    have hdm := Nat.div_add_mod (limbsNat s.mem a.toNat na.toNat) (limbsNat s.mem b.toNat nb.toNat)
    have hrm := Nat.mod_lt (limbsNat s.mem a.toNat na.toNat) hbPos
    have h1 := Nat.add_mul_div_right (limbsNat sRet.mem r.toNat nb.toNat)
      (limbsNat sRet.mem q.toNat na.toNat) hbPos
    rw [Nat.add_comm, hDivEqF] at h1
    rw [Nat.div_eq_of_lt hRLtF, Nat.zero_add] at h1
    exact h1.symm
  have hrEq : limbsNat sRet.mem r.toNat nb.toNat =
      limbsNat s.mem a.toNat na.toNat % limbsNat s.mem b.toNat nb.toNat := by
    have hdm := Nat.div_add_mod (limbsNat s.mem a.toNat na.toNat) (limbsNat s.mem b.toNat nb.toNat)
    rw [hqEq, Nat.mul_comm] at hDivEqF
    omega
  have hmemEq : sRet.mem = memFast :=
    mem_eq_of_natDiv_eq hr hsz hmoaF.1 hszF
      (hqEq.trans hqF.symm) (hrEq.trans hrF.symm) hmoaF.2 houtF
  exact ⟨hpc65, hmemEq, hstkF.trans hstk10, hrcF.trans hrc10⟩

private theorem runSafeSlow_of_done_nd {P : Prog} {s : VM.State} (hsh : VM.SafeHalts P s)
    {rs : List UInt64} {mem' : ByteArray}
    (hd : VM.stepSafe P s hsh.safeStep = .done rs mem') :
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hsh = (rs, mem') := by
  rcases s with ⟨pc, hi, mem0, stk, rc⟩
  conv => lhs; rw [VM.runSafeSlow]
  dsimp only
  split
  · next rs1 mem1 heq => cases heq.symm.trans hd; rfl
  · next pc1 hi1 mem1 stk1 rc1 heq =>
    have e : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rs mem' := heq.symm.trans hd
    cases e

private theorem rangeAll_get {f : Nat → Bool} :
    ∀ (k i u : Nat), rangeAll i k f = true → i ≤ u → u < i + k → f u = true
  | 0, _, _, _, _, hlt => by omega
  | k + 1, i, u, h, hle, hlt => by
    unfold rangeAll at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : u = i
    · subst heq; exact h.1
    · exact rangeAll_get k (i + 1) u h.2 (by omega) (by omega)

private theorem checkEntryArgsLive_get {P : Prog} {fnIdx : Nat} (hfn : fnIdx < P.fns.size)
    (hns : 6 ≤ P.fns[fnIdx].numSlots.toNat)
    (hlive : checkEntryArgsLive P fnIdx 6 = true) :
    checkFnEntryUnique P fnIdx P.fns[fnIdx].entry.toNat = true ∧
    ∀ u, u < 6 → (fnLiveRow P fnIdx 0).getD u false = true := by
  unfold checkEntryArgsLive at hlive
  rw [Array.getElem?_eq_getElem hfn] at hlive
  simp only [Bool.and_eq_true] at hlive
  refine ⟨hlive.1, fun u hu => ?_⟩
  have hbit : liveBitGet ((computeLiveHintsBits P.fns P.fns[fnIdx]
      (extractSlice P.code P.fns[fnIdx])).getD 0 #[]) u = true :=
    rangeAll_get 6 0 u hlive.2 (Nat.zero_le u) (by omega)
  have hposBits : 0 < (computeLiveHintsBits P.fns P.fns[fnIdx]
      (extractSlice P.code P.fns[fnIdx])).size := by
    by_cases h0 : (computeLiveHintsBits P.fns P.fns[fnIdx]
        (extractSlice P.code P.fns[fnIdx])).size = 0
    · exfalso
      have hemp : (computeLiveHintsBits P.fns P.fns[fnIdx]
          (extractSlice P.code P.fns[fnIdx])).getD 0 #[] = #[] := by simp [Array.getD, h0]
      rw [hemp] at hbit
      simp [liveBitGet, Array.getD] at hbit
    · omega
  simp only [Array.getD, hposBits, ↓reduceDIte] at hbit
  have huLt : u < P.fns[fnIdx].numSlots.toNat := by omega
  unfold fnLiveRow fnLiveTable
  rw [Array.getElem?_eq_getElem hfn]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hposBits,
    Option.map_some, Option.getD_some, bitsToRow, Array.getElem?_ofFn, huLt, ↓reduceDIte]
  exact hbit

private theorem readSlice_zero {hi : ByteArray} {rc : UInt16} (hrc : rc = 0)
    (h1 : Frame.SliceOk hi 0 rc) (h2 : hi.size < USize.size) :
    Frame.readSlice hi 0 rc h1 h2 = [] := by
  subst hrc; unfold Frame.readSlice; rw [Frame.readSliceAux]; rfl

private theorem copySlice_zero {src dst : ByteArray} {db : Slot} {rc : UInt16} (hrc : rc = 0)
    (h1 : Frame.SliceOk src 0 rc) (h2 : Frame.SliceOk dst db rc)
    (hs1 : src.size < USize.size) (hs2 : dst.size < USize.size) :
    Frame.copySlice src 0 dst db rc h1 h2 hs1 hs2 = dst := by
  subst hrc; unfold Frame.copySlice; rw [Frame.copySliceAux]; rfl

/-- Soundness of `stepPackNatDiv` (`opcode 129`) under `PackStepSpec` (`<= std3`, 32/64-bit
agnostic, supporting both `dirtyOk = true` and `dirtyOk = false`). -/
public theorem stepPackNatDiv_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = natDivOpcode) :
    PackStepSpec P pcByte hi mem bank
      (stepPackNatDiv P pp hchk env henv w hw pcByte hi mem bank hp hf hOp) := by
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hcoldSpec : ∀ (hfns' : env.fns = P.fns) (hmem' : mem.size < USize.size)
      (hhi' : hi.size < USize.size) (hbank' : CallBankOk bank)
      (hidx' : (pimm w pcByte hf hz).toNat < env.cold.size)
      (hsafe' : VM.InstrSafe P ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx')),
      PackStepSpec P pcByte hi mem bank
        (stepPackCold P env hfns' (pcByte >>> 3) hi mem bank hmem' hhi' hbank'
          (pimm w pcByte hf hz) hidx' hsafe') := by
    intro hfns' hmem' hhi' hbank' hidx' hsafe'
    refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
    have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
    subst hpcSame
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hc.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
    exact ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc,
      stepPackCold_eq_bankOutToByte hfns' hc hidx' (decodeWord_natDiv_ins hOp hdec) _,
      PackedStepRel.one hc _ rfl⟩
  unfold stepPackNatDiv
  dsimp only
  split
  · next hrc =>
    cases hstep : natDivModBankStep hi mem bank hs.hhi hs.hmem hs.hbank
        (callBankOk_head_ret0 hs.hbank hrc) with
    | none => exact hcoldSpec _ _ _ _ _ _
    | some out =>
      -- Unpack `natDivModBankStep = some out`
      unfold natDivModBankStep at hstep
      split at hstep
      · next h48 =>
          dsimp only at hstep
          let a  := Frame.get hi 0 (natDiv_slot_lt6_ok h48 0 (by decide)) hs.hhi
          let na := Frame.get hi 1 (natDiv_slot_lt6_ok h48 1 (by decide)) hs.hhi
          let b  := Frame.get hi 2 (natDiv_slot_lt6_ok h48 2 (by decide)) hs.hhi
          let nb := Frame.get hi 3 (natDiv_slot_lt6_ok h48 3 (by decide)) hs.hhi
          let q  := Frame.get hi 4 (natDiv_slot_lt6_ok h48 4 (by decide)) hs.hhi
          let r  := Frame.get hi 5 (natDiv_slot_lt6_ok h48 5 (by decide)) hs.hhi
          cases hfast : natDivModMemFast mem hs.hmem a na b nb q r with
          | none => rw [hfast] at hstep; cases hstep
          | some memFast =>
            rw [hfast] at hstep
            have houtEq : out = CallBank.execRet hi memFast bank 0 hs.hhi hs.hbank
                (by rw [hrc]; exact ⟨by decide, fun _ h => by cases h⟩)
                (callBankOk_head_ret0 hs.hbank hrc) := Option.some.inj hstep.symm
            have hszFast : memFast.size = mem.size :=
              (packNatDivModMemFast_spec hs.hmem hfast).2.2.1
            -- Unpack `checkPacked_natDiv_sound`
            have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by
              rw [← hw, ← hpcB]; exact hf
            have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = natDivOpcode := by
              subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
            obtain ⟨_, _, hfn, hpcEntry, hcanon⟩ := checkPacked_natDiv_sound hchk hs.hpc hOp'
            obtain ⟨hfn', _, _, hns17, _, hfit32, ⟨hfitCode, hcodeAt⟩, hargsLive⟩ :=
              checkBnDivModCanon_sound hcanon
            let fnIdx := (pfn12 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat
            let entry := (P.fns[fnIdx]'hfn').entry
            have ctx : CanonCtx P entry := ⟨hfit32, hfitCode, hcodeAt⟩
            have hpcUsz : (pcByte >>> 3) = entry.toUSize :=
              USize.toNat.inj (hpcEntry.trans (UInt32.toNat_toUSize entry).symm)
            -- Prove `PackStepSpec`
            intro pc n s hpcEq hn hsr
            have hpcSame : pc = pcByte >>> 3 := by
              rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
            subst hpcSame
            -- Extract `s.pc`, `s.mem = mem`, `s.retCount = 0`, and args `0..5` from `PackStateRel`
            have hsProps : s.pc = entry.toUSize ∧ s.mem = mem ∧ s.retCount = 0 ∧
                (∀ (i : Slot), i.toNat < 6 → (hok : Frame.SlotOk s.hi i) →
                  ∀ (hhiS : s.hi.size < USize.size), Frame.get s.hi i hok hhiS =
                    match i.toNat with
                    | 0 => a | 1 => na | 2 => b | 3 => nb | 4 => q | _ => r) := by
              unfold PackStateRel at hsr
              by_cases hdir : bank.dirtyOk = true
              · simp only [hdir, ↓reduceIte] at hsr
                obtain ⟨_, hlive⟩ := hsr
                rcases hlive with ⟨hpcS, hmemS, hrcS, _, _, idx, hidx, hgeI, hltI, _, hag⟩
                have huniq := checkEntryArgsLive_get hfn' (by rw [hns17]; decide) hargsLive
                have hidxEq : idx = fnIdx :=
                  checkFnEntryUnique_eq huniq.1 hidx
                    (hpcEntry ▸ hpcS ▸ hgeI) (hpcEntry ▸ hpcS ▸ hltI)
                subst hidxEq
                have hspcNat : s.pc.toNat = entry.toNat := by rw [← hpcS]; exact hpcEntry
                have hoff0 : s.pc.toNat - P.fns[fnIdx].entry.toNat = 0 := by
                  rw [hspcNat]; exact Nat.sub_self _
                refine ⟨hpcS.symm.trans hpcUsz, hmemS.symm, hrcS.symm.trans hrc,
                  fun i hi hok hhiS => ?_⟩
                have hagree := hag.2.2.2.2.2 i
                  (by rw [hns17, show (17 : UInt16).toNat = 17 from rfl]; omega)
                  (by rw [hoff0]; exact huniq.2 i.toNat hi)
                  hok (natDiv_slot_lt6_ok h48 i hi) hhiS hs.hhi
                rw [← hagree]
                have hiC : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨
                    i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 := by omega
                rcases hiC with h0 | h1 | h2 | h3 | h4 | h5
                · have he : i = 0 := UInt16.toNat.inj h0; subst he; rfl
                · have he : i = 1 := UInt16.toNat.inj h1; subst he; rfl
                · have he : i = 2 := UInt16.toNat.inj h2; subst he; rfl
                · have he : i = 3 := UInt16.toNat.inj h3; subst he; rfl
                · have he : i = 4 := UInt16.toNat.inj h4; subst he; rfl
                · have he : i = 5 := UInt16.toNat.inj h5; subst he; rfl
              · simp only [hdir] at hsr
                rcases hsr with ⟨hpcS, hbp, hmemS, _, hrcS, _, _⟩
                refine ⟨hpcS.symm.trans hpcUsz, hmemS.symm, hrcS.symm.trans hrc,
                  fun i hiLt hok hhiS => ?_⟩
                have heq : Frame.get s.hi i hok hhiS =
                    Frame.get hi i (natDiv_slot_lt6_ok h48 i hiLt) hs.hhi :=
                  (Frame.BytePrefix.get_eq hbp hok (natDiv_slot_lt6_ok h48 i hiLt) hhiS hs.hhi).symm
                rw [heq]
                have hiC : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨
                    i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 := by omega
                rcases hiC with h0 | h1 | h2 | h3 | h4 | h5
                · have he : i = 0 := UInt16.toNat.inj h0; subst he; rfl
                · have he : i = 1 := UInt16.toNat.inj h1; subst he; rfl
                · have he : i = 2 := UInt16.toNat.inj h2; subst he; rfl
                · have he : i = 3 := UInt16.toNat.inj h3; subst he; rfl
                · have he : i = 4 := UInt16.toNat.inj h4; subst he; rfl
                · have he : i = 5 := UInt16.toNat.inj h5; subst he; rfl
            obtain ⟨hpcS, hmemS, hrcS, hargsS⟩ := hsProps
            -- Execute concrete `bnDivModCanonCode` from entry `[0]` to `.ret 0` at `[65]`!
            have hfastS : natDivModMemFast s.mem (hmemS ▸ hs.hmem)
                a na b nb q r = some memFast := by
              have hcon : ∀ (m1 m2 : ByteArray) (hm : m1 = m2) (h1 : m1.size < USize.size),
                  natDivModMemFast m1 h1 a na b nb q r =
                    natDivModMemFast m2 (hm ▸ h1) a na b nb q r := by
                intro m1 m2 hm h1; subst hm; rfl
              exact (hcon s.mem mem hmemS (hmemS ▸ hs.hmem)).trans hfast
            have hrunRet := bnDiv_run_to_ret ctx (hmemS ▸ hs.hmem) hpcS hfastS hargsS n hn
            obtain ⟨k, sRet, hnRet, hkPos, hkLe,
              ⟨hpc65, hmemRet, hstkRet, hrcRet⟩, hslowRet⟩ := hrunRet
            have hsRetSafe := VM.SafeHalts.safeStep ⟨n - k, hnRet⟩
            have hc65 : P.code[sRet.pc.toNat]'hsRetSafe.hpc = .ret 0 :=
              (canon_code_eq ctx (by decide) hpc65 hsRetSafe).trans rfl
            -- Now match `s.stk` vs `bank.toStack` at `.ret 0`!
            cases hts : bank.toStack with
            | nil =>
              have hretBank := CallBank.execRet_nil hi memFast bank 0 hs.hhi hs.hbank
                (by rw [hrc]; exact ⟨by decide, fun _ h => by cases h⟩)
                (callBankOk_head_ret0 hs.hbank hrc) hts
              have hstkNil : s.stk = [] := by
                unfold PackStateRel at hsr
                by_cases hdir : bank.dirtyOk = true
                · simp only [hdir, ↓reduceIte] at hsr
                  have hst := hsr.2.2.2.2.2.1; rw [hts] at hst
                  cases h0 : s.stk with
                  | nil => rfl
                  | cons _ _ => rw [h0] at hst; cases hst
                · simp only [hdir] at hsr
                  have hst := hsr.2.2.2.1; rw [hts] at hst
                  cases h0 : s.stk with
                  | nil => rfl
                  | cons _ _ => rw [h0] at hst; cases hst
              have hstep65 : VM.stepSafe P sRet hsRetSafe = .done [] memFast := by
                have hstkR : sRet.stk = [] := hstkRet.trans hstkNil
                have hrcR : sRet.retCount = 0 := hrcRet.trans hrcS
                rcases sRet with ⟨pcR, hiR, memR, stkR, rcR⟩
                dsimp only at hstkR hrcR hmemRet hc65 ⊢
                subst hstkR; subst hrcR; subst hmemRet
                rw [stepSafe_eq_of_code hsRetSafe hc65 (hc65 ▸ hsRetSafe.hins)]
                dsimp only [VM.stepSafeAux, VM.execRet, VM.LoopOut.toStepOut]
                rw [readSlice_zero rfl]
              have hslowDone := runSafeSlow_of_done_nd ⟨n - k, hnRet⟩ hstep65
              have hresEq : bankOutToByte out = .done [] memFast := by
                rw [houtEq, hretBank]; dsimp only [bankOutToByte]
                rw [readSlice_zero hrc]
              dsimp only
              rw [hresEq]
              exact ⟨(hslowDone.symm.trans hslowRet), hszFast⟩
            | cons sb restB =>
              obtain ⟨bk', hretBank, hbkOk', hbkDir', hbkRc', hbkStk'⟩ :=
                CallBank.execRet_cons hi memFast bank 0 hs.hhi hs.hbank
                  (by rw [hrc]; exact ⟨by decide, fun _ h => by cases h⟩)
                  (callBankOk_head_ret0 hs.hbank hrc) hts
              have hresEq : bankOutToByte out = .next (sb.pc <<< 3) sb.hi memFast bk' := by
                rw [houtEq, hretBank]; dsimp only [bankOutToByte]
                rw [copySlice_zero hrc]
              dsimp only
              rw [hresEq]
              -- Step `.ret 0` on `sRet` (`s.stk = sa :: restA`)
              have hstkCons : ∃ sa restA, s.stk = sa :: restA := by
                unfold PackStateRel at hsr
                by_cases hdir : bank.dirtyOk = true
                · simp only [hdir, ↓reduceIte] at hsr
                  have hst := hsr.2.2.2.2.2.1; rw [hts] at hst
                  cases h0 : s.stk with
                  | nil => rw [h0] at hst; cases hst
                  | cons sa restA => exact ⟨sa, restA, rfl⟩
                · simp only [hdir] at hsr
                  have hst := hsr.2.2.2.1; rw [hts] at hst
                  cases h0 : s.stk with
                  | nil => rw [h0] at hst; cases hst
                  | cons sa restA => exact ⟨sa, restA, rfl⟩
              obtain ⟨sa, restA, hstkEq⟩ := hstkCons
              have hstep65 : VM.stepSafe P sRet hsRetSafe =
                  .next ⟨sa.pc, sa.hi, memFast, restA, sa.retCount⟩ := by
                have hstkR : sRet.stk = sa :: restA := hstkRet.trans hstkEq
                have hrcR : sRet.retCount = 0 := hrcRet.trans hrcS
                rcases sRet with ⟨pcR, hiR, memR, stkR, rcR⟩
                dsimp only at hstkR hrcR hmemRet hc65 ⊢
                subst hstkR; subst hrcR; subst hmemRet
                rw [stepSafe_eq_of_code hsRetSafe hc65 (hc65 ▸ hsRetSafe.hins)]
                rfl
              obtain ⟨m, hmEq, hmRet⟩ := safeHaltsIn_step_pred hnRet hsRetSafe hstep65
              have hslowStep := runSafeSlow_next_eq ⟨n - k, hnRet⟩ ⟨m, hmRet⟩ hstep65
              have hpackNext : PackStateRel P ⟨sa.pc, sa.hi, memFast, restA, sa.retCount⟩
                  ⟨sb.pc, sb.hi, memFast, bk'⟩ := by
                unfold PackStateRel at hsr ⊢
                by_cases hdir : bank.dirtyOk = true
                · have hdir' : bk'.dirtyOk = true := hbkDir'.trans hdir
                  simp only [hdir, hdir', ↓reduceIte] at hsr ⊢
                  obtain ⟨hg, hlive⟩ := hsr
                  have hst := hlive.2.2.2.2.1
                  rw [hstkEq, hts, hrcS] at hst
                  cases hst with
                  | cons cidx hcidx ck hck1 hspc hspcEq hsrb hsrc hcfnRc _ hsag hpost hrestL =>
                    refine ⟨hg, hspc.symm, rfl, hbkRc'.trans hsrc.symm, hbkOk',
                      hbkStk'.symm ▸ (hcfnRc.symm ▸ hrestL), cidx, hcidx,
                      by dsimp only; omega, by dsimp only; omega, hcfnRc, ?_⟩
                    have hoff : sa.pc.toNat - P.fns[cidx].entry.toNat = ck + 1 := by omega
                    rw [hoff]
                    exact hsag.mono (hg.row_sz hcidx hck1) fun v hv hlv =>
                      hpost v hv hlv
                        (by change ¬(sa.retBase.toNat ≤ v ∧ v < sa.retBase.toNat + 0); omega)
                · have hdir' : ¬bk'.dirtyOk = true := by rw [hbkDir']; exact hdir
                  simp only [hdir, hdir'] at hsr ⊢
                  have hst := hsr.2.2.2.1
                  have hdirF : bank.dirtyOk = false := hsr.2.2.2.2.2.2
                  rw [hstkEq, hts] at hst
                  cases hst with
                  | cons hspc hsbp _ hsrc hrestP =>
                    exact ⟨hspc.symm, hsbp, rfl, hbkStk'.symm ▸ hrestP, hbkRc'.trans hsrc.symm,
                      hbkOk', hbkDir'.trans hdirF⟩
              exact ⟨sb.pc, m, ⟨sa.pc, sa.hi, memFast, restA, sa.retCount⟩, hmRet,
                pack_pc_shl3_u sb.pc, by omega, hpackNext, hszFast, hslowStep.trans hslowRet⟩
      · cases hstep
  · exact hcoldSpec _ _ _ _ _ _

end LeanQbe.T.FastInterp
